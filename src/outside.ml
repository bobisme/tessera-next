(* What the evaluator asks the system for: files, folders and variables. The same as backend/runtime/src/files.rs, with the same numbers of
   io.error, 0 if all went well. What a function found waits here until the next primitive takes it. *)

exception Went of int64

let reason = ref ""
let loaded = ref ""

(* The size, the seconds and nanoseconds of the last change, and the number of the kind. *)
let looked = ref [||]
let entries = ref [||]

(* `making`: there "Not a directory" is not the same as NotFound. *)
let went_well ?(making = false) work =
  match work () with
  | () -> 0L
  | exception Went number -> number
  | exception Unix.Unix_error (error, _, _) -> (
      match error with
      | ENOTDIR when not making -> 1L
      | ENOENT -> 1L
      | EACCES | EPERM | EROFS -> 2L
      | ENOSPC -> 3L
      | EPIPE -> 6L
      | EEXIST -> 8L
      | _ -> reason := Unix.error_message error; 7L)

let refuse error = raise (Unix.Unix_error (error, "", ""))
let is_folder path = match Disk.stat path with found -> Some (found.st_kind = Unix.S_DIR) | exception Unix.Unix_error _ -> None

(* The name for the system. No file has a zero in its name: nothing is found there, and nothing can be made. *)
let name_or other path =
  match File_names.to_bytes path with
  | None -> raise (Went 5L)
  | Some name -> if String.contains name '\000' then other () else name

let to_find = name_or (fun () -> raise (Went 1L))
let to_make = name_or (fun () -> refuse EINVAL)

(* What a program printed is no text: where, and how many lines are `above`. *)
let where_bad ?(above = 0) text =
  let rec go i line start =
    let found = String.get_utf_8_uchar text i in
    if not (Uchar.utf_decode_is_valid found) then Printf.sprintf "line %d, byte %d is \\x%02x" line (i - start + 1) (Char.code text.[i])
    else if text.[i] = '\n' then go (i + 1) (line + 1) (i + 1)
    else go (i + Uchar.utf_decode_length found) line start
  in
  go 0 (above + 1) 0

let most = 8 * 1024 * 1024

let load path =
  went_well (fun () ->
      let file = Disk.openfile (to_find path) [ Unix.O_RDONLY ] 0 in
      Fun.protect ~finally:(fun () -> Disk.close file) (fun () ->
          let rec go bytes used =
            let count = Disk.read file bytes used (Bytes.length bytes - used) in
            let used = used + count in
            if used > most then raise (Went 4L)
            else if count = 0 then Bytes.sub_string bytes 0 used
            else go (if used < Bytes.length bytes then bytes else Bytes.extend bytes 0 (min used (most + 1 - used))) used
          in
          let text = go (Bytes.create 1024) 0 in
          if not (String.is_valid_utf_8 text) then raise (Went 5L);
          loaded := text))

(* ---- files that are read line by line: the same as backend/runtime/src/streams.rs ---- *)

type reader = { mutable file : Disk.file option; mutable code : int64; mutable why : string; mutable waiting : string; mutable from : int; mutable lines : int; names : bool; child : Process.t option }

(* By number: whoever is in this table must not hold the name, or nobody would ever let go of it. *)
let readers : (int, reader) Hashtbl.t = Hashtbl.create 8
let count = ref 0
let line = ref ""

let end_ reader code =
  Option.iter Disk.close reader.file;
  Option.iter Process.stop reader.child;
  reader.file <- None;
  reader.waiting <- "";
  reader.from <- 0;
  if code > 0L then reader.why <- !reason;
  reader.code <- code;
  code

let end_of_file = -1L

(* Nobody counts here who holds a file. It is closed when the memory of its name is freed, so that has to happen before there are too many. *)
let name_of reader =
  incr count;
  let number = !count in
  Hashtbl.replace readers number reader;
  let own = string_of_int number in
  Gc.finalise (fun _ -> ignore (end_ reader end_of_file); Hashtbl.remove readers number) own;
  own

let open_lines path =
  let reader = { file = None; code = end_of_file; why = ""; waiting = ""; from = 0; lines = 0; names = false; child = None } in
  let rec go again path =
    match Disk.openfile path [ Unix.O_RDONLY ] 0 with
    | file -> reader.file <- Some file
    | exception Unix.Unix_error ((EMFILE | ENFILE), _, _) when again -> Gc.full_major (); go false path
  in
  let code = went_well (fun () -> go true (to_find path)) in
  if code > 0L then (reader.code <- code; reader.why <- !reason);
  name_of reader

(* A program and its words, which is started at once. `names`: it prints names of files. *)
let start_program ?(names = false) ~input ~directory ~variables words =
  let started = ref None in
  (* One that nobody reads any more ends now, not at some later time. *)
  if Hashtbl.fold (fun _ reader found -> found || (reader.file <> None && reader.child <> None)) readers false then Gc.full_major ();
  let code =
    went_well (fun () ->
        let given texts = List.map (fun text -> try to_make text with Went _ -> refuse EINVAL) texts in
        let words = given words and variables = given variables in
        try
          let directory = try to_make directory with Went _ | Unix.Unix_error _ -> raise (Unix.Unix_error (EINVAL, "chdir", "")) in
          started := Some (Process.start ~input ~directory ~variables words)
        with Unix.Unix_error (error, "chdir", _) -> reason := Unix.error_message error; raise (Went 9L))
  in
  name_of
    (match !started with
    | Some (output, child) -> { file = Some (Disk.Real output); code = end_of_file; why = ""; waiting = ""; from = 0; lines = 0; names; child = Some child }
    | None -> { file = None; code; why = !reason; waiting = ""; from = 0; lines = 0; names = false; child = None })

let piece = Bytes.create 65536
let read_from reader file = match reader.child with Some child -> Process.read child (Disk.descriptor file) piece | None -> Disk.read file piece 0 (Bytes.length piece)

(* Behind the last byte: that is the end, or the program ended badly. *)
let last reader = match reader.child with Some child -> (match Process.finish child with 0L -> end_of_file | code -> code) | None -> end_of_file

(* Whoever hears of a bad end can ask for more. *)
let told reader code = if Process.is_bad_end code then Option.iter Process.report reader.child; code

(* All that a program prints. *)
let all_of own =
  let reader = Hashtbl.find readers (int_of_string own) in
  match reader.file with
  | None -> reason := reader.why; reader.code
  | Some file -> (
      let all = Buffer.create 1024 and count = ref 1 in
      match went_well (fun () -> while !count > 0 do count := read_from reader file; Buffer.add_subbytes all piece 0 !count; if Buffer.length all > most then raise (Went 4L) done) with
      | 0L -> (
          match last reader with
          | -1L -> ignore (end_ reader end_of_file); if reader.names then (line := File_names.of_bytes (Buffer.contents all); 0L) else if String.is_valid_utf_8 (Buffer.contents all) then (line := Buffer.contents all; 0L) else (reason := where_bad (Buffer.contents all); 5L)
          | code -> ignore (end_ reader end_of_file); line := (if reader.names then File_names.of_bytes else Process.any_text) (Buffer.contents all); told reader code)
      | code -> end_ reader code)

(* std.process.show. Only tests run it here, and there is no terminal for it: `print` gets what it says. A native program hands its own files over (backend/runtime/src/shown.rs). *)
let show print words =
  let own = start_program ~input:"" ~directory:"." ~variables:[] words in
  let code = all_of own in
  let code = if code = 5L then 0L else code in
  if code = 0L || Process.is_bad_end code then (print !line; line := "");
  if Process.is_bad_end code then (Buffer.add_string Process.heard !Process.errors; Process.errors := "");
  code

let next_line own =
  let reader = Hashtbl.find readers (int_of_string own) in
  let give text =
    reader.lines <- reader.lines + 1;
    if reader.names then (line := File_names.of_bytes text; 0L)
    else if String.is_valid_utf_8 text then (line := text; 0L) else (ignore (end_ reader 5L); reason := where_bad ~above:(reader.lines - 1) text; 5L)
  in
  (* `seen`: so much of what waits has no end of a line in it. *)
  let rec go parts seen =
    match reader.file with
    | None -> let code = reader.code in reader.code <- end_of_file; if code > 0L then reason := reader.why; told reader code
    | Some file -> (
        match String.index_from_opt reader.waiting reader.from '\n' with
        | Some at ->
            let text = String.concat "" (List.rev (String.sub reader.waiting reader.from (at - reader.from) :: parts)) in
            reader.from <- at + 1;
            let n = String.length text in
            let text = if n > 0 && text.[n - 1] = '\r' then String.sub text 0 (n - 1) else text in
            if String.length text > most then end_ reader 4L else give text
        | None -> (
            let rest = String.sub reader.waiting reader.from (String.length reader.waiting - reader.from) in
            let parts = rest :: parts and seen = seen + String.length rest in
            reader.waiting <- "";
            reader.from <- 0;
            if seen > most + 1 then end_ reader 4L
            else
              let read = ref 0 in
              match went_well (fun () -> read := read_from reader file) with
              | 0L when !read > 0 -> reader.waiting <- Bytes.sub_string piece 0 !read; go parts seen
              | 0L ->
                  let text = String.concat "" (List.rev parts) in
                  if String.length text > most then end_ reader 4L
                  else
                    let code = if text = "" then 0L else give text in
                    if code <> 0L then code
                    else
                      let last = last reader in
                      ignore (end_ reader last);
                      if text <> "" then 0L else (reader.code <- end_of_file; told reader last)
              | code -> end_ reader code))
  in
  go [] 0

(* The next `size` bytes, fewer only at the end of the file. *)
let next_chunk own size =
  let reader = Hashtbl.find readers (int_of_string own) in
  let rec go () =
    let waiting = String.length reader.waiting - reader.from in
    let read = ref 0 in
    match reader.file with
    | None -> let code = reader.code in reader.code <- end_of_file; if code > 0L then reason := reader.why; code
    | Some _ when waiting >= size ->
        line := String.sub reader.waiting reader.from size;
        reader.from <- reader.from + size;
        0L
    | Some file -> (
        match went_well (fun () -> read := read_from reader file) with
        | 0L ->
            let rest = String.sub reader.waiting reader.from waiting in
            if !read > 0 then (reader.waiting <- rest ^ Bytes.sub_string piece 0 !read; reader.from <- 0; go ())
            else (
              ignore (end_ reader end_of_file);
              if rest = "" then end_of_file else (line := rest; 0L))
        | code -> end_ reader code)
  in
  go ()

let look path =
  went_well (fun () ->
      let found = Disk.lstat (to_find path) in
      let seconds = Float.floor found.st_mtime in
      let kind = match found.st_kind with Unix.S_REG -> 0L | S_DIR -> 1L | S_LNK -> 2L | _ -> 3L in
      (* OCaml has the time as a decimal number, so its last nanoseconds are not those of a native program (bn-lyf8). *)
      looked := [| found.st_size; Int64.of_float seconds; Int64.of_float ((found.st_mtime -. seconds) *. 1e9); kind |])

let enter path =
  let is_there = match to_find path with name -> is_folder name <> None | exception Went _ -> false in
  went_well ~making:is_there (fun () ->
      let folder = Disk.opendir (to_find path) in
      Fun.protect ~finally:(fun () -> Disk.closedir folder) (fun () ->
          let rec all found =
            match Disk.readdir folder with "." | ".." -> all found | name -> all (name :: found) | exception End_of_file -> found
          in
          entries := Array.of_list (List.map File_names.of_bytes (all []))))

let make_folder path =
  went_well ~making:true (fun () ->
      let path = to_make path in
      if path = "" then raise (Went 1L);
      let n = String.length path in
      let make last name =
        try Disk.mkdir name 0o777
        with Unix.Unix_error (error, _, _) -> ( match is_folder name with Some true -> () | Some false when not last -> refuse ENOTDIR | _ -> refuse error)
      in
      (* a//b and a/ have no other folders than a/b and a. *)
      for i = 1 to n do
        if (i = n || path.[i] = '/') && (i = 1 || path.[i - 1] <> '/') then make (i = n) (String.sub path 0 i)
      done)

(* As in every native program: a pipe that is closed and a file that may not get larger are errors, and no signal ends the evaluator. *)
let without_signals work =
  let before = List.map (fun signal -> (signal, Sys.signal signal Sys.Signal_ignore)) [ Sys.sigpipe; Sys.sigxfsz ] in
  Fun.protect ~finally:(fun () -> List.iter (fun (signal, old) -> Sys.set_signal signal old) before) work

(* Closes the file in any case. Some systems say only there that the disk is full. *)
let write_to ?(behind = ignore) file text =
  (try ignore (Disk.write_substring file text 0 (String.length text)); behind ()
   with error -> (try Disk.close file with Unix.Unix_error _ -> ()); raise error);
  Disk.close file

let add_text path text =
  went_well (fun () ->
      without_signals @@ fun () ->
      write_to (Disk.openfile (to_make path) [ Unix.O_WRONLY; Unix.O_APPEND; Unix.O_CREAT ] 0o666) text)

(* ---- the same as backend/runtime/src/changes.rs, but a new file always has a name here: if somebody kills us, it stays ---- *)

let folder_of path = match String.rindex_opt path '/' with Some i -> String.sub path 0 (i + 1) | None -> ""

let rec behind_links ?(links = 0) path =
  match Disk.readlink path with
  | target ->
      if links = 40 then refuse ELOOP;
      behind_links ~links:(links + 1) (if String.starts_with ~prefix:"/" target then target else folder_of path ^ target)
  | exception Unix.Unix_error ((EINVAL | ENOENT), _, _) -> path

let number = ref 0

(* The owner and the group first: with them the rights can change. *)
let same_rights path file (old : Unix.LargeFile.stats) =
  let new_ = Disk.fstat file in
  if (new_.st_uid, new_.st_gid) <> (old.st_uid, old.st_gid) then Disk.fchown file old.st_uid old.st_gid;
  Disk.same_list path file;
  Disk.fchmod file (old.st_perm land 0o7777)

let is_own_output (old : Unix.LargeFile.stats) =
  List.exists (fun file -> match Disk.fstat (Real file) with own -> (own.st_dev, own.st_ino) = (old.st_dev, old.st_ino) | exception Unix.Unix_error _ -> false) [ Unix.stdout; Unix.stderr ]

let replace path old text =
  if old <> None then Disk.close (Disk.openfile path [ Unix.O_WRONLY ] 0);
  let rec make () =
    incr number;
    let beside = Printf.sprintf "%s.tessera-%d-%d" (folder_of path) (Unix.getpid ()) !number in
    match Disk.openfile beside [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL ] (if old = None then 0o666 else 0o600) with
    | file -> (beside, file)
    | exception Unix.Unix_error (EEXIST, _, _) -> make ()
  in
  let beside, file = make () in
  try
    write_to ~behind:(fun () -> Option.iter (same_rights path file) old) file text;
    Disk.rename beside path
  with error -> Disk.unlink beside; raise error

let replace_text path text =
  went_well (fun () ->
      without_signals @@ fun () ->
      if String.length text > most then raise (Went 4L);
      let path = to_make path in
      match Disk.stat path with
      | { st_kind = S_DIR; _ } -> refuse EISDIR
      | { st_kind = S_REG; _ } as old when is_own_output old -> refuse EBUSY
      | { st_kind = S_REG; _ } as old -> replace (behind_links path) (Some old) text
      | _ -> write_to (Disk.openfile path [ Unix.O_WRONLY ] 0) text
      | exception Unix.Unix_error (ENOENT, _, _) -> replace (behind_links path) None text)

(* NotFound only if nothing is there. *)
let with_what_is_there path work =
  let there = match Disk.lstat (to_find path) with _ -> true | exception (Unix.Unix_error _ | Went _) -> false in
  went_well ~making:there (fun () -> let path = to_find path in ignore (Disk.lstat path); work path)

(* Both names first, and then what is there. *)
let move before after =
  match went_well (fun () -> ignore (to_find before); ignore (to_make after)) with
  | 0L -> with_what_is_there before (fun before -> Disk.rename before (to_make after))
  | code -> code
let kind path = (Disk.lstat path).st_kind
let remove_one path = with_what_is_there path (fun path -> if kind path = S_DIR then Disk.rmdir path else Disk.unlink path)

(* Goes by names, so somebody who puts a link in the way meanwhile can lead it elsewhere, and folders cannot be deeper than a name may be long.
   Neither holds for the runtime. *)
let remove_tree path =
  let rec length n = if n > 1 && path.[n - 1] = '/' then length (n - 1) else n in
  let path = String.sub path 0 (length (String.length path)) in
  let rec all path =
    (* An empty one goes at once, also one into which nobody may look. *)
    match Disk.rmdir path with () -> () | exception Unix.Unix_error ((ENOTEMPTY | EEXIST), _, _) -> all_in path
  and all_in path =
    let inside name =
      let path = Filename.concat path name in
      if kind path = S_DIR then all path else Disk.unlink path
    in
    let folder = Disk.opendir path in
    let rec names found = match Disk.readdir folder with "." | ".." -> names found | name -> names (name :: found) | exception End_of_file -> found in
    List.iter inside (Fun.protect ~finally:(fun () -> Disk.closedir folder) (fun () -> names []));
    Disk.rmdir path
  in
  let own = folder_of path in
  let last = String.sub path (String.length own) (String.length path - String.length own) in
  if path <> "" && (last = "" || last = "." || last = "..") then went_well (fun () -> ignore (to_find path); refuse EINVAL)
  else with_what_is_there path (fun path -> if kind path <> S_DIR then refuse ENOTDIR; all path)

(* No variable has a = in its name, but the system would find A=B in A=B=C. *)
let variable name =
  match to_find name with
  | exception Went _ -> None
  | name -> Process.has_read name; if String.contains name '=' then None else Option.map File_names.of_bytes (Sys.getenv_opt name)
