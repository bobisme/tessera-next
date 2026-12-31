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
let is_folder path = match Unix.LargeFile.stat path with found -> Some (found.st_kind = Unix.S_DIR) | exception Unix.Unix_error _ -> None

(* No file has a zero in its name: nothing is found there, and nothing can be made. *)
let to_find path = if String.contains path '\000' then raise (Went 1L)
let to_make path = if String.contains path '\000' then refuse EINVAL

let most = 8 * 1024 * 1024

let load path =
  went_well (fun () ->
      to_find path;
      let file = Unix.openfile path [ Unix.O_RDONLY ] 0 in
      Fun.protect ~finally:(fun () -> Unix.close file) (fun () ->
          let bytes = Bytes.create (most + 1) in
          let rec go used =
            let count = Unix.read file bytes used (most + 1 - used) in
            if used + count > most then raise (Went 4L) else if count = 0 then used else go (used + count)
          in
          let text = Bytes.sub_string bytes 0 (go 0) in
          if not (String.is_valid_utf_8 text) then raise (Went 5L);
          loaded := text))

let look path =
  went_well (fun () ->
      to_find path;
      let found = Unix.LargeFile.lstat path in
      let seconds = Float.floor found.st_mtime in
      let kind = match found.st_kind with Unix.S_REG -> 0L | S_DIR -> 1L | S_LNK -> 2L | _ -> 3L in
      (* OCaml has the time as a decimal number, so its last nanoseconds are not those of a native program (bn-lyf8). *)
      looked := [| found.st_size; Int64.of_float seconds; Int64.of_float ((found.st_mtime -. seconds) *. 1e9); kind |])

let enter path =
  went_well ~making:(not (String.contains path '\000') && is_folder path <> None) (fun () ->
      to_find path;
      let folder = Unix.opendir path in
      Fun.protect ~finally:(fun () -> Unix.closedir folder) (fun () ->
          let rec all found =
            match Unix.readdir folder with "." | ".." -> all found | name -> all (name :: found) | exception End_of_file -> found
          in
          let found = all [] in
          if not (List.for_all String.is_valid_utf_8 found) then raise (Went 5L);
          entries := Array.of_list found))

let make_folder path =
  went_well ~making:true (fun () ->
      to_make path;
      if path = "" then raise (Went 1L);
      let n = String.length path in
      let make last name =
        try Unix.mkdir name 0o777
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
  (try ignore (Unix.write_substring file text 0 (String.length text)); behind ()
   with error -> (try Unix.close file with Unix.Unix_error _ -> ()); raise error);
  Unix.close file

let add_text path text =
  went_well (fun () ->
      without_signals @@ fun () ->
      to_make path;
      write_to (Unix.openfile path [ Unix.O_WRONLY; Unix.O_APPEND; Unix.O_CREAT ] 0o666) text)

(* ---- the same as backend/runtime/src/changes.rs ---- *)

let folder_of path = match String.rindex_opt path '/' with Some i -> String.sub path 0 (i + 1) | None -> ""

let rec behind_links ?(links = 0) path =
  match Unix.readlink path with
  | target ->
      if links = 40 then refuse ELOOP;
      behind_links ~links:(links + 1) (if String.starts_with ~prefix:"/" target then target else folder_of path ^ target)
  | exception Unix.Unix_error ((EINVAL | ENOENT), _, _) -> path

let number = ref 0

external same_list : string -> Unix.file_descr -> unit = "tessera_same_list"

(* The owner and the group first: with them the rights can change. *)
let same_rights path file (old : Unix.LargeFile.stats) =
  let new_ = Unix.LargeFile.fstat file in
  if (new_.st_uid, new_.st_gid) <> (old.st_uid, old.st_gid) then Unix.fchown file old.st_uid old.st_gid;
  same_list path file;
  Unix.fchmod file (old.st_perm land 0o7777)

let is_own_output (old : Unix.LargeFile.stats) =
  List.exists (fun file -> match Unix.LargeFile.fstat file with own -> (own.st_dev, own.st_ino) = (old.st_dev, old.st_ino) | exception Unix.Unix_error _ -> false) [ Unix.stdout; Unix.stderr ]

let replace path old text =
  if old <> None then Unix.close (Unix.openfile path [ Unix.O_WRONLY ] 0);
  let rec make () =
    incr number;
    let beside = Printf.sprintf "%s.tessera-%d-%d" (folder_of path) (Unix.getpid ()) !number in
    match Unix.openfile beside [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL ] (if old = None then 0o666 else 0o600) with
    | file -> (beside, file)
    | exception Unix.Unix_error (EEXIST, _, _) -> make ()
  in
  let beside, file = make () in
  try
    write_to ~behind:(fun () -> Option.iter (same_rights path file) old) file text;
    Unix.rename beside path
  with error -> Unix.unlink beside; raise error

let replace_text path text =
  went_well (fun () ->
      without_signals @@ fun () ->
      if String.length text > most then raise (Went 4L);
      to_make path;
      match Unix.LargeFile.stat path with
      | { st_kind = S_DIR; _ } -> refuse EISDIR
      | { st_kind = S_REG; _ } as old when is_own_output old -> refuse EBUSY
      | { st_kind = S_REG; _ } as old -> replace (behind_links path) (Some old) text
      | _ -> write_to (Unix.openfile path [ Unix.O_WRONLY ] 0) text
      | exception Unix.Unix_error (ENOENT, _, _) -> replace (behind_links path) None text)

(* NotFound only if nothing is there. *)
let with_what_is_there path work =
  let there = (not (String.contains path '\000')) && match Unix.LargeFile.lstat path with _ -> true | exception Unix.Unix_error _ -> false in
  went_well ~making:there (fun () -> to_find path; ignore (Unix.LargeFile.lstat path); work ())

let move before after = with_what_is_there before (fun () -> to_make after; Unix.rename before after)
let kind path = (Unix.LargeFile.lstat path).st_kind
let remove_one path = with_what_is_there path (fun () -> if kind path = S_DIR then Unix.rmdir path else Unix.unlink path)

(* Goes by names, so somebody who puts a link in the way meanwhile can lead it elsewhere, and folders cannot be deeper than a name may be long.
   Neither holds for the runtime. *)
let remove_tree path =
  let rec length n = if n > 1 && path.[n - 1] = '/' then length (n - 1) else n in
  let path = String.sub path 0 (length (String.length path)) in
  let rec all path =
    (* An empty one goes at once, also one into which nobody may look. *)
    match Unix.rmdir path with () -> () | exception Unix.Unix_error ((ENOTEMPTY | EEXIST), _, _) -> all_in path
  and all_in path =
    let inside name =
      let path = Filename.concat path name in
      if kind path = S_DIR then all path else Unix.unlink path
    in
    let folder = Unix.opendir path in
    let rec names found = match Unix.readdir folder with "." | ".." -> names found | name -> names (name :: found) | exception End_of_file -> found in
    List.iter inside (Fun.protect ~finally:(fun () -> Unix.closedir folder) (fun () -> names []));
    Unix.rmdir path
  in
  let own = folder_of path in
  let last = String.sub path (String.length own) (String.length path - String.length own) in
  if path <> "" && (last = "" || last = "." || last = "..") then went_well (fun () -> to_find path; refuse EINVAL)
  else with_what_is_there path (fun () -> if kind path <> S_DIR then refuse ENOTDIR; all path)

(* No variable has a = in its name, but the system would find A=B in A=B=C. *)
let variable name = if String.contains name '=' || String.contains name '\000' then None else Sys.getenv_opt name
