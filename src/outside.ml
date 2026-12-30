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

let load path =
  went_well (fun () ->
      to_find path;
      let file = Unix.openfile path [ Unix.O_RDONLY ] 0 in
      Fun.protect ~finally:(fun () -> Unix.close file) (fun () ->
          let most = 8 * 1024 * 1024 in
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

let add_text path text =
  went_well (fun () ->
      without_signals @@ fun () ->
      to_make path;
      let file = Unix.openfile path [ Unix.O_WRONLY; Unix.O_APPEND; Unix.O_CREAT ] 0o666 in
      Fun.protect ~finally:(fun () -> Unix.close file) (fun () -> ignore (Unix.write_substring file text 0 (String.length text))))

(* No variable has a = in its name, but the system would find A=B in A=B=C. *)
let variable name = if String.contains name '=' || String.contains name '\000' then None else Sys.getenv_opt name
