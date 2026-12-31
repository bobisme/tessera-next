(* The finished program of `tessera run`, kept for the next start: if nothing has changed that it was made from, nobody checks and builds it again.
   notes/kept-code.md has the reasons.

   There is one file for each program in ~/.cache/tessera/programs, under a digest of what does not change when somebody edits: the compiler and the tools behind it,
   the place of the program, and the settings. In it stands the program as the linker made it, and behind that what the compiler has read, so that each start can
   look whether all of that is still the same. *)

(* What the compiler read: a path, and the digest of its text or why there was none. *)
type seen = (string * string) list

(* `files`: the digest of the names of all .tes files beside the first one, since one more can say a type twice. *)
type about = { files : string; seen : seen }

let digest_of = function Ok text -> Digest.string text | Error why -> "no text: " ^ why

(* Reads as the compiler wants it, and notes what it got. *)
let noted (seen : seen ref) path =
  let answer = Build.try_read path in
  seen := (path, digest_of answer) :: !seen;
  answer

(* Reading a pipe would take from it what the program wants, or wait for ever. *)
let is_ordinary path = match Unix.stat path with { st_kind = S_REG; _ } -> true | _ -> false | exception Unix.Unix_error _ -> true

let folder_of path = match Filename.dirname path with "" -> "." | folder -> folder

let files_beside path =
  match Sys.readdir (folder_of path) with
  | names -> Digest.string (String.concat "\000" (List.sort compare (List.filter (fun name -> Filename.check_suffix name ".tes") (Array.to_list names))))
  | exception Sys_error why -> why

(* As Files has it for Manifest: "" or with a / at its end. *)
let inside path = String.sub path 0 (String.length path - String.length (Filename.basename path))

(* All settings count, so that nobody has to think of a new one, and what the linker looks at, such as LD_RUN_PATH. The real folder counts too: whether a file belongs to a package hangs on the names above it. *)
let key ~setup path =
  let settings = List.filter (fun one -> List.exists (fun prefix -> String.starts_with ~prefix one) [ "TESSERA_"; "LD" ]) (Array.to_list (Unix.environment ())) in
  let real = try Unix.realpath (folder_of path) with Unix.Unix_error _ -> "" in
  Build.digest ([ "1"; setup; path; real ] @ List.sort compare settings)

let folder () = Build.cache_folder "programs"
let is_on () = Build.kept_code () <> []

(* The compiler, the object writer, the runtime and the linker. *)
let setup () = Build.digest [ Build.compiler (); Build.setup () ]

(* The program, what is known about it as text, the length of that in 8 bytes, a digest of all of it and of the name. *)
let whole key program about =
  let about = Marshal.to_string (about : about) [] in
  let length = Bytes.create 8 in
  Bytes.set_int64_be length 0 (Int64.of_int (String.length about));
  let text = String.concat "" [ program; about; Bytes.to_string length ] in
  text ^ Digest.string (key ^ Digest.string text)

let about_of key text =
  let size = String.length text - 16 in
  if size < 8 || Digest.string (key ^ Digest.substring text 0 size) <> String.sub text size 16 then None
  else
    let length = Int64.to_int (String.get_int64_be text (size - 8)) in
    Some (Marshal.from_string text (size - 8 - length) : about)

(* All together. *)
let most_bytes = 500_000_000

(* The open file of the program, if all is as it was. *)
let find ~setup path =
  let key = key ~setup path in
  match Unix.openfile (Filename.concat (folder ()) key) [ Unix.O_RDONLY; Unix.O_CLOEXEC; Unix.O_NONBLOCK ] 0 with
  | exception Unix.Unix_error _ -> None
  | file -> (
      let is_same (path, digest) = is_ordinary path && digest_of (Build.try_read path) = digest in
      let known () =
        let s = Unix.fstat file in
        s.st_kind = Unix.S_REG && s.st_size <= most_bytes
        &&
        let channel = Unix.in_channel_of_descr (Unix.dup ~cloexec:true file) in
        let text = Fun.protect ~finally:(fun () -> close_in channel) (fun () -> In_channel.input_all channel) in
        match about_of key text with Some about -> about.files = files_beside path && List.for_all is_same about.seen | None -> false
      in
      match known () with
      | true ->
          (* For `clean`. *)
          (try if Unix.gettimeofday () -. (Unix.fstat file).st_mtime > 86400.0 then Unix.utimes (Filename.concat (folder ()) key) 0.0 0.0 with Unix.Unix_error _ -> ());
          Some file
      | false | (exception (Sys_error _ | Unix.Unix_error _)) -> Unix.close file; None)

let most_days = 7.0

(* What nobody started for a week goes, and the oldest ones if all together are too much. Once an hour. *)
let clean ?(most_bytes = most_bytes) () =
  let folder = folder () in
  let mark = Filename.concat folder "cleaned" and now = Unix.gettimeofday () in
  if match Unix.stat mark with s -> Float.abs (now -. s.st_mtime) > 3600.0 | exception Unix.Unix_error _ -> true then (
    Build.write_file mark "";
    let is_hex c = ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') in
    let is_ours name = String.length name >= 32 && String.for_all is_hex (String.sub name 0 32) in
    let one name =
      let path = Filename.concat folder name in
      match Unix.lstat path with s when is_ours name && s.st_kind = S_REG -> Some (now -. s.st_mtime, s.st_size, path) | _ | (exception Unix.Unix_error _) -> None
    in
    let remove sum (age, size, path) =
      if sum + size > most_bytes || age > most_days *. 86400.0 then (try Sys.remove path with Sys_error _ -> ());
      sum + size
    in
    ignore (List.fold_left remove 0 (List.sort compare (List.filter_map one (Array.to_list (Sys.readdir folder))))))

(* `files`: from before the compiler read anything. `still`: are the compiler and the tools those of `setup`? Asked when the program is there: if not, nobody knows which
   ones made it. *)
let keep ~setup ~files ~still path (seen : seen) program =
  let manifest = Option.to_list (Manifest.place (inside path)) in
  if List.for_all is_ordinary (manifest @ List.map fst seen) && still () then
    try
      Build.make_folder (folder ());
      let key = key ~setup path in
      let target = Filename.concat (folder ()) key in
      let unfinished = Printf.sprintf "%s.%d" target (Unix.getpid ()) in
      (try
         Build.write_file unfinished (whole key (Build.read_file program) { files; seen = List.sort_uniq compare seen });
         Unix.chmod unfinished 0o700;
         Sys.rename unfinished target
       with wrong -> (try Sys.remove unfinished with Sys_error _ -> ()); raise wrong);
      clean ()
    with Sys_error _ | Unix.Unix_error _ | End_of_file -> ()
