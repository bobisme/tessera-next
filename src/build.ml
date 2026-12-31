(* From the text for Cranelift to a finished program: the object writer, then the linker. *)

exception Failed of string

(* The two Rust parts stand in backend/, somewhere above this program. *)
let backend =
  lazy
    (match Sys.getenv_opt "TESSERA_BACKEND" with
    | Some folder -> folder
    | None ->
        let rec up folder =
          let here = Filename.concat folder "backend/target/release" in
          (* dune copies them into _build for the tests; those can be old. *)
          let copied = List.mem "_build" (String.split_on_char '/' folder) in
          if (not copied) && Sys.file_exists (Filename.concat here "tessera-object") then here
          else
            let parent = Filename.dirname folder in
            if parent = folder then raise (Failed "backend/target/release is missing; run: backend/build")
            else up parent
        in
        up (Filename.dirname Sys.executable_name))

let read_file path = In_channel.with_open_bin path In_channel.input_all

(* A pipe or a device: reading it can wait for ever, or never end. *)
let is_endless path = match Unix.stat path with { st_kind = S_REG | S_DIR | S_LNK; _ } -> false | _ -> true | exception Unix.Unix_error _ -> false

(* The system says of a folder only "Is a directory". *)
let read_any path = try Ok (read_file path) with Sys_error why -> Error (if String.starts_with ~prefix:path why then why else path ^ ": " ^ why)

let try_read path = if is_endless path then Error (path ^ ": this is no file with text") else read_any path

(* The names of all files of the language in a folder, "" for the one in which we are, sorted. None if it cannot be read. *)
let sources_in folder =
  match Sys.readdir (if folder = "" then Filename.current_dir_name else folder) with
  | names -> List.sort compare (List.filter (fun name -> Filename.check_suffix name ".tes") (Array.to_list names))
  | exception Sys_error _ -> []

(* What the compiler asks of the disk. Whoever keeps a result notes in here all that was asked for: whatever goes past it can change without anybody noticing. *)
type disk = { read : string -> (string, string) result; sources_in : string -> string list; real : string -> string option (* the folder or file behind all links *) }

let real path = try Some (Unix.realpath path) with Unix.Unix_error _ -> None

let disk = { read = try_read; sources_in; real }

(* The file that somebody has named may be a pipe, as in tessera check <(git show HEAD:p.tes). The disk is asked too, so that it is noted. *)
let read_named disk path = match disk.read path with Error _ when is_endless path -> read_any path | found -> found

(* `flush`: closing says nothing if the disk is full. *)
let write_file path text = Out_channel.with_open_bin path (fun out -> Out_channel.output_string out text; Out_channel.flush out)

(* Runs a program with this input. `check`: a program of ours, with the checking mode for memory (memory.rs). `seconds`: more of CPU than this only a
   program without an end takes. It ends with this process (child.ml). *)
let execute ?(input = "") ?(check = false) ?(seconds = 60) program arguments =
  (* With the number of this process: processes that were forked from one would all choose the same names. *)
  let folder = Filename.temp_dir (Printf.sprintf "tessera-%d-" (Unix.getpid ())) "" in
  let file name = Filename.concat folder name in
  write_file (file "in") input;
  let from = Unix.openfile (file "in") [ Unix.O_RDONLY ] 0 in
  let into name = Unix.openfile (file name) [ Unix.O_RDWR; Unix.O_CREAT ] 0o600 in
  let out = into "out" and err = into "err" in
  (* What is open stays until it is closed. So nothing is left behind if somebody ends this process. *)
  List.iter (fun name -> Sys.remove (file name)) [ "in"; "out"; "err" ];
  Sys.rmdir folder;
  let said from =
    ignore (Unix.lseek from 0 Unix.SEEK_SET);
    let channel = Unix.in_channel_of_descr from in
    set_binary_mode_in channel true;
    Fun.protect ~finally:(fun () -> close_in channel) (fun () -> In_channel.input_all channel)
  in
  let others = List.filter (fun entry -> not (String.starts_with ~prefix:"TESSERA_CHECK=" entry)) (Array.to_list (Unix.environment ())) in
  let environment = Array.of_list (if check then "TESSERA_CHECK=1" :: others else others) in
  match Child.start ~seconds program (Array.of_list (program :: arguments)) environment from out err with
  | exception wrong ->
      List.iter Unix.close [ from; out; err ];
      raise wrong
  | pid ->
      Unix.close from;
      let _, status = Unix.waitpid [] pid in
      { Eval.out = said out; err = said err; code = (match status with Unix.WEXITED code -> code | Unix.WSIGNALED n | Unix.WSTOPPED n -> 1000 + abs n) }

(* Seconds that all cores together worked and rested since the machine started. *)
let cores () =
  match String.split_on_char ' ' (In_channel.with_open_bin "/proc/stat" (fun file -> Option.get (In_channel.input_line file))) with
  | "cpu" :: "" :: numbers -> (
      match List.map (fun n -> float_of_string n /. 100.0) numbers with
      | user :: nice :: system :: idle :: waiting :: irq :: softirq :: _ -> Some (user +. nice +. system +. irq +. softirq, idle +. waiting)
      | _ -> None)
  | _ -> None
  | exception (Sys_error _ | Invalid_argument _ | Failure _) -> None

(* `ours`: seconds of these tests. Two threads share a core, so from about half of the machine on, everybody's work takes
   more seconds. A third for the others, since ours come on top. *)
let is_busy ~before ~after ~ours =
  match (before, after) with
  | Some (worked, rested), Some (worked', rested') ->
      let all = worked' -. worked +. rested' -. rested in
      all > 0.0 && (worked' -. worked -. ours) /. all > 1.0 /. 3.0
  | _ -> false

let must what program arguments =
  let result = execute ~seconds:0 program arguments in
  if result.code <> 0 then raise (Failed (Printf.sprintf "%s failed:\n%s%s" what result.out result.err))

(* What turns TARGET.clif into TARGET: a name for messages, the program, its words. *)
let object_writer = "tessera-object"
let for_the_linker = [ "tessera-runtime.o"; "tessera-libc.so" ]

(* What a program with std.http needs beside that: https and all that belongs to it. No other program is linked with it, or waits until it is built. *)
let for_the_web = [ "tessera-web.o"; "tessera-web-libc.so" ]
let with_web = List.hd for_the_linker :: for_the_web

(* The names of functions stand at the beginning of the text for Cranelift, in front of the code. *)
let needs_web code =
  let wanted = "function import tes_http_" in
  let size = String.length wanted in
  let rec from i =
    match String.index_from_opt code i '\n' with
    | Some i when i + 1 + size > String.length code || String.sub code (i + 1) 4 = "code" -> false
    | Some i -> String.sub code (i + 1) size = wanted || from (i + 1)
    | None -> false
  in
  String.starts_with ~prefix:wanted code || from 0

let commands ?(web = false) ~backend target =
  let object_file = target ^ ".o" in
  let symbols = if Sys.getenv_opt "TESSERA_SYMBOLS" = None then [ "-s" ] else [] in
  [
    ("the object writer", Filename.concat backend object_writer, [ target ^ ".clif"; object_file ]);
    (* Not cc, which would look for all that a C program could need. Here that stands in the last two files: see backend/build. *)
    ( "the linker",
      "ld",
      symbols
      @ [ "--gc-sections"; "-pie"; "-z"; "noexecstack"; "-dynamic-linker"; "/lib64/ld-linux-x86-64.so.2"; "-o"; target; object_file ]
      (* All names of libc at the start: ld leaves an empty place where Rust would have asked for memory of a thread, and the loader refuses that one if it fills them later. *)
      @ (if web then [ "-z"; "now" ] else [])
      @ List.map (Filename.concat backend) (if web then with_web else for_the_linker) );
  ]

(* The length stands in front of each part, so that nothing can move from one part into the next. *)
let digest parts =
  let part text = string_of_int (String.length text) ^ ":" ^ text in
  Digest.to_hex (Digest.string (String.concat "" (List.map part parts)))

let rec make_folder path =
  if not (Sys.file_exists path) then (
    make_folder (Filename.dirname path);
    try Unix.mkdir path 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ())

(* ~/.cache/tessera/NAME *)
let cache_folder name =
  let home = try Sys.getenv "HOME" with Not_found -> Filename.get_temp_dir_name () in
  let cache = match Sys.getenv_opt "XDG_CACHE_HOME" with Some folder when folder <> "" -> folder | _ -> Filename.concat home ".cache" in
  List.fold_left Filename.concat cache [ "tessera"; name ]

(* The digest of a large file. It is kept, since reading the compiler and the runtime takes longer than checking a small program. What is
   kept counts only as long as the file is the same one, with the same size and times. Nobody can set the last of them (ctime).
   `settled`: nobody writes it any more, however new it is. *)
let digest_file (s : Unix.stats) = Filename.concat (cache_folder "digests") (digest [ string_of_int s.st_dev; string_of_int s.st_ino ])

(* Each new compiler leaves some behind, hundreds on a day of work. So whoever writes one deletes those that are older than a day. If one of them is still in use,
   its file is read once more. Only names that are made here: 32 digits, and a number behind them if somebody was ended while writing. *)
let forget_old_digests folder =
  let is_hex c = ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') in
  let is_ours name =
    match String.split_on_char '.' name with
    | key :: behind -> String.length key = 32 && String.for_all is_hex key && (match behind with [] -> true | [ pid ] -> int_of_string_opt pid <> None | _ -> false)
    | [] -> false
  in
  let now = Unix.gettimeofday () in
  let one name =
    let path = Filename.concat folder name in
    if is_ours name then try if now -. (Unix.lstat path).st_mtime > 86400.0 then Sys.remove path with Sys_error _ | Unix.Unix_error _ -> () (* another process was quicker *)
  in
  Array.iter one (Sys.readdir folder)

let file_digest ?(settled = false) path =
  let s = Unix.stat path in
  let stands = Printf.sprintf "%d %d %d %h %h" s.st_dev s.st_ino s.st_size s.st_mtime s.st_ctime in
  let kept = digest_file s in
  let whole found = digest [ stands; found ] ^ found in
  match try_read kept with
  | Ok text when String.length text = 64 && text = whole (String.sub text 32 32) -> String.sub text 32 32
  | _ ->
      let found = Digest.to_hex (Digest.file path) in
      (* Not for a file that is so new that it could change once more without another time. *)
      (if settled || Float.abs (Unix.gettimeofday () -. s.st_ctime) > 2.0 then
         try
           make_folder (Filename.dirname kept);
           let unfinished = Printf.sprintf "%s.%d" kept (Unix.getpid ()) in
           write_file unfinished (whole found);
           Sys.rename unfinished kept;
           forget_old_digests (Filename.dirname kept)
         with Sys_error _ | Unix.Unix_error _ -> ());
      found

(* Of the compiler: the file that this process was started from, even if there is a new one at its place by now. *)
let compiler () = try file_digest "/proc/self/exe" with Sys_error _ | Unix.Unix_error _ -> file_digest Sys.executable_name

(* Everything behind the text for Cranelift: the commands as they are started, and the programs and libraries that they use. Where these
   stand does not count, so that workspaces share their results. *)
let setup_of ~commands ~files = digest ((Sys.ocaml_version :: files) @ List.concat_map (fun (program, words) -> digest (program :: words) :: []) commands)

let setup () =
  let backend = Lazy.force backend in
  let ours name = file_digest (Filename.concat backend name) in
  (* Too large to read each time, so only when it was changed. *)
  let tool name =
    let stands folder = match Unix.stat (Filename.concat folder name) with s -> Some (Printf.sprintf "%s %d %f" name s.st_size s.st_mtime) | exception Unix.Unix_error _ -> None in
    Option.value ~default:name (List.find_map stands (String.split_on_char ':' (Option.value ~default:"" (Sys.getenv_opt "PATH"))))
  in
  setup_of
    ~commands:(List.map (fun (_, program, words) -> (program, words)) (commands ~backend:"BACKEND" "TARGET"))
    ~files:(tool "ld" :: List.map ours ("tessera-object" :: for_the_linker))

(* Has somebody built other Rust parts between two calls of this? Quicker than their digests. *)
let versions () =
  let backend = Lazy.force backend in
  let one name =
    match Unix.stat (Filename.concat backend name) with
    | s -> (s.st_ino, s.st_size, s.st_mtime, s.st_ctime)
    | exception Unix.Unix_error _ -> raise (Failed (Filename.concat backend name ^ " is missing; run: backend/build"))
  in
  List.map one ("tessera-object" :: for_the_linker)

(* Where the object writer keeps the machine code of functions: backend/object/src/kept.rs. The program is the same without it, so it does not count in `commands`.
   With TESSERA_KEEP_CODE=0 nothing is kept, and nothing that is kept is used; with old it is used, and nothing new is kept. *)
let kept_code () = if Sys.getenv_opt "TESSERA_KEEP_CODE" = Some "0" then [] else [ cache_folder "code" ]

(* As backend/build writes it: the digest of what the part for std.http is made from. *)
let web_sources backend = match try_read (Filename.concat backend "web-sources") with Ok text -> text | Error _ -> ""

(* The first program that needs it waits for this. *)
let build_web backend =
  let is_there () = List.for_all (fun name -> Sys.file_exists (Filename.concat backend name)) for_the_web && try_read (Filename.concat backend "web-of") = Ok (web_sources backend) in
  if not (is_there ()) then (
    let build = Filename.concat (Filename.dirname (Filename.dirname backend)) "build" in
    let missing = "the part for std.http is missing; run: backend/build web" in
    if not (Sys.file_exists build) then raise (Failed missing);
    flush_all ();
    match Unix.waitpid [] (Unix.create_process build [| build; "web" |] Unix.stdin Unix.stderr Unix.stderr) with
    | _, Unix.WEXITED 0 when is_there () -> ()
    | _ -> raise (Failed missing))

(* `code`: the text for Cranelift. `here`: changes the words, for another runtime. *)
let link_text ?(here = Fun.id) code target =
  let backend = Lazy.force backend in
  let web = needs_web code in
  if web then build_web backend;
  write_file (target ^ ".clif") code;
  let start (what, program, words) = must what program (List.map here words @ if Filename.basename program = object_writer then kept_code () else []) in
  List.iter start (commands ~web ~backend target);
  Sys.remove (target ^ ".clif");
  Sys.remove (target ^ ".o")

let link code target = link_text (Clif.program code) target
