(* Other programs, for the evaluator: the same as backend/runtime/src/process.rs, where the reasons stand. *)

type t = {
  mutable number : int; (* 0: it has ended *)
  mutable errors : Unix.file_descr option;
  mutable input : (Unix.file_descr * string * int) option; (* what it gets, and how much of that it has *)
  said : Buffer.t;
  mutable left_out : int;
  mutable ended : int64;
  sees : string -> bool; (* the names of its variables *)
  mutable inside : int; (* so many brackets were open *)
}

(* Those that began in a bracket, and how many brackets are open. Here a program has no group of its own, so what it has started goes on: only tests see that. *)
let bound : t list ref = ref []
let depth = ref 0

let kept = 65536
let is_bad_end code = code = 20L || code = 21L
let code = ref 0L
let errors = ref ""
let held_back = ref [||]
let read_names = ref []
let heard = Buffer.create 64 (* the error output of those that ended well: ours *)
let has_read name = if not (List.mem name !read_names) then read_names := name :: !read_names

let name_in entry = match String.index_opt entry '=' with Some i -> String.sub entry 0 i | None -> entry

let is_given read name =
  name <> "TESSERA_JSON" && (List.mem name [ "PATH"; "HOME"; "TZ"; "LANG"; "LANGUAGE" ] || String.starts_with ~prefix:"LC_" name || List.mem name read)

let rec again work = try work () with Unix.Unix_error (EINTR, _, _) -> again work

(* The files that execvpe would try from here, with their whole names. *)
let places program =
  let here = Sys.getcwd () in
  let whole path = if String.starts_with ~prefix:"/" path then path else here ^ "/" ^ path in
  if program = "" then []
  else if String.contains program '/' then [ whole program ]
  else List.map (fun folder -> whole (if folder = "" then program else folder ^ "/" ^ program)) (String.split_on_char ':' (Option.value (Sys.getenv_opt "PATH") ~default:"/bin:/usr/bin"))

let start ?(input = "") ?(directory = ".") ?(variables = []) words =
  if directory = "" then raise (Unix.Unix_error (ENOENT, "chdir", ""));
  let own = List.map name_in variables and read = !read_names in
  let sees name = is_given read name || List.mem name own in
  let given = Array.of_list (List.filter (fun entry -> let name = name_in entry in is_given read name && not (List.mem name own)) (Array.to_list (Unix.environment ())) @ variables) in
  let files = if directory = "." then [] else places (List.hd words) in
  let close = List.iter Unix.close in
  let from, to_input = if input = "" then (Unix.openfile "/dev/null" [ O_RDONLY; O_CLOEXEC ] 0, None) else let from, into = Unix.pipe ~cloexec:true () in (from, Some into) in
  let output, to_output = Unix.pipe ~cloexec:true () in
  let errors, to_errors = Unix.pipe ~cloexec:true () in
  (* What is ignored here would be ignored there. *)
  let signals = List.map (fun signal -> (signal, Sys.signal signal Sys.Signal_default)) [ Sys.sigpipe; Sys.sigxfsz ] in
  Sys.set_signal Sys.sigchld Sys.Signal_default;
  let started = try Ok (Child.start ~directory:(if directory = "." then "" else directory) ~files:(Array.of_list files) (List.hd words) (Array.of_list words) given from to_output to_errors) with error -> Error error in
  List.iter (fun (signal, old) -> Sys.set_signal signal old) signals;
  close [ from; to_output; to_errors ];
  match started with
  | Error error -> close (Option.to_list to_input @ [ output; errors ]); raise error
  | Ok number ->
      Unix.set_nonblock errors;
      Option.iter Unix.set_nonblock to_input;
      let child = { number; errors = Some errors; input = Option.map (fun file -> (file, input, 0)) to_input; said = Buffer.create 64; left_out = 0; ended = 0L; sees; inside = !depth } in
      if !depth > 0 then bound := child :: !bound;
      (output, child)

let forget child =
  child.number <- 0;
  bound := List.filter (fun other -> other != child) !bound

let shorten child =
  let more = Buffer.length child.said - kept in
  if more > 0 then (
    let last = Buffer.sub child.said more kept in
    Buffer.clear child.said;
    Buffer.add_string child.said last;
    child.left_out <- child.left_out + more)

let close_errors child = Option.iter Unix.close child.errors; child.errors <- None
let close_input child = Option.iter (fun (file, _, _) -> Unix.close file) child.input; child.input <- None

(* As much of its input as it takes now. One that does not want all of it is no mistake. *)
let rec feed child =
  match child.input with
  | None -> ()
  | Some (_, text, at) when at = String.length text -> close_input child
  | Some (file, text, at) -> (
      let old = Sys.signal Sys.sigpipe Sys.Signal_ignore in
      let written = try Ok (again (fun () -> Unix.single_write_substring file text at (String.length text - at))) with Unix.Unix_error (error, _, _) -> Error error in
      Sys.set_signal Sys.sigpipe old;
      match written with
      | Ok count -> child.input <- Some (file, text, at + count); feed child
      | Error (EAGAIN | EWOULDBLOCK) -> ()
      | Error _ -> close_input child)

(* Waits until one of these has something, or the program takes more. *)
let ready child files seconds =
  let into = match child.input with Some (file, _, _) -> [ file ] | None -> [] in
  let from, into, _ = again (fun () -> Unix.select files into [] seconds) in
  if into <> [] then feed child;
  from

let rec hear child =
  let part = Bytes.create 4096 in
  match child.errors with
  | None -> ()
  | Some file -> (
      match again (fun () -> Unix.read file part 0 4096) with
      | 0 -> close_errors child
      | count ->
          Buffer.add_subbytes child.said part 0 count;
          if Buffer.length child.said > 2 * kept then shorten child;
          hear child
      | exception Unix.Unix_error ((EAGAIN | EWOULDBLOCK), _, _) -> ())

let rec read child output piece =
  let ready = if child.errors = None && child.input = None then [ output ] else ready child (output :: Option.to_list child.errors) (-1.0) in
  if List.exists (fun file -> Some file = child.errors) ready then hear child;
  if List.mem output ready then again (fun () -> Unix.read output piece 0 (Bytes.length piece)) else read child output piece

let any_text text =
  let out = Buffer.create (String.length text) in
  let rec go i =
    if i < String.length text then (
      let found = String.get_utf_8_uchar text i in
      Buffer.add_utf_8_uchar out (Uchar.utf_decode_uchar found);
      go (i + Uchar.utf_decode_length found))
  in
  go 0;
  Buffer.contents out

let words child =
  (if child.left_out > 0 then Printf.sprintf "… %d bytes in front of this are left out\n" child.left_out else "") ^ any_text (Buffer.contents child.said)

let finish child =
  let rec go () =
    let is_open = child.errors <> None || child.input <> None in
    if is_open && ready child (Option.to_list child.errors) 0.01 <> [] then hear child;
    match again (fun () -> Unix.waitpid (if is_open then [ WNOHANG ] else []) child.number) with 0, _ -> go () | _, status -> status
  in
  let status = go () in
  hear child;
  forget child;
  shorten child;
  close_errors child;
  close_input child;
  match status with
  | WEXITED 0 -> Buffer.add_string heard (words child); 0L
  | WEXITED code -> child.ended <- Int64.of_int code; 20L
  | WSIGNALED signal | WSTOPPED signal -> child.ended <- Int64.of_int (128 + Sys.signal_to_int signal); 21L

let stop child =
  if child.number > 0 then (
    close_errors child;
    close_input child;
    let has_ended flags = fst (again (fun () -> Unix.waitpid flags child.number)) > 0 in
    if not (has_ended [ WNOHANG ]) then (
      Unix.kill child.number Sys.sigterm;
      let rec wait left = left > 0 && (has_ended [ WNOHANG ] || (Unix.sleepf 0.001; wait (left - 1))) in
      if not (wait 1000) then (Unix.kill child.number Sys.sigkill; ignore (has_ended [])));
    forget child)

let move_out depth = List.iter (fun child -> child.inside <- min depth child.inside) !bound
let end_all depth = List.iter (fun child -> if child.inside >= depth then stop child) !bound

let report child =
  code := child.ended;
  errors := words child;
  let names = List.map name_in (Array.to_list (Unix.environment ())) in
  held_back := Array.of_list (List.map File_names.of_bytes (List.sort_uniq compare (List.filter (fun name -> not (child.sees name)) names)))
