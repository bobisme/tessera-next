(* Other programs, for the evaluator: the same as backend/runtime/src/process.rs, where the reasons stand. *)

type t = {
  mutable number : int; (* 0: it has ended *)
  mutable errors : Unix.file_descr option;
  said : Buffer.t;
  mutable left_out : int;
  mutable ended : int64;
  before : string list; (* the variables that were read before it began *)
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

let start words =
  let given = Array.of_list (List.filter (fun entry -> is_given !read_names (name_in entry)) (Array.to_list (Unix.environment ()))) in
  let close = List.iter Unix.close in
  let nothing = Unix.openfile "/dev/null" [ O_RDONLY; O_CLOEXEC ] 0 in
  let output, to_output = Unix.pipe ~cloexec:true () in
  let errors, to_errors = Unix.pipe ~cloexec:true () in
  (* What is ignored here would be ignored there. *)
  let signals = List.map (fun signal -> (signal, Sys.signal signal Sys.Signal_default)) [ Sys.sigpipe; Sys.sigxfsz ] in
  Sys.set_signal Sys.sigchld Sys.Signal_default;
  let started = try Ok (Child.start (List.hd words) (Array.of_list words) given nothing to_output to_errors) with error -> Error error in
  List.iter (fun (signal, old) -> Sys.set_signal signal old) signals;
  close [ nothing; to_output; to_errors ];
  match started with
  | Error error -> close [ output; errors ]; raise error
  | Ok number ->
      Unix.set_nonblock errors;
      let child = { number; errors = Some errors; said = Buffer.create 64; left_out = 0; ended = 0L; before = !read_names; inside = !depth } in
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
  let ready = match child.errors with None -> [ output ] | Some errors -> let ready, _, _ = again (fun () -> Unix.select [ output; errors ] [] [] (-1.0)) in ready in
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
    Option.iter (fun file -> if again (fun () -> Unix.select [ file ] [] [] 0.01) <> ([], [], []) then hear child) child.errors;
    match again (fun () -> Unix.waitpid (if child.errors = None then [] else [ WNOHANG ]) child.number) with 0, _ -> go () | _, status -> status
  in
  let status = go () in
  hear child;
  forget child;
  shorten child;
  close_errors child;
  match status with
  | WEXITED 0 -> Buffer.add_string heard (words child); 0L
  | WEXITED code -> child.ended <- Int64.of_int code; 20L
  | WSIGNALED signal | WSTOPPED signal -> child.ended <- Int64.of_int (128 + Sys.signal_to_int signal); 21L

let stop child =
  if child.number > 0 then (
    close_errors child;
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
  held_back := Array.of_list (List.map any_text (List.sort_uniq compare (List.filter (fun name -> not (is_given child.before name)) names)))
