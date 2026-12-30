(* Processes that end when the one that started them ends, also if that one is killed. Otherwise a program without an end runs on alone and
   takes a core for as long as the PC is on: 13 of them did, for up to five hours (2026-12-30). *)

external bind : int -> unit = "tessera_child_bind"
external start_bound : string -> string array -> string array -> Unix.file_descr * Unix.file_descr * Unix.file_descr -> int -> int = "tessera_child_start"

(* As Unix.fork. *)
let fork () =
  let parent = Unix.getpid () in
  match Unix.fork () with 0 -> bind parent; 0 | pid -> pid

(* As Unix.create_process_env. `seconds`: at most so many of CPU, if no lower limit stands already; 0 for none. *)
let start ?(seconds = 0) program words environment from out err =
  match start_bound program words environment (from, out, err) seconds with
  | pid when pid > 0 -> pid
  | wrong -> raise (Unix.Unix_error ((if wrong = -2 then Unix.ENOENT else if wrong = -13 then Unix.EACCES else Unix.EUNKNOWNERR (-wrong)), "start", program))
