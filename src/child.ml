(* Processes that end when the one that started them ends, also if that one is killed. Otherwise a program without an end runs on alone and
   takes a core for as long as the PC is on: 13 of them did, for up to five hours (2026-12-30). *)

external bind : int -> unit = "tessera_child_bind"
external start_bound : string -> string array -> string array -> Unix.file_descr * Unix.file_descr * Unix.file_descr -> int * string * string array -> int = "tessera_child_start"
external become_file : Unix.file_descr -> string array -> int = "tessera_child_become"

let failed what program wrong =
  raise (Unix.Unix_error ((if wrong = -2 then Unix.ENOENT else if wrong = -13 then Unix.EACCES else Unix.EUNKNOWNERR (-wrong)), what, program))

(* As Unix.fork. *)
let fork () =
  let parent = Unix.getpid () in
  match Unix.fork () with 0 -> bind parent; 0 | pid -> pid

(* As Unix.create_process_env. `seconds`: at most so many of CPU, if no lower limit stands already; 0 for none. `directory`: there it runs, if this is not ""; and then the program is the first of `files` that
   can be started, whose names begin with a /. *)
let start ?(seconds = 0) ?(directory = "") ?(files = [||]) program words environment from out err =
  match start_bound program words environment (from, out, err) (seconds, directory, files) with
  | pid when pid > 0 -> pid
  | wrong when wrong < -10000 -> failed "chdir" directory (wrong + 10000)
  | wrong -> failed "start" program wrong

(* This process goes on as the program in this file. Comes back only if that is not possible, as on a disk where nothing may be started. *)
let go_on_as file words =
  flush_all ();
  ignore (become_file file words)

(* This process goes on as this program, whose file is deleted first, with the folder around it. So there is nobody in between: whatever ends
   this process ends the program, once, and whoever waits for it sees how the program ended. *)
let become program words =
  let file = Unix.openfile program [ Unix.O_RDONLY; Unix.O_CLOEXEC ] 0 in
  Sys.remove program;
  Sys.rmdir (Filename.dirname program);
  flush_all ();
  failed "become" program (become_file file words)
