(* A new folder tessera-NAME-PID-… for this process. Those that a process left behind which no longer runs go away, once for each process. *)
let is_alive pid = match Unix.kill pid 0 with () -> true | exception Unix.Unix_error (Unix.ESRCH, _, _) -> false | exception Unix.Unix_error _ -> true
let cleaned = Hashtbl.create 1

(* Only files, and only of this user: anything else stays, and so does its folder. *)
let remove folder =
  try
    let is_mine path kind = let s = Unix.lstat path in s.st_uid = Unix.getuid () && s.st_kind = kind in
    if is_mine folder Unix.S_DIR then (
      let files = List.map (Filename.concat folder) (Array.to_list (Sys.readdir folder)) in
      List.iter (fun file -> if is_mine file Unix.S_REG then Sys.remove file) files;
      Unix.rmdir folder)
  with Unix.Unix_error _ | Sys_error _ -> ()

let folder name =
  let start = "tessera-" ^ name ^ "-" and all = Filename.get_temp_dir_name () in
  if not (Hashtbl.mem cleaned name) then (
    Hashtbl.replace cleaned name ();
    Array.iter
      (fun entry ->
        if String.starts_with ~prefix:start entry then
          match String.split_on_char '-' (String.sub entry (String.length start) (String.length entry - String.length start)) with
          | [ pid; _ ] -> (match int_of_string_opt pid with Some pid when pid > 1 && not (is_alive pid) -> remove (Filename.concat all entry) | _ -> ())
          | _ -> ())
      (Sys.readdir all));
  Filename.temp_dir (Printf.sprintf "%s%d-" start (Unix.getpid ())) ""
