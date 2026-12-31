(* The folders of the tests. Each is removed when its process ends, and if that is killed, by the next test that wants a folder: it has a lock as long as somebody
   lives who has it, see src/leftovers.ml. 45,000 of them once lay in /tmp, which has room for a million files on this PC. *)

open Tessera

(* Never follows a link. Tests take the permissions of some folders away, and may be killed before they give them back. What cannot go stays, but all else goes:
   then the folder itself is not empty, and this says so. *)
let rec remove path =
  let s = Unix.lstat path in
  if s.st_kind = S_DIR then (
    if s.st_perm land 0o700 <> 0o700 then Unix.chmod path 0o700;
    Array.iter (fun name -> try_remove (Filename.concat path name)) (Sys.readdir path);
    Unix.rmdir path)
  else Unix.unlink path

and try_remove path = try remove path with Unix.Unix_error _ | Sys_error _ -> ()

(* Where the folder of all of them stands. Dune has a new one for each run, dune_…_actions, and leaves it behind if it is killed. Nobody would look in there again,
   so ours stand beside it. Worked out once, since tests go to other folders and set TMPDIR. *)
let beside temporary =
  let rec outside path =
    if Filename.dirname path = path then None
    else if String.starts_with ~prefix:"dune_" (Filename.basename path) then Some (Filename.dirname path)
    else outside (Filename.dirname path)
  in
  let temporary = if temporary = "" then "/tmp" else if Filename.is_relative temporary then Filename.concat (Sys.getcwd ()) temporary else temporary in
  Option.value (outside temporary) ~default:temporary

let place = ref (beside (Filename.get_temp_dir_name ()))

(* All that lies in there is removed sooner or later. So it must be a real folder and only ours: a link could lead to the files of the user. Not that of the
   compiler, tessera-UID: a test looks at what lies in that one. *)
let all () =
  let path = Filename.concat !place (Printf.sprintf "tessera-tests-%d" (Unix.getuid ())) in
  (try Unix.mkdir path 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let s = Unix.lstat path in
  if s.st_kind <> S_DIR || s.st_uid <> Unix.getuid () || s.st_perm land 0o022 <> 0 then failwith (path ^ " is not a folder of our own");
  path

let same (a : Unix.stats) (b : Unix.stats) = a.st_dev = b.st_dev && a.st_ino = b.st_ino

let clean all =
  let one name =
    let path = Filename.concat all name in
    try
      let s = Unix.lstat path in
      (* Opening a pipe would wait. *)
      if s.st_kind = S_DIR then (
        if s.st_perm land 0o700 <> 0o700 then Unix.chmod path 0o700;
        let lock = Leftovers.opened path in
        (* Somebody else may have removed it meanwhile, and a new one with this name belongs to somebody who lives. *)
        Fun.protect ~finally:(fun () -> Unix.close lock) (fun () -> if Leftovers.system_lock lock = Ours && same (Unix.fstat lock) (Unix.lstat path) then try_remove path))
    with Unix.Unix_error _ -> ()
  in
  Array.iter one (Sys.readdir all)

let cleaned = Hashtbl.create 1

(* A new one. A process that was forked from this one leaves it alone at its end, but keeps the lock. One that ends with Unix._exit has to remove its own.
   With the number of the process in its name: forked ones draw the same names, and one that was removed early must not be mistaken for that of a child. *)
let make name =
  let all = all () in
  if not (Hashtbl.mem cleaned all) then (Hashtbl.replace cleaned all (); clean all);
  let owner = Unix.getpid () in
  match Leftovers.locked all (Printf.sprintf "%s-%d-" name owner) with
  | None -> failwith ("no folder with a lock in " ^ all)
  | Some folder ->
      at_exit (fun () -> if Unix.getpid () = owner then try_remove folder);
      folder

(* What this process and all that it starts put into the temporary folder goes into this one of ours, and away with it. *)
let holds_all_temporary folder =
  let path = Filename.concat folder "temporary" in
  Unix.mkdir path 0o700;
  Unix.putenv "TMPDIR" path;
  Filename.set_temp_dir_name path

(* What somebody may want to look at after a failure stays: `name` in _build/to_look_at, which loses what is older than an hour. In _build/default dune would
   remove it the next time. *)
let kept name =
  let all = Filename.concat Filename.(dirname (dirname (dirname Sys.executable_name))) "to_look_at" in
  Build.make_folder all;
  let is_old path = match Unix.lstat path with s -> s.st_mtime < Unix.time () -. 3600. | exception Unix.Unix_error _ -> false in
  Array.iter (fun name -> let path = Filename.concat all name in if is_old path then try_remove path) (Sys.readdir all);
  Filename.concat all (Printf.sprintf "%s-%d" name (Unix.getpid ()))
