(* New folders, locked as long as this process lives. The system takes the lock away however it ends. So a folder without one was left behind by a
   process that was killed, and goes away as soon as somebody makes one with the same name. No number of a process says that as well: in another
   container the same number is another process.
   They are in a folder of our own, tessera-UID: looking through all of /tmp took half the time of a small `tessera run`. *)

type lock = Ours | Taken | Impossible

external system_lock : Unix.file_descr -> lock = "tessera_try_lock"

(* Tests put others in its place. *)
let try_lock = ref system_lock
let cleaned = Hashtbl.create 1
let is_mine path kind = let s = Unix.lstat path in s.st_uid = Unix.getuid () && s.st_kind = kind
let opened folder = Unix.openfile folder [ Unix.O_RDONLY; Unix.O_CLOEXEC ] 0

(* Everybody can write to /tmp. So what stands there under our name may be a link, or belong to somebody else, or be open to others. *)
let own () =
  let path = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "tessera-%d" (Unix.getuid ())) in
  (try Unix.mkdir path 0o700 with Unix.Unix_error _ -> ());
  match Unix.lstat path with
  | s when s.st_kind = Unix.S_DIR && s.st_uid = Unix.getuid () && s.st_perm land 0o022 = 0 -> Some path
  | _ | (exception Unix.Unix_error _) -> None

(* Only files, and only of this user: anything else stays, and so does its folder. *)
let remove folder =
  try
    if is_mine folder Unix.S_DIR then
      let lock = opened folder in
      Fun.protect ~finally:(fun () -> Unix.close lock) (fun () ->
          if !try_lock lock = Ours then (
            Array.iter (fun name -> let file = Filename.concat folder name in if is_mine file Unix.S_REG then Sys.remove file) (Sys.readdir folder);
            Unix.rmdir folder))
  with Unix.Unix_error _ | Sys_error _ -> ()

(* Somebody who cleans up can come between making the folder and locking it. Then it has the lock, or the folder is gone: another one, a few times.
   None also where nothing can be locked, as folders on NFS. *)
let rec locked ?(attempts = 5) all start =
  if attempts = 0 then None
  else
    let again () = locked ~attempts:(attempts - 1) all start in
    match Filename.temp_dir ~temp_dir:all start "" with
    | exception Sys_error _ -> None
    | folder -> (
        match opened folder with
        | exception Unix.Unix_error (Unix.ENOENT, _, _) -> again ()
        | exception Unix.Unix_error _ -> None
        | lock -> (
            match !try_lock lock with
            | Ours when Sys.file_exists folder -> Some folder
            | Impossible -> Unix.close lock; (try Unix.rmdir folder with Unix.Unix_error _ -> ()); None
            | Ours | Taken -> Unix.close lock; again ()))

let folder name =
  let start = name ^ "-" in
  (* Our own folder stays. With an empty or relative TMPDIR it would be in whatever folder somebody works in. *)
  let found =
    Option.bind (if Filename.is_relative (Filename.get_temp_dir_name ()) then None else own ()) (fun all ->
        if not (Hashtbl.mem cleaned (all, name)) then (
          Hashtbl.replace cleaned (all, name) ();
          let is_one entry = String.starts_with ~prefix:start entry && not (String.contains_from entry (String.length start) '-') in
          Array.iter (fun entry -> if is_one entry then remove (Filename.concat all entry)) (try Sys.readdir all with Sys_error _ -> [||]));
        locked all start)
  in
  (* Outside of our own folder nobody looks for leftovers, so this one needs no lock. *)
  match found with Some folder -> folder | None -> Filename.temp_dir ("tessera-" ^ start) ""
