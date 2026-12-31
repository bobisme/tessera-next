(* What outside.ml asks for goes through here, and through nothing else: a test of the suite looks for that. While Eval.run_main runs a program it goes to
   the system. At all other times it goes to a disk in memory, which is empty when a test or a round of a property begins, and never to the system.
   The functions have the names, the parameters and the errors of those in Unix. backend/runtime/src/disk.rs is the same for native programs.

   The disk in memory has no links, no owners and no rights, and it is never full. `/` is the folder in which the test runs. Each change takes a second,
   from 1970 on. *)

type node = { number : int; mutable above : node option; mutable changed : int; what : what }
and what = Folder of (string, node) Hashtbl.t | File of text
and text = { mutable bytes : Bytes.t; mutable used : int }

type held = { node : node; mutable at : int; append : bool }
type file = Real of Unix.file_descr | Held of held
type folder = Real_folder of Unix.dir_handle | Names of string list ref

let is_real = ref false

let with_real work =
  let before = !is_real in
  is_real := true;
  Fun.protect ~finally:(fun () -> is_real := before) work

let now = ref 0
let count = ref 0
let new_node what = incr count; { number = !count; above = None; changed = !now; what }
let first = ref (new_node (Folder (Hashtbl.create 1)))
let empty () = now := 0; count := 0; first := new_node (Folder (Hashtbl.create 8))
let changed node = incr now; node.changed <- !now
let no error = raise (Unix.Unix_error (error, "", ""))

(* ---- paths ---- *)

type last = Name | Dot | Above | First

(* Where a path leads: the folder and the last word in it. `slash`: one stands behind that. *)
type place = { folder : node; name : string; last : last; slash : bool }

let entries node = match node.what with Folder names -> names | File _ -> no ENOTDIR

(* None: nothing is there. *)
let node_at { folder; name; last; _ } =
  match last with
  | Name when String.length name > 255 -> no ENAMETOOLONG
  | Name -> Hashtbl.find_opt (entries folder) name
  | Above -> Some (Option.value folder.above ~default:folder)
  | Dot | First -> Some folder

(* Goes through all words but the last one. *)
let way path =
  if path = "" then no ENOENT;
  if String.length path >= 4096 then no ENAMETOOLONG;
  let place folder name slash = ignore (entries folder); { folder; name; last = (match name with "." -> Dot | ".." -> Above | _ -> Name); slash } in
  let rec go folder = function
    | [ name ] -> place folder name (String.ends_with ~suffix:"/" path)
    | name :: rest -> ( match node_at (place folder name true) with Some node -> go node rest | None -> no ENOENT)
    | [] -> { folder; name = ""; last = First; slash = true }
  in
  go !first (List.filter (( <> ) "") (String.split_on_char '/' path))

let is_folder node = match node.what with Folder _ -> true | File _ -> false

let found path =
  let place = way path in
  match node_at place with
  | None -> no ENOENT
  | Some node -> if place.slash && not (is_folder node) then no ENOTDIR else node

let put place node =
  node.above <- Some place.folder;
  Hashtbl.replace (entries place.folder) place.name node;
  changed place.folder

let take place = Hashtbl.remove (entries place.folder) place.name; changed place.folder

let make place what =
  let node = new_node what in
  put place node;
  node.changed <- !now;
  node

(* ---- open files ---- *)

let openfile path how rights =
  if !is_real then Real (Unix.openfile path how rights)
  else
    let asks one = List.mem one how in
    let node =
      if asks Unix.O_CREAT then (
        let place = way path in
        if place.last <> Name || place.slash then no EISDIR;
        match node_at place with
        | None -> make place (File { bytes = Bytes.create 64; used = 0 })
        | Some _ when asks Unix.O_EXCL -> no EEXIST
        | Some node -> node)
      else found path
    in
    if is_folder node && (asks Unix.O_WRONLY || asks Unix.O_RDWR) then no EISDIR;
    Held { node; at = 0; append = asks Unix.O_APPEND }

let descriptor = function Real file -> file | Held _ -> invalid_arg "Disk.descriptor"
let close = function Real file -> Unix.close file | Held _ -> ()

let read file into from most =
  match file with
  | Real file -> Unix.read file into from most
  | Held held -> (
      match held.node.what with
      | Folder _ -> no EISDIR
      | File text ->
          let count = min most (text.used - held.at) in
          Bytes.blit text.bytes held.at into from count;
          held.at <- held.at + count;
          count)

let write_substring file from start count =
  match file with
  | Real file -> Unix.write_substring file from start count
  | Held held -> (
      match held.node.what with
      | Folder _ -> no EBADF
      | File text ->
          if held.append then held.at <- text.used;
          let until = held.at + count in
          if until > Bytes.length text.bytes then text.bytes <- Bytes.extend text.bytes 0 (max until (2 * Bytes.length text.bytes) - Bytes.length text.bytes);
          Bytes.blit_string from start text.bytes held.at count;
          if count > 0 then changed held.node;
          held.at <- until;
          text.used <- max text.used until;
          count)

(* ---- what is there ---- *)

let describe node : Unix.LargeFile.stats =
  let time = float_of_int node.changed in
  let kind, rights, size = match node.what with Folder _ -> (Unix.S_DIR, 0o755, 0) | File text -> (Unix.S_REG, 0o644, text.used) in
  { st_dev = -1; st_ino = node.number; st_kind = kind; st_perm = rights; st_nlink = 1; st_uid = 0; st_gid = 0; st_rdev = 0; st_size = Int64.of_int size; st_atime = time; st_mtime = time; st_ctime = time }

let stat path = if !is_real then Unix.LargeFile.stat path else describe (found path)
let lstat path = if !is_real then Unix.LargeFile.lstat path else describe (found path)
let fstat = function Real file -> Unix.LargeFile.fstat file | Held held -> describe held.node
let readlink path = if !is_real then Unix.readlink path else (ignore (found path); no EINVAL)

let opendir path =
  if !is_real then Real_folder (Unix.opendir path) else Names (ref (List.of_seq (Hashtbl.to_seq_keys (entries (found path)))))

let readdir = function
  | Real_folder folder -> Unix.readdir folder
  | Names names -> ( match !names with [] -> raise End_of_file | name :: rest -> names := rest; name)

let closedir = function Real_folder folder -> Unix.closedir folder | Names _ -> ()

(* ---- changes ---- *)

let mkdir path rights =
  if !is_real then Unix.mkdir path rights
  else
    let place = way path in
    if place.last <> Name || node_at place <> None then no EEXIST;
    ignore (make place (Folder (Hashtbl.create 8)))

let is_full node = match node.what with Folder names -> Hashtbl.length names > 0 | File _ -> false

let remove path ~folder =
  let place = way path in
  (match place.last with
  | Name -> ()
  | _ when not folder -> no EISDIR
  | Dot -> no EINVAL
  | Above -> no ENOTEMPTY
  | First -> no EBUSY);
  match node_at place with
  | None -> no ENOENT
  | Some node ->
      if is_folder node <> folder then no (if folder then ENOTDIR else EISDIR);
      if (not folder) && place.slash then no ENOTDIR;
      if is_full node then no ENOTEMPTY;
      take place

let rmdir path = if !is_real then Unix.rmdir path else remove path ~folder:true
let unlink path = if !is_real then Unix.unlink path else remove path ~folder:false

let rec is_inside node folder = node == folder || match node.above with Some above -> is_inside above folder | None -> false

let rename before after =
  if !is_real then Unix.rename before after
  else
    let from = way before in
    let into = way after in
    if from.last <> Name || into.last <> Name then no EBUSY;
    match node_at from with
    | None -> no ENOENT
    | Some node -> (
        let there = node_at into in
        if is_inside into.folder node then no EINVAL;
        (match there with Some there when is_inside from.folder there -> no ENOTEMPTY | _ -> ());
        if (not (is_folder node)) && (from.slash || into.slash) then no ENOTDIR;
        let give () = take from; put into node in
        match there with
        | Some there when there == node -> ()
        | Some there ->
            if is_folder node <> is_folder there then no (if is_folder node then ENOTDIR else EISDIR);
            if is_full there then no ENOTEMPTY;
            take into;
            give ()
        | None -> give ())

(* ---- owners and rights, which the disk in memory does not have ---- *)

external real_same_list : string -> Unix.file_descr -> unit = "tessera_same_list"

let same_list path = function Real file -> real_same_list path file | Held _ -> ()
let fchown file user group = match file with Real file -> Unix.fchown file user group | Held _ -> ()
let fchmod file rights = match file with Real file -> Unix.fchmod file rights | Held _ -> ()
