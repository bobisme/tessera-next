(* The packages of a program as they are in a commit, for whoever checks the program from there: compare.ml, hints.ml.

   Only what stands in the same repository has such a commit. Everything else, and what git does not know, is read as it is now, and `unknown` names it. *)

type entry = Text | Link | Other (* a folder, or another repository *)

type t = {
  disk : Build.disk; (* as of that commit *)
  without_permissions : Build.disk; (* the same, for a commit that has none: those of today can speak of a package that was not there yet *)
  guessed : bool ref; (* were those of today read? *)
  has : string -> bool; (* does the commit have this file? *)
  has_folder : string -> bool;
}

(* `file`: of the program. *)
let at ~since file =
  let without_end text = if String.ends_with ~suffix:"\n" text then String.sub text 0 (String.length text - 1) else text in
  let root = lazy (match Places.git (Filename.dirname file) [ "rev-parse"; "--show-toplevel" ] with { code = 0; out; _ } -> Build.real (without_end out) | _ -> None) in
  (* "" or with a / at its end. None: this folder stands somewhere else. *)
  let inside folder =
    match Lazy.force root with
    | Some root when folder = root -> Some (root, "")
    | Some root ->
        let start = if root = "/" then root else root ^ "/" in
        if String.starts_with ~prefix:start folder then Some (root, String.sub folder (String.length start) (String.length folder - String.length start) ^ "/") else None
    | None -> None
  in
  let folders = Hashtbl.create 8 in
  (* What the commit has in this folder. The folders above it are asked for at once, since the way to it leads through them. *)
  let entries folder =
    match (Hashtbl.find_opt folders folder, inside folder) with
    | Some found, _ -> found
    | None, None -> Hashtbl.create 1
    | None, Some (root, own) ->
        let rec above own = own :: (if own = "" then [] else match Filename.dirname own with "." -> [ "" ] | up -> above (up ^ "/")) in
        let full own = if own = "" then root else Filename.concat root (String.sub own 0 (String.length own - 1)) in
        let asked = List.filter (fun own -> not (Hashtbl.mem folders (full own))) (above own) in
        List.iter (fun own -> Hashtbl.replace folders (full own) (Hashtbl.create 16)) asked;
        let add line =
          match String.index_opt line '\t' with
          | None -> ()
          | Some i ->
              let path = Filename.concat root (String.sub line (i + 1) (String.length line - i - 1)) in
              let what = if String.starts_with ~prefix:"100" line then Text else if String.starts_with ~prefix:"120" line then Link else Other in
              Option.iter (fun all -> Hashtbl.replace all (Filename.basename path) what) (Hashtbl.find_opt folders (Filename.dirname path))
        in
        List.iter add (String.split_on_char '\000' (Places.git root ([ "ls-tree"; "-z"; "-t"; since ] @ List.map (( ^ ) "./") asked)).out);
        Hashtbl.find folders folder
  in
  let entry path = Hashtbl.find_opt (entries (Filename.dirname path)) (Filename.basename path) in
  let texts = Hashtbl.create 16 in
  (* Of a link: where it leads. All that can be wanted from this folder is read at once. *)
  let text path =
    let folder = Filename.dirname path in
    let is_wanted name what = what = Link || Filename.check_suffix name ".tes" || Filename.check_suffix name ".toml" in
    let read (root, own) =
      let add name what all = if (Filename.concat folder name = path || (what <> Other && is_wanted name what)) && not (String.contains (own ^ name) '\n') then (own ^ name) :: all else all in
      List.iter (fun (name, text) -> Hashtbl.replace texts (Filename.concat root name) text) (Places.texts_at ~since root (Hashtbl.fold add (entries folder) []))
    in
    if not (Hashtbl.mem texts path) then Option.iter read (inside folder);
    Hashtbl.find_opt texts path
  in
  (* Where a path leads in that commit, once links are followed: those of the commit, or of today where it knows nothing. *)
  let place ?(is_folder = false) path =
    let path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
    (* All folders on the way at once, if no link stands there. *)
    let short = List.fold_left (fun found name -> match name with "" | "." -> found | ".." -> Filename.dirname found | _ -> Filename.concat found name) "/" (String.split_on_char '/' path) in
    ignore (entries (if is_folder then short else Filename.dirname short));
    let rec go most at = function
      | [] -> at
      | ("" | ".") :: rest -> go most at rest
      | ".." :: rest -> go most (Filename.dirname at) rest
      | name :: rest -> (
          let full = Filename.concat at name in
          let link = match entry full with Some Link -> text full | Some _ -> None | None -> ( try Some (Unix.readlink full) with Unix.Unix_error _ -> None) in
          match link with
          | Some target when most > 0 -> go (most - 1) (if Filename.is_relative target then at else "/") (String.split_on_char '/' target @ rest)
          | _ -> go most full rest)
    in
    go 40 "/" (String.split_on_char '/' path)
  in
  (* For what the commit does not know. A message names the path as it was written. *)
  let today path full = match Build.real path with Some other when other <> full -> full | None when Sys.file_exists full -> full | _ -> path in
  let guessed = ref false in
  let read ~permissions path =
    let full = place path in
    match if entry full = Some Text then text full else None with
    | Some text -> Ok text
    | None when Filename.basename full = Manifest.permissions_file ->
        if not permissions then Ok ""
        else (
          let found = Build.disk.read (today path full) in
          if Result.is_ok found then guessed := true;
          found)
    | None -> Build.disk.read (today path full)
  in
  let has_folder folder = Hashtbl.length (entries (place ~is_folder:true folder)) > 0 in
  let sources_in folder =
    let full = place ~is_folder:true folder in
    let all = entries full in
    if Hashtbl.length all = 0 then Build.disk.sources_in (today folder full)
    else List.sort compare (Hashtbl.fold (fun name what found -> if what <> Other && Filename.check_suffix name ".tes" then name :: found else found) all [])
  in
  let real path =
    let full = place path in
    if entry full <> None || has_folder full then Some full else Build.disk.real (today path full)
  in
  let disk ~permissions = { Build.read = read ~permissions; sources_in; real } in
  { disk = disk ~permissions:true; without_permissions = disk ~permissions:false; guessed; has = (fun path -> entry (place path) = Some Text); has_folder }

(* The program from there. `is_bad`: it has mistakes. *)
let load before ~is_bad load =
  let found = load before.disk in
  if is_bad found && !(before.guessed) then load before.without_permissions else found

(* The package of this file, as it was. If the commit has none: as it is now. *)
let package before file =
  let folder = String.sub file 0 (String.length file - String.length (Filename.basename file)) in
  match Manifest.around ~read:before.disk.read folder with Package _ as found -> found | None_here _ -> Manifest.of_file file

(* The folders of the packages that a program uses. `texts`: all its files. *)
let folders file texts =
  let own = Filename.dirname file in
  List.sort_uniq compare (List.filter (( <> ) own) (List.map (fun (path, _) -> Filename.dirname path) texts))

let manifest folder = Filename.concat (Filename.dirname folder) Manifest.file

(* The commit has other files of this package, but not this one. *)
let lacks before path = before.has_folder (Filename.dirname path) && not (before.has path)

(* Is one of these packages another one than in the commit, or what the program wants of them? *)
let is_other before file texts =
  let folders = folders file texts in
  let now path = Result.to_option (Build.disk.read path) and was path = Result.to_option (before.disk.read path) in
  (* A file that is new can have taken the place of another one. *)
  let is_changed (path, text) = List.mem (Filename.dirname path) folders && (was path <> Some text || lacks before path) in
  folders <> []
  && (List.exists is_changed texts || List.exists (fun folder -> let path = manifest folder in now path <> was path) folders
     || match Manifest.of_file file with Package (path, text) -> was path <> Some text | None_here _ -> false)

(* The files of packages of which nobody knows how they were: of a whole package only its folder. *)
let unknown before file texts =
  let folders = folders file texts in
  let one path =
    if not (List.mem (Filename.dirname path) folders) || before.has path then [] else if lacks before path then [ path ] else [ Filename.dirname (Filename.dirname path) ]
  in
  let of_folder folder = if before.has_folder folder && not (before.has (manifest folder)) then [ manifest folder ] else [] in
  List.sort_uniq compare (List.concat_map (fun (path, _) -> one path) texts @ List.concat_map of_folder folders)
