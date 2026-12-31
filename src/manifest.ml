(* tessera.toml, the edge of a package: the files in src/ beside it are one program and know each other as self.report. A file somewhere else is a program
   of its own.

     [package]
     name = "blog"          # what others write in front of its names, so it is needed
     version = "0.1.0"      # these two can be left out
     edition = "1"

     [dependencies]         # packages that it uses, each by its own name
     weather = { path = "../weather" }

   tessera.permissions.toml beside it says what these may do outside of the program: see `permissions`.

   Of TOML it takes what this needs: tables, keys, texts on one line, lists of them, comments. All else is refused, and so is a key that nobody knows: a misspelled
   one would change nothing, and nobody would notice. *)

open Syntax

type dependency = { package : string; folder : string (* as it is written *); at : pos }
type t = { name : string; version : string; edition : string; dependencies : dependency list }

let file = "tessera.toml"
let folder = "src"
let source_folder = folder

let permissions_file = "tessera.permissions.toml"

let tables = [ "package"; "dependencies" ]
let keys = [ "name"; "version"; "edition" ]
let taken = [ "self"; "std" ]

let why_no_name name =
  let is_name_char c = Spelling.is_name c && c <> '_' in
  if name = "" then Some "it is empty"
  else if not (name.[0] >= 'a' && name.[0] <= 'z') then Some "it has to start with a small letter"
  else if not (String.for_all is_name_char name) then Some "it can have only letters and digits"
  else if List.mem name Spelling.reserved then Some "that is a word of the language"
  else if List.mem name taken then Some "the language uses that name itself"
  else None

(* A name that fits for the folder of a program: my-blog becomes myBlog. *)
let name_for text =
  let words = List.filter (( <> ) "") (String.split_on_char ' ' (String.map (fun c -> if Spelling.is_name c && c <> '_' then c else ' ') text)) in
  let name = match words with [] -> "" | first :: rest -> String.concat "" (String.uncapitalize_ascii first :: List.map String.capitalize_ascii rest) in
  if why_no_name name = None then name else "blog"

let is_version text =
  let is_number part = part <> "" && String.for_all Spelling.is_digit part && (part = "0" || part.[0] <> '0') in
  match String.split_on_char '.' text with [ _; _; _ ] as parts -> List.for_all is_number parts | _ -> false

(* What a name has to look like that nobody knows: with the nearest that there is. *)
let unknown what name all =
  match Nearest.of_ name all with
  | Some near -> Printf.sprintf "there is no %s %s; the nearest is %s" what name near
  | None -> Printf.sprintf "there is no %s %s, only %s" what name (String.concat ", " all)

type value = Text of string | Texts of (string * pos) list | Fields of (string * pos * value * pos) list

(* Goes through the lines of such a file: `on_table` gets each [name] and says what follows for its keys, `on_key` each key with its value, which is read only if the key is right.
   Raises Mistake. *)
let lines_of path text ~no_table ~on_table ~on_key =
  let table = ref None in
  let line number text =
    let n = String.length text in
    let at i = { file = path; line = number; col = Array.length (Letters.runes (String.sub text 0 i)) + 1 } in
    let fail i format = error (at i) format in
    let rec blank i = if i < n && (text.[i] = ' ' || text.[i] = '\t') then blank (i + 1) else i in
    let ends i =
      let i = blank i in
      if i < n && text.[i] <> '#' then fail i "expected the end of the line"
    in
    let is_bare c = Spelling.is_name c || c = '-' || c >= '\128' in
    let rec bare i = if i < n && is_bare text.[i] then bare (i + 1) else i in
    let is_quote i = i < n && (text.[i] = '"' || text.[i] = '\'') in
    (* A text from its first quote on, and where it ends. *)
    let quoted i =
      let quote = text.[i] in
      if i + 2 < n && text.[i + 1] = quote && text.[i + 2] = quote then fail i "a text stands on one line here, between two %c" quote;
      match String.index_from_opt text (i + 1) quote with
      | None -> fail i "this text has no closing %c" quote
      | Some last ->
          let inside = String.sub text (i + 1) (last - i - 1) in
          if quote = '"' && String.contains inside '\\' then fail i "a \\ has no use in this file" else (inside, last + 1)
    in
    let key i =
      if is_quote i then quoted i
      else
        let last = bare i in
        if last = i then fail i "expected a table such as [package], or a key such as name = \"blog\"" else (String.sub text i (last - i), last)
    in
    let equals i = let i = blank i in if i >= n || text.[i] <> '=' then fail i "expected =" else blank (i + 1) in
    (* What stands between two brackets, with commas. *)
    let several closing one i =
      let rec go found i =
        let i = blank i in
        if i < n && text.[i] = closing then (List.rev found, i + 1)
        else
          let item, i = one i in
          let i = blank i in
          if i < n && text.[i] = ',' then go (item :: found) (i + 1)
          else if i < n && text.[i] = closing then (List.rev (item :: found), i + 1)
          else fail i "expected %c on this line" closing
      in
      go [] i
    in
    let rec value ~example i =
      if is_quote i then let inside, last = quoted i in (Text inside, last)
      else if i < n && text.[i] = '[' then
        let all, last = several ']' (fun i -> if is_quote i then let inside, last = quoted i in ((inside, at i), last) else fail i "expected a text, as in %s" example) (i + 1) in
        (Texts all, last)
      else if i < n && text.[i] = '{' then
        let field i =
          let name, last = key i in
          let start = equals last in
          let inside, last = value ~example start in
          ((name, at i, inside, at start), last)
        in
        let all, last = several '}' field (i + 1) in
        (Fields all, last)
      else fail i "expected a text, as in %s" example
    in
    let start = blank 0 in
    if start < n && text.[start] <> '#' then
      if text.[start] = '[' then (
        if start + 1 < n && text.[start + 1] = '[' then fail start "[[…]] has no use in this file";
        let from = blank (start + 1) in
        let name, last = key from in
        let last = blank last in
        let below = last < n && text.[last] = '.' in
        let name = if below then String.trim (String.sub text from (Option.value ~default:n (String.index_from_opt text from ']') - from)) else name in
        let ended () =
          if last >= n || text.[last] <> ']' then fail last "expected ]";
          ends (last + 1)
        in
        table := Some (on_table ~below ~ended (at from) name))
      else
        let name, last = key start in
        let last = blank last in
        let has_dot = last < n && text.[last] = '.' in
        match !table with
        | None -> no_table (at start) (if has_dot then "this key" else name)
        | Some table ->
            let read ~example =
              let from = equals last in
              let inside, last = value ~example from in
              ends last;
              (inside, at from)
            in
            on_key table (at start) name ~has_dot ~read
  in
  let without_end text = if String.ends_with ~suffix:"\r" text then String.sub text 0 (String.length text - 1) else text in
  let text = if String.starts_with ~prefix:"\xEF\xBB\xBF" text then String.sub text 3 (String.length text - 3) else text in
  List.iteri (fun i text -> line (i + 1) (without_end text)) (String.split_on_char '\n' text)

let the_text at ~example = function Text text -> text | _ -> error at "expected a text, as in %s" example

(* Raises Mistake. *)
let read path text =
  let known = Hashtbl.create 4 and seen = Hashtbl.create 4 and dependencies = ref [] in
  let no_table at name = error at "%s stands in front of the first table; it belongs below a line [package]" name in
  let on_table ~below ~ended at name =
    if below && String.starts_with ~prefix:"dependencies" name then error at "write this below [dependencies], as in weather = { path = \"../weather\" }";
    if below then error at "%s" (unknown "table" name tables);
    ended ();
    if not (List.mem name tables) then error at "%s" (unknown "table" name tables);
    if Hashtbl.mem seen name then error at "[%s] stands here twice" name;
    Hashtbl.replace seen name ();
    name
  in
  let dependency at name ~has_dot ~read =
    let example = Printf.sprintf "%s = { path = \"../%s\" }" (if why_no_name name = None then name else "weather") (if why_no_name name = None then name else "weather") in
    if has_dot then error at "write %s" example;
    if List.exists (fun one -> one.package = name) !dependencies then error at "%s stands here twice" name;
    Option.iter (fun why -> error at "\"%s\" cannot be the name of a package: %s" name why) (why_no_name name);
    let only = Printf.sprintf "only folders are built so far, as in %s" example in
    match read ~example:(Printf.sprintf "path = \"../%s\"" name) with
    | Fields fields, from ->
        List.iter (fun (key, at, _, _) -> if key <> "path" then error at "there is no key %s here; %s" key only) fields;
        (match fields with
        | [ (_, _, Text "", from) ] -> error from "this path is empty"
        | [ (_, _, Text folder, _) ] -> dependencies := { package = name; folder; at } :: !dependencies
        | [ (_, _, _, from) ] -> error from "expected a text, as in path = \"../%s\"" name
        | [] -> error from "the path is missing, as in %s" example
        | _ :: (_, at, _, _) :: _ -> error at "path stands here twice")
    | _, from -> error from "%s" only
  in
  let on_key table at name ~has_dot ~read =
    if table = "dependencies" then dependency at name ~has_dot ~read
    else (
      if has_dot then error at "a key has no dot here; below [package] stands name = \"blog\"";
      if not (List.mem name keys) then error at "%s" (unknown "key" name keys);
      let example = Printf.sprintf "%s = \"%s\"" name (match name with "name" -> "blog" | "version" -> "0.1.0" | _ -> "1") in
      let value, from = read ~example in
      if Hashtbl.mem known name then error at "%s stands here twice" name;
      let value = the_text from ~example value in
      (match name with
      | "name" -> Option.iter (fun why -> error from "\"%s\" cannot be the name of a package: %s; write name = \"%s\"" value why (name_for value)) (why_no_name value)
      | "version" -> if not (is_version value) then error from "\"%s\" is no version; it has three numbers, as in 0.1.0" value
      | _ -> if value <> "1" then error from "there is no edition \"%s\", only \"1\"" value);
      Hashtbl.replace known name value)
  in
  lines_of path text ~no_table ~on_table ~on_key;
  let value name default = Option.value (Hashtbl.find_opt known name) ~default in
  match Hashtbl.find_opt known "name" with
  | None -> error { file = path; line = 1; col = 1 } "this package has no name; write %sname = \"blog\"" (if Hashtbl.mem seen "package" then "below [package] " else "[package] and below it ")
  | Some name -> { name; version = value "version" "0.1.0"; edition = value "edition" "1"; dependencies = List.rev !dependencies }

(* ---- what packages may do ---- *)

(* Of one package: the effects, and the programs that it may start. *)
type permission = { allowed : string list; programs : string list; from : pos }

let permission_keys = [ "uses"; "process" ]

(*   [weather]
     uses = ["net", "fs.read"]
     process = ["git"]

   Raises Mistake. *)
let permissions path text =
  let found = Hashtbl.create 4 in
  let no_table at name = error at "%s stands in front of the first table; it belongs below the name of a package, as in [weather]" name in
  let on_table ~below ~ended at name =
    if below then error at "here stands the name of a package, as in [weather]";
    ended ();
    Option.iter (fun why -> error at "\"%s\" cannot be the name of a package: %s" name why) (why_no_name name);
    if Hashtbl.mem found name then error at "[%s] stands here twice" name;
    Hashtbl.replace found name { allowed = []; programs = []; from = at };
    (name, Hashtbl.create 2)
  in
  let on_key (package, seen) at name ~has_dot ~read =
    if has_dot || not (List.mem name permission_keys) then error at "%s" (unknown "key" name permission_keys);
    if Hashtbl.mem seen name then error at "%s stands here twice" name;
    Hashtbl.replace seen name ();
    let example = if name = "uses" then "uses = [\"fs.read\"]" else "process = [\"git\"]" in
    let all = match read ~example with Texts all, _ -> all | _, from -> error from "expected texts in [], as in %s" example in
    let one (what, at) =
      if name = "process" then if what = "" then error at "a program has a name" else [ what ]
      else if what = "process" then error at "say which programs, on a line of its own, as in process = [\"git\"]"
      else if what = "fs" then [ "fs.read"; "fs.write"; "fs.remove" ]
      else if List.mem what effects then [ what ]
      else error at "%s" (unknown "effect" what effects)
    in
    let all = List.concat_map one all and old = Hashtbl.find found package in
    Hashtbl.replace found package (if name = "uses" then { old with allowed = all } else { old with programs = all })
  in
  lines_of path text ~no_table ~on_table ~on_key;
  found

(* ---- the package of a file ---- *)

(* "" and "./" are folders too, so the name of a folder is that of the real one. *)
let real path = try Unix.realpath path with Unix.Unix_error _ -> path

type found =
  | Package of string * string (* path and text of its tessera.toml *)
  | None_here of string (* and so its files cannot use each other: what somebody is told who tries, with what is to be done *)

(* For files that are not on the disk: those of a test, or of an older commit. *)
let somewhere = Package (file, "[package]\nname = \"somewhere\"\n")

(* Something else than a file, such as a pipe, could keep the compiler waiting. *)
let is_something_else path = match Unix.stat path with { st_kind = S_REG; _ } -> false | _ -> true | exception Unix.Unix_error _ -> false

(* Where the tessera.toml of a file has to be, if it stands in a folder src/. `inside`: the folder of the file, "" or with a / at its end. *)
let place inside =
  let is_written = inside <> "" && Filename.basename inside = folder in
  if not (is_written || Filename.basename (real (if inside = "" then Filename.current_dir_name else inside)) = folder) then None
  else if inside = folder ^ "/" then Some file
  else if String.ends_with ~suffix:("/" ^ folder ^ "/") inside then Some (String.sub inside 0 (String.length inside - String.length folder - 1) ^ file)
  else Some (inside ^ "../" ^ file)

let around ~read inside =
  let is_missing why = String.ends_with ~suffix:"No such file or directory" why || String.ends_with ~suffix:"Not a directory" why in
  let none what = None_here ("self is the package of this file, and there is none: " ^ what) in
  let lines above = Printf.sprintf "the two lines [package] and name = \"%s\"" (name_for (Filename.basename (real above))) in
  let here = if inside = "" then Filename.current_dir_name else inside in
  match place inside with
  | Some path -> (
    if is_something_else path then None_here (Printf.sprintf "self is the package of this file, but its %s is no file with text" path)
    else
      match read path with
      | Ok text -> Package (path, text)
      | Error why when is_missing why -> none (Printf.sprintf "write %s with %s" path (lines (Filename.dirname path)))
      | Error why -> None_here ("self is the package of this file, but it cannot be read: " ^ why))
  | None ->
  if Sys.file_exists (inside ^ file) then none (Printf.sprintf "the files of a package stand in the folder %s/ beside %s, so move them there" folder file)
  else none (Printf.sprintf "put its files into a folder %s/, and beside that %s with %s" folder file (lines here))

(* For an older text of this file: its package as it is now, with what that uses. *)
let of_file path =
  let base = Filename.basename path in
  match around ~read:Build.try_read (String.sub path 0 (String.length path - String.length base)) with Package _ as found -> found | None_here _ -> somewhere

(* ---- all packages of a program ---- *)

(* `source`: with a / at its end, in front of the names of its files. "": the package of the file that the compiler was given; its folder is that of this file. *)
type member = { manifest : t; toml : string; real_folder : string; source : string; wanted : string (* who asks for it, and where it says that it is *) }

(* ../weather from blog/ is weather/, unless a link stands on the way: then the path stays as it is. "" is the folder where we are. *)
let tidy ~(disk : Build.disk) path =
  let rec go found = function
    | [] -> List.rev found
    | "." :: rest | "" :: (_ :: _ as rest) when found <> [] || List.hd (String.split_on_char '/' path) <> "" -> go found rest
    | ".." :: rest when (match found with [] | (".." | "") :: _ -> false | _ -> true) -> go (List.tl found) rest
    | one :: rest -> go (one :: found) rest
  in
  let short = String.concat "/" (go [] (String.split_on_char '/' path)) in
  let same = match disk.real path with None -> false | found -> found = disk.real (if short = "" then "." else short) in
  if same then short else path

(* From tessera.toml of the program to all packages that it needs, also through others. Two things are one package if they are the same folder once links are followed. Raises Mistake;
   `on_text` gets what was read before that. *)
let family ~(disk : Build.disk) ~on_text toml (manifest : t) =
  let tidy = tidy ~disk and read_file = disk.read in
  let members = ref [] in
  let folder_of toml = Filename.dirname toml in
  let rec visit chain name (one : member) =
    members := (name, one) :: !members;
    let next (wish : dependency) =
      let written = if Filename.is_relative wish.folder then Filename.concat (folder_of one.toml) wish.folder else wish.folder in
      let folder = match disk.real written with Some folder -> folder | None -> error wish.at "there is no folder %s for the package %s" written wish.package in
      (* The folder alone, and then what is in it: two files tessera.toml can be links to the same one, and the folders around them are others. *)
      let there = tidy written in
      let shown = if there = "" then written else there and inside name = if there = "" then name else Filename.concat there name in
      let toml = inside file in
      let wanted = Printf.sprintf "%s wants the one in %s" name shown in
      match List.find_opt (fun (_, other) -> other.real_folder = folder) (List.rev !members) with
      | Some (other, _) ->
          if other <> wish.package then error wish.at "the package in %s is called %s, so write %s = { path = \"%s\" }" wish.folder other other wish.folder;
          if List.mem other (name :: chain) then (
            let rec upto = function one :: rest -> if one = other then [ one ] else one :: upto rest | [] -> [] in
            error wish.at "packages cannot need each other in a circle: %s" (String.concat " → " (List.rev (other :: upto (name :: chain)))))
      | None ->
          if is_something_else toml then error wish.at "%s is no file with text" toml;
          let text = match read_file toml with Ok text -> text | Error _ -> error wish.at "%s is no package: it has no %s" shown file in
          on_text toml text;
          let found = (read toml text : t) in
          if found.name <> wish.package then error wish.at "the package in %s is called %s, so write %s = { path = \"%s\" }" wish.folder found.name found.name wish.folder;
          (match List.assoc_opt found.name !members with
          | Some other -> error wish.at "a program can have only one package called %s: %s, and %s" found.name other.wanted wanted
          | None -> ());
          visit (name :: chain) found.name { manifest = found; toml; real_folder = folder; source = inside source_folder ^ "/"; wanted }
    in
    List.iter next one.manifest.dependencies
  in
  let own = folder_of toml in
  visit [] manifest.name { manifest; toml; real_folder = Option.value ~default:own (disk.real own); source = ""; wanted = Printf.sprintf "the program itself is one, in %s" own };
  List.rev !members
