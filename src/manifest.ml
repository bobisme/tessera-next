(* tessera.toml, the edge of a package: the files in src/ beside it are one program and know each other as self.report. A file somewhere else is a program
   of its own.

     [package]
     name = "blog"          # what others write in front of its names, so it is needed
     version = "0.1.0"      # these two can be left out
     edition = "1"

   Of TOML it takes what this needs: tables, keys, texts on one line, comments. All else is refused, and so is a key that nobody knows: a misspelled
   one would change nothing, and nobody would notice. *)

open Syntax

type t = { name : string; version : string; edition : string }

let file = "tessera.toml"
let folder = "src"

(* Packages come with bn-2rhm. Until then the message says so. *)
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

(* Raises Mistake. *)
let read path text =
  let known = Hashtbl.create 4 and seen = Hashtbl.create 4 in
  let table = ref None in
  let line number text =
    let n = String.length text in
    let fail i format = error { file = path; line = number; col = Array.length (Letters.runes (String.sub text 0 i)) + 1 } format in
    let rec blank i = if i < n && (text.[i] = ' ' || text.[i] = '\t') then blank (i + 1) else i in
    let ends i =
      let i = blank i in
      if i < n && text.[i] <> '#' then fail i "expected the end of the line"
    in
    let is_bare c = Spelling.is_name c || c = '-' || c >= '\128' in
    let rec bare i = if i < n && is_bare text.[i] then bare (i + 1) else i in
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
      if i < n && (text.[i] = '"' || text.[i] = '\'') then quoted i
      else
        let last = bare i in
        if last = i then fail i "expected a table such as [package], or a key such as name = \"blog\"" else (String.sub text i (last - i), last)
    in
    let start = blank 0 in
    if start < n && text.[start] <> '#' then
      if text.[start] = '[' then (
        if start + 1 < n && text.[start + 1] = '[' then fail start "[[…]] has no use in this file";
        let at = blank (start + 1) in
        let name, last = key at in
        let last = blank last in
        if last < n && text.[last] = '.' && name = "dependencies" then fail at "packages of others are not built yet";
        if last < n && text.[last] = '.' then fail at "%s" (unknown "table" (String.trim (String.sub text at (Option.value ~default:n (String.index_from_opt text at ']') - at))) tables);
        if last >= n || text.[last] <> ']' then fail last "expected ]";
        ends (last + 1);
        if not (List.mem name tables) then fail at "%s" (unknown "table" name tables);
        if Hashtbl.mem seen name then fail at "[%s] stands here twice" name;
        Hashtbl.replace seen name ();
        table := Some name)
      else
        let name, last = key start in
        let last = blank last in
        match !table with
        | None -> fail start "%s stands in front of the first table; it belongs below a line [package]" (if last < n && text.[last] = '.' then "this key" else name)
        | Some "dependencies" -> fail start "packages of others are not built yet"
        | Some _ ->
            if last < n && text.[last] = '.' then fail start "a key has no dot here; below [package] stands name = \"blog\"";
            if not (List.mem name keys) then fail start "%s" (unknown "key" name keys);
            if last >= n || text.[last] <> '=' then fail last "expected =";
            if Hashtbl.mem known name then fail start "%s stands here twice" name;
            let at = blank (last + 1) in
            if at >= n || not (text.[at] = '"' || text.[at] = '\'') then fail at "expected a text, as in %s = \"%s\"" name (match name with "name" -> "blog" | "version" -> "0.1.0" | _ -> "1");
            let value, last = quoted at in
            ends last;
            (match name with
            | "name" -> Option.iter (fun why -> fail at "\"%s\" cannot be the name of a package: %s; write name = \"%s\"" value why (name_for value)) (why_no_name value)
            | "version" -> if not (is_version value) then fail at "\"%s\" is no version; it has three numbers, as in 0.1.0" value
            | _ -> if value <> "1" then fail at "there is no edition \"%s\", only \"1\"" value);
            Hashtbl.replace known name value
  in
  let without_end text = if String.ends_with ~suffix:"\r" text then String.sub text 0 (String.length text - 1) else text in
  let text = if String.starts_with ~prefix:"\xEF\xBB\xBF" text then String.sub text 3 (String.length text - 3) else text in
  List.iteri (fun i text -> line (i + 1) (without_end text)) (String.split_on_char '\n' text);
  let value name default = Option.value (Hashtbl.find_opt known name) ~default in
  match Hashtbl.find_opt known "name" with
  | None -> error { file = path; line = 1; col = 1 } "this package has no name; write %sname = \"blog\"" (if Hashtbl.mem seen "package" then "below [package] " else "[package] and below it ")
  | Some name -> { name; version = value "version" "0.1.0"; edition = value "edition" "1" }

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
