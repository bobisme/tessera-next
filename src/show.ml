(* tessera show: what one needs to read, check and change a function, constant or type, without the files around it. All comes from the checked program: who calls it, and
   which type a value has, are not found by looking for words. ⟨at, why⟩ makes a Demand without saying so.

   Every file of the package is asked, whichever program it belongs to. If some of them do not check, the others are checked without them, and `missing` says so.

   Of a large package only a few files are read and gone through: `listed` says of each which names stand in it. It is kept beside what the check has found out, under the same key.
   A list only says where to look. What is shown comes from the files themselves, so a list with a name too many costs time and nothing else. *)

open Syntax
module T = Typed

(* ---- definitions as they stand in the text ---- *)

(* `arrow`: the one in front of the body of a function, which is not among the tokens. `own`: its name in its file, State.demand if it stands below a type; "" for a test. `first`: without the comments above it. `docs`: where its ## lines begin. *)
type item = { file : string; path : string; own : string; d : definition; tokens : Lexer.lexeme array; arrow : pos option; docs : int; first : int; last : int; indent : int }
type source = { items : item array; lines : string array; offers : (string option * string * pos) list (* pub self.amounts.total, in lib.tes *) }

let nothing = { items = [||]; lines = [||]; offers = [] }
let id_of item = if item.file = "" then item.own else item.file ^ "/" ^ item.own
let is_type item = match item.d with RecordType _ | CaseType _ | Alias _ -> true | _ -> false
let is_test item = match item.d with RowTest _ | BlockTest _ | Property _ -> true | _ -> false
let is_pub item = match item.d with Function { pub; _ } | Constant { pub; _ } | RecordType { pub; _ } | CaseType { pub; _ } | Alias { pub; _ } -> pub | _ -> false
let line_of source n = if n >= 1 && n <= Array.length source.lines then source.lines.(n - 1) else ""
let indent_of line = let rec go i = if i < String.length line && line.[i] = ' ' then go (i + 1) else i in go 0
let is_comment line = let line = String.trim line in line <> "" && line.[0] = '#'
let is_blank line = String.trim line = ""

let own_name = function
  | Function { name; _ } | Constant { name; _ } | RecordType { name; _ } | CaseType { name; _ } | Alias { name; _ } -> Some name
  | RowTest _ | BlockTest _ | Property _ -> Some ""
  | File _ | Package _ | Type_named _ | Offer _ -> None

let source_of ~packages file path text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let source = { nothing with lines } in
  let line = line_of source in
  let parts = Parser.parts ~packages path text in
  let begins = List.filter_map (fun (d, (tokens : Lexer.lexeme array)) -> Option.map (fun own -> (d, own, tokens)) (own_name d)) parts in
  let arrows = Hashtbl.create 64 in
  let all = Lexer.read path text in
  Array.iteri (fun i (one : Lexer.lexeme) -> if i > 0 && one.token = SIGN "←" then Hashtbl.replace arrows all.(i - 1).at one.at) all;
  let rec docs_of n = if n > 1 && String.starts_with ~prefix:"##" (String.trim (line (n - 1))) then docs_of (n - 1) else n in
  (* It goes on in lines that stand further to the right, and in those that close a bracket. *)
  let last_of first indent until =
    let goes_on n =
      let here = line n in
      indent_of here > indent || (indent_of here = indent && List.exists (fun sign -> String.starts_with ~prefix:sign (String.trim here)) [ ")"; "]"; "⟩" ])
    in
    let rec go last n =
      if n > until then last else if is_blank (line n) || (is_comment (line n) && not (goes_on n)) then go last (n + 1) else if goes_on n then go n (n + 1) else last
    in
    go first (first + 1)
  in
  let rec items = function
    | [] -> []
    | (d, own, (tokens : Lexer.lexeme array)) :: rest ->
        let first = tokens.(0).at.line in
        let indent = indent_of (line first) in
        let until = match rest with (_, _, (next : Lexer.lexeme array)) :: _ -> docs_of next.(0).at.line - 1 | [] -> Array.length lines in
        { file; path; own; d; tokens; arrow = Hashtbl.find_opt arrows tokens.(Array.length tokens - 1).at; docs = docs_of first; first; last = last_of first indent until; indent } :: items rest
  in
  { source with items = Array.of_list (items begins); offers = List.filter_map (function Offer { file; name; pos }, _ -> Some (file, name, pos) | _ -> None) parts }

(* The definition in which this line stands. *)
let around source n =
  Array.fold_left (fun found item -> if item.first <= n then Some item else found) None source.items

(* What stands in front of the body, on one line if it is short and promises nothing. `title`: in place of its own name. *)
let signature source ?title ?ty item =
  (* plain(scope: Scope, at: Place) of one with a line for each parameter. *)
  let joined lines =
    let add text line =
      let opens = List.exists (fun sign -> String.ends_with ~suffix:sign text) [ "("; "["; "⟨" ] and closes = List.exists (fun sign -> String.starts_with ~prefix:sign line) [ ")"; "]"; "⟩" ] in
      let text = if closes && String.ends_with ~suffix:"," text then String.sub text 0 (String.length text - 1) else text in
      if text = "" || opens || closes then text ^ line else text ^ " " ^ line
    in
    List.fold_left add "" lines
  in
  match item.d with
  | Function { promises; _ } ->
      let until, cut =
        match item.arrow with
        | Some at ->
            let front = Array.sub (Letters.runes (line_of source at.line)) 0 (at.col - 1) in
            (at.line, String.concat "" (Array.to_list (Array.map Syntax.utf8 front)))
        | None -> (item.last, line_of source item.last)
      in
      let lines = List.init (until - item.first + 1) (fun i -> if item.first + i = until then cut else line_of source (item.first + i)) in
      let lines = List.filter (fun line -> not (is_blank line || is_comment line)) lines in
      let lines = match lines with first :: rest -> String.trim first :: rest | [] -> [] in
      let lines = match lines with
        | first :: rest ->
            let front = if String.starts_with ~prefix:"pub " first then 4 else 0 in
            let first = String.sub first front (String.length first - front) in
            let bare = snd (Common.split_name item.own) in
            let first = match title with Some title when String.starts_with ~prefix:bare first -> title ^ String.sub first (String.length bare) (String.length first - String.length bare) | _ -> first in
            first :: rest
        | [] -> []
      in
      let short = joined (List.map String.trim lines) in
      if promises.requires = [] && promises.validates = [] && promises.ensures = [] && Array.length (Letters.runes short) <= 160 then short
      else String.concat "\n" (List.map (fun line -> if indent_of line >= item.indent then String.sub line (min item.indent (indent_of line)) (String.length line - min item.indent (indent_of line)) else line) lines)
  | Constant { name; _ } -> (
      let title = Option.value ~default:name title in
      match ty with Some ty -> title ^ ": " ^ ty | None -> title ^ (let line = String.trim (line_of source item.first) in let front = if is_pub item then "pub " ^ name else name in if String.starts_with ~prefix:front line then String.sub line (String.length front) (String.length line - String.length front) else ""))
  | _ -> String.trim (line_of source item.first)

(* As fmt writes it, at the place where it stands. What stands below a type is no program alone, so it is moved to the left edge for that. *)
let text_of source item ~from ~until =
  let lines = List.init (until - from + 1) (fun i -> line_of source (from + i)) in
  let raw = String.concat "\n" lines in
  let left line = let k = min item.indent (indent_of line) in String.sub line k (String.length line - k) in
  let formatted = try Some (Fmt.text ~most:(Fmt.width - item.indent) item.path (String.concat "\n" (List.map left lines) ^ "\n")) with Mistake _ | Fmt.Cannot _ | Failure _ -> None in
  match formatted with
  | None -> raw
  | Some text ->
      let margin = String.make item.indent ' ' in
      String.concat "\n" (List.map (fun line -> if line = "" then line else margin ^ line) (String.split_on_char '\n' (String.trim text)))

(* ---- the package ---- *)

type reference = { id : string; made : bool (* a value of this type *); at : pos }

(* What stands in one file, without the texts. *)
module Listed = struct
  type place = { line : int; col : int; first : int (* line of the definition around it, 0 if there is none *); in_test : bool }

  type t = {
    names : string array; (* its definitions but tests, Price.plus too, one behind the other as they stand there *)
    types : (string * bool) list; (* its types: has it pub *)
    mentions : (string * int) list; (* types in signatures and declarations, as they are written, and the number of the definition in `names` *)
    used : (string * place list) list; (* functions and constants of the package, by their id *)
    made : (string * place list) list; (* types of which it makes a value, by their id *)
  }

  let nothing = { names = [||]; types = []; mentions = []; used = []; made = [] }
end

type t = {
  folder : string;
  sources : (string, source Lazy.t) Hashtbl.t; (* by the name of the file, markdown@target for one of another package *)
  listed : (string, Listed.t Lazy.t) Hashtbl.t; (* the same files *)
  files : string list; (* of the package itself *)
  names : (string, string) Hashtbl.t; (* from the path of a file to its name *)
  packages : (string * string) list; (* with their folders *)
  program : T.program option;
  dark : string list; (* the files that do not check, or use one that does not *)
  first_mistake : (pos * string) option;
  paths : (string, string) Hashtbl.t; (* and from its name to the path *)
  pub_types : (string * string, string) Hashtbl.t Lazy.t; (* the file of a type with pub, by package and name *)
  open_file : string -> unit; (* so that its functions stand in the program *)
}

exception Cannot of string

(* A name that no file can have: the file that names all others of the package. *)
let all_files = "(all)" ^ Files.ending

let name_in folder path = Filename.chop_suffix (String.sub path (String.length folder) (String.length path - String.length folder)) Files.ending

(* Of the whole package as far as it checks. `keep` as in Files.program. *)
let checked ~reuse ~keep ~on_files ~(disk : Build.disk) ~root files =
  let load also = Files.load ~keep ~disk ~also ~read:disk.read root "" in
  let folder = String.sub root 0 (String.length root - String.length (Filename.basename root)) in
  let rec go also dark first =
    let loaded = load also in
    let result = if loaded.mistakes <> [] then Error loaded.mistakes else Check.program ~reuse ~wanted:(Files on_files) ~packages:loaded.packages ?rights:loaded.rights ~file:root loaded.sources in
    loaded.keep_headers ();
    match result with
    | Ok program -> (Some program, loaded, dark, first)
    | Error mistakes ->
        let first = if first = None then List.nth_opt mistakes 0 else first in
        let is_ours (pos : pos) = String.starts_with ~prefix:folder pos.file && Filename.check_suffix pos.file Files.ending in
        let bad = Hashtbl.create 8 in
        List.iter (fun ((pos : pos), _) -> if is_ours pos then Hashtbl.replace bad (name_in folder pos.file) ()) mistakes;
        let uses = Hashtbl.create 64 in
        List.iter (fun (source : Check.source) -> Hashtbl.replace uses source.name source.uses) loaded.sources;
        let seen = Hashtbl.create 64 in
        let rec is_bad name =
          Hashtbl.mem bad name
          || match Hashtbl.find_opt seen name with
             | Some found -> found
             | None ->
                 Hashtbl.replace seen name false;
                 let found = List.exists is_bad (Option.value ~default:[] (Hashtbl.find_opt uses name)) in
                 Hashtbl.replace seen name found;
                 found
        in
        let more, rest = List.partition is_bad also in
        if more = [] || rest = [] then (None, loaded, files, first) else go rest (more @ dark) first
  in
  (* A link that leads nowhere, or no text. *)
  let rec readable good bad first = function
    | [] -> go (List.rev good) bad first
    | file :: rest -> (
        let path = folder ^ file ^ Files.ending in
        match disk.read path with
        | Ok _ -> readable (file :: good) bad first rest
        | Error why -> readable good (file :: bad) (if first = None then Some ({ file = path; line = 1; col = 1 }, why) else first) rest)
  in
  readable [] [] None files

let references_of table (opened : Reach.opened) =
  let found = Hashtbl.create 1024 in
  let add id made at = Hashtbl.replace found { id = Types.without_mark id; made; at } () in
  let rec go (e : T.expr) =
    (match e.e with
    | Global (id, _) | Constant id -> (
        add (Types.own_of_smaller id) false e.pos;
        (* Below its type the rule stands where a value is made, and Score.make(⟨points⟩) makes one too. *)
        match Types.made_for table id with Some (key, _) -> add key true e.pos | None -> ())
    | Case _ | Product _ -> ( match Types.look e.ty with Con (name, _) -> add name true e.pos | _ -> ())
    | _ -> ());
    List.iter go (T.children e)
  in
  let is_ours (pos : pos) = pos.file <> "library" in
  List.iter (fun (f : T.func) -> if is_ours f.at then List.iter go (T.conditions f @ Option.to_list (T.the_body f))) opened.own;
  List.iter (fun (_, (e : T.expr)) -> if is_ours e.pos then go e) opened.values;
  List.iter (fun test -> List.iter go (Places.code_of_test test)) opened.tests;
  Hashtbl.fold (fun one () all -> if is_ours one.at then one :: all else all) found []

let rec typs (ty : typ) =
  match ty.t with
  | TName (name, parts) -> name :: List.concat_map typs parts
  | TTuple parts | TKinds parts -> List.concat_map typs parts
  | TFun (parts, result) -> List.concat_map typs (parts @ [ result ])
  | TSized (ty, _, _) -> typs ty

let typs_of_params = List.concat_map (fun (one : param) -> Option.fold ~none:[] ~some:typs one.ptype)

let typs_of_signature = function
  | Function { params; result; _ } -> typs_of_params params @ typs result
  | Constant { annotation; _ } -> Option.fold ~none:[] ~some:typs annotation
  | RecordType { fields; _ } -> List.concat_map (fun (_, ty) -> typs ty) fields
  | CaseType { cases; _ } -> List.concat_map (fun (one : variants) -> List.concat_map typs one.parts) cases
  | Alias { target; _ } -> typs target
  | _ -> []

let listed_of source path references =
  let named = Array.of_list (List.filter (fun item -> item.own <> "") (Array.to_list source.items)) in
  let around = Array.make (Array.length source.lines + 2) None in
  Array.iteri
    (fun i item ->
      let until = if i + 1 < Array.length source.items then source.items.(i + 1).first - 1 else Array.length around - 1 in
      for line = item.first to min until (Array.length around - 1) do around.(line) <- Some item done)
    source.items;
  let place (at : pos) =
    let item = if at.line < Array.length around then around.(at.line) else None in
    { Listed.line = at.line; col = at.col; first = Option.fold ~none:0 ~some:(fun item -> item.first) item; in_test = Option.fold ~none:false ~some:is_test item }
  in
  let by_id made =
    let all = Hashtbl.create 64 in
    (* What was copied from another file is in the list of that one. *)
    List.iter (fun one -> if one.made = made && one.at.file = path then Hashtbl.replace all one.id (place one.at :: Option.value ~default:[] (Hashtbl.find_opt all one.id))) references;
    List.sort compare (Hashtbl.fold (fun id places found -> (id, List.sort compare places) :: found) all [])
  in
  let mentions number item = List.map (fun name -> (name, number)) (List.sort_uniq compare (typs_of_signature item.d)) in
  {
    Listed.names = Array.map (fun item -> item.own) named;
    types = List.filter_map (fun item -> if is_type item then Some (item.own, is_pub item) else None) (Array.to_list named);
    mentions = List.concat (List.mapi mentions (Array.to_list named));
    used = by_id false;
    made = by_id true;
  }

(* The folder with the files of the package, and the one file that was named. *)
let place_of file =
  let is_package folder = Sys.file_exists (Filename.concat folder Manifest.file) in
  match file with
  | Some path when Sys.file_exists path && Sys.is_directory path ->
      if is_package path then (Filename.concat path "src/", None) else raise (Cannot (path ^ ": this folder has no tessera.toml, so it is no package"))
  | Some path -> (String.sub path 0 (String.length path - String.length (Filename.basename path)), Some path)
  | None ->
      let rec up folder left =
        if is_package (if folder = "" then "." else folder) then if folder = "../" && Filename.basename (Sys.getcwd ()) = "src" then "" else folder ^ "src/"
        else if left = 0 then raise (Cannot "there is no tessera.toml here or above, so say in which file: tessera show NAME FILE")
        else up (folder ^ "../") (left - 1)
      in
      (up "" 12, None)

let load ?(reuse = true) ~keep ~(disk : Build.disk) file =
  let folder, one = place_of file in
  Option.iter (fun path -> match disk.read path with Ok _ -> () | Error why -> raise (Cannot why)) one;
  let is_package = match Manifest.around ~read:disk.read folder with Package _ -> true | None_here _ -> false in
  let names = Hashtbl.create 64 and sources = Hashtbl.create 64 in
  let all = if is_package then List.map (fun name -> Filename.chop_suffix name Files.ending) (List.filter (fun name -> name.[0] <> '.') (disk.sources_in folder)) else [] in
  let root = if is_package then folder ^ all_files else Option.get one in
  let read path = match disk.read path with Ok text -> text | Error why -> raise (Cannot why) in
  (* The last one counts: a check that has lost something begins anew. *)
  let files_now = ref { Reach.key_of = (fun _ -> None); open_file = (fun _ -> { own = []; values = []; tests = [] }) } in
  let on_files found = files_now := found in
  let program, (loaded : Files.loaded), dark, first_mistake =
    if is_package then
      let disk = { disk with read = (fun path -> if path = root then Ok "" else disk.read path) } in
      checked ~reuse ~keep ~on_files ~disk ~root all
    else
      let loaded = Files.load ~keep ~disk ~read:disk.read root (read root) in
      let result = if loaded.mistakes <> [] then Error loaded.mistakes else Check.program ~reuse ~wanted:(Files on_files) ~packages:loaded.packages ?rights:loaded.rights ~file:root loaded.sources in
      loaded.keep_headers ();
      match result with
      | Ok program -> (Some program, loaded, [], None)
      | Error mistakes -> (None, loaded, [ "" ], List.nth_opt mistakes 0)
  in
  let files = if is_package then all else [ "" ] in
  let packages = List.map fst loaded.packages in
  let listed = Hashtbl.create 64 and opened = Hashtbl.create 16 in
  let is_dark = Hashtbl.create 8 in
  List.iter (fun file -> Hashtbl.replace is_dark file ()) dark;
  let open_file file =
    match Hashtbl.find_opt opened file with
    | Some found -> found
    | None ->
        let found = if program = None then { Reach.own = []; values = []; tests = [] } else !files_now.open_file file in
        Hashtbl.replace opened file found;
        found
  in
  let references file = match program with None -> [] | Some program -> references_of program.types (open_file file) in
  let paths = Hashtbl.create 64 in
  (* As the check has read them: a file can be another one by now, and a list of that must not be kept under the key of this one. *)
  let texts = Hashtbl.create 64 in
  List.iter (fun (path, text) -> Hashtbl.replace texts path text) loaded.texts;
  let text_of path = match Hashtbl.find_opt texts path with Some text -> Ok text | None -> disk.read path in
  let add file path =
    Hashtbl.replace names path file;
    Hashtbl.replace paths file path;
    let source =
      lazy
        (match text_of path with
        | Error _ -> nothing
        | Ok text -> ( try source_of ~packages file path text with Mistake _ -> { nothing with lines = Array.of_list (String.split_on_char '\n' text) }))
    in
    Hashtbl.replace sources file source;
    let list () =
      (* Of another package only what stands there counts, and not whom it calls. *)
      let is_ours = Types.package_of (file ^ "/") = "" in
      let make () = listed_of (Lazy.force source) path (if is_ours then references file else []) in
      match if program = None || Hashtbl.mem is_dark file then None else !files_now.key_of file with
      | None -> make ()
      | Some key -> (
          match Kept.read_listed key with
          | Some text -> (Marshal.from_string text 0 : Listed.t)
          | None ->
              let found = make () in
              Kept.save_listed key (Marshal.to_string found [ Marshal.No_sharing ]);
              found)
    in
    Hashtbl.replace listed file (Lazy.from_fun list)
  in
  if is_package then List.iter (fun file -> add file (folder ^ file ^ Files.ending)) all else add "" root;
  List.iter
    (fun (package, inside) -> List.iter (fun name -> add (Types.in_package package (Filename.chop_suffix name Files.ending)) (inside ^ name)) (disk.sources_in inside))
    loaded.packages;
  let pub_types =
    lazy
      (let all = Hashtbl.create 64 in
       let add file (list : Listed.t Lazy.t) = List.iter (fun (name, pub) -> let key = (Types.package_of (file ^ "/"), name) in
         (* Two with one name are a mistake: the first file counts. *)
         if pub && Option.fold ~none:true ~some:(fun other -> file < other) (Hashtbl.find_opt all key) then Hashtbl.replace all key file) (Lazy.force list).types in
       Hashtbl.iter add listed;
       all)
  in
  ( Option.map (fun path -> if is_package then Filename.chop_suffix (Filename.basename path) Files.ending else "") one,
    { folder; sources; listed; files; names; packages = loaded.packages; program; dark; first_mistake; paths; pub_types; open_file = (fun file -> ignore (open_file file)) } )

(* What lib.tes says that the package offers: the file, the name and where. *)
let offers_of t =
  match Hashtbl.find_opt t.sources "lib" with
  | None -> []
  | Some source -> (Lazy.force source).offers

let source t file = match Hashtbl.find_opt t.sources file with Some source -> Lazy.force source | None -> nothing
let listed t file = match Hashtbl.find_opt t.listed file with Some listed -> Lazy.force listed | None -> Listed.nothing
let item_of t id =
  let file, own = Types.split_file id in
  if own = "" then None else List.find_opt (fun item -> item.own = own) (Array.to_list (source t file).items)

(* The definition around a place in the program. *)
let holder t (at : pos) = Option.bind (Hashtbl.find_opt t.names at.file) (fun file -> around (source t file) at.line)

(* As a file writes it: goal in its own, self.pages.goal in others, and a type alone. *)
let title ~from item = if item.file = from then item.own else Scope.title (id_of item)

(* ---- which one is meant ---- *)

(* goal, pages.goal, self.pages.goal, State.demand, demand, scope.State.demand, markdown.parsed *)
type found = { in_file : string; name : string; number : int (* of the definitions with a name in this file *) }

(* From the lists alone: a name can stand in all files. *)
let found t ~file name =
  let name = if String.starts_with ~prefix:"self." name then String.sub name 5 (String.length name - 5) else name in
  let last own = snd (Common.split_name own) in
  let all_in file is_one = List.filter (fun one -> is_one one.name) (List.mapi (fun number own -> { in_file = file; name = own; number }) (Array.to_list (listed t file).names)) in
  let ours is_one = List.concat_map (fun file -> all_in file (is_one file)) t.files in
  let exact _ own = own = name in
  let with_file file =
    let front = String.length file + 1 in
    if file <> "" && String.starts_with ~prefix:file name && String.length name > front then
      let behind = String.sub name front (String.length name - front) in
      match name.[front - 1] with '.' | '/' -> fun own -> own = behind | _ -> fun _ -> false
    else fun _ -> false
  in
  let below _ own = String.ends_with ~suffix:name own && own <> name && last own = name in
  let of_package () =
    match String.index_opt name '.' with
    | Some i when List.mem_assoc (String.sub name 0 i) t.packages ->
        let package = String.sub name 0 i and own = String.sub name (i + 1) (String.length name - i - 1) in
        let files = Hashtbl.fold (fun file _ all -> if Types.package_of (file ^ "/") = package && file <> "" then file :: all else all) t.listed [] in
        List.concat_map (fun file -> all_in file (( = ) own)) files
    | _ -> []
  in
  let found = match ours exact @ ours with_file with [] -> ( match ours below with [] -> of_package () | found -> found) | found -> found in
  match List.filter (fun one -> Some one.in_file = file) found with [] -> found | here -> here

(* None: another package has it without pub, or somebody has changed the file meanwhile. *)
let item_found t one =
  let named = List.filter (fun item -> item.own <> "") (Array.to_list (source t one.in_file).items) in
  match List.nth_opt named one.number with Some item when item.own = one.name && (Types.package_of (one.in_file ^ "/") = "" || is_pub item) -> Some item | _ -> None

let find t ~file name = List.filter_map (item_found t) (found t ~file name)

let nearest t name =
  let all = List.concat_map (fun file -> Array.to_list (listed t file).names) t.files in
  Nearest.of_ name (List.sort_uniq compare all)

(* ---- what is said about one ---- *)

(* What needs the text of a file is worked out only if it is shown: a name can stand in all files, and five places are shown. *)
type place = { path : string; line : int; by : string Lazy.t (* the definition in which it stands *); code : string Lazy.t }
type near = { path : string; line : int; words : string }

type answer = {
  name : string;
  path : string;
  first : int;
  last : int;
  text : string;
  bindings : (string * string) list;
  calls : near list;
  types : near list;
  is_type : bool;
  is_alias : bool; (* type Day ← I64[1..=7]: each number can be one, and nothing in the program says where it becomes one *)
  functions : near list; (* below the type *)
  offered : place option;
  callers : place list;
  named : near Lazy.t list; (* definitions with the type in their signature or declaration *)
  makers : place list;
  tests : place list;
  unsure : bool; (* some files of the package do not check *)
  missing : string list;
}

let rec inside (e : expr) = e :: List.concat_map inside (inner e)
let body_of = function Function { body; _ } -> inside body | Constant { value; _ } -> inside value | _ -> []

let typs_of_body d =
  let one (e : expr) =
    match e.e with
    | Member (ty, _) -> typs ty
    | Named (name, _, _) -> [ name ]
    | Lambda (params, _) -> typs_of_params params
    | Let ({ annotation = Some ty; _ }, _) -> typs ty
    | _ -> []
  in
  List.concat_map one (body_of d)

let unique all = List.rev (List.fold_left (fun found one -> if List.mem one found then found else one :: found) [] all)

(* Only one type with pub has this name in the package, and one without is known in its file alone. *)
let type_id t ~from name =
  match String.index_opt name '.' with
  | Some _ -> Option.map id_of (List.find_opt is_type (find t ~file:None name))
  | None ->
      if String.length name = 0 || not (Spelling.is_upper name.[0]) then None
      else
        let file = if List.mem_assoc name (listed t from).types then Some from else Hashtbl.find_opt (Lazy.force t.pub_types) (Types.package_of (from ^ "/"), name) in
        Option.map (fun file -> if file = "" then name else file ^ "/" ^ name) file

let type_named t ~from name = Option.bind (type_id t ~from name) (item_of t)

(* The declaration alone, without what stands below the type. *)
let last_of_type t item =
  let below = List.filter (fun other -> String.starts_with ~prefix:(item.own ^ ".") other.own) (Array.to_list (source t item.file).items) in
  List.fold_left (fun last other -> min last (other.docs - 1)) item.last below

let text_of_item t item =
  let source = source t item.file in
  let rec last n = if n > item.first && is_blank (line_of source n) then last (n - 1) else n in
  let last = last (if is_type item then last_of_type t item else item.last) in
  (last, text_of source item ~from:item.docs ~until:last)

(* Of another type: what is long gets a count. *)
let most_lines = 12

let declaration t item =
  let source = source t item.file in
  let last, _ = text_of_item t item in
  let lines = String.split_on_char '\n' (text_of source item ~from:item.first ~until:last) in
  let words = if List.length lines <= most_lines then lines else List.take (most_lines - 2) lines @ [ Printf.sprintf "  # %d more lines: tessera show %s" (List.length lines - most_lines + 2) item.own ] in
  { path = item.path; line = item.first; words = String.concat "\n" words }

let type_words ty = Types.show ty

let near t ~from item =
  let ty =
    match (item.d, t.program) with
    | Constant { annotation = None; _ }, Some program -> Option.map (fun (e : T.expr) -> type_words e.ty) (Hashtbl.find_opt program.constants (id_of item))
    | Constant { annotation = Some _; _ }, Some program -> Option.map (fun (e : T.expr) -> type_words e.ty) (Hashtbl.find_opt program.constants (id_of item))
    | _ -> None
  in
  { path = item.path; line = item.first; words = signature (source t item.file) ~title:(title ~from item) ?ty item }

(* Names whose types are not plain to see: those of patterns, and of values that are neither written out nor a condition. *)
let bindings_of (f : T.expr list) d =
  let annotated = List.filter_map (fun (e : expr) -> match e.e with Let ({ target = { p = PName name; _ }; annotation = Some _; _ }, _) -> Some name | _ -> None) (body_of d) in
  let written name = match String.rindex_opt name '.' with Some i -> String.sub name 0 i | None -> name in
  let rec is_plain (e : T.expr) =
    match e.e with
    | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Join _ | Show _ | Compare _ -> true
    | If (_, a, b) -> is_plain a || is_plain b
    | _ -> Types.look e.ty = Types.bool
  in
  let found = ref [] in
  let add (pattern : T.pattern) =
    List.iter
      (fun (name, ty) ->
        let name = written name in
        if name <> "" && Spelling.is_name name.[0] && name.[0] <> '_' && (not (String.contains name ' ')) && not (List.mem name annotated) then found := (name, type_words ty) :: !found)
      (T.bound pattern)
  in
  let rec go (e : T.expr) =
    (match e.e with
    | Let (pattern, value, _) -> if not (is_plain value) then add pattern
    | Match (_, arms) -> List.iter (fun (arm : T.arm) -> add arm.pattern) arms
    | Is (_, pattern) -> add pattern
    | _ -> ());
    List.iter go (T.children e)
  in
  List.iter go f;
  unique (List.rev !found)

let place_here t (at : pos) =
  let holder = lazy (holder t at) in
  let by = lazy (Option.fold ~none:"" ~some:(fun item -> if is_test item then String.trim (line_of (source t item.file) item.first) else item.own) (Lazy.force holder)) in
  let code = lazy (match Hashtbl.find_opt t.names at.file with Some file -> String.trim (line_of (source t file) at.line) | None -> "") in
  { path = at.file; line = at.line; by; code }

(* For the test: all that is in the lists. *)
let references t =
  let one file =
    let listed = listed t file and path = Hashtbl.find t.paths file in
    let all made = List.concat_map (fun (id, places) -> List.map (fun (one : Listed.place) -> { id; made; at = { file = path; line = one.line; col = one.col } }) places) in
    all false listed.used @ all true listed.made
  in
  List.concat_map one t.files

(* All places with this id, and whether each is in a test. *)
let uses_of t ~made id =
  let one file =
    let listed = listed t file and path = Hashtbl.find t.paths file in
    let places = Option.value ~default:[] (List.assoc_opt id (if made then listed.made else listed.used)) in
    List.map (fun (one : Listed.place) -> ({ file = path; line = one.line; col = one.col }, one)) places
  in
  List.concat_map one t.files

let in_order (all : place list) = List.sort_uniq (fun (a : place) (b : place) -> compare (a.path, a.line) (b.path, b.line)) all

(* The numbers of the lines in which this word stands. *)
let lines_with word source =
  let has line =
    let n = String.length line and k = String.length word in
    let is_name i = i >= 0 && i < n && Spelling.is_name line.[i] in
    let rec go i = i + k <= n && ((String.sub line i k = word && (not (is_name (i - 1))) && not (is_name (i + k))) || go (i + 1)) in
    go 0
  in
  List.concat (List.mapi (fun i line -> if has line then [ i + 1 ] else []) (Array.to_list source.lines))

(* Lines with this word in files that nobody could check. *)
let words_in_the_dark t ?item word =
  let one file =
    let source = source t file in
    let path = Hashtbl.fold (fun path name found -> if name = file then path else found) t.names (t.folder ^ file ^ Files.ending) in
    let is_itself n = match item with Some (item : item) -> file = item.file && n = item.first | None -> false in
    List.filter_map (fun n -> if is_itself n then None else Some (Printf.sprintf "%s:%d" path n)) (lines_with word source)
  in
  List.concat_map one (List.sort compare t.dark)

(* What nobody knows, since some files do not check. *)
let unknown t ?item name =
  match t.first_mistake with
  | None -> []
  | Some (at, why) ->
      let first = if String.ends_with ~suffix:all_files at.file then why else Printf.sprintf "%s:%d:%d: %s" at.file at.line at.col why in
      let count = List.length t.dark in
      let places = words_in_the_dark t ?item (snd (Common.split_name name)) in
      [ Printf.sprintf "%s not check, so nobody knows who names it there; first mistake: %s" (if count = 1 then "1 file does" else Printf.sprintf "%d files do" count) first ]
      @ (match item with Some item when List.mem item.file t.dark -> [ "the types of names, and calls of what stands below a type: its own file is one of those" ] | _ -> [])
      @ if places = [] then [] else [ Printf.sprintf "the word stands there at %s" (String.concat ", " (if List.length places > 20 then List.take 20 places @ [ Printf.sprintf "and %d more" (List.length places - 20) ] else places)) ]

let answer t item =
  let from = item.file in
  let id = id_of item in
  let last, text = text_of_item t item in
  let is_dark = t.program = None || List.mem item.file t.dark in
  let ours = Types.package_of (item.file ^ "/") = "" in
  let is_inside (at : pos) = at.file = item.path && at.line >= item.first && at.line <= item.last in
  let code =
    match t.program with
    | None -> []
    | Some program -> (
        t.open_file item.file;
        match Hashtbl.find_opt program.functions id with
        | Some f -> T.conditions f @ Option.to_list (T.the_body f)
        | None -> Option.to_list (Hashtbl.find_opt program.constants id))
  in
  let asked, made =
    if not is_dark then
      let test = T.Block { name = ""; body = List.map (fun e -> T.Assert (e, e.T.pos)) code } in
      let own = references_of (Option.get t.program).types { own = []; values = []; tests = [ test ] } in
      let own = List.sort (fun a b -> compare (a.at.line, a.at.col) (b.at.line, b.at.col)) (List.filter (fun one -> is_inside one.at) own) in
      (List.filter_map (fun one -> if one.made then None else item_of t one.id) own, List.filter_map (fun one -> if one.made then item_of t one.id else None) own)
    else
      (* As far as the names alone say it. *)
      let locals =
        let of_params = List.concat_map (fun (one : param) -> List.map fst (names_in one.name)) in
        let one (e : expr) =
          match e.e with
          | Lambda (params, _) -> of_params params
          | Let ({ target; _ }, _) | Is (_, target) | For (target, _, _, _) -> List.map fst (names_in target)
          | Match (_, arms) -> List.concat_map (fun (arm : arm) -> List.map fst (names_in arm.pattern)) arms
          | _ -> []
        in
        (match item.d with Function { params; _ } -> of_params params | _ -> []) @ List.concat_map one (body_of item.d)
      in
      let one (e : expr) =
        match e.e with
        | Name name when List.mem name locals -> None
        | Name name -> item_of t (id_of { item with own = name })
        | Field ({ e = Name front; _ }, name) when String.starts_with ~prefix:"self." front -> item_of t (String.sub front 5 (String.length front - 5) ^ "/" ^ name)
        | Field ({ e = Name front; _ }, name) when List.mem_assoc front t.packages -> List.nth_opt (find t ~file:None (front ^ "." ^ name)) 0
        | _ -> None
      in
      (List.filter_map one (body_of item.d), [])
  in
  let is_other other = not (other.file = item.file && other.own = item.own) in
  let calls = unique (List.filter (fun other -> is_other other && not (is_type other)) asked) in
  let said = List.filter_map (type_named t ~from) (typs_of_signature item.d @ typs_of_body item.d) in
  let types = unique (List.filter (fun other -> is_other other && is_type other) (said @ made)) in
  let used = List.filter (fun (at, _) -> not (is_type item && is_inside at)) (uses_of t ~made:(is_type item) id) in
  let tests, uses = List.partition (fun (_, (one : Listed.place)) -> one.in_test) used in
  let named =
    if not (is_type item) then []
    else
      let in_file file =
        let listed = listed t file in
        let is_it (name, number) =
          snd (Common.split_name name) = item.own && (not (file = item.file && listed.names.(number) = item.own)) && type_id t ~from:file name = Some id
        in
        let numbers = List.sort_uniq compare (List.filter_map (fun one -> if is_it one then Some (snd one) else None) listed.mentions) in
        List.map (fun number -> (file, { in_file = file; name = listed.names.(number); number })) numbers
      in
      List.concat_map in_file t.files
  in
  (* pub type Later ← … | Meets(Demand) *)
  let near_named other =
    if not (is_type other) then near t ~from other
    else
      let source = source t other.file in
      let line n = String.trim (line_of source n) in
      let rec from n = if n > last_of_type t other then other.first else if List.mem n (lines_with item.own source) then n else from (n + 1) in
      let n = from other.first in
      { path = other.path; line = n; words = (if n = other.first then line n else line other.first ^ " … " ^ line n) }
  in
  let offered =
    if ours && item.file = "lib" && is_pub item then Some { path = item.path; line = item.first; by = lazy ""; code = lazy (String.trim (line_of (source t item.file) item.first)) }
    else if not ours then None
    else
      List.find_map (fun (file, name, (at : pos)) -> if (match file with Some file -> file ^ "/" ^ name = id | None -> is_type item && is_pub item && name = item.own) then Some (place_here t at) else None) (offers_of t)
  in
  let functions = if is_type item then List.filter (fun other -> String.starts_with ~prefix:(item.own ^ ".") other.own) (Array.to_list (source t item.file).items) else [] in
  let missing =
    (if not ours then [ Printf.sprintf "who calls it in %s itself: ask in the folder of that package" (Types.package_of (item.file ^ "/")) ] else [])
    @ unknown t ~item item.own
  in
  {
    name = title ~from:"" item;
    path = item.path;
    first = item.docs;
    last;
    text;
    bindings = bindings_of code item.d;
    calls = List.map (near t ~from) calls;
    types = List.map (declaration t) types;
    is_type = is_type item;
    is_alias = (match item.d with Alias _ -> true | _ -> false);
    functions = List.map (near t ~from) functions;
    offered;
    callers = (if is_type item then [] else in_order (List.map (fun (at, _) -> place_here t at) uses));
    named = List.map (fun (file, one) -> lazy (match item_found t one with Some other -> near_named other | None -> { path = Hashtbl.find t.paths file; line = 1; words = one.name })) named;
    makers = (if is_type item then in_order (List.map (fun (at, _) -> place_here t at) uses) else []);
    tests = in_order (List.map (fun ((at : pos), (one : Listed.place)) -> place_here t { at with line = one.first }) tests);
    unsure = t.first_mistake <> None;
    missing;
  }

(* ---- how it is shown ---- *)

let below_missing = function [] -> "" | all -> "\n# missing\n" ^ String.concat "" (List.map (fun one -> "# " ^ one ^ "\n") all)

let few = 5 (* of callers and the like *)
let many = 20 (* of what it calls itself, which one has to know to read it *)

(* Each line is Tessera, or a comment. *)
let show ?(all = false) answer =
  let out = Buffer.create 2000 in
  let line format = Printf.ksprintf (fun text -> Buffer.add_string out text; Buffer.add_char out '\n') format in
  let where path n = if path = answer.path then Printf.sprintf ":%d" n else Printf.sprintf "%s:%d" path n in
  let where_unsure = if answer.unsure then " in the files that check" else "" in
  let cut most list = if all || List.length list <= most then list else List.take most list in
  let more most list = if all || List.length list <= most then "" else Printf.sprintf ", %d shown; all: --all" most in
  line "# %s:%d%s" answer.path answer.first (if answer.last > answer.first then Printf.sprintf "-%d" answer.last else "");
  line "%s" answer.text;
  if answer.bindings <> [] then (
    (* path, index: String *)
    let rec grouped = function
      | [] -> []
      | (name, ty) :: rest ->
          let same, rest = List.partition (fun (_, other) -> other = ty) rest in
          (String.concat ", " (name :: List.map fst same) ^ ": " ^ ty) :: grouped rest
    in
    line "\n# types of names\n# %s" (String.concat "; " (grouped answer.bindings)));
  let near_list title most (list : near Lazy.t list) =
    if list <> [] then (
      line "\n# %s%s" title (more most list);
      List.iter
        (fun one ->
          let one : near = Lazy.force one in
          match String.split_on_char '\n' one.words with
          | [] -> ()
          | first :: rest ->
              line "%s  # %s" first (where one.path one.line);
              List.iter (line "%s") rest)
        (cut most list))
  in
  let place_list title most (list : place list) =
    line "\n# %s%s" title (more most list);
    List.iter (fun (one : place) -> line "# %s %s: %s" (where one.path one.line) (Lazy.force one.by) (Lazy.force one.code)) (cut most list)
  in
  let given = List.map Lazy.from_val in
  near_list "calls" many (given answer.calls);
  near_list "types" many (given answer.types);
  near_list "functions below it" many (given answer.functions);
  if answer.is_type then (
    if answer.named <> [] then near_list (Printf.sprintf "in the signature or declaration of %d" (List.length answer.named)) few answer.named;
    if answer.is_alias then line "\n# where a value becomes one is not known: it is a name for the type behind the ←"
    else place_list (match List.length answer.makers with 0 -> "nobody makes one" ^ where_unsure | n -> Printf.sprintf "made at %d place%s" n (if n = 1 then "" else "s")) few answer.makers)
  else place_list (match List.length answer.callers with 0 -> "nobody calls it" ^ where_unsure | n -> Printf.sprintf "called at %d place%s" n (if n = 1 then "" else "s")) few answer.callers;
  Option.iter (fun (one : place) -> line "# offered in %s; packages that use this one are not looked at" (where one.path one.line)) answer.offered;
  (match answer.tests with
  | [] when answer.is_alias -> ()
  | [] -> line "\n# no test %s%s" (if answer.is_type then "makes one" else "calls it directly") where_unsure
  | tests ->
      line "\n# tests%s" (more few tests);
      List.iter (fun (one : place) -> line "# %s %s" (where one.path one.line) (Lazy.force one.by)) (cut few tests));
  Buffer.add_string out (below_missing answer.missing);
  Buffer.contents out

let json ?(all = false) answer =
  let text words = Syntax.quoted words in
  let record fields = "{" ^ String.concat ", " (List.map (fun (name, value) -> text name ^ ": " ^ value) fields) ^ "}" in
  let list one all = "[" ^ String.concat ", " (List.map one all) ^ "]" in
  let some most one list' = record [ ("count", string_of_int (List.length list')); ("shown", list one (if all then list' else List.take most list')) ] in
  let at path line = [ ("file", text path); ("line", string_of_int line) ] in
  let near (one : near) = record (at one.path one.line @ [ ("text", text one.words) ]) in
  let place (one : place) = record (at one.path one.line @ [ ("in", text (Lazy.force one.by)); ("text", text (Lazy.force one.code)) ]) in
  let test (one : place) = record (at one.path one.line @ [ ("test", text (Lazy.force one.by)) ]) in
  record
    ([ ("name", text answer.name); ("kind", text (if answer.is_type then "type" else "value")) ]
    @ at answer.path answer.first
    @ [
        ("lastLine", string_of_int answer.last);
        ("text", text answer.text);
        ("names", list (fun (name, ty) -> record [ ("name", text name); ("type", text ty) ]) answer.bindings);
        ("calls", some many near answer.calls);
        ("types", some many near answer.types);
      ]
    @ (if answer.is_type then [ ("functions", some many near answer.functions); ("named", some few (fun one -> near (Lazy.force one)) answer.named); ("made", if answer.is_alias then "null" else some few place answer.makers) ] else [ ("callers", some few place answer.callers) ])
    @ [ ("offered", Option.fold ~none:"null" ~some:place answer.offered); ("tests", some few test answer.tests); ("missing", list (fun one -> text one) answer.missing) ])

(* All names that were asked for, and whether each was found. *)
let missing ~as_json name whys =
  let below = function [] -> "" | why :: hidden -> "# " ^ why ^ "\n" ^ below_missing hidden in
  (false, if as_json then Printf.sprintf "{\"name\": %s, \"missing\": [%s]}" (Syntax.quoted name) (String.concat ", " (List.map (fun one -> Syntax.quoted one) whys)) else below whys)

let rec answers ?(all = false) ?json:(as_json = false) ~keep ~disk ~file names =
  (* Another process can clean up what is kept, at any time. *)
  let now reuse = answers_now ~reuse ~all ~as_json ~keep ~disk ~file names in
  try now true with Kept.Lost -> now false

and answers_now ~reuse ~all ~as_json ~keep ~disk ~file names =
  let is_library name = name = "std" || String.starts_with ~prefix:"std." name in
  let of_library name = Library.answer ~all ~as_json name in
  let found =
    if file = None && List.for_all is_library names then List.map of_library names
    else
      match load ~reuse ~keep ~disk file with
      | file, t -> List.map (fun name -> if is_library name then of_library name else said t ~all ~as_json ~file name) names
      (* There is no package, and what is in the library needs none. *)
      | exception Cannot why when file = None ->
          if not (as_json || List.exists Library.has names) then raise (Cannot (why ^ String.concat "" (List.map Library.nearest names)));
          let missing name = missing ~as_json name [ why ^ Library.nearest name ] in
          List.map (fun name -> if is_library name || Library.has name then of_library name else missing name) names
  in
  (List.for_all fst found, if as_json then "[" ^ String.concat ",\n" (List.map snd found) ^ "]\n" else String.concat "\n" (List.map snd found))

and said t ~all ~as_json ~file name =
  let found = found t ~file name in
  let is_ours one = Types.package_of (one.in_file ^ "/") = "" in
  (* What another package has without pub does not count, so of that all have to be looked at. *)
  let found = if List.for_all is_ours found then found else List.filter (fun one -> item_found t one <> None) found in
  let count = List.length found in
  match List.filter_map (item_found t) (if all then found else List.take many found) with
  | [ item ] -> let found = answer t item in (true, if as_json then json ~all found else show ~all found)
  | [] when Library.has name ->
      (* A file that cannot be read may have a `map` of its own, but no Array.map. *)
      let hidden = if String.contains name '.' || words_in_the_dark t name = [] then [] else unknown t name in
      let good, text = Library.answer ~missing:hidden ~all ~as_json name in
      (good, if as_json then text else text ^ below_missing hidden)
  | [] ->
      let hidden = unknown t name in
      let is_there = words_in_the_dark t (snd (Common.split_name name)) <> [] in
      let near =
        if is_there then " in the files that can be read" else match nearest t name with Some near -> "; the nearest is " ^ near | None -> Library.nearest name
      in
      let why = Printf.sprintf "there is no %s in %s%s" name (if t.folder = "" then "this folder" else t.folder) near in
      missing ~as_json name (why :: hidden)
  | words ->
      let in_full item = if item.file = "" then item.own else item.file ^ "." ^ item.own in
      let hidden = unknown t name in
      if as_json then
        let one item = let found = near t ~from:item.file item in Printf.sprintf "{\"name\": %s, \"file\": %s, \"line\": %d, \"text\": %s}" (Syntax.quoted (in_full item)) (Syntax.quoted item.path) item.first (Syntax.quoted found.words) in
        (true, Printf.sprintf "{\"name\": %s, \"several\": {\"count\": %d, \"shown\": [%s]}, \"missing\": [%s]}" (Syntax.quoted name) count (String.concat ", " (List.map one words)) (String.concat ", " (List.map (fun one -> Syntax.quoted one) hidden)))
      else
        let one item = Printf.sprintf "%s  # tessera show %s, %s:%d" (near t ~from:item.file item).words (in_full item) item.path item.first in
        let more = if List.length words < count then Printf.sprintf ", %d shown; all: --all" (List.length words) else "" in
        (true, Printf.sprintf "# %s stands for %d%s\n%s\n" name count more (String.concat "\n" (List.map one words) ) ^ below_missing hidden)
