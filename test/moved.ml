(* Programs with `use` lines get names in full (bn-2rhm): total becomes self.report.total, fs.readText std.fs.readText, report.Row and an imported Row
   become Row. test/move.py calls it. Both go away as soon as nobody has old programs any more.

   moved packages FOLDER...     each folder is a src/, or files that know each other; all are written anew
   moved lists FILE...          lists of programs, == a title, the program, -- what is said about it; the places in there move along
   moved one FOLDER FILE        only this file, to stdout

   It needs no types: what a name means stands in the `use` lines, and else it is a local one. So it takes programs with mistakes as well, as long as they
   can be parsed. *)

open Tessera
open Syntax
module Names = Set.Make (String)

let problems = ref 0
let problem fmt = Printf.ksprintf (fun what -> incr problems; prerr_endline ("moved: " ^ what)) fmt

(* Two types of one name stand in a package, at least one of them with pub. *)
let new_names =
  let parsed = List.map (fun name -> (("syntax", name), "Parsed" ^ name)) [ "Arm"; "Condition"; "Definition"; "Expr"; "ExprShape"; "Item"; "Pattern"; "PatternShape"; "Promises"; "Statement"; "Type"; "Binding" ] in
  [
    ( "compiler",
      parsed
      @ [
          (("syntax", "Row"), "TestRow"); (("whole_arrays", "Source"), "ArraySource"); (("lexer", "State"), "LexerState"); (("parser", "Signature"), "ParsedSignature"); (("unused", "Names"), "NamesUsed");
        ] );
    ("numbers", [ (("left", "Row"), "Weight"); (("left", "Option"), "Choice"); (("left", "Problem"), "LeftProblem"); (("left", "State"), "Window"); (("right", "Problem"), "RightProblem") ]);
  ]

(* ---- what stands where ---- *)

type edit = { from : int; until : int; new_ : string }

(* Where each line begins. A column counts characters. *)
let starts text = Array.of_list (0 :: List.filter_map (fun i -> if text.[i] = '\n' then Some (i + 1) else None) (List.init (String.length text) Fun.id))
let is_inside c = Char.code c land 0xC0 = 0x80

let offset text starts (pos : pos) =
  let rec go i col = if col <= 1 then i else let rec next j = if j < String.length text && is_inside text.[j] then next (j + 1) else j in go (next (i + 1)) (col - 1) in
  go starts.(pos.line - 1) pos.col

let apply text edits =
  let out = Buffer.create (String.length text) in
  let last = List.fold_left (fun at one -> if one.from < at then failwith "two changes at the same place"; Buffer.add_string out (String.sub text at (one.from - at)); Buffer.add_string out one.new_; one.until) 0 edits in
  Buffer.add_string out (String.sub text last (String.length text - last));
  Buffer.contents out

(* Where a place of the old text is in the new one. *)
let moved_place text edits line col =
  let old = starts text in
  if line < 1 || line > Array.length old then (line, col)
  else
    let at = offset text old { file = ""; line; col } in
    let by = List.fold_left (fun by one -> if one.until <= at && one.from < at then by + String.length one.new_ - (one.until - one.from) else by) 0 edits in
    let new_text = apply text edits in
    let at = min (at + by) (String.length new_text) in
    let new_ = starts new_text in
    let rec find i = if i + 1 < Array.length new_ && new_.(i + 1) <= at then find (i + 1) else i in
    let line = find 0 in
    let chars = ref 0 in
    for i = new_.(line) to at - 1 do if not (is_inside new_text.[i]) then incr chars done;
    (line + 1, !chars + 1)

(* ---- one file ---- *)

let parsed files =
  List.map (fun (name, text) -> (Filename.remove_extension name, (text, try Some (Parser.program name text) with Mistake _ -> None))) files

let defined name = function
  | Function one -> one.name = name
  | Constant one -> one.name = name
  | RecordType one -> one.name = name
  | CaseType one -> one.name = name
  | Alias one -> one.name = name
  | _ -> false

(* The file in which it really stands: others may only hand it on, with pub use. *)
let rec home ?(seen = []) files file name =
  match List.assoc_opt file files with
  | Some (_, Some definitions) when not (List.exists (defined name) definitions) -> (
      let on = List.find_map (function Use { path = [ "self"; other ]; names = Some names; pub = true; _ } when List.mem_assoc name names -> Some other | _ -> None) definitions in
      match on with Some other when not (List.mem other (file :: seen)) -> home ~seen:(file :: seen) files other name | _ -> file)
  | _ -> file

let is_type files file name = match List.assoc_opt file files with Some (_, Some definitions) -> List.exists (function (RecordType _ | CaseType _ | Alias _) as one -> defined name one | _ -> false) definitions | _ -> true

(* These names alone mean the type of the library in every file but the one that declares its own. *)
let of_library =
  let library = lazy (fst (Lazy.force !Check.library_now)).Scope.library in
  fun name -> let library = Lazy.force library in Hashtbl.mem library.types name && not (Hashtbl.mem library.hidden ("type " ^ name))

let edits ~package files own =
  match List.assoc own files with
  | _, None -> []
  | text, Some definitions ->
      let renamed file name = match List.assoc_opt package new_names with Some all -> Option.value ~default:name (List.assoc_opt (file, name) all) | None -> name in
      let starts = starts text in
      let found = Hashtbl.create 64 in
      let change pos old new_ =
        let from = offset text starts pos in
        let n = String.length old in
        (* The type of a + b below a type stands nowhere. *)
        if old = new_ then () else if from + n > String.length text || String.sub text from n <> old then problem "%s:%d:%d: %s does not stand there" own pos.line pos.col old
        else Hashtbl.replace found from { from; until = from + n; new_ }
      in
      let modules = List.concat_map (function Use { path = [ root; m ]; names = None; _ } -> [ (m, root) ] | _ -> []) definitions in
      let imports = List.concat_map (function Use { path = [ root; m ]; names = Some names; _ } -> List.map (fun (name, _) -> (name, (root, m))) names | _ -> []) definitions in
      let own_type name = List.exists (function (RecordType _ | CaseType _ | Alias _) as one -> defined name one | _ -> false) definitions in
      (* A type of another file, alone if nothing else has its name here. Else it stands in full: that is always the same type. *)
      let of_other file name =
        let new_ = renamed file name in
        if file <> own && (of_library new_ || own_type name && renamed own name = new_) then Printf.sprintf "self.%s.%s" file new_ else new_
      in
      (* A type or a case with its type in front, and what stands in front of that: cli.Exit, report.Shape.Dot, Shape.Dot, Shape. *)
      let upper ?(alone = true) pos name =
        match String.split_on_char '.' name with
        | m :: _ when List.mem m [ "self"; "std" ] -> ()
        | m :: typ :: _ when List.mem_assoc m modules ->
            let old = m ^ "." ^ typ in
            if List.assoc m modules = "std" then change pos m ("std." ^ m)
            else
              let file = home files m typ in
              if is_type files file typ then change pos old (of_other file typ) else problem "%s:%d:%d: %s is no type" own pos.line pos.col old
        | typ :: rest when is_upper_name typ -> (
            (* Dot alone is a case of whatever type is wanted. *)
            if rest <> [] || alone then
              match List.assoc_opt typ imports with
              | Some ("std", m) -> change pos typ (Printf.sprintf "std.%s.%s" m typ)
              | Some (_, m) -> change pos typ (of_other (home files m typ) typ)
              | None -> if own_type typ then change pos typ (renamed own typ))
        | _ -> ()
      in
      let value locals pos name =
        if not (Names.mem name locals) then
          match List.assoc_opt name imports with
          | Some ("std", m) -> Some (Printf.sprintf "std.%s.%s" m name)
          | Some (_, m) -> Some (Printf.sprintf "self.%s.%s" (home files m name) name)
          | None -> ignore pos; None
        else None
      in
      let rec typ (t : Syntax.typ) =
        match t.t with
        | TName (name, parts) -> upper t.tpos name; List.iter typ parts
        | TTuple parts | TKinds parts -> List.iter typ parts
        | TFun (params, result) -> List.iter typ params; typ result
        | TSized (one, _, _) -> typ one
      in
      let rec pattern (p : pattern) =
        match p.p with
        | PCase (name, parts) -> upper ~alone:false p.ppos name; List.iter pattern parts
        | PTuple parts | POr parts -> List.iter pattern parts
        | PRecord fields -> List.iter (fun (_, p) -> pattern p) fields
        | PArray (before, rest, after) -> List.iter pattern (before @ Option.to_list rest @ after)
        | _ -> ()
      in
      let with_names locals p = pattern p; List.fold_left (fun locals (name, _) -> Names.add name locals) locals (names_in p) in
      let rec expr locals (e : expr) =
        let go = expr locals in
        match e.e with
        | Name name when name <> "" && (is_upper_name name || String.contains name '.') -> upper ~alone:false e.pos name
        | Name name -> Option.iter (change e.pos name) (value locals e.pos name)
        | Member (one, _) -> typ one
        | Field ({ e = Name m; pos }, f) when List.mem_assoc m modules && not (Names.mem m locals) ->
            if List.assoc m modules = "std" then change pos m ("std." ^ m) else change pos m ("self." ^ home files m f)
        | Record (base, all) -> record locals base all
        | Named (name, base, all) -> upper e.pos name; record locals base all
        | Lambda (params, body) ->
            List.iter (fun (one : param) -> Option.iter typ one.ptype) params;
            expr (List.fold_left (fun locals (one : param) -> with_names locals one.name) locals params) body
        | Match (value, arms) ->
            go value;
            List.iter (fun (arm : arm) -> let locals = with_names locals arm.pattern in Option.iter (expr locals) arm.guard; expr locals arm.body) arms
        | Let (one, body) -> expr (binding locals one) body
        | For (p, items, body, _) -> go items; expr (with_names locals p) body
        | Is (value, p) -> go value; pattern p
        (* What a pattern behind `is` binds counts behind ∧ and then. *)
        | And (a, b) -> go a; expr (bound locals a) b
        | If (a, b, c) -> go a; expr (bound locals a) b; expr (bound_if_not locals a) c
        | Guard (a, b, c) -> go a; expr (bound_if_not locals a) b; expr (bound locals a) c
        | Or (a, b) -> go a; expr (bound_if_not locals a) b
        | _ -> List.iter go (inner e)
      and bound locals (e : expr) =
        match e.e with Is (_, p) -> List.fold_left (fun locals (name, _) -> Names.add name locals) locals (names_in p) | And (a, b) -> bound (bound locals a) b | Not a -> bound_if_not locals a | _ -> locals
      and bound_if_not locals (e : expr) = match e.e with Not a -> bound locals a | Or (a, b) -> bound_if_not (bound_if_not locals a) b | _ -> locals
      and record locals base all =
        (match base with Old one -> expr locals one | New | Defaults -> ());
        let field (name, (one : expr)) =
          match one.e with
          (* ⟨a, quoted⟩ is ⟨a, quoted: quoted⟩. *)
          | Name n when n = name -> (
              match value locals one.pos n with
              | None -> ()
              | Some full ->
                  let from = offset text starts one.pos in
                  let rec before i = if i >= 0 && (text.[i] = ' ' || text.[i] = '\n') then before (i - 1) else i in
                  let i = before (from - 1) in
                  change one.pos n (if i >= 0 && text.[i] = ':' then full else n ^ ": " ^ full))
          | _ -> expr locals one
        in
        List.iter field all
      and binding locals (one : binding) =
        Option.iter typ one.annotation;
        let inside = with_names locals one.target in
        expr (match one.value.e with Lambda _ -> inside | _ -> locals) one.value;
        inside
      in
      let params locals all =
        List.iter (fun (one : param) -> Option.iter typ one.ptype) all;
        List.fold_left (fun locals (one : param) -> with_names locals one.name) locals all
      in
      let condition locals (one : condition) = expr locals one.test in
      let rec statements locals = function
        | [] -> ()
        | Assert (e, _) :: rest -> expr locals e; statements (bound locals e) rest
        | Bind one :: rest -> statements (binding locals one) rest
        | Rounds (p, items, body, _) :: rest -> expr locals items; statements (with_names locals p) body; statements locals rest
      in
      let add = List.fold_left (fun locals name -> Names.add name locals) in
      let none = Names.empty in
      let type_name name pos skip =
        (* The place is that of the definition, or of `type` behind pub: the name stands on this line. *)
        ignore skip;
        let from = offset text starts pos in
        let new_ = renamed own name in
        if new_ <> name then
          match Str.search_forward (Str.regexp ("type +\\(" ^ name ^ "\\)")) text from with
          | _ -> let from = Str.group_beginning 1 in Hashtbl.replace found from { from; until = from + String.length name; new_ }
          | exception Not_found -> problem "%s: no type %s" own name
      in
      let definition = function
        | Function f ->
            let locals = params none f.params in
            typ f.result;
            List.iter (fun (_, t) -> typ t) f.where;
            List.iter (condition locals) f.promises.requires;
            List.iter (fun (c, bad) -> condition locals c; expr locals bad) f.promises.validates;
            let results = add locals (List.map (fun (name, _, _) -> name) f.promises.results) in
            List.iter (function Always c -> condition results c | Cases all -> List.iter (fun (p, c) -> condition (with_names results p) c) all) f.promises.ensures;
            Option.iter (condition locals) f.promises.shrinks;
            expr locals f.body
        | Constant c -> Option.iter typ c.annotation; expr none c.value
        | RecordType r ->
            type_name r.name r.pos ();
            List.iter (fun (_, t) -> typ t) r.fields;
            let locals = add none (List.map fst r.fields) in
            List.iter (condition locals) r.rules;
            List.iter (fun (_, value) -> expr locals value) r.defaults
        | CaseType c -> type_name c.name c.pos (); List.iter (fun (one : variants) -> List.iter typ one.parts) c.cases
        | Alias a -> type_name a.name a.pos (); typ a.target
        | RowTest t -> List.iter (fun (row : row) -> List.iter (expr none) row.arguments; expr none row.expected) t.rows
        | BlockTest t -> statements none t.body
        | Property p -> List.iter (fun (_, t) -> typ t) p.draws; statements (add none (List.map fst p.draws)) p.body
        | Use _ | File _ | Type_named _ | Offer _ -> ()
      in
      List.iter definition definitions;
      (* ---- the lines themselves ---- *)
      let n = String.length text in
      let line_end i = match String.index_from_opt text i '\n' with Some j -> j + 1 | None -> n in
      let use_lines (pos : pos) names =
        let from = starts.(pos.line - 1) in
        let rec closing i = if i >= n then n else if text.[i] = ')' then i else closing (i + 1) in
        let until = line_end (if names = None then from else closing (offset text starts pos)) in
        if String.contains (String.sub text from (until - from)) '#' then problem "%s:%d: a comment stands beside this use, and goes" own pos.line;
        { from; until; new_ = "" }
      in
      let offers (names : (string * pos) list) file =
        String.concat "" (List.map (fun (name, _) -> let file = home files file name in Printf.sprintf "pub %s\n" (if is_upper_name name then of_other file name else Printf.sprintf "self.%s.%s" file name)) names)
      in
      let uses =
        List.filter_map
          (function
            | Use { path = [ "self"; m ]; names = Some names; pub = true; pos } when own = "lib" -> Some { (use_lines pos (Some names)) with new_ = offers names m }
            | Use { names; pos; _ } -> Some (use_lines pos names)
            | _ -> None)
          definitions
      in
      (* Two blank lines around a block of them become one, and at the beginning none is left. *)
      let rec joined = function
        | a :: b :: rest when a.new_ = "" && b.new_ = "" && (a.until = b.from || String.trim (String.sub text a.until (b.from - a.until)) = "") -> joined ({ a with until = b.until } :: rest)
        | a :: rest -> a :: joined rest
        | [] -> []
      in
      let tidy one =
        if one.new_ <> "" then one
        else
          let is_blank_before = one.from = 0 || (one.from >= 2 && text.[one.from - 1] = '\n' && text.[one.from - 2] = '\n') in
          let rec blanks i = if i < n && text.[i] = '\n' then blanks (i + 1) else i in
          if is_blank_before then { one with until = blanks one.until } else one
      in
      let uses = List.map tidy (joined (List.sort compare uses)) in
      let inside one = List.exists (fun use -> use.from <= one.from && one.from < use.until) uses in
      let others = Hashtbl.fold (fun _ one all -> if inside one then all else one :: all) found [] in
      List.sort compare (uses @ others)

(* ---- packages ---- *)

let tes folder = List.filter (fun name -> Filename.check_suffix name ".tes") (List.sort compare (Array.to_list (Sys.readdir folder)))

let package_of folder =
  match Build.try_read (Filename.concat (Filename.dirname folder) Manifest.file) with
  | Ok text -> ( try (Manifest.read Manifest.file text).name with Mistake (_, why) -> problem "%s: %s" folder why; "")
  | Error _ -> ""

let package folder =
  let files = List.map (fun name -> (name, Build.read_file (Filename.concat folder name))) (tes folder) in
  let all = parsed files in
  let package = package_of folder in
  List.iter (fun (name, (text, found)) -> if found = None && Str.string_match (Str.regexp "\\(.*\n\\)*\\(pub \\)?use ") text 0 then problem "%s/%s.tes cannot be parsed, and keeps its use lines" folder name) all;
  let one (name, text) =
    let edits = edits ~package all (Filename.remove_extension name) in
    if edits <> [] then Build.write_file (Filename.concat folder name) (apply text edits)
  in
  List.iter one files

let one folder name =
  let files = List.map (fun name -> (name, Build.read_file (Filename.concat folder name))) (tes folder) in
  print_string (apply (List.assoc name files) (edits ~package:(package_of folder) (parsed files) (Filename.remove_extension name)))

(* ---- lists ---- *)

(* 3:14: at the beginning of a line, or a.tes:3:14: *)
let place = Str.regexp "^\\(\\([a-zA-Z0-9_]+\\)\\.tes:\\)?\\([0-9]+\\):\\([0-9]+\\)"

let list path =
  let text = Build.read_file path in
  let block text =
    let title, rest = match String.index_opt text '\n' with Some i -> (String.sub text 0 (i + 1), String.sub text (i + 1) (String.length text - i - 1)) | None -> (text, "") in
    let lines = String.split_on_char '\n' rest in
    let is_said line = String.starts_with ~prefix:"-- " line in
    let rec code = function line :: rest when not (is_said line) -> let a, b = code rest in (line :: a, b) | rest -> ([], rest) in
    let program, said = code lines in
    let program = String.concat "\n" program ^ "\n" in
    let files = Pieces.split program in
    let all = parsed files in
    let edits = List.map (fun (name, _) -> let name = Filename.remove_extension name in (name, edits ~package:"" all name)) files in
    if List.for_all (fun (_, one) -> one = []) edits then text
    else
      let new_files = List.map (fun (name, text) -> (name, apply text (List.assoc (Filename.remove_extension name) edits))) files in
      let new_program = String.concat "" (List.mapi (fun i (name, text) -> (if i = 0 then "" else "=== " ^ name ^ "\n") ^ text) new_files) in
      let new_line line =
        if not (is_said line) then line
        else
          let rest = String.sub line 3 (String.length line - 3) in
          if Str.string_match place rest 0 then (
            let until = Str.match_end () in
            let file = try Str.matched_group 2 rest with Not_found -> "main" in
            let line = int_of_string (Str.matched_group 3 rest) and col = int_of_string (Str.matched_group 4 rest) in
            match (List.assoc_opt file edits, List.assoc_opt (file ^ ".tes") files) with
            | Some edits, Some text ->
                let line, col = moved_place text edits line col in
                Printf.sprintf "-- %s%d:%d%s" (if file = "main" then "" else file ^ ".tes:") line col (String.sub rest until (String.length rest - until))
            | _ -> "-- " ^ rest)
          else
            (* stopped: line 6: division by zero *)
            let main = List.assoc "main" edits and text = List.assoc "main.tes" files in
            Str.global_substitute (Str.regexp "\\bline \\([0-9]+\\)") (fun said -> Printf.sprintf "line %d" (fst (moved_place text main (int_of_string (Str.matched_group 1 said)) 1))) line
      in
      title ^ new_program ^ String.concat "\n" (List.map new_line said)
  in
  (* A block begins with ==, and not with ===. *)
  let blocks = Str.full_split (Str.regexp "^== ") text in
  let rec go = function
    | Str.Delim d :: Str.Text t :: rest -> d ^ block t ^ go rest
    | (Str.Text t | Str.Delim t) :: rest -> t ^ go rest
    | [] -> ""
  in
  let new_ = go blocks in
  if new_ <> text then Build.write_file path new_

let () =
  (match Array.to_list Sys.argv with
  | _ :: "packages" :: folders -> List.iter package folders
  | _ :: "lists" :: files -> List.iter list files
  | [ _; "one"; folder; name ] -> one folder name
  | _ -> prerr_endline "moved packages FOLDER... | lists FILE... | one FOLDER FILE"; exit 2);
  if !problems > 0 then exit 1
