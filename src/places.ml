(* After a change: the places that still compile, but may have to change too. notes/places.md says why just these.

   The program as it is now is compared with the last commit. Of that only the declarations are read, not checked, so it does not matter
   whether it compiled. What is said are facts about the new case or field, no guesses about what somebody wanted. *)

open Types
open Typed
module S = Syntax

(* ---- the last commit ---- *)

let git ?input folder words =
  let folder = if folder = "" then "." else folder in
  try Build.execute ?input "git" ([ "--no-optional-locks"; "-c"; "core.fsmonitor=false"; "-C"; folder ] @ words) with Unix.Unix_error _ -> { Eval.out = ""; err = ""; code = 1 }

(* These files as they are in the commit. Those that it does not have are left out. *)
let texts_at ~since folder names =
  let found = (git ~input:(String.concat "" (List.map (fun name -> since ^ ":./" ^ name ^ "\n") names)) folder [ "cat-file"; "--batch" ]).out in
  (* A line with the size in front of each text, or one that ends with "missing" for a new file. *)
  let rec read i = function
    | [] -> []
    | name :: rest -> (
        match String.index_from_opt found i '\n' with
        | None -> []
        | Some till -> (
            match String.split_on_char ' ' (String.sub found i (till - i)) with
            | [ _; "blob"; size ] ->
                let size = int_of_string size in
                (name, String.sub found (till + 1) size) :: read (till + size + 2) rest
            | _ -> read (till + 1) rest))
  in
  read 0 names

(* The names of all files that a commit has in this folder. *)
let files_at ~since folder = List.map Filename.basename (List.filter (( <> ) "") (String.split_on_char '\000' (git folder [ "ls-tree"; "--name-only"; "-z"; since; "./" ]).out))

(* The files in this folder that are not as in the last commit, with their texts from there. Nothing without git or without a commit. *)
let old_texts ~since folder =
  let changed = git folder [ "diff"; "--no-ext-diff"; "--no-renames"; "--relative"; "--name-only"; "-z"; since; "--"; "*.tes" ] in
  (* Without this a commit that does not exist would look as if nothing had to be done. *)
  if changed.code <> 0 && since <> "HEAD" then raise (Build.Failed (Printf.sprintf "git cannot compare with %s: %s" since (List.hd (String.split_on_char '\n' changed.err))));
  let fine name = name <> "" && not (String.exists (fun c -> c = '/' || c = '\n') name) in
  let names = if changed.code = 0 then List.filter fine (String.split_on_char '\000' changed.out) else [] in
  if names = [] then [] else texts_at ~since folder names

(* ---- what is new ---- *)

type news =
  (* `old`: the numbers of the cases or fields that were there before *)
  | New_case of { key : string; tag : int; name : string; old : int list }
  | New_field of { key : string; index : int; name : string; old : int list }
  | New_code of { id : string; name : string; requires : string list (* that it did not ask for before *) }

(* A line that begins in the first column with a letter begins a definition; what stands there otherwise, such as a bracket, does not. *)
let blocks text =
  let add blocks line =
    let begins = line <> "" && (Lexer.is_lower line.[0] || Lexer.is_upper line.[0] || line.[0] = '#') in
    match blocks with block :: rest when not begins -> (line :: block) :: rest | _ -> [ line ] :: blocks
  in
  List.rev_map (fun block -> String.concat "\n" (List.rev block)) (List.fold_left add [] (String.split_on_char '\n' text))

(* Both texts without what stands in both: reading 400 large files twice because of a comment in each would take three seconds. All types
   stay. *)
let differing old now =
  let known text = let all = Hashtbl.create 64 in List.iter (fun block -> Hashtbl.replace all block ()) text; all in
  let stays block = List.exists (fun prefix -> String.starts_with ~prefix block) [ "type "; "pub type "; "pub opaque type " ] in
  let old = blocks old and now = blocks now in
  let left some others = String.concat "\n" (List.filter (fun block -> stays block || (block.[0] <> '#' && not (Hashtbl.mem others block))) (List.filter (( <> ) "") some)) ^ "\n" in
  (left old (known now), left now (known old))

let definitions file text = try Some (Parser.program file text) with S.Mistake _ -> None

(* The same tokens, wherever they stand. *)
let rec same_code a b = List.equal same_token a b

and same_token (a : Lexer.lexeme) (b : Lexer.lexeme) =
  match (a.token, b.token) with
  | FORMAT a, FORMAT b -> List.equal (fun a b -> match (a, b) with Lexer.PCode a, Lexer.PCode b -> same_code (Array.to_list a) (Array.to_list b) | a, b -> a = b) a b
  | a, b -> a = b

(* The tokens of each function, so without comments and layout, and what others see of it. *)
let functions_of text definitions =
  let rec typ (t : S.typ) =
    let some all = "(" ^ String.concat ", " (List.map typ all) ^ ")" in
    match t.t with
    | TName (name, parts) -> name ^ some parts
    | TTuple parts -> "tuple" ^ some parts
    | TKinds parts -> "kinds" ^ some parts
    | TFun (params, result) -> some params ^ "→" ^ typ result
    | TSized (one, _, words) -> typ one ^ "[" ^ words ^ "]"
  in
  let place = function
    | S.Function { pos; _ } | Constant { pos; _ } | RecordType { pos; _ } | CaseType { pos; _ } | File { pos; _ } | Package { pos; _ } | Type_named { pos; _ } | Offer { pos; _ } | Alias { pos; _ } | RowTest { pos; _ } | BlockTest { pos; _ } | Property { pos; _ } -> pos.line
  in
  (* From the line of a definition to that of the next one. *)
  let starts = List.filter_map (function S.File _ | Package _ | Type_named _ -> None | one -> Some (place one)) definitions in
  let code = Hashtbl.create 64 in
  let add (at, rest) (l : Lexer.lexeme) =
    let at, rest = match rest with next :: rest when next <= l.at.line -> (next, rest) | _ -> (at, rest) in
    Hashtbl.add code at l;
    (at, rest)
  in
  ignore (Array.fold_left add (0, starts) (Lexer.read "" text));
  List.filter_map
    (function
      | S.Function { name; params; result; promises; pos; _ } ->
          let signature = String.concat ", " (List.map (fun (p : S.param) -> Option.fold ~none:"" ~some:typ p.ptype) params) ^ " → " ^ typ result in
          Some (name, (signature, List.map (fun (c : S.condition) -> c.words) promises.requires @ List.map (fun (c : S.condition) -> "0 ≤ " ^ c.words) (Option.to_list promises.shrinks), Hashtbl.find_all code pos.line))
      | _ -> None)
    definitions

(* `file`: moves for moves.tes, "" for the file that the compiler was given. *)
let key_of file name = if file = "" then name else file ^ "/" ^ name

(* The id of a function, or of Money.cents. A type with the name of one in the library has a ' behind it. *)
let function_of program file name =
  let id = key_of file name in
  let marked = match S.split_name name with "", _ -> id | owner, own -> below_id (key_of file owner ^ "'") own in
  List.find_opt (Hashtbl.mem program.functions) [ marked; id ]

(* State.parse of a type whose cases have words, and defaults: nobody has written these as functions. *)
let is_made program id =
  match String.rindex_opt id '.' with
  | Some i -> String.contains id '=' || (String.ends_with ~suffix:".parse" id && Types.words program.types (String.sub id 0 i) <> [])
  | None -> false

(* `old`, `now`: for each changed file its name and its text. *)
let news program ~old ~now =
  let both = List.filter_map (fun (file, text) -> Option.map (fun text' -> let a, b = differing text text' in ((file, a), (file, b))) (List.assoc_opt file now)) old in
  let old = List.map (fun (file, text) -> match List.find_opt (fun ((other, _), _) -> other = file) both with Some (one, _) -> one | None -> (file, text)) old in
  let now = List.map snd both in
  let read all = List.filter_map (fun (file, text) -> Option.map (fun d -> (file, text, d)) (definitions file text)) all in
  let old = read old and now = read now in
  let types =
    let one file = function
      | S.CaseType { name; cases; _ } -> Some (file, name, List.map (fun (c : S.variants) -> c.case) cases)
      | RecordType { name; fields; _ } -> Some (file, name, List.map fst fields)
      | _ -> None
    in
    List.concat_map (fun (file, _, all) -> List.filter_map (one file) all) old
  in
  let names key =
    match Hashtbl.find_opt program.types key with
    | Some { shape = Cases cases; _ } -> List.map (fun (name, _) -> snd (S.split_name name)) cases
    | Some { shape = Record fields; _ } -> List.map fst fields
    | _ -> []
  in
  let of_program = List.filter (fun key -> names key <> [] && not (is_kinds key)) (List.of_seq (Hashtbl.to_seq_keys program.types)) in
  (* A type with the name of one in the library has a ' behind it. *)
  let there file name = List.find_opt (fun key -> List.mem key of_program) [ key_of file name ^ "'"; key_of file name ] in
  let is_old key = List.exists (fun (file, name, _) -> there file name = Some key) types in
  let half some all = 2 * List.length (List.filter (fun one -> List.mem one all) some) >= List.length some in
  let today (file, name, parts) =
    match there file name with
    | Some key -> Some key
    | None -> (
        let free = List.filter (fun key -> not (is_old key)) of_program in
        match List.filter (fun key -> plain key = name && half parts (names key)) free with
        | [ moved ] -> Some moved
        | _ -> ( match List.filter (fun key -> fst (split_file key) = file && half parts (names key)) free with [ renamed ] -> Some renamed | _ -> None))
  in
  let of_type ((_, _, before) as old) =
    match today old with
    | None -> []
    | Some key ->
        let after = names key in
        let more = List.filter (fun name -> not (List.mem name before)) after and gone = List.filter (fun name -> not (List.mem name after)) before in
        (* As many are gone as came: they have other names now. *)
        if List.length more <= List.length gone then []
        else
          let old = List.filter (fun i -> not (List.mem (List.nth after i) more)) (List.init (List.length after) Fun.id) in
          let one name =
            let i = Option.get (List.find_index (( = ) name) after) in
            match (Hashtbl.find program.types key).shape with Cases _ -> New_case { key; tag = i; name; old } | _ -> New_field { key; index = i; name; old }
          in
          List.map one more
  in
  let of_function file before (name, (signature, requires, code)) =
    match Hashtbl.find_opt before name with
    | Some (signature', requires', code') when signature = signature' && not (same_code code code') ->
        Option.map (fun id -> New_code { id; name; requires = List.filter (fun c -> not (List.mem c requires')) requires }) (function_of program file name)
    | _ -> None
  in
  let of_file (file, text, d) =
    match List.find_opt (fun (other, _, _) -> other = file) old with
    | Some (_, text', d') -> List.filter_map (of_function file (Hashtbl.of_seq (List.to_seq (functions_of text' d')))) (functions_of text d)
    | None -> []
  in
  List.concat_map of_type types @ List.concat_map of_file now

(* ---- what a piece of code names ---- *)

(* A function or a constant of the program. *)
type part = { id : string; own : string; at : S.pos; code : expr list }

let rec all_of e = e :: List.concat_map all_of (children e)

let patterns_of e =
  match e.e with
  | Match (_, arms) -> List.map (fun (arm : arm) -> arm.pattern) arms
  | Is (_, p) | Let (p, _, _) -> [ p ]
  | Lambda (params, _) -> List.map fst params
  | _ -> []

let rec parts_of pattern =
  pattern :: (match pattern.p with PCase (_, all) | PProduct all | POr all -> List.concat_map parts_of all | PArray (a, rest, b) -> List.concat_map parts_of (a @ Option.to_list rest @ b) | _ -> [])

let is_type key ty = match look ty with Con (name, _) -> name = key | _ -> false
let texts e = match e.e with Text t -> [ t ] | Join all -> [ String.concat " " (List.filter_map (fun e -> match e.e with Text t -> Some t | _ -> None) all) ] | _ -> []

(* The words of a text: in-progress is one. *)
let words text = List.concat_map (String.split_on_char '\000') [ String.map (fun c -> if Lexer.is_name c || c = '-' || Char.code c > 127 then c else '\000') text ]

(* The cases of this type that stand in expressions. *)
let cases_in key e = List.filter_map (fun e -> match e.e with Case (tag, _) when is_type key e.ty -> Some tag | _ -> None) (all_of e)
let cases_in_pattern key p = List.filter_map (fun p -> match p.p with PCase (tag, _) when is_type key p.pty -> Some tag | _ -> None) (parts_of p)

type field_use = Set of int | Read of int | Default of int

(* A copy ⟨..old, n: 1⟩ is a Product whose other parts are read from the old one: that says nothing about these fields. *)
let fields_of key e =
  match e.e with
  | Product all when is_type key e.ty ->
      List.concat
        (List.mapi
           (fun i one ->
             let default id = String.starts_with ~prefix:(key ^ ".") id in
             match one.e with
             | Constant id | Call ({ e = Global (id, _); _ }, []) when default id -> [ Default i ]
             | Part ({ ty; _ }, k) when k = i && is_type key ty -> []
             | _ -> [ Set i ])
           all)
  | _ -> []

let rec uses_of key e =
  let mine = fields_of key e in
  let below =
    match (e.e, mine) with
    | Product all, _ when is_type key e.ty -> List.filter (fun one -> match one.e with Part ({ ty; _ }, _) when is_type key ty -> false | _ -> true) all
    | _ -> children e
  in
  let read = match e.e with Part (value, i) when is_type key value.ty -> [ Read i ] | _ -> [] in
  let in_patterns =
    List.concat_map
      (fun p -> match p.p with PProduct all when is_type key p.pty -> List.mapi (fun i _ -> Read i) all | _ -> [])
      (List.concat_map parts_of (patterns_of e))
  in
  List.map (fun use -> (use, e.pos)) (mine @ read @ in_patterns) @ List.concat_map (uses_of key) below

(* ---- the places ---- *)

(* `like`: how many old cases go the same way there. *)
type place = { part : part; pos : S.pos; says : string; like : int }

(* Where a value of this type stands in a pattern: the parts on the way, and what is asked there. *)
let rec asked key way pattern =
  let below step all = List.concat (List.mapi (fun i p -> asked key ((step, i) :: way) p) all) in
  match pattern.p with
  | PAny -> [ (List.rev way, `Rest "_") ]
  | PName own -> [ (List.rev way, `Rest (List.hd (String.split_on_char '.' own))) ]
  | PCase (tag, all) -> (if is_type key pattern.pty then [ (List.rev way, `Case tag) ] else []) @ below tag all
  | PProduct all -> below 0 all
  | POr all -> List.concat_map (asked key way) all
  | PArray (a, rest, b) -> below 0 a @ below 1 (Option.to_list rest) @ below 2 b
  | PInt _ | PText _ | PRange _ -> []

let rec is_prefix short long = match (short, long) with [], _ -> true | a :: short, b :: long -> a = b && is_prefix short long | _ -> false

let silent_places types part key tag ~old names =
  let place pos says like = [ { part; pos; says; like } ] in
  let without named = List.length (List.filter (fun one -> not (List.mem one named)) old) in
  let show ?(write = Fun.id) named = String.concat ", " (List.map (fun one -> write (List.nth names one)) (List.sort_uniq compare named)) in
  (* As it stands there: State.Open in a comparison, but Open in a pattern. *)
  let made = show ~write:(made_text types key) in
  let one (e : expr) =
    match e.e with
    | Match (_, arms) ->
        let all = List.map (fun (arm : arm) -> (arm, asked key [] arm.pattern)) arms in
        let ways = List.sort_uniq compare (List.concat_map (fun (_, found) -> List.filter_map (function way, `Case _ -> Some way | _ -> None) found) all) in
        let of_way way =
          let named = List.concat_map (fun (_, found) -> List.filter_map (function other, `Case tag when other = way -> Some tag | _ -> None) found) all in
          let rest ((arm : arm), found) = List.find_map (function other, `Rest name when is_prefix other way -> Some (arm, name) | _ -> None) found in
          if List.mem tag named then []
          else
            let taking = List.filter_map rest all in
            let sure = List.filter (fun ((arm : arm), _) -> arm.guard = None) taking in
            match sure @ taking with (arm, name) :: _ -> place arm.at (Printf.sprintf "`%s` takes it" name) (without named) | [] -> []
        in
        List.concat_map of_way ways
    | Is (_, pattern) -> (
        match cases_in_pattern key pattern with
        | [] -> []
        | named when List.mem tag named -> []
        | named -> place e.pos (Printf.sprintf "`is %s` is false for it" (show named)) (without named))
    | Compare (op, a, b) -> (
        let sides = (cases_in key a, cases_in key b) in
        let sign = function S.Eq -> "=" | Ne -> "≠" | Lt -> "<" | Le -> "≤" | Gt -> ">" | Ge -> "≥" in
        let turned = function S.Lt -> S.Gt | Le -> Ge | Gt -> Lt | Ge -> Le | same -> same in
        let literal e = match e.e with Case _ -> true | _ -> false in
        let against op named =
          let answer one = match op with S.Eq -> false | Ne -> true | Lt -> one < List.hd named | Le -> one <= List.hd named | Gt -> one > List.hd named | Ge -> one >= List.hd named in
          let like = match op with Eq | Ne -> without named | _ -> List.length (List.filter (fun one -> answer one = answer tag) old) in
          if List.mem tag named then [] else place e.pos (Printf.sprintf "`%s %s` is %b for it" (sign op) (made named) (answer tag)) like
        in
        match sides with
        | [], (_ :: _ as named) when literal b -> against op named
        | (_ :: _ as named), [] when literal a -> against (turned op) named
        | _ -> [])
    | Call ({ e = Global (id, _); _ }, [ { e = Array _; _ } as list; _ ]) when String.ends_with ~suffix:".contains" id -> (
        match cases_in key list with
        | [] -> []
        | named when List.mem tag named -> []
        | named -> place e.pos (Printf.sprintf "`∈ [%s]` is false for it" (made named)) (without named))
    | _ -> []
  in
  List.concat_map one (List.concat_map all_of part.code)

(* The cases that some code makes, and not only compares with. *)
let rec made_in key e =
  let literal e = match e.e with Case _ -> true | _ -> false in
  let below =
    match e.e with
    | Compare (_, a, b) -> List.filter (fun side -> not (literal side)) [ a; b ]
    | Call ({ e = Global (id, _); _ }, [ { e = Array _; _ }; item ]) when String.ends_with ~suffix:".contains" id -> [ item ]
    | _ -> children e
  in
  (match e.e with Case (tag, _) when is_type key e.ty -> [ tag ] | _ -> []) @ List.concat_map (made_in key) below

(* More than half of the others, and at least two. *)
let most named others = named >= 2 && 2 * named > others

(* It names the others and not the new one: in what it makes, or in a text. *)
let forgetting_cases program part key tag ~old names =
  let others = List.length old in
  let says n where = if n = others then Printf.sprintf "%s %s others, but not it" where (if n = 2 then "both" else Printf.sprintf "all %d" n) else Printf.sprintf "%s %d of the %d others, but not it" where n others in
  let made = List.filter (fun one -> one = tag || List.mem one old) (List.sort_uniq compare (List.concat_map (made_in key) part.code)) in
  let shown one = [ List.nth names one; word_of program.types key one (List.nth names one) ] in
  let of_text (e : expr) =
    let named text = List.filter (fun one -> List.exists (fun name -> List.mem name (words text)) (shown one)) (tag :: old) in
    let one text = let found = named text in if (not (List.mem tag found)) && most (List.length found) others then Some { part; pos = e.pos; says = says (List.length found) "the text names"; like = 0 } else None in
    List.filter_map one (texts e)
  in
  (if (not (List.mem tag made)) && most (List.length made) others then [ { part; pos = part.at; says = says (List.length made) "names"; like = 0 } ] else [])
  @ List.concat_map of_text (List.concat_map all_of part.code)

let forgetting_fields part key index ~old =
  let uses = List.concat_map (uses_of key) part.code in
  let others = List.length old in
  let named = List.filter (fun i -> i = index || List.mem i old) @@ List.sort_uniq compare (List.filter_map (function (Set i | Read i), _ -> Some i | Default _, _ -> None) uses) in
  let n = List.length named in
  let forgets = (not (List.mem index named)) && most n others in
  let defaults = List.filter_map (function Default i, pos when i = index -> Some pos | _ -> None) uses in
  let kinds = List.filter (fun i -> List.exists (function Set k, _ -> k = i | _ -> false) uses) named in
  let what = if kinds = [] then "reads" else if List.length kinds = n then "sets" else "uses" in
  (if forgets then [ { part; pos = part.at; says = (if n = others then Printf.sprintf "%s %s other fields, but not it" what (if n = 2 then "both" else Printf.sprintf "all %d" n) else Printf.sprintf "%s %d of the %d other fields, but not it" what n others); like = 0 } ] else [])
  @ if forgets then [] else List.map (fun pos -> { part; pos; says = "`..` gives it the default"; like = 1 }) defaults

(* ---- which tests reach what ---- *)

(* The functions and constants that stand in some code by their names. *)
let named (e : expr) = match e.e with Global (id, _) | Constant id -> [ id ] | _ -> []
let mentions code = List.concat_map named (List.concat_map all_of code)

let code_of_test = function
  | Row { actual; expected; _ } -> [ actual; expected ]
  | Block { body; _ } | Property { body; _ } -> List.map (function Assert (e, _) | Bind (_, e) -> e) body

(* What stands below a type and nobody calls by a name: + 0 < or the look in a text. *)
let is_unnamed id = match String.rindex_opt id '.' with Some i -> S.is_unnamed (String.sub id (i + 1) (String.length id - i - 1)) | None -> false
(* What is called wherever JSON is made or read. *)
let is_asked_by_json id = String.ends_with ~suffix:"Json" id || is_rule id
(* The same for a table with commas. *)
let is_asked_by_csv id = String.ends_with ~suffix:".parse" id
(* `json`: also that. *)
let has_unnamed ?(json = false) program =
  Seq.exists (fun (id, (f : func)) -> f.at.file <> "library" && (is_unnamed id || (json && (is_asked_by_json id || is_asked_by_csv id)))) (Hashtbl.to_seq program.functions)

(* The functions that this expression itself takes by a type and not by a name, with what their type parameters stand for. *)
let by_type program ty_of (e : expr) =
  let own name ty = Option.to_list (own_function program ty name) in
  match e.e with
  | Int n when n = 0L || n = 1L -> own (Int64.to_string n) (ty_of e)
  | Arithmetic (op, _, _) -> own (S.operator op) (ty_of e)
  | Negative a -> ( match own S.own_negative (ty_of a) with [] -> own "0" (ty_of a) @ own "-" (ty_of a) | found -> found)
  | Compare ((Lt | Le | Gt | Ge), a, _) -> orders program (ty_of a)
  | Show a -> below_parts program (fun ty -> if hides_text program (Some (file_of program e.pos)) ty then Some None else Option.map Option.some (own_text program ty)) (ty_of a)
  | _ -> []

(* All functions and constants that some code gets to. A function with type parameters is looked at for each set of types, since they choose
   the operators in it: sum, for an Array Money, gets to Money.+. `through`: whether to go on in this function, with these types. `json`: also to the toJson and fromJson of the types
   inside of others, and to their rules. That takes more time, so without it this is only done if JSON is made or read there, and a function for it was not found, or maybe not for all types. `unnamed`: has_unnamed, unless it is known already, since it goes through the whole program. *)
let rec reached ?unnamed ?(through = fun _ _ -> true) ?(json = false) program code =
  let found = Hashtbl.create 256 and seen = Hashtbl.create 256 and deep = Hashtbl.create 8 in
  let unnamed = match unnamed with Some known -> known | None -> has_unnamed ~json program in
  let rec go vars code =
    let ty_of (e : expr) = substitute vars e.ty in
    let one (e : expr) =
      (match e.e with
      | Global (id, types) -> visit id (if unnamed then List.map (substitute vars) types else [])
      | Constant id -> visit id []
      (* Its rule is asked there, or was proven with what it calls. *)
      | Product _ -> ( match look (ty_of e) with Con (key, types) when is_ruled program.types key -> visit (rule_id key) types | _ -> ())
      | _ -> ());
      if unnamed then List.iter (fun (id, types) -> visit id types) (by_type program ty_of e)
    in
    List.iter one (List.concat_map all_of code)
  and visit id types =
    let key = (id, List.map (show ~exact:true) types) in
    if not (Hashtbl.mem seen key || grows program.types deep id types) then (
      Hashtbl.replace seen key ();
      Hashtbl.replace found id ();
      if through id types then
        match (Hashtbl.find_opt program.functions id, types) with
        | Some { body = None; _ }, [ ty ] when id = "Array.sum" -> List.iter (fun name -> Option.iter (fun (id, types) -> visit id types) (own_function program ty name)) [ "+"; "0" ]
        | Some { body = None; _ }, [ _ ] when id = "Array.product" -> visit "Array.productOf" types
        | Some { body = None; _ }, [ ty ] when id = ".compare" -> List.iter (fun (id, types) -> visit id types) (orders program ty)
        | Some { body = None; _ }, [ ty ] when json && id = "Json.write" -> of_json "toJson" ty
        | Some { body = None; _ }, [ ty ] when json && id = "Json.read" -> of_json "fromJson" ty
        | Some { body = None; _ }, [ ty ] when json && id = "csv.readRow" ->
            let rule ty = match look ty with Con (key, types) when is_ruled program.types key -> visit (rule_id key) types | _ -> () in
            rule ty;
            List.iter (fun ty -> Option.iter (fun (id, types) -> visit id types) (own_function program ty "parse")) (Csv.cells program ty)
        | Some { body = None; _ }, [ ty ] when id = "csv.cellsOf" -> List.iter (fun ty -> Option.iter (fun (id, types) -> visit id types) (own_text program ty)) (Csv.cells program ty)
        | Some f, _ -> go (if types = [] then [] else List.combine f.types types) (conditions f @ Option.to_list (the_body f))
        | None, _ -> go [] (Option.to_list (Hashtbl.find_opt program.constants id)))
  (* What is read asks the rule of its type, too, unless the type has a fromJson of its own. *)
  and of_json name ty =
    let find ty =
      let own = own_function program ty name in
      (match look ty with Con (key, types) when own = None && name = "fromJson" && is_ruled program.types key -> visit (rule_id key) types | _ -> ());
      Option.map Option.some own
    in
    List.iter (fun (id, types) -> visit id types) (below_parts program find ty)
  in
  go [] code;
  let is_missing (id, (f : func)) = f.at.file <> "library" && (is_asked_by_json id || is_asked_by_csv id) && (f.types <> [] || not (Hashtbl.mem found id)) in
  if (not json) && (Hashtbl.mem found "Json.write" || Hashtbl.mem found "Json.read" || Hashtbl.mem found "csv.readRow") && Seq.exists is_missing (Hashtbl.to_seq program.functions) then reached ~through ~json:true program code
  else found

(* What some code calls, by a name or not: + and the look in a text too, and what the library calls for it, such as the toJson of a type. *)
let calls program =
  if not (has_unnamed ~json:true program) then mentions
  else
    let is_library id = match Hashtbl.find_opt program.functions id with Some (f : func) -> f.at.file = "library" | None -> false in
    fun code -> List.of_seq (Hashtbl.to_seq_keys (reached ~unnamed:true ~json:true ~through:(fun id _ -> is_library id) program code))

let reached_from program id = reached program [ { e = Global (id, []); ty = unit; pos = { S.file = ""; line = 0; col = 0 } } ]

(* Through what does this function come back to itself, other than by its name in its body? `looked` gets the name of each function and constant into which this looks. *)
let way_back ~looked program id =
  let start (e : expr) =
    match e.e with
    | Global (other, _) when own_of_smaller other = id -> []
    | Global _ | Constant _ -> [ e ]
    | Product _ -> ( match look e.ty with Con (key, types) when is_ruled program.types key -> [ { e with e = Global (rule_id key, types) } ] | _ -> [])
    | _ -> List.map (fun (id, types) -> { e with e = Global (id, types) }) (by_type program (fun (e : expr) -> e.ty) e)
  in
  let f = Hashtbl.find program.functions id in
  let all = List.concat_map start (List.concat_map all_of (conditions f @ Option.to_list (the_body f))) in
  let comes_back code = Hashtbl.mem (reached ~unnamed:true ~through:(fun other _ -> looked other; true) ~json:true program code) id in
  if comes_back all then List.find_map (fun e -> if comes_back [ e ] then List.nth_opt (named e) 0 else None) all else None

(* What an expression uses: what it names, and the operators that it chooses by handing types to a function: sort(prices) uses Money.< *)
let uses_directly program (e : expr) =
  let by_types =
    match e.e with
    | Global (_, types) when types <> [] ->
        let found = reached program ~through:(fun id types -> types <> [] && not (is_unnamed id)) [ e ] in
        List.filter is_unnamed (List.of_seq (Hashtbl.to_seq_keys found))
    | _ -> List.map fst (by_type program (fun (e : expr) -> e.ty) e)
  in
  named e @ by_types

(* What a test itself says, and the constants that it takes. *)
let own_code program test =
  let seen = Hashtbl.create 8 in
  let rec go code =
    code
    @ List.concat_map
        (fun id ->
          match Hashtbl.find_opt program.constants id with
          | Some value when not (Hashtbl.mem seen id) -> Hashtbl.replace seen id (); go [ value ]
          | _ -> [])
        (mentions code)
  in
  go (code_of_test test)

(* ---- the list ---- *)

(* `subject`, `about`: Archived, is new in State. … *)
type found = { subject : string; about : string; places : place list; hidden : int (* places where many old cases go the same way *) }

let few = 3

(* `passed`: for each test of the program, whether it passed. Without it nobody knows, and nothing is left out because of tests. *)
let rec find ?passed ?part program ~old ~now =
  (* Of a program that lacks files: these first, and the others only if one of them can hold something to say. *)
  let is_gone =
    match Option.iter (fun (part : Reach.part) -> List.iter (fun (name, _) -> part.load name) now) part with () -> false | exception Kept.Lost -> true
  in
  let says_nothing = function New_code { requires = []; _ } -> passed <> None | _ -> false in
  match (if is_gone then [] else news program ~old ~now), part with
  | [], _ when not is_gone -> []
  | news, Some _ when (not is_gone) && List.for_all says_nothing news -> []
  | _, Some part ->
      let program, passed = part.everything (Option.get passed) in
      find ~passed program ~old ~now
  | news, None ->
      let own id = snd (split_file (without_mark id)) in
      let of_library (pos : S.pos) = pos.file = "library" in
      let functions =
        Seq.filter_map (fun (f : func) -> if of_library f.at || is_made program f.id || is_smaller f.id then None else Some { id = f.id; own = own f.id; at = f.at; code = conditions f @ cases_of f @ Option.to_list (the_body f) }) (Hashtbl.to_seq_values program.functions)
      in
      let constants =
        Seq.filter_map (fun (id, (value : expr)) -> if of_library value.pos || is_default (own id) then None else Some { id; own = own id; at = value.pos; code = [ value ] }) (Hashtbl.to_seq program.constants)
      in
      let order (a : part) (b : part) = compare (a.at.file, a.at.line, a.at.col) (b.at.file, b.at.line, b.at.col) in
      let parts = List.sort order (List.of_seq (Seq.append functions constants)) in
      let tests = List.filter_map (fun (test, passed) -> if passed then Some test else None) (List.combine program.tests (Option.value passed ~default:(List.map (fun _ -> false) program.tests))) in
      (* A test that says the new name itself and reaches a place: somebody has thought of it there. *)
      let thought_of says_it = reached program (List.concat_map (fun test -> if List.exists says_it (own_code program test) then code_of_test test else []) tests) in
      let list subject about names_it places =
        let known = lazy (thought_of names_it) in
        let open_ = List.filter (fun place -> not (Hashtbl.mem (Lazy.force known) place.part.id)) places in
        let shown, hidden = List.partition (fun place -> place.like <= few) open_ in
        { subject; about; places = List.stable_sort (fun a b -> compare a.like b.like) shown; hidden = List.length hidden }
      in
      let tested = lazy (reached program (List.concat_map code_of_test tests)) in
      let unnamed = has_unnamed program in
      let uses (e : expr) = if unnamed then uses_directly program e else named e in
      let changed = List.filter_map (function New_code { id; _ } -> Some id | _ -> None) news in
      (* Whether code names what is new. *)
      let names_case key tag e = List.mem tag (cases_in key e) || List.exists (fun p -> List.mem tag (cases_in_pattern key p)) (List.concat_map patterns_of (all_of e)) in
      let names_field key index e = List.exists (function (Set i | Read i), _ -> i = index | _ -> false) (uses_of key e) in
      (* A function that got an arm for a new case has other code, but for its old callers nothing is different. *)
      let follows id =
        let code = List.concat_map (fun part -> if part.id = id then part.code else []) parts in
        List.exists (function New_case { key; tag; _ } -> List.exists (names_case key tag) code | New_field { key; index; _ } -> List.exists (names_field key index) code | New_code _ -> false) news
      in
      let names_of key = match (Hashtbl.find program.types key).shape with Cases cases -> List.map (fun (name, _) -> snd (S.split_name name)) cases | Record fields -> List.map fst fields | Basic -> [] in
      let one = function
        | New_case { key; tag; name; old } ->
            let names = names_of key in
            let places part = match forgetting_cases program part key tag ~old names with [] -> silent_places program.types part key tag ~old names | some -> some @ List.filter (fun p -> p.like <= few) (silent_places program.types part key tag ~old names) in
            list name (Printf.sprintf "new in %s. These places compile, but do not name it:" (plain key)) (names_case key tag) (List.concat_map places parts)
        | New_field { key; index; name; old } ->
            list ("The field " ^ name) (Printf.sprintf "new in %s. These places compile, but do not name it:" (plain key)) (names_field key index) (List.concat_map (fun part -> forgetting_fields part key index ~old) parts)
        | New_code { id; name; requires } ->
            (* After the tests only what callers owe now: in thirty changes, 3 of 43 callers of other code had to change too. *)
            let said = passed = None || requires <> [] in
            let place (part : part) =
              (* Score.make: the rule of Score stands there already. *)
              let is_made_too = match made_for program.types part.id with Some (_, d) -> d.ruled && not (is_rule part.id) | None -> false in
              if is_made_too || part.id = id || List.mem part.id changed || Hashtbl.mem (Lazy.force tested) part.id then None
              else Option.map (fun (e : expr) -> { part; pos = e.pos; says = ""; like = 0 }) (List.find_opt (fun e -> List.mem id (uses e)) (List.concat_map all_of part.code))
            in
            let what = if requires = [] then "has other code" else Printf.sprintf "requires %s now" (String.concat " and " requires) in
            { subject = Scope.title name; about = (what ^ if passed = None then ". These use it:" else ". These use it, and no test that passed reaches them:"); places = (if follows id || not said then [] else List.filter_map place parts); hidden = 0 }
      in
      List.filter (fun found -> found.places <> []) (List.map one news)

(* What is said of several places stands on one line. `most`: lines for everything together, and places on each. *)
let show ?(most = max_int) found =
  let left = ref most and on_a_line = if most = max_int then max_int else 6 in
  let where p = Printf.sprintf "%s:%d %s" (Filename.basename p.pos.file) p.pos.line (Scope.title p.part.own) in
  let same (a : found) (b : found) = a.about = b.about && List.map (fun p -> (p.pos, p.says)) a.places = List.map (fun p -> (p.pos, p.says)) b.places in
  let one = function
    | [] -> ""
    | { about; places; hidden; _ } :: _ as all ->
        let rec group = function
          | [] -> []
          | first :: rest ->
              let same, others = List.partition (fun p -> p.says = first.says) rest in
              (first :: same) :: group others
        in
        let line places =
          let places = List.sort_uniq (fun a b -> compare (a.pos.file, a.pos.line, a.part.own) (b.pos.file, b.pos.line, b.part.own)) places in
          let shown = List.map where (List.take on_a_line places) and more = List.length places - on_a_line in
          let says = (List.hd places).says in
          "  " ^ (if says = "" then "" else says ^ ": ") ^ String.concat ", " shown ^ if more > 0 then Printf.sprintf " and %d more" more else ""
        in
        let groups = group places in
        let shown = List.take (max 1 !left) groups in
        left := max 0 (!left - List.length shown);
        let rest = List.length (List.concat (List.drop (List.length shown) groups)) in
        let last =
          (if rest > 0 then [ Printf.sprintf "  %d more places of other kinds; tessera places FILE shows all" rest ] else [])
          @ if hidden > 0 then [ Printf.sprintf "  %d more treat it like more than %d other cases" hidden few ] else []
        in
        let title = match List.map (fun one -> one.subject) all with
          | [ one ] -> one ^ (if String.starts_with ~prefix:"new" about then " is " else " ")
          | several -> String.concat ", " several ^ " are " in
        String.concat "\n" (((title ^ about) :: List.map line shown) @ last) ^ "\n"
  in
  let rec together = function
    | [] -> []
    | (first : found) :: rest ->
        let mine, others = if String.starts_with ~prefix:"new" first.about then List.partition (same first) rest else ([], rest) in
        (first :: mine) :: together others
  in
  String.concat "" (List.map one (together found))

(* For the file that the compiler was given. `texts`: all files of the program as they are now. `since`: a commit. *)
let after_change ?passed ?part ?(since = "HEAD") program ~texts =
  let folder = Filename.dirname program.file in
  let main = Filename.basename program.file in
  let name path = if path = main then "" else Filename.remove_extension path in
  (* A changed file beside it that the program does not use says nothing about it; one that is gone may have held what now stands elsewhere. *)
  let matters (path, _) = List.exists (fun (other, _) -> Filename.basename other = path) texts || not (Sys.file_exists (Filename.concat folder path)) in
  match List.filter matters (old_texts ~since folder) with
  | [] -> []
  | old ->
      let now = List.filter_map (fun (path, text) -> if List.mem_assoc (Filename.basename path) old then Some (name (Filename.basename path), text) else None) texts in
      find ?passed ?part program ~old:(List.map (fun (path, text) -> (name path, text)) old) ~now
