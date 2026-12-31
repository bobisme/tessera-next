(* The syntax tree of a file, in the form of programs/compiler/task.md. The parser in Tessera has to print the same. *)

open Tessera
open Syntax

type node = { head : string; children : node list }

let node head children = { head; children }
let placed at head children = node (Printf.sprintf "%d:%d %s" at.line at.col head) children

let rec print out indent tree =
  Printf.bprintf out "%s%s\n" indent tree.head;
  List.iter (print out (indent ^ "  ")) tree.children

let some value show = Option.to_list (Option.map show value)

let rec of_type kind =
  let head, children =
    match kind.t with
    | TName (name, arguments) -> ("type " ^ name, arguments)
    | TTuple parts -> ("types", parts)
    | TKinds all -> ("kinds", all)
    | TFun (params, result) -> ("function", params @ [ result ])
    | TSized (one, _, words) -> ("sized " ^ words, [ one ])
  in
  placed kind.tpos head (List.map of_type children)

let rune r = quoted ~mark:'\'' (utf8 r)

let rec of_pattern (wanted : pattern) =
  let all = List.map of_pattern in
  let bound = function Some n -> Int64.to_string n | None -> "none" in
  let head, children =
    match wanted.p with
    | PAny -> ("any", [])
    | PName name -> ("name " ^ name, [])
    | PInt n -> ("int " ^ Int64.to_string n, [])
    | PText text -> ("text " ^ quoted text, [])
    | PRune r -> ("rune " ^ rune r, [])
    | PBool b -> ("bool " ^ string_of_bool b, [])
    | PCase (name, parts) -> ("case " ^ name, all parts)
    | PTuple parts -> ("parts", all parts)
    | PRecord fields -> ("fields", List.map (fun (name, part) -> node ("field " ^ name) [ of_pattern part ]) fields)
    | PArray (before, rest, after) -> ("items", all before @ some rest (fun one -> node "rest" [ of_pattern one ]) @ all after)
    | PRange (low, high) -> (Printf.sprintf "between %s %s" (bound low) (bound high), [])
    | POr parts -> ("either", all parts)
  in
  placed wanted.ppos head children

let rec of_expr (e : expr) =
  let all head parts = (head, List.map of_expr parts) in
  let head, children =
    match e.e with
    | Int n -> all ("int " ^ Int64.to_string n) []
    | Float x -> all ("float " ^ float_text x) []
    | Text text -> all ("text " ^ quoted text) []
    | Rune r -> all ("rune " ^ rune r) []
    | Bool b -> all ("bool " ^ string_of_bool b) []
    | Unit -> all "unit" []
    | Format pieces -> ("format", List.map (function Letters text -> node ("letters " ^ quoted text) [] | Value value -> node "shown" [ of_expr value ]) pieces)
    | Name name -> all ("value " ^ name) []
    | Member (owner, name) -> ("member " ^ name, [ of_type owner ])
    | Call (f, arguments) -> all "call" (f :: arguments)
    | Field (value, name) -> all ("field " ^ name) [ value ]
    | Part (value, i) -> all (Printf.sprintf "part %d" i) [ value ]
    | Index (value, index) -> all "index" [ value; index ]
    | Each (list, read) -> all "each" [ list; read ]
    | Reads read -> all "reads" [ read ]
    | It -> all "it" []
    | Array items -> ("list", List.map (function One value -> of_expr value | Spread value -> node "spread" [ of_expr value ]) items)
    | Tuple parts -> all "tuple" parts
    | Record (base, fields) -> ("record", of_record base fields)
    | Named (name, base, fields) -> ("record " ^ name, of_record base fields)
    | Inside (path, value) -> all ("inside " ^ String.concat " " (List.map Syntax.quoted path)) [ value ]
    | Lambda (params, body) -> ("lambda", List.map of_param params @ [ of_expr body ])
    | If (test, yes, no) -> all "if" [ test; yes; no ]
    | Match (value, arms) ->
        let arm (a : arm) = node "arm" ((of_pattern a.pattern :: some a.guard (fun test -> node "guard" [ of_expr test ])) @ [ of_expr a.body ]) in
        ("match", of_expr value :: List.map arm arms)
    | Let (b, body) -> ("let", [ of_binding b; of_expr body ])
    | Line (line, body) -> all "line" [ line; body ]
    | Guard (test, other, rest) -> ("guard", [ of_expr test; of_expr other; of_expr rest ])
    | Holds (test, _, rest) -> all "assert" [ test; rest ]
    | Held (value, test, _) -> all "asserted" [ value; test ]
    | For (target, list, body, _) -> ("for", [ of_pattern target; of_expr list; of_expr body ])
    | Arithmetic (op, a, b) ->
        all (match op with Add -> "add" | Sub -> "subtract" | Mul -> "multiply" | Div -> "divide" | FloorDiv -> "floorDivide") [ a; b ]
    | Range (low, high, closed) -> all (if closed then "through" else "below") [ low; high ]
    | Compare (first, others) ->
        let sign = function Eq -> "equal" | Ne -> "notEqual" | Lt -> "less" | Le -> "lessEqual" | Gt -> "greater" | Ge -> "greaterEqual" in
        ("compare", of_expr first :: List.map (fun (op, value) -> node (sign op) [ of_expr value ]) others)
    | In (item, list) -> all "in" [ item; list ]
    | Is (value, wanted) -> ("is", [ of_expr value; of_pattern wanted ])
    | And (a, b) -> all "and" [ a; b ]
    | Or (a, b) -> all "or" [ a; b ]
    | Not a -> all "not" [ a ]
    | Negative a -> all "negative" [ a ]
    | Square a -> all "square" [ a ]
    | Near (a, b, tolerance) -> all "near" [ a; b; tolerance ]
    | Product (a, b) -> all "product" [ a; b ]
    | Try a -> all "try" [ a ]
    | Primitive -> all "primitive" []
  in
  placed e.pos head children

and of_record base fields =
  (match base with New -> [] | Old value -> [ node "old" [ of_expr value ] ] | Defaults -> [ node "defaults" [] ]) @ List.map (named "field") fields

and named what (name, value) = node (what ^ " " ^ name) [ of_expr value ]
and of_param (param : param) = node "param" (of_pattern param.name :: some param.ptype of_type)
and of_binding b = node "binding" ((of_pattern b.target :: some b.annotation of_type) @ [ of_expr b.value ])

let rec of_statement = function
  | Assert (test, at) -> placed at "assert" [ of_expr test ]
  | Bind b -> of_binding b
  | Rounds (target, list, lines, at) -> placed at "for" (of_pattern target :: of_expr list :: List.map of_statement lines)

let of_definition definition =
  let typed what (name, kind) = node (what ^ " " ^ name) [ of_type kind ] in
  let owed what (c : condition) bad = node (what ^ " " ^ quoted c.words) (List.map of_expr (c.test :: bad)) in
  let words = String.concat " " and counted length = Option.to_list (Option.map (fun (name, _) -> "[" ^ name ^ "]") length) in
  let make ?(pub = false) at head children = placed at ((if pub then "pub " else "") ^ head) children in
  match definition with
  | Function { name; params; result; where; uses; promises; body; pub; pos } ->
      make ~pub pos ("function " ^ name)
        (List.map of_param params
        @ [ node "result" [ of_type result ] ]
        @ List.map (fun (name, at, kind) -> placed at ("named " ^ name) [ of_type kind ]) promises.results
        @ List.map (typed "where") where
        @ List.map (fun (name, at) -> placed at ("uses " ^ name) []) uses
        @ List.map (fun c -> owed "requires" c []) promises.requires
        @ List.map (fun (c, bad) -> owed "validates" c [ bad ]) promises.validates
        @ List.map
            (function
              | Always c -> owed "ensures" c []
              | Cases all -> node "cases" (List.map (fun (wanted, (c : condition)) -> node ("ensures " ^ quoted c.words) [ of_pattern wanted; of_expr c.test ]) all))
            promises.ensures
          @ List.map (fun (c : condition) -> node ("shrinks " ^ quoted c.words) [ of_expr c.test ]) (Option.to_list promises.shrinks)
        @ [ of_expr body ])
  | Constant { name; annotation; value; pub; pos } -> make ~pub pos ("constant " ^ name) (some annotation of_type @ [ of_expr value ])
  | RecordType { name; params; length; fields; rules; defaults; opaque; pub; pos } ->
      make ~pub pos (words (((if opaque then "opaque record" else "record") :: name :: params) @ counted length)) (List.map (typed "field") fields @ List.map (named "default") defaults @ List.map (fun (c : condition) -> node ("requires " ^ quoted c.words) [ of_expr c.test ]) rules)
  | CaseType { name; params; cases; ordered; opaque; pub; pos } ->
      let one v = placed v.cpos (Printf.sprintf "case %s%s" v.case (match v.word with Some word -> " as " ^ quoted word | None -> "")) (List.map of_type v.parts) in
      make ~pub pos (words (((if opaque then "opaque " else "") ^ if ordered then "ordered" else "cases") :: name :: params)) (List.map one cases)
  | Alias { name; params; length; target; pub; pos } -> make ~pub pos (words (("alias" :: name :: params) @ counted length)) [ of_type target ]
  | RowTest { name; rows; pos } ->
      let row r = placed r.rpos ("row" ^ match r.label with Some label -> " " ^ quoted label | None -> "") (List.map of_expr r.arguments @ [ node "expected" [ of_expr r.expected ] ]) in
      make pos ("rows " ^ name) (List.map row rows)
  | File { file; pos } -> make pos ("names in " ^ quoted file) []
  | Type_named { name; pos; _ } -> make pos ("named " ^ name) []
  | Package { name; pos } -> make pos ("package " ^ name) []
  | Offer { file; name; pos } -> make pos (words ("offer" :: Option.to_list file @ [ name ])) []
  | BlockTest { name; body; pos } -> make pos ("test " ^ quoted name) (List.map of_statement body)
  | Property { name; draws; body; pos } -> make pos ("property " ^ quoted name) (List.map (typed "draw") draws @ List.map of_statement body)

type verdict = Same | Not_built of string | Different

(* Of the answers of both parsers, as in checked_same.ml: what Tessera does not know is no difference, if it says that. `form`: the form that is new in OCaml (src/not_in_tessera.ml);
   of a program with one the messages may differ, but Tessera may not refuse in other words what is right. *)
let verdict ~form ~(ocaml : Eval.outcome) (tessera : Eval.outcome) =
  let marker = Str.regexp "^[0-9]+:[0-9]+: not built here yet: \\(.*\\)\n$" in
  if tessera = ocaml then Same
  else if tessera.code = 1 && tessera.out = "" && Str.string_match marker tessera.err 0 then Not_built (Str.matched_group 1 tessera.err)
  else match form with Some form when ocaml.code <> 0 && tessera.code = 1 -> Not_built form | _ -> Different

(* As a program that ended: what it printed, or its message. *)
let of_text ?(library = false) text =
  match Parser.program ~library "" text with
  | found ->
      let out = Buffer.create 4096 in
      List.iter (function Type_named _ -> () | definition -> print out "" (of_definition definition)) found;
      { Eval.out = (if found = [] then "\n" else Buffer.contents out); err = ""; code = 0 }
  | exception Mistake (at, message) -> { Eval.out = ""; err = Printf.sprintf "%d:%d: %s\n" at.line at.col message; code = 1 }
