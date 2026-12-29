(* A checked program as text, in the form of programs/compiler/task.md. src/shown.tes prints the same with the checker in Tessera.

   Only what the types say: unused names, effects and promises that are certain to be broken are not asked, since that is not built there yet. *)

open Tessera
open Types
open Syntax
module T = Typed

type node = { head : string; local : string; tail : string; children : node list }

let node ?(local = "") ?(tail = "") head children = { head; local; tail; children }
let exact ty = show ~exact:true ty
let part ty = " " ^ show_part ~exact:false ty
let placed (at : pos) = Printf.sprintf "%d:%d" at.line at.col

let rec of_pattern (p : T.pattern) =
  let head, local, parts =
    match p.p with
    | PAny -> ("any", "", [])
    | PName own -> ("name ", own, [])
    | PCase (tag, parts) -> (Printf.sprintf "case %d" tag, "", parts)
    | PProduct parts -> ("parts", "", parts)
    | PInt n -> ("int " ^ Int64.to_string n, "", [])
    | PText text -> ("text " ^ quoted text, "", [])
    | PRange (a, b) -> (Printf.sprintf "between %Ld %Ld" a b, "", [])
    | PArray (a, rest, b) -> (Printf.sprintf "items %d %b" (List.length a) (rest <> None), "", a @ Option.to_list rest @ b)
    | POr parts -> ("either", "", parts)
  in
  node head ~local ~tail:(" : " ^ exact p.pty) (List.map of_pattern parts)

let rec of_expr (e : T.expr) =
  let all head parts = (head, List.map of_expr parts) in
  let head, children =
    match e.e with
    | Int n -> all ("int " ^ Int64.to_string n) []
    | Float x -> all ("float " ^ float_text x) []
    | Text text -> all ("text " ^ quoted text) []
    | Rune r -> all ("rune " ^ quoted ~mark:'\'' (utf8 r)) []
    | Bool b -> all (Printf.sprintf "bool %b" b) []
    | Unit -> all "unit" []
    | Join parts -> all "join" parts
    | Show value -> all "show" [ value ]
    | Local _ -> all "local " []
    | Global (id, types) -> all ("global " ^ id ^ String.concat "" (List.map part types)) []
    | Constant name -> all ("constant " ^ name) []
    | Case (tag, parts) -> all (Printf.sprintf "case %d" tag) parts
    | Product parts -> all "product" parts
    | Part (value, i) -> all (Printf.sprintf "part %d" i) [ value ]
    | Array items -> ("list", List.map (function T.One value -> of_expr value | Spread value -> node "spread" [ of_expr value ]) items)
    | Index (value, i) -> all "index" [ value; i ]
    | Call (f, arguments) -> all "call" (f :: arguments)
    | Lambda (params, body) -> ("lambda", List.map (fun (p, _) -> of_pattern p) params @ [ of_expr body ])
    | Itself (_, value) -> all "itself" [ value ]
    | If (a, b, c) -> all "if" [ a; b; c ]
    | Match (value, arms) ->
        let arm (a : T.arm) = node "arm" ((of_pattern a.pattern :: List.map of_expr (Option.to_list a.guard)) @ [ of_expr a.body ]) in
        ("match", of_expr value :: List.map arm arms)
    | Is (value, wanted) -> ("is", [ of_expr value; of_pattern wanted ])
    | Let (p, value, body) -> ("let", [ of_pattern p; of_expr value; of_expr body ])
    | Arithmetic (op, a, b) -> all ("arithmetic " ^ operator op) [ a; b ]
    | Compare (op, a, b) -> all (match op with Eq -> "equal" | Ne -> "notEqual" | Lt -> "less" | Le -> "lessEqual" | Gt -> "greater" | Ge -> "greaterEqual") [ a; b ]
    | Negative value -> all "negative" [ value ]
    | ToFloat value -> all "toFloat" [ value ]
    | Try value -> all "try" [ value ]
    | Return value -> all "return" [ value ]
  in
  node (placed e.pos ^ " " ^ head) ~local:(match e.e with Local own -> own | _ -> "") ~tail:(" : " ^ exact e.ty) children

let lines nodes =
  let numbers = Hashtbl.create 16 in
  let rec go indent one =
    let name =
      if one.local = "" then ""
      else (
        if not (Hashtbl.mem numbers one.local) then Hashtbl.replace numbers one.local (Hashtbl.length numbers + 1);
        Printf.sprintf "%s#%d" (List.hd (String.split_on_char '.' one.local)) (Hashtbl.find numbers one.local))
    in
    (indent ^ one.head ^ name ^ one.tail) :: List.concat_map (go (indent ^ "  ")) one.children
  in
  List.concat_map (go "  ") nodes

(* ---- what a file declares ---- *)

let of_type table name =
  let d = Hashtbl.find table name in
  let held =
    match d.shape with
    | Record fields -> List.map (fun (field, ty) -> Printf.sprintf "  field %s : %s%s" field (exact ty) (if List.mem field d.defaults then " default" else "")) fields
    | Cases cases ->
        let one tag (case, parts) = "  case " ^ case ^ String.concat "" (List.map part parts) ^ match List.assoc_opt tag d.words with Some word -> " as " ^ quoted word | None -> "" in
        List.mapi one cases
    | Basic -> [ "  basic" ]
  in
  let own (sign, asked) = "  own " ^ sign ^ String.concat "" (List.map (fun (group, i) -> Printf.sprintf " %s:%d" group i) asked) in
  ((String.concat " " (("type " ^ name) :: d.params) ^ (if d.ordered then " ordered" else "") ^ if d.opaque then " opaque" else "") :: held) @ List.sort compare (List.map own d.own)

let of_signature (name, (s : Scope.signature)) =
  let where = String.concat "" (List.map (fun (group, var) -> Printf.sprintf " %s %s" group var) s.where) in
  Printf.sprintf "signature %s %s : %s%s" name s.id (exact (Fun (s.ptypes, s.result))) (if where = "" then "" else " where" ^ where)

let sorted table = List.sort compare (List.of_seq (table |> Hashtbl.to_seq))

let of_names table (names : Scope.names) =
  List.concat_map (of_type table) (List.sort compare (List.map snd (sorted names.types))) @ List.map of_signature (sorted names.functions)

(* ---- one definition after the other ---- *)

let title = function
  | Function { name; _ } -> "function " ^ name
  | Constant { name; _ } -> "constant " ^ name
  | RecordType { name; _ } | CaseType { name; _ } | Alias { name; _ } -> "type " ^ name
  | Use { path; _ } -> "use " ^ String.concat "." path
  | RowTest { name; _ } -> "rows " ^ name
  | BlockTest { name; _ } -> "test " ^ quoted name
  | Property { name; _ } -> "property " ^ quoted name

let place = function
  | Function { pos; _ } | Constant { pos; _ } | RecordType { pos; _ } | CaseType { pos; _ } | Alias { pos; _ } | Use { pos; _ } | RowTest { pos; _ } | BlockTest { pos; _ } | Property { pos; _ } -> pos

let mistake (at, message) = Printf.sprintf "%s: %s" (placed at) message

let of_definition (world : Scope.world) functions definition =
  let constant name = Hashtbl.find world.done_constants name in
  match Definitions.define world world.program functions ~library:false definition with
  | tests -> (
      match (definition, tests) with
      | Function { name; _ }, _ ->
          let id = Definitions.function_id world ~library:false name in
          let f : T.func = Hashtbl.find functions id in
          ("  function " ^ id ^ " : " ^ exact f.result) :: lines (List.map (fun (p, _) -> of_pattern p) f.params @ List.map of_expr (Option.to_list f.body))
      | Constant { name; _ }, _ -> lines [ of_expr (constant name) ]
      | RecordType { name; defaults; _ }, _ ->
          List.concat_map (fun (field, _) -> ("  default " ^ field) :: lines [ of_expr (constant (default_name (Hashtbl.find world.program.types name) field)) ]) defaults
      | _, tests ->
          let one = function
            | T.Row { actual; expected; _ } -> lines [ of_expr actual; of_expr expected ]
            | T.Block { body; _ } | T.Property { body; _ } ->
                lines (List.map (function T.Assert (e, at) -> node (placed at ^ " assert") [ of_expr e ] | T.Bind (p, e) -> node "bind" [ of_pattern p; of_expr e ]) body)
          in
          List.concat_map one tests)
  | exception Mistake (at, message) ->
      world.open_constants := [];
      [ "  " ^ mistake (at, message) ]
  | exception Scope.Too_many_hints at -> trying := false; undo := []; world.open_constants := []; [ "  " ^ mistake (at, "too many hints") ]

let library_text () = let world, _ = Lazy.force Check.library in String.concat "\n" (of_names world.table world.library) ^ "\n"

(* The names of the file and its definitions, each with what `one` makes of it and the new form that was met there. `whole`: one that all of the file can depend on. *)
let each_of text ~whole one =
  Not_in_tessera.seen := None;
  let all_of_it () = if !whole = None then whole := !Not_in_tessera.seen in
  Fun.protect ~finally:all_of_it @@ fun () ->
  let checked, functions = Lazy.force Check.library in
  let table () = Hashtbl.create 8 in
  let world =
    {
      checked with
      table = Hashtbl.copy checked.table; sources = Hashtbl.copy checked.sources; done_constants = Hashtbl.copy checked.done_constants; open_constants = ref []; closed = table ();
      program = Declarations.new_names (); files = table (); used = table (); imports = table (); below = table (); below_names = table (); reaches = Hashtbl.of_seq (Seq.return ("", ()));
    }
  in
  let own = Hashtbl.copy functions in
  (* By place, so one of another program could be meant. *)
  Hashtbl.reset Parser.ok_ifs;
  let definitions = Parser.program "" text in
  Declarations.declare world world.program ~library:false definitions;
  all_of_it ();
  let checked definition =
    Not_in_tessera.seen := None;
    let constants = Hashtbl.length world.done_constants in
    Scope.hints := 0;
    Hashtbl.reset Unused.notes;
    let found = one world own definition in
    ignore (Unused.take ());
    let form = !Not_in_tessera.seen in
    (* Others use a constant, and do not check it again. *)
    (match definition with Constant _ | RecordType _ -> all_of_it () | _ -> if Hashtbl.length world.done_constants > constants then all_of_it ());
    Not_in_tessera.seen := None;
    (found, form)
  in
  (world, List.map checked definitions)

(* As a program that ended: what it printed. A mistake in the names of the file, or in its form, is all that is said. *)
type said = { text : string; whole : string option; each : string option list (* for each definition: a new form in it *) }

let of_text text =
  let whole = ref None in
  let one world own definition = Printf.sprintf "== %s %s" (placed (place definition)) (title definition) :: of_definition world own definition in
  let found = 
    match each_of text ~whole one with
    | world, bodies -> (of_names world.table world.program @ List.concat_map fst bodies, List.map snd bodies)
    | exception Mistake (at, message) -> ([ mistake (at, message) ], [])
  in
  { text = String.concat "\n" (fst found) ^ "\n"; whole = !whole; each = snd found }

(* A new form in the library. The library that Check has was checked when somebody asked for it first, or when the compiler was built. *)
let library_form () =
  Not_in_tessera.seen := None;
  let counts = (!Types.count, !Scope.local_count) in
  ignore (Check.check_library Prelude_text.text);
  Types.count := fst counts;
  Scope.local_count := snd counts;
  !Not_in_tessera.seen

(* The same work without the text, to count instructions. *)
let work text =
  let one world own definition = try ignore (Definitions.define world world.Scope.program own ~library:false definition) with Mistake _ -> () in
  try ignore (each_of text ~whole:(ref None) one) with Mistake _ -> ()
