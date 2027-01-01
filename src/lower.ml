(* A checked program to Core: one copy of a function for each set of types it is used with, functions inside of functions
   become functions of their own that take their values along, and `match` becomes tests. *)

open Types
open Typed
module C = Core

module Names = Map.Make (String)

type state = {
  program : program;
  deep : (string, int) Hashtbl.t; (* for Types.grows *)
  mutable asked_by : Syntax.pos; (* the place in the program that needs what is made now *)
  mutable from : (Syntax.pos * string * ty list) option; (* the call in a function without a, b, … that led to what is made now, if that is a copy for types *)
  made : (string, unit) Hashtbl.t; (* functions that exist or are waiting *)
  waiting : (unit -> C.func) Queue.t;
  mutable next : int;
  layouts : (ty, C.layout) Hashtbl.t; (* of tuples and records, once for each type: a function may read each of 1,000 fields *)
  goes_through : string -> bool; (* Ranges *)
  goes : string -> Joined.goes;
  in_place : string -> int -> bool; (* Joined.calls_in_one_place *)
  gives : string -> Joined.chain option;
  hides : bool; (* some opaque type has no text of its own *)
}

(* Off: every array is made, in the order of the evaluator. The tests compare with that where two mistakes stand in one loop. *)
let joins = ref (Sys.getenv_opt "TESSERA_JOINS" <> Some "0")

type env = {
  s : state;
  vars : (string * ty) list;
  locals : C.exp Names.t;
  range : (string * C.exp * C.exp) option; (* the parameter that is no array but a range: its first number, and how many *)
  known : (string * known) list; (* parameters that this copy of a function of the library has no value for: `joined` *)
  read : given option; (* the item of that array which this round of the loop is about *)
  name : string;
  stops_as : C.exp option; (* the place that a stop names, if not its own: what the caller gave (Typed.in_name_of_caller), or the name of this function of the library *)
  finite : bool; (* Typed.stays_finite of the function that this is a part of *)
  told : bool; (* `stops_as` is no name of a function but a line, in a copy for one call *)
  trusted : bool; (* this is a function of the library whose items cannot stop: Joined.items_never_stop *)
  library : bool; (* this is a function of the library: its names are for nobody (Explain), and what keeps an array was asked at the call from the program (Joined.keeps_from) *)
  itself : (string * string) option; (* the local function around this place that can call itself: its name in there, and in Core *)
}

(* What a parameter stands for if it is known where the function is called: a function, or an array that is not made. `number`: each has another one. *)
and known = { number : int; what : what }
and what = Function of func_value | Items of source

(* A Lambda or a Global, as it stands in the program, with what its names mean there; or a value. *)
and func_value = Written of env * expr | Value of C.exp * C.kind (* of its result *)

(* What gives one item after the other. The type is that of the items of what stands here. *)
and source =
  | Range of C.exp * C.exp (* the first number, and how many *)
  | Array_of of C.exp * C.kind
  | Mapped of source * func_value
  | Mapped_by_index of source * func_value
  | Filtered of source * func_value
  | Picked of source * func_value * ty (* filterMap; the type of the item *)
  | Zipped of source * source
  | Enumerated of source
  | View of C.exp * C.exp * C.exp * C.kind (* slice: of this array, from here on, so many *)

(* An item, or an argument of a function that is known. Whoever takes a tuple apart needs none, and whoever only goes through an array neither: Joined.passes. *)
and given =
  | Made of C.exp
  | Apart of given list * C.mark
  | Unmade of { found : Joined.chain; opened : (source -> C.exp) -> C.exp; (* works out what comes before its first item *) made : unit -> C.exp }

let fresh s =
  s.next <- s.next + 1;
  s.next

(* The expression that is lowered now, for the marks of what it makes. `lower` puts back what was there. *)
let here = ref C.nowhere.pos

(* For Explain: the last place around it that is in the function that is made now, and not in one that stands here in the place of its call. *)
let outside = ref C.nowhere.pos

let place_for_explain () = if C.in_library !outside then !here else !outside
let mark what = { C.pos = !here; what; by = !outside }
let runtime (name, es) = C.Runtime (name, es, mark "")
let called (name, es) = C.Call (name, es, place_for_explain ())
let type_word ty = match ty with Con (name, _) -> name | Tuple _ -> "tuple" | _ -> ""

(* The mark of a record of which a function took only the fields along that it reads. Nobody asks for the others, or for all of it. *)
(* What a name has for Explain. *)
type C.ty += Type of ty

let in_parts = { C.nowhere with what = "in parts" }

let place_of_program s = if !here.file = "library" || !here = C.nowhere.pos then s.asked_by else !here

(* A function whose types get larger each time it leads back to itself, among those that these lead to: f([x]) in f(x: a). Followed for each type parameter, from what is
   handed on: it has no end only if one gets back to itself and was put into a larger type on the way. f(x, [x]) in f(x: a, y: b) has one, since y goes nowhere. *)
let calls_itself_with_more s ids =
  let ways = Hashtbl.create 64 and seen = Hashtbl.create 16 in
  let rec vars ty = match Types.look ty with Types.Var v -> [ v ] | ty -> List.concat_map vars (Types.parts_of ty) in
  let is_larger ty = match Types.look ty with Types.Var _ -> false | _ -> true in
  let own ty name = Option.to_list (own_function s.program ty name) in
  let by_type (e : expr) =
    match e.e with
    (* And what the library may take from these types: sum a +, sort a <. *)
    | Global (next, types) -> (next, types) :: List.concat_map (fun ty -> List.concat_map (own ty) [ "+"; "×"; "<" ]) types
    | Arithmetic (op, a, _) -> own a.ty (Syntax.operator op)
    | Compare ((Lt | Le | Gt | Ge), a, _) -> own a.ty "<"
    | Show a -> Option.to_list (own_text s.program a.ty)
    | _ -> []
  in
  let rec visit id =
    if not (Hashtbl.mem seen id) then (
      Hashtbl.replace seen id ();
      Option.iter (go id) (Option.bind (Hashtbl.find_opt s.program.functions id) the_body))
  and go id e =
    List.iter
      (fun (next, types) ->
        (match Hashtbl.find_opt s.program.functions next with
        | Some (f : func) when List.length f.types = List.length types ->
            List.iter2 (fun param ty -> List.iter (fun v -> Hashtbl.add ways (id, v) ((next, param), is_larger ty)) (List.sort_uniq compare (vars ty))) f.types types
        | _ -> ());
        visit next)
      (by_type e);
    List.iter (go id) (children e)
  in
  List.iter visit ids;
  let leads from goal =
    let met = Hashtbl.create 16 in
    let rec go at = at = goal || ((not (Hashtbl.mem met at)) && (Hashtbl.replace met at (); List.exists (fun (next, _) -> go next) (Hashtbl.find_all ways at))) in
    go from
  in
  let grows = Hashtbl.fold (fun from (next, larger) found -> if larger && leads next from then fst from :: fst next :: found else found) ways [] in
  match List.find_opt (fun id -> List.mem id grows) ids with Some id -> Some id | None -> List.nth_opt (List.sort compare grows) 0

(* It is right, and check says so. But for each set of types there is a copy of the function, with all of them in its name. *)
let too_large pos id types =
  let parts, deep = List.fold_left (fun (n, d) ty -> let parts, deep = Types.size ty in (n + parts, max d deep)) (0, 0) types in
  let shown = String.concat "" (List.mapi (fun i c -> if i > 0 && (String.length (string_of_int parts) - i) mod 3 = 0 then "," ^ String.make 1 c else String.make 1 c) (List.of_seq (String.to_seq (string_of_int parts)))) in
  Syntax.error pos "%s is needed for a type of %s%s parts, nested %d deep, and no code is made for types that large; give an inner part a name of its own, as in type Part ← ⟨…⟩, which counts as one"
    (Scope.title id) (if parts >= 1_000_000 then "more than " else "") shown deep

let without_end s what ty =
  let has_no_end = Types.has_no_end s.program.types in
  (match s.from with
  (* What the program asked for first: it is small, and `ty` has thousands of parts by now. *)
  | Some (pos, id, types) when not (List.exists has_no_end types || calls_itself_with_more s [ id ] <> None || has_no_end ty) -> too_large pos id types
  | None when not (has_no_end ty) -> too_large (place_of_program s) what [ ty ]
  | _ -> ());
  let table = s.program.types and words = "more and more types, and no code can be made for types without end" in
  match s.from with
  | Some (pos, id, types) ->
      let way_out = Option.value ~default:"" (List.find_opt (( <> ) "") (List.map (way_out table what) types)) in
      Syntax.error pos "%s with %s leads to %s%s" (Scope.title id) (String.concat ", " (List.map (fun ty -> show ty) types)) words way_out
  | None -> Syntax.error (place_of_program s) "this leads to %s%s" words (way_out table what ty)

(* Asks for a function by its name. It is made later, so functions may call each other. *)
let ask s name make =
  if not (Hashtbl.mem s.made name) then (
    Hashtbl.replace s.made name ();
    let asked_by = place_of_program s and from = s.from in
    let make () =
      here := C.nowhere.pos;
      outside := C.nowhere.pos;
      s.asked_by <- asked_by;
      s.from <- from;
      make ()
    in
    Queue.add make s.waiting);
  name

(* Binds a value to a variable, unless it is one already. *)
let bind s value body =
  match value with
  | C.Var _ | C.Int _ | C.Str _ | C.Message _ -> body value
  | C.Object (_, _, mark) when mark == in_parts -> body value
  | _ ->
      let v = fresh s in
      let rest = body (C.Var v) in
      C.Let (v, value, rest)

let rec bind_all s values body =
  match values with [] -> body [] | value :: rest -> bind s value (fun v -> bind_all s rest (fun vs -> body (v :: vs)))

let place s pos = Syntax.place ~main:s.program.file pos
let place_in env pos = Option.value env.stops_as ~default:(C.Message (place env.s pos))

let stop_at at why = match at with C.Message place -> C.Stop (place ^ why) | _ -> runtime ("stop", [ at; C.Message why ])

let truth b = C.Int (if b then 1L else 0L)
let negate c = C.If (c, truth false, truth true)
let both a b = C.If (a, b, truth false)
let equal_int a b = C.Op (C.IEqual, [ a; b ])
let join pieces = match pieces with [ one ] -> one | _ -> C.Join (pieces, mark "")
let ignore_then s value body = C.Let (fresh s, value, body)

(* What does not know its type any more can stand for anything. *)
let concrete vars ty =
  let rec go ty =
    match look ty with
    | Var name -> failwith ("a type is left open: " ^ name)
    | Unknown _ -> unit
    | ty -> Types.with_parts go ty
  in
  go (substitute vars ty)

let named name types = if types = [] then name else Printf.sprintf "%s<%s>" name (String.concat ", " (List.map (Types.show ~exact:true) types))

let parts_of s ty =
  match ty with
  | Tuple parts -> `Product (List.map (fun ty -> ("", ty)) parts)
  | Con ("Dict", [ key; value ]) -> `Dict (key, value)
  | Con (name, arguments) -> (
      match shape s.program.types name arguments with
      | Record fields -> `Product fields
      | Cases cases -> `Cases (name, cases)
      | Basic -> ( match arguments with [ item ] when name = "Array" -> `Array item | _ -> `Basic name))
  | Fun _ -> `Basic "function"
  | _ -> `Basic "Unit"

let is_set ty = match ty with Con ("Set", _) -> true | _ -> false
let item_of ty = match ty with Con (_, [ item ]) -> item | _ -> assert false

(* ---- which words are references ---- *)

(* A type with one case that holds one value, such as Cents(I64), is that value in the machine: it costs nothing to have one. Gives the type
   of the value. None also for a type without end, which has no values. *)
let rec wrapped ?(left = 50) s ty =
  match ty with
  | Con (name, arguments) when left > 0 && not (is_kinds name) -> (
      match shape s.program.types name arguments with
      | Cases [ (_, [ part ]) ] -> if left > 1 && ends (left - 1) s part then Some part else None
      | _ -> None)
  | _ -> None

and ends left s ty =
  left > 0 && is_small ty
  &&
  match ty with
  | Con (name, arguments) when not (is_kinds name) -> ( match shape s.program.types name arguments with Cases [ (_, [ part ]) ] -> ends (left - 1) s part | _ -> true)
  | _ -> true

let rec kind_of s ty =
  match ty with
  | Con (("I64" | "F64" | "Bool" | "Rune" | "Unit"), _) -> C.Raw
  | _ -> ( match wrapped s ty with Some part -> kind_of s part | None -> C.Ref)


let layout ?(always = false) ?(case = 0) kinds =
  let refs = Array.of_list (List.map (fun kind -> kind = C.Ref) kinds) in
  { C.size = Array.length refs; refs; always; case }

let product_layout s types = layout ~always:true (List.map (kind_of s) types)
let case_layout s case types = layout ~case (C.Raw :: List.map (kind_of s) types)

(* Can an item of this type hold the array that it stands in? Only through an array of the same type, or through a function,
   whose type does not say what it holds. *)
let can_hold_its_array s item =
  let seen = Hashtbl.create 16 and within = limit () in
  let rec reaches ty =
    (not (Hashtbl.mem seen ty))
    && (Hashtbl.replace seen ty ();
        (not (within ty))
        ||
        match ty with
        | Fun _ | Var _ | Unknown _ -> true
        | Con ("Array", [ inner ]) when inner = item -> true
        | Tuple parts -> List.exists reaches parts
        | Con (name, arguments) -> (
            match shape s.program.types name arguments with
            | Basic -> List.exists reaches arguments
            | Record fields -> List.exists (fun (_, ty) -> reaches ty) fields
            | Cases cases -> List.exists (fun (_, parts) -> List.exists reaches parts) cases))
  in
  reaches item

(* For the runtime: 1 if the items are references, 2 more if an append must not go in place while others hold them. *)
let items_flag s ty = if kind_of s ty = C.Raw then 0 else if can_hold_its_array s ty then 3 else 1
let refs_flag s ty = C.Int (Int64.of_int (items_flag s ty))

(* ---- the locals that a function takes along ---- *)

(* What of a local is read: all of it, or only these fields. Then only they go along (bn-1wnv): in `⟨..s, a: update(s.a, 0, y ↦ y + s.b[0])⟩` a function
   that took `s` along would hold `s.a` while it is written, and so it would be copied. *)
type read = All | Fields of (int * read) list

let rec join_reads a b =
  match (a, b) with
  | All, _ | _, All -> All
  | Fields a, Fields b ->
      let add found (i, read) = match List.assoc_opt i found with Some other -> (i, join_reads other read) :: List.remove_assoc i found | None -> (i, read) :: found in
      Fields (List.fold_left add a b)

(* The same with the values: of a record in parts each word that goes along. *)
type along = Whole of C.exp * C.kind | Some_of of along option list

let rec leaves = function Whole (value, kind) -> [ (value, kind) ] | Some_of parts -> List.concat_map (function Some part -> leaves part | None -> []) parts

(* The value again, in there. `next` gives the variable for each leaf in turn. *)
let rec put_together next = function
  | Whole (value, kind) -> next (value, kind)
  | Some_of parts -> C.Object (false, List.map (function Some part -> put_together next part | None -> C.Int 0L) parts, in_parts)

(* If a function reads more fields, it takes the record along, unless the record holds an array that the function does not read. *)
let most_fields = 8

let rec free bound found e =
  let all = List.fold_left (free bound) in
  let rec use ?(bound = bound) ?(found = found) e read =
    match e.e with
    | Local name when List.exists (String.equal name) bound -> found
    | Local name -> (
        match by_name name found with
        | Some (_, All) -> found
        | Some (ty, other) -> List.map (fun (own, was) -> if own = name then (own, (ty, join_reads other read)) else (own, was)) found
        | None -> (name, (e.ty, read)) :: found)
    | Part (a, i) -> use ~bound ~found a (Fields [ (i, read) ])
    | _ -> free bound found e
  in
  let rec is_place e = match e.e with Local _ -> true | Part (a, _) -> is_place a | _ -> false in
  match e.e with
  | Local _ | Part _ -> use e All
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Global _ | Constant _ -> found
  | Join es | Case (_, es) | Product es -> all found es
  | Show a | Negative a | ToFloat a | Try a | Return a | Is (a, _) | Keeps { value = a; _ } -> free bound found a
  | Array items -> all found (List.map (function One a | Spread a -> a) items)
  | Index (a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> all found [ a; b ]
  | Call (f, es) -> all found (f :: es)
  | If (a, b, c) -> all (free (bound_by a @ bound) (free bound found a) b) [ c ]
  | Lambda (params, body) -> free (List.concat_map (fun (p, _) -> names p) params @ bound) found body
  | Itself (name, lambda) -> free (name :: bound) found lambda
  (* `⟨..s, n: 1⟩` gives s another name first, and reads the fields of that one. *)
  | Let ({ p = PName own; _ }, a, b) when is_place a ->
      (* Another local around it may have the same name. *)
      let outer, found = List.partition (fun (name, _) -> name = own) found in
      let mine, found = List.partition (fun (name, _) -> name = own) (free (List.filter (( <> ) own) bound) found b) in
      use ~found:(outer @ found) a (match mine with (_, (_, read)) :: _ -> read | [] -> Fields [])
  | Let (p, a, b) -> free (names p @ bound) (free bound found a) b
  | Match (a, arms) ->
      List.fold_left
        (fun found (arm : arm) ->
          let bound = names arm.pattern @ bound in
          let more = match arm.guard with Some guard -> bound_by guard | None -> [] in
          free (more @ bound) (List.fold_left (free bound) found (Option.to_list arm.guard)) arm.body)
        (free bound found a) arms

and names pattern = List.map fst (bound pattern)

(* The names that a condition binds if it is true. They are there behind the ∧, in the `then` and behind the arrow of a guard. *)
and bound_by test = List.map fst (bound_if test)

and bound_if test =
  match test.e with
  | Is (_, pattern) -> bound pattern
  | If (a, b, { e = Bool false; _ }) -> bound_if a @ bound_if b (* a ∧ b *)
  | _ -> []

(* The same pattern without alternatives that bind names: one pattern for each choice, in the order in which they are tried. *)
let rec choices pattern =
  let rec all = function [] -> [ [] ] | p :: rest -> List.concat_map (fun p -> List.map (List.cons p) (all rest)) (choices p) in
  let make found = List.map (fun p -> { pattern with p }) found in
  match pattern.p with
  | _ when bound pattern = [] -> [ pattern ]
  | POr parts -> List.concat_map choices parts
  | PCase (tag, parts) -> make (List.map (fun parts -> PCase (tag, parts)) (all parts))
  | PProduct parts -> make (List.map (fun parts -> PProduct parts) (all parts))
  | PArray (a, rest, b) ->
      let n = List.length a and r = List.length (Option.to_list rest) in
      let split parts =
        let between from until = List.filteri (fun i _ -> i >= from && i < until) parts in
        PArray (between 0 n, List.nth_opt (between n (n + r)) 0, between (n + r) (List.length parts))
      in
      make (List.map split (all (a @ Option.to_list rest @ b)))
  | PName _ | PAny | PInt _ | PText _ | PRange _ -> [ pattern ]

(* The same pattern, but it binds only this name. *)
let rec only name pattern =
  let all = List.map (only name) in
  let p =
    match pattern.p with
    | PName other when other <> name -> PAny
    | PCase (tag, parts) -> PCase (tag, all parts)
    | PProduct parts -> PProduct (all parts)
    | PArray (a, rest, b) -> PArray (all a, Option.map (only name) rest, all b)
    | POr parts -> POr (all parts)
    | p -> p
  in
  { pattern with p }

(* ---- what a type brings along: its text, =, <, a hash ---- *)

let is_enum cases = List.for_all (fun (_, parts) -> parts = []) cases

(* The items of a short list of literals, or of a constant that is one: to work them out neither stops nor does anything. For a long one a loop is less code. *)
let rec literals s (e : expr) =
  let constant name = Hashtbl.find s.program.constants name in
  let rec literal (e : expr) =
    match e.e with
    | Int _ | Float _ | Text _ | Rune _ | Bool _ | Case (_, []) -> Some e
    | Constant name -> literal (constant name)
    | _ -> None
  in
  match e.e with
  | Constant name -> literals s (constant name)
  | Array items when List.compare_length_with items 32 <= 0 ->
      let found = List.filter_map (function One e -> literal e | Spread _ -> None) items in
      if List.compare_lengths found items = 0 then Some found else None
  | _ -> None

(* One branch for each case. *)
let by_case s value cases branch =
  if List.length cases = 1 then branch 0 (List.hd cases)
  else
  bind s (C.Tag (value, List.length cases)) (fun tag ->
      let rec go i = function
        | [] -> C.Stop "a value has no case"
        | [ last ] -> branch i last
        | case :: rest -> C.If (equal_int tag (C.Int (Int64.of_int i)), branch i case, go (i + 1) rest)
      in
      go 0 cases)

(* From where a text is made at this place: only if that matters, so that otherwise each type has one function for it. *)
let view s pos = if s.hides then Some (file_of s.program pos) else None
let seen what = function Some file -> Printf.sprintf "%s in %s" what file | None -> what

(* Part i of a value of this type, whose case holds `parts`. *)
let in_case s ty value case i parts = if wrapped s ty <> None then value else C.Part (value, i + 1, case_layout s case parts)

let rec library s id types arguments = called (func s id types, arguments)

(* A function that takes nothing along, as a value. *)
and as_value s name kinds result =
  let wrapper =
    ask s (name ^ " as a value") (fun () ->
        let params = List.map (fun kind -> (fresh s, kind)) kinds in
        let body = called (name, List.map (fun (v, _) -> C.Var v) params) in
        { C.name = name ^ " as a value"; params = (fresh s, C.Ref) :: params; results = [ result ]; body })
  in
  C.Closure (wrapper, [], mark "")

(* A function that is made for a type. *)
and derived s what ty kinds result body =
  (* "the", so that a function of the program with this name is another one. *)
  let name = named ("the " ^ what) [ ty ] in
  if (not (Hashtbl.mem s.made name)) && grows s.program.types s.deep ("the " ^ what) [ ty ] then without_end s (if String.starts_with ~prefix:"show" what then "text" else what) ty;
  ask s name (fun () ->
      let params = List.map (fun kind -> (fresh s, kind)) kinds in
      { C.name; params; results = [ result ]; body = body (List.map (fun (v, _) -> C.Var v) params) })

(* `made`: cases as a program makes them, State.Open and not Open or a word. *)
and show ?(made = false) ?from s ty value =
  match parts_of s ty with
  | _ when hides_text s.program from ty -> ignore_then s value (C.Str (hidden_text ty))
  | _ when own_text s.program ty <> None -> (
      let id, types = Option.get (own_text s.program ty) in
      let text = called (func s id types, [ value ]) in
      match around_text s.program ty with Some (front, behind) when made -> join [ C.Str front; text; C.Str behind ] | _ -> text)
  | `Basic "I64" -> runtime ("I64_text", [ value ])
  | `Basic "F64" -> runtime ("F64_text", [ value ])
  | `Basic "String" -> library s "String.quoted" [] [ value ]
  | `Basic "Bool" -> C.If (value, C.Str "true", C.Str "false")
  | `Basic "Rune" -> called (derived s "show" ty [ C.Raw ] C.Ref show_rune, [ value ])
  | `Basic "function" -> ignore_then s value (C.Str "function")
  | `Basic _ -> ignore_then s value (C.Str "()")
  | _ -> called (show_function ~made ?from s ty, [ value ])

and show_rune values =
  let rune = List.hd values in
  let special = [ (10, "'\\n'"); (9, "'\\t'"); (13, "'\\r'"); (39, "'\\''"); (92, "'\\\\'") ] in
  List.fold_right
    (fun (code, text) rest -> C.If (equal_int rune (C.Int (Int64.of_int code)), C.Str text, rest))
    special
    (join [ C.Str "'"; runtime ("Rune_text", [ rune ]); C.Str "'" ])

and show_function ?(made = false) ?from s ty =
  let show = show ~made ?from in
  let list first last pieces =
    let rec go = function a :: (_ :: _ as rest) -> a @ (C.Str ", " :: go rest) | [ a ] -> a | [] -> [] in
    join ((C.Str first :: go pieces) @ [ C.Str last ])
  in
  let whole = ty in
  derived s (seen (if made then "show as made" else "show") from) ty [ kind_of s ty ] C.Ref (fun values ->
      let value = List.hd values in
      match parts_of s ty with
      | `Product _ when is_set ty ->
          let item = item_of ty in
          join [ C.Str "Set.from("; show s (Types.array item) (library s "Set.items" [ item ] [ value ]); C.Str ")" ]
      | `Dict (k, v) ->
          let pairs = Types.array (Tuple [ k; v ]) in
          join [ C.Str "Dict.from("; show s pairs (library s "Dict.entries" [ k; v ] [ value ]); C.Str ")" ]
      | `Array item -> library s "Array.showWith" [ item ] [ value; as_value s (shower ~made ?from s item) [ kind_of s item ] C.Ref ]
      | `Product fields ->
          let named = List.exists (fun (name, _) -> name <> "") fields in
          let layout = product_layout s (List.map snd fields) in
          let one i (name, ty) = (if named then [ C.Str (field_text name ^ ": ") ] else []) @ [ show s ty (C.Part (value, i, layout)) ] in
          list (if named then "⟨" else "(") (if named then "⟩" else ")") (List.mapi one fields)
      | `Cases (name, cases) when is_kinds name -> by_case s value cases (fun case (_, parts) -> show s (List.hd parts) (C.Part (value, 1, case_layout s case parts)))
      | `Cases (type_name, cases) ->
          by_case s value cases (fun tag (name, parts) ->
              let name = if made then made_text s.program.types type_name name else word_of s.program.types type_name tag name in
              if parts = [] then C.Str name
              else list (name ^ "(") ")" (List.mapi (fun i ty -> [ show s ty (in_case s whole value tag i parts) ]) parts))
      | `Basic _ -> C.Str "")

(* As in f"{value}": a text or a character as it is. *)
and top_text ?from s ty value =
  match (ty, parts_of s ty) with
  | Con ("String", _), _ -> value
  | Con ("Rune", _), _ -> runtime ("Rune_text", [ value ])
  | _, `Cases (name, cases) when is_kinds name ->
      by_case s value cases (fun case (_, parts) -> top_text ?from s (List.hd parts) (C.Part (value, 1, case_layout s case parts)))
  | _ -> show ?from s ty value

(* The same as a function, for the items of an array. *)
and shower ?(made = false) ?from s ty =
  match parts_of s ty with
  | _ when own_text s.program ty <> None || hides_text s.program from ty ->
      derived s (seen (if made then "show each as made" else "show each") from) ty [ kind_of s ty ] C.Ref (fun values -> show ~made ?from s ty (List.hd values))
  | `Basic _ -> derived s "show each" ty [ kind_of s ty ] C.Ref (fun values -> show s ty (List.hd values))
  | _ -> show_function ~made ?from s ty

and equal s ty a b =
  match parts_of s ty with
  | `Basic "F64" -> C.Op (C.FEqual, [ a; b ])
  | `Basic "String" -> runtime ("String_equal", [ a; b ])
  | `Basic _ -> equal_int a b
  | `Cases _ when wrapped s ty <> None -> equal s (Option.get (wrapped s ty)) a b
  | `Cases (_, cases) when is_enum cases -> equal_int (C.Tag (a, List.length cases)) (C.Tag (b, List.length cases))
  | _ -> called (equal_function s ty, [ a; b ])

and equal_function s ty =
  derived s "equal" ty [ C.Ref; C.Ref ] C.Raw (fun values ->
      let a, b = match values with [ a; b ] -> (a, b) | _ -> assert false in
      let all from layout types =
        match List.mapi (fun i ty -> equal s ty (C.Part (a, i + from, layout)) (C.Part (b, i + from, layout))) types with
        | [] -> truth true
        | first :: rest -> List.fold_left both first rest
      in
      match parts_of s ty with
      | `Dict (k, v) ->
          library s "Dict.equalWith" [ k; v ] [ a; b; as_value s (equaler s v) [ kind_of s v; kind_of s v ] C.Raw ]
      | `Array item -> library s "Array.equalWith" [ item ] [ a; b; as_value s (equaler s item) [ kind_of s item; kind_of s item ] C.Raw ]
      | `Product fields ->
          let types = List.map snd fields in
          all 0 (product_layout s types) types
      | `Cases (_, cases) ->
          C.If (equal_int (C.Tag (a, List.length cases)) (C.Tag (b, List.length cases)), by_case s a cases (fun case (_, parts) -> all 1 (case_layout s case parts) parts), truth false)
      | `Basic _ -> equal s ty a b)

and equaler s ty =
  match parts_of s ty with
  | `Basic _ | `Cases _ ->
      derived s "equal each" ty [ kind_of s ty; kind_of s ty ] C.Raw (function [ a; b ] -> equal s ty a b | _ -> assert false)
  | _ -> equal_function s ty

(* Below 0, 0 or above 0: here always -1, 0 or 1. *)
and compare s ty a b =
  let words less = bind_all s [ a; b ] (function [ a; b ] -> C.If (less a b, C.Int (-1L), less b a) | _ -> assert false) in
  match parts_of s ty with
  | _ when own_function s.program ty "<" <> None -> words (fun a b -> Option.get (own s ty "<" [ a; b ]))
  | `Basic "F64" -> words (fun a b -> C.Op (C.FLess, [ a; b ]))
  | `Basic "String" -> runtime ("String_compare", [ a; b ])
  | `Basic _ -> words (fun a b -> C.Op (C.ILess, [ a; b ]))
  | `Cases ("Descending", [ (_, ([ item ] as parts)) ]) -> compare s item (in_case s ty b 0 0 parts) (in_case s ty a 0 0 parts)
  | `Cases _ when wrapped s ty <> None -> compare s (Option.get (wrapped s ty)) a b
  | `Cases (_, cases) when is_enum cases -> words (fun a b -> C.Op (C.ILess, [ C.Tag (a, List.length cases); C.Tag (b, List.length cases) ]))
  | _ -> called (compare_function s ty, [ a; b ])

and compare_function s ty =
  derived s "compare" ty [ C.Ref; C.Ref ] C.Raw (fun values ->
      let a, b = match values with [ a; b ] -> (a, b) | _ -> assert false in
      (* The first part that is different decides. *)
      let rec all i layout = function
        | [] -> C.Int 0L
        | [ ty ] -> compare s ty (C.Part (a, i, layout)) (C.Part (b, i, layout))
        | ty :: rest ->
            bind s (compare s ty (C.Part (a, i, layout)) (C.Part (b, i, layout))) (fun found ->
                C.If (equal_int found (C.Int 0L), all (i + 1) layout rest, found))
      in
      match parts_of s ty with
      | `Array item ->
          let kind = kind_of s item in
          let each = derived s "compare each" item [ kind; kind ] C.Raw (function [ a; b ] -> compare s item a b | _ -> assert false) in
          library s "Array.compareWith" [ item ] [ a; b; as_value s each [ kind; kind ] C.Raw ]
      | `Product fields -> all 0 (product_layout s (List.map snd fields)) (List.map snd fields)
      | `Cases (_, cases) ->
          bind_all s [ C.Tag (a, List.length cases); C.Tag (b, List.length cases) ] (function
            | [ i; j ] ->
                let same = by_case s a cases (fun case (_, parts) -> all 1 (case_layout s case parts) parts) in
                C.If (equal_int i j, same, C.If (C.Op (C.ILess, [ i; j ]), C.Int (-1L), C.Int 1L))
            | _ -> assert false)
      | _ -> failwith "this type has no order")

(* For backend/runtime/src/sorts.rs, which has 0, 1 and 2 itself: whole numbers, F64 and texts. *)
and order_in_runtime s ty =
  match parts_of s ty with
  | `Basic "F64" -> C.Int 1L
  | `Basic "String" -> C.Int 2L
  | `Basic _ -> C.Int 0L
  | `Cases (name, _) when name <> "Descending" && wrapped s ty <> None -> order_in_runtime s (Option.get (wrapped s ty))
  | _ ->
      let kind = kind_of s ty in
      C.Closure (derived s (String.sub C.for_the_runtime 4 (String.length C.for_the_runtime - 4)) ty [ kind; kind ] C.Raw (function [ a; b ] -> compare s ty a b | _ -> assert false), [], mark "")

(* What stands below a type for a sign. *)
and own s ty name values = Option.map (fun (id, types) -> own_call s id types values) (own_function s.program ty name)

(* In place, if it only works with numbers: Cents(a) + Cents(b) ← Cents(a + b) then costs the same as a + b. *)
and own_call s id types values =
  let f = Hashtbl.find s.program.functions id in
  let vars = List.combine f.types types in
  let left = ref 12 in
  let is_number (e : expr) = match concrete vars e.ty with Con (("I64" | "F64" | "Rune" | "Bool"), _) -> true | _ -> false in
  let rec is_small (e : expr) =
    decr left;
    !left >= 0
    && (match e.e with
       | Int _ | Arithmetic _ | Negative _ | ToFloat _ -> is_number e
       | Compare (_, a, _) -> is_number a
       | Float _ | Bool _ | Rune _ | Local _ | Case _ | Product _ | Part _ | If _ | Let _ -> true
       | _ -> false)
    && List.for_all is_small (children e)
  in
  match the_body f with
  | Some body when is_small body ->
      let rec go env = function
        | (pattern, _) :: rest, value :: left -> take env pattern value (fun env -> go env (rest, left))
        | _ -> lower env body
      in
      bind_all s values (fun values -> go { s; vars; locals = Names.empty; range = None; known = []; read = None; told = false; trusted = false; finite = stays_finite f.id; name = id; stops_as = own_place f; library = C.in_library f.at; itself = None } (f.params, values))
  | _ -> called (func s id types, values)

(* total + item for each item, from the 0 of the type on. *)
and sum_of s ty xs =
  let the name values = Option.get (own s ty name values) in
  let loop = named "the sum" [ ty ] in
  let make () =
    let xs = fresh s and i = fresh s and total = fresh s in
    let rest = called (loop, [ C.Var xs; C.Op (C.IAdd, [ C.Var i; C.Int 1L ]); the "+" [ C.Var total; C.Item (C.Var xs, C.Var i, kind_of s ty) ] ]) in
    { C.name = loop; params = [ (xs, C.Ref); (i, C.Raw); (total, kind_of s ty) ]; results = [ kind_of s ty ]; body = C.If (C.Op (C.ILess, [ C.Var i; C.Length (C.Var xs) ]), rest, C.Var total) }
  in
  called (ask s loop make, [ xs; C.Int 0L; the "0" [] ])

(* Goes on with a hash that is there already. *)
and hash s ty start value =
  match parts_of s ty with
  | `Basic "String" -> runtime ("mix", [ start; runtime ("String_hash", [ value ]) ])
  | `Basic _ -> runtime ("mix", [ start; value ])
  | _ -> called (hash_function s ty, [ start; value ])

and hash_function s ty =
  derived s "hash" ty [ C.Raw; kind_of s ty ] C.Raw (fun values ->
      let start, value = match values with [ a; b ] -> (a, b) | _ -> assert false in
      let all start from layout types =
        snd (List.fold_left (fun (i, start) ty -> (i + 1, hash s ty start (C.Part (value, i, layout)))) (from, start) types)
      in
      match parts_of s ty with
      | `Array item ->
          let kinds = [ C.Raw; kind_of s item ] in
          let each = derived s "hash each" item kinds C.Raw (function [ a; b ] -> hash s item a b | _ -> assert false) in
          let length = runtime ("mix", [ start; C.Length value ]) in
          library s "Array.hashWith" [ item ] [ value; length; as_value s each kinds C.Raw ]
      | `Product _ when is_set ty ->
          (* Added up, so that the order does not count. *)
          let item = item_of ty in
          let kinds = [ C.Raw; kind_of s item ] in
          let add = function [ sum; one ] -> C.Op (C.IAdd, [ sum; hash s item (C.Int 1L) one ]) | _ -> assert false in
          let each = as_value s (derived s "hash and add" item kinds C.Raw add) kinds C.Raw in
          runtime ("mix", [ start; library s "Array.hashWith" [ item ] [ library s "Set.items" [ item ] [ value ]; C.Int 0L; each ] ])
      | `Product fields ->
          let types = List.map snd fields in
          all start 0 (product_layout s types) types
      | `Cases (_, cases) ->
          by_case s value cases (fun i (_, parts) ->
              let start = runtime ("mix", [ start; C.Int (Int64.of_int i) ]) in
              match wrapped s ty with Some part -> hash s part start value | None -> all start 1 (case_layout s i parts) parts)
      | `Dict _ -> failwith "a Dict is no key"
      | `Basic _ -> hash s ty start value)

and tagged s ty tag parts = if parts = [] then C.Plain tag else if wrapped s ty <> None then List.hd parts else C.Object (true, C.Int (Int64.of_int tag) :: parts, mark (type_word ty))

(* ---- patterns ---- *)

(* The first name of a variable counts, but one of the program before one of the library: the state of a fold gets its name from the lambda. *)
and name_told env (told : C.told) v name ty =
  let better = match C.Table.find_opt told.names v with None -> true | Some old -> old.from_library && not env.library in
  if better then C.Table.replace told.names v { name; ty = Type ty; from_library = env.library }

(* Goes on with `body` if the value fits, and to `other` if not. `value` is a variable. If `other` is `take`'s, it is known
   to fit, and there are no tests. *)
and fits env pattern value other body =
  let s = env.s in
  let sure = other = C.(Stop no_test) in
  let choose condition yes = if sure then yes else C.If (condition, yes, other) in
  let test condition = choose condition (body env) in
  match pattern.p with
  | PAny -> body env
  | PName name ->
      (match value with C.Var v -> C.tell (fun told -> if name.[0] <> '?' then name_told env told v name (concrete env.vars pattern.pty)) | _ -> ());
      body { env with locals = Names.add name value env.locals }
  | POr _ when names pattern <> [] ->
      (* Alternatives inside of others side by side: one inside of the other, the code would double and more at each level. *)
      let parts = choices pattern in
      (* First which alternative fits, the first one that does. Then each name gets its value from there, so that the body stands here only once. *)
      let rec which i = function
        | [ _ ] when sure -> C.Int (Int64.of_int i)
        | part :: rest -> C.If (fits env part value (truth false) (fun _ -> truth true), C.Int (Int64.of_int i), which (i + 1) rest)
        | [] -> C.Int (-1L)
      in
      bind s (which 0 parts) (fun chosen ->
          let value_of name =
            let from part = take env (only name part) value (fun env -> Names.find name env.locals) in
            let rec go i = function
              | [] -> assert false
              | [ last ] -> from last
              | part :: rest -> C.If (equal_int chosen (C.Int (Int64.of_int i)), from part, go (i + 1) rest)
            in
            go 0 parts
          in
          let rec bind_names env = function
            | [] -> body env
            | name :: rest -> bind s (value_of name) (fun own -> bind_names { env with locals = Names.add name own env.locals } rest)
          in
          let inside = bind_names env (names pattern) in
          choose (C.Op (C.ILessEqual, [ C.Int 0L; chosen ])) inside)
  | POr parts ->
      let any = List.fold_right (fun part rest -> C.If (fits env part value (truth false) (fun _ -> truth true), truth true, rest)) parts (truth false) in
      test any
  | PInt n -> test (equal_int value (C.Int n))
  | PRange (low, high) ->
      test (both (C.Op (C.ILessEqual, [ C.Int low; value ])) (C.Op (C.ILessEqual, [ value; C.Int high ])))
  | PText t -> test (runtime ("String_equal", [ value; C.Str t ]))
  | PCase (tag, _) when look pattern.pty = bool -> test (equal_int value (C.Int (Int64.of_int tag)))
  | PCase (tag, parts) ->
      let ty = concrete env.vars pattern.pty in
      let cases = match parts_of s ty with `Cases (_, cases) -> cases | _ -> assert false in
      let inside = if wrapped s ty <> None then parts_fit env [ (List.hd parts, value) ] other body else words env 1 (case_layout s tag (snd (List.nth cases tag))) parts value other body in
      if List.length cases = 1 then inside else choose (equal_int (C.Tag (value, List.length cases)) (C.Int (Int64.of_int tag))) inside
  | PProduct parts -> words env 0 (layout_of s (concrete env.vars pattern.pty)) parts value other body
  | PArray (before, rest, after) ->
      let b = List.length before and a = List.length after in
      let size = C.Int (Int64.of_int (a + b)) in
      let item = match concrete env.vars pattern.pty with Con (_, [ item ]) -> kind_of s item | _ -> assert false in
      bind s (C.Length value) (fun length ->
          let from_end i = C.Op (C.ISub, [ length; C.Int (Int64.of_int (a - i)) ]) in
          let items =
            List.mapi (fun i p -> (p, C.Item (value, C.Int (Int64.of_int i), item))) before
            @ List.map
                (fun p -> (p, runtime ("Array_slice", [ value; C.Int (Int64.of_int b); C.Op (C.ISub, [ length; C.Int (Int64.of_int a) ]) ])))
                (Option.to_list rest)
            @ List.mapi (fun i p -> (p, C.Item (value, from_end i, item))) after
          in
          let enough = if rest = None then equal_int length size else C.Op (C.ILessEqual, [ size; length ]) in
          choose enough (parts_fit env items other body))

and words env from layout parts value other body =
  C.tell (fun told ->
      let name i (p : pattern) = match (value, p.p) with
        | C.Var v, PName name when not (env.library || name.[0] = '?') -> C.Table.add told.parts v (i + from, { C.name; ty = Type (concrete env.vars p.pty); from_library = false })
        | _ -> ()
      in
      List.iteri name parts);
  parts_fit env (List.mapi (fun i p -> (p, C.Part (value, i + from, layout))) parts) other body

(* Of a tuple or a record. *)
(* Field i of a record or a tuple. *)
and part_of s ty value i = match value with C.Object (_, words, mark) when mark == in_parts -> List.nth words i | _ -> C.Part (value, i, layout_of s ty)

and layout_of s ty =
  match Hashtbl.find_opt s.layouts ty with
  | Some layout -> layout
  | None ->
      let layout =
        match ty with
        | Tuple parts -> product_layout s parts
        | Con (name, arguments) -> (
            match shape s.program.types name arguments with Record fields -> product_layout s (List.map snd fields) | _ -> assert false)
        | _ -> assert false
      in
      Hashtbl.replace s.layouts ty layout;
      layout

and parts_fit env parts other body =
  match parts with
  | [] -> body env
  | ({ p = PAny; _ }, _) :: rest -> parts_fit env rest other body
  | (pattern, value) :: rest ->
      bind env.s value (fun value -> fits env pattern value other (fun env -> parts_fit env rest other body))

(* Where the pattern is known to fit: of a parameter, a binding, or the last case. *)
and take env pattern value body = fits env pattern value C.(Stop no_test) body

(* Goes on with `body` and the names that the condition binds if it is true, and to `other` if not. `other` stands there several
   times, so it is a jump or a plain value. *)
and holds env test other body =
  match test.e with
  | Is (value, pattern) -> bind env.s (lower env value) (fun value -> fits env pattern value other body)
  | If (a, b, { e = Bool false; _ }) when bound_by a <> [] || bound_by b <> [] -> holds env a other (fun env -> holds env b other body)
  | _ -> C.If (lower env test, body env, other)

(* An arm with a guard and several alternatives: if the guard says no for one that fits, the next one is tried. The guard stands here
   once for each, but the body only once. So the alternative that is taken hands on its names in an object, a case 1; a case 0
   says that there is none. *)
and guarded env choices guard value body other =
  let s = env.s in
  let all = bound (List.hd choices) @ bound_if guard in
  let layout = case_layout s 1 (List.map (fun (_, ty) -> concrete env.vars ty) all) in
  let rec try_each = function
    | [] -> C.Plain 0
    | pattern :: rest ->
        let next = fresh s in
        let found env = tagged s unit 1 (List.map (fun (name, _) -> Names.find name env.locals) all) in
        C.Block (next, fits env pattern value (C.Jump next) (fun env -> holds env guard (C.Jump next) found), try_each rest)
  in
  bind s (try_each choices) (fun found ->
      let rec take_out i env = function
        | [] -> lower env body
        | (name, _) :: rest -> bind s (C.Part (found, i, layout)) (fun own -> take_out (i + 1) { env with locals = Names.add name own env.locals } rest)
      in
      C.If (equal_int (C.Tag (found, 2)) (C.Int 1L), take_out 1 env all, other))

(* ---- expressions ---- *)

(* For Explain: the last place in a value. If two begin at the same place, that of the shorter one. What holds whole lines, as let, says nothing. *)
and told_end told e =
  match e.e with
  | Let _ | If _ | Match _ | Return _ | Local _ -> ()
  | _ ->
      let rec last (at : Syntax.pos) e = List.fold_left last (if e.pos.file = at.file && Stdlib.compare (e.pos.line, e.pos.col) (at.line, at.col) > 0 then e.pos else at) (children e) in
      let found = last e.pos e in
      (match Hashtbl.find_opt told.C.ends e.pos with
      | Some old when Stdlib.compare (old.line, old.col) (found.line, found.col) <= 0 -> ()
      | _ -> Hashtbl.replace told.C.ends e.pos found)

and lower env e : C.exp =
  let around = !here and beyond = !outside in
  here := e.pos;
  C.tell (fun told -> if not (C.in_library e.pos) && (C.in_library beyond || told.around beyond = told.around e.pos) then outside := e.pos);
  C.tell (fun told -> if not (C.in_library e.pos) then told_end told e);
  let made = lower_here env e in
  here := around;
  outside := beyond;
  made

and lower_here env e : C.exp =
  let s = env.s in
  let type_of (e : expr) = concrete env.vars e.ty in
  match e.e with
  | Int n -> (
      match type_of e with
      | Con ("F64", _) -> C.Int (Int64.bits_of_float (Int64.to_float n))
      | Con (("I64" | "Rune"), _) -> C.Int n
      | ty -> Option.value (own s ty (Int64.to_string n) []) ~default:(C.Int n))
  | Float x -> C.Int (Int64.bits_of_float x)
  | Text t -> C.Str t
  | Rune r -> C.Int (Int64.of_int r)
  | Bool b -> truth b
  | Unit -> C.Int 0L
  | Join pieces -> ( match pieces with [] -> C.Str "" | _ -> join (List.map (lower env) pieces))
  (* A text is itself. Nothing may stand around it, or a call in the last place is no loop any more. *)
  | Show value when type_of value = Con ("String", []) -> lower env value
  | Show value -> bind s (lower env value) (top_text ?from:(view s e.pos) s (type_of value))
  | Local name ->
      let value = value_of env name in
      (match value with C.Var v -> C.tell (fun told -> C.Table.add told.read_at v e.pos) | _ -> ());
      value
  | Global (id, types) ->
      let kinds, result = match type_of e with Fun (params, result) -> (List.map (kind_of s) params, kind_of s result) | _ -> assert false in
      let types = List.map (concrete env.vars) types in
      if requires_when_built (Hashtbl.find s.program.functions id) = [] && not (in_name_of_caller id) then as_value s (func s id types) kinds result
      else
        (* Who calls it later cannot be blamed: it is the place where it is handed on that the message names. *)
        let name = Printf.sprintf "%s, handed on, %s" (named id types) (match place_in env e.pos with C.Message text -> text | _ -> failwith "a place that is only an argument") in
        let make () =
          let params = List.map (fun kind -> (fresh s, kind)) kinds in
          { C.name; params; results = [ result ]; body = call env e.pos id types (List.map (fun (v, _) -> C.Var v) params) }
        in
        as_value s (ask s name make) kinds result
  | Constant name -> (
      match Hashtbl.find s.program.constants name with
      | { e = Int _ | Float _ | Text _ | Rune _ | Bool _; _ } as literal -> lower env literal
      | value ->
          let own = "constant " ^ name in
          let result = kind_of s (concrete [] value.ty) in
          let make () =
            let value = lower { env with vars = []; locals = Names.empty; known = []; finite = false; name = own; stops_as = None } value in
            { C.name = own; params = []; results = [ result ]; body = C.Once (name, value, result) }
          in
          called (ask s own make, []))
  | Case (tag, parts) -> tagged s (type_of e) tag (List.map (lower env) parts)
  | Product parts -> let parts = List.map (lower env) parts in C.Object (false, parts, mark (type_word (type_of e)))
  | Part (value, i) -> part_of s (type_of value) (lower env value) i
  | Array items -> array env (match type_of e with Con (_, [ item ]) -> items_flag s item | _ -> assert false) items
  | (Index ({ e = Local own; _ }, i) | Call ({ e = Global ("Array.at", _); _ }, [ { e = Local own; _ }; i ])) when items_of env own <> None -> (
      match env.read with
      | Some item -> whole_of s item
      | None ->
          let source = Option.get (items_of env own) in
          bind s (lower env i) (fun i ->
              let count = count_of source in
              let inside = both (C.Op (C.ILessEqual, [ C.Int 0L; i ])) (C.Op (C.ILess, [ i; count ])) in
              let outside = C.StopNumbers (C.Message (place s e.pos ^ "index "), i, " is out of bounds, the length is ", count, "") in
              C.If (inside, item s source i ~skip:(fun () -> failwith "nothing is left out here") (whole_of s), outside)))
  | Index ({ e = Local own; _ }, i) when is_range env own ->
      let _, low, count = Option.get env.range in
      bind s (lower env i) (fun i ->
          let inside = both (C.Op (C.ILessEqual, [ C.Int 0L; i ])) (C.Op (C.ILess, [ i; count ])) in
          C.If (inside, C.Op (C.IAdd, [ low; i ]), C.StopNumbers (C.Message (place s e.pos ^ "index "), i, " is out of bounds, the length is ", count, "")))
  | Index (xs, i) ->
      bind_all s [ lower env xs; lower env i ] (function
        | [ xs; i ] ->
            bind s (C.Length xs) (fun length ->
                let inside = both (C.Op (C.ILessEqual, [ C.Int 0L; i ])) (C.Op (C.ILess, [ i; length ])) in
                C.If (inside, C.Item (xs, i, kind_of s (type_of e)), C.StopNumbers (C.Message (place s e.pos ^ "index "), i, " is out of bounds, the length is ", length, "")))
        | _ -> assert false)
  | Call ({ e = Global (id, types); _ }, { e = Local own; _ } :: rest) when is_range env own -> (
      let _, low, count = Option.get env.range in
      match (id, rest) with
      | "Array.length", _ -> count
      | _ -> with_place env e.pos id (over_range s id (List.map (concrete env.vars) types)) (low :: count :: List.map (lower env) rest))
  | Call ({ e = Global ("Array.length", _); _ }, [ { e = Local own; _ } ]) when items_of env own <> None -> count_of (Option.get (items_of env own))
  (* x ∈ ['a', 'b'] is x = 'a' ∨ x = 'b', as in a match. *)
  | Call ({ e = Global ("Array.contains", [ item ]); _ }, [ xs; x ]) when literals s xs <> None ->
      let ty = concrete env.vars item in
      let any test = List.fold_right (fun item rest -> C.If (test item, truth true, rest)) (Option.get (literals s xs)) (truth false) in
      let tag_of (item : expr) = match item.e with Case (tag, _) -> tag | _ -> assert false in
      bind s (lower env x) (fun x ->
          match parts_of s ty with
          | `Cases (_, cases) when is_enum cases -> bind s (C.Tag (x, List.length cases)) (fun tag -> any (fun item -> equal_int tag (C.Int (Int64.of_int (tag_of item)))))
          | _ -> any (fun item -> equal s ty x (lower env item)))
  (* Only room: how many there are is not known yet. *)
  | Call ({ e = Global ("Array.withRoom", types); _ }, [ { e = Call (_, [ { e = Local own; _ } ]); _ } ]) when Option.fold ~none:false ~some:leaves_out (items_of env own) ->
      call env e.pos "Array.withRoom" (List.map (concrete env.vars) types) [ C.Int 0L ]
  | Call ({ e = Global (id, types); _ }, arguments) when List.exists (fun (a : expr) -> match a.e with Local own -> by_name own env.known <> None | _ -> false) arguments && is_copied s id ->
      joined env e.pos id (List.map (concrete env.vars) types) arguments
  | Call ({ e = Local own; _ }, arguments) when by_name own env.known <> None -> (
      match List.assoc own env.known with
      | { what = Function f; _ } -> applied s f (List.map (given_of env) arguments) (whole_of s)
      | _ -> assert false)
  | Call ({ e = Global ("Array.sum", [ item ]); _ }, [ first ]) when Ranges.ends first = None && sum_of_items env item <> None && items_can_go env (Option.get (sum_of_items env item)) first [] ->
      joined env e.pos (Option.get (sum_of_items env item)) [] [ first ]
  | Call ({ e = Global (id, types); _ }, first :: rest) when Ranges.ends first = None && items_can_go env id first rest ->
      joined env e.pos id (List.map (concrete env.vars) types) (first :: rest)
  (* As in `call`: into the array itself. *)
  | Call ({ e = Global (("Array.eachItem" as id), types); _ }, [ xs; ({ e = Lambda _; _ } as f) ])
    when !joins && List.mem (List.map (concrete env.vars) types) [ [ i64; i64 ]; [ f64; f64 ] ] && not (Joined.chain ~gives:s.gives xs <> None && items_can_go env id xs [ f ]) ->
      joined env e.pos "Array.renewItems" [ concrete env.vars (List.hd types) ] [ xs; f; { e = Int 0L; ty = i64; pos = e.pos } ]
  | Call ({ e = Global (id, types); _ }, (_ :: rest as all)) when !joins && Joined.has_function ~in_place:s.in_place ~goes:s.goes ~goes_through:s.goes_through ~gives:s.gives id rest && is_copied s id ->
      joined env e.pos id (List.map (concrete env.vars) types) all
  | Call ({ e = Global (id, types); _ }, first :: rest) when Ranges.ends first <> None && (Ranges.is_known id || s.goes_through id) ->
      let which, low, high = Option.get (Ranges.ends first) in
      bind_all s [ lower env low; lower env high ] (function
        | [ low; high ] ->
            let library pos id values = with_place env pos id (func s id []) values in
            bind s (library first.pos (Ranges.count which) [ low; high ]) (fun count ->
                if id = "Array.length" then count
                else if id = "Array.sum" then library e.pos "I64.sumOfRange" [ low; count ]
                else if id = "Array.contains" then library e.pos "I64.isWithin" (low :: count :: List.map (lower env) rest)
                else with_place env e.pos id (over_range s id (List.map (concrete env.vars) types)) (low :: count :: List.map (lower env) rest))
        | _ -> assert false)
  | Call ({ e = Global (id, types); _ }, arguments) -> call env e.pos id (List.map (concrete env.vars) types) (List.map (lower env) arguments)
  (* Not by address, so that in the last place it is a loop. *)
  | Call ({ e = Local name; _ }, arguments) when Option.map fst env.itself = Some name ->
      called (snd (Option.get env.itself), Names.find name env.locals :: List.map (lower env) arguments)
  | Call (f, arguments) -> C.Apply (lower env f, List.map (lower env) arguments, kind_of s (type_of e), place_for_explain ())
  | Lambda (params, body) -> lambda env params body e.pos
  | Itself (own, { e = Lambda (params, body); _ }) -> lambda ~own env params body e.pos
  | Itself _ -> assert false
  | Is _ -> holds env e (truth false) (fun _ -> truth true)
  | If (test, yes, no) when bound_by test <> [] ->
      let next = fresh s in
      C.Block (next, holds env test (C.Jump next) (fun env -> lower env yes), lower env no)
  (* What is known here already leaves nothing of the other side: Array.hasMadeOrder. *)
  | If (test, yes, no) -> ( match lower env test with C.Int n -> lower env (if n = 0L then no else yes) | test -> let yes = lower env yes in C.If (test, yes, lower env no))
  | Let (pattern, value, body) -> bind s (lower env value) (fun value -> take env pattern value (fun env -> lower env body))
  | Match (value, arms) ->
      bind s (lower env value) (fun value ->
          let rec go = function
            | [] -> C.Stop "no case fits"
            | (arm : arm) :: rest ->
                let always = arm.guard = None && (match arm.pattern.p with PAny | PName _ -> true | _ -> rest = []) in
                (* The checker knows that the cases cover everything, so the last one needs no test. *)
                let choices = if arm.guard = None then [] else choices arm.pattern in
                if always then take env arm.pattern value (fun env -> lower env arm.body)
                else if List.length choices > 1 then guarded env choices (Option.get arm.guard) value arm.body (go rest)
                else
                  let next = fresh s in
                  let first =
                    fits env arm.pattern value (C.Jump next) (fun env ->
                        match arm.guard with
                        | None -> lower env arm.body
                        | Some guard -> holds env guard (C.Jump next) (fun env -> lower env arm.body))
                  in
                  C.Block (next, first, go rest)
          in
          go arms)
  | Arithmetic (FloorDiv, a, b) -> call env e.pos "I64.floorDiv" [] [ lower env a; lower env b ]
  | Arithmetic (op, a, b) when (match type_of a with Con (("I64" | "F64"), _) -> false | _ -> true) ->
      Option.get (own s (type_of a) (Syntax.operator op) [ lower env a; lower env b ])
  | Arithmetic (op, a, b) -> (
      let float = type_of a = f64 in
      let a = lower env a and b = lower env b in
      let at = place_in env e.pos in
      let checked op = if float then None else Some (C.Checked (op, a, b, at)) in
      let finite op = if env.finite then C.Op (op, [ a; b ]) else C.Finite (C.Op (op, [ a; b ]), at) in
      match op with
      | Add -> Option.value (checked C.CAdd) ~default:(finite C.FAdd)
      | Sub -> Option.value (checked C.CSub) ~default:(finite C.FSub)
      | Mul -> Option.value (checked C.CMul) ~default:(finite C.FMul)
      | Div | FloorDiv ->
          bind_all s [ a; b ] (function
            | [ a; b ] ->
                C.If (C.Op (C.FEqual, [ b; C.Int 0L ]), stop_at at "division by zero", C.Finite (C.Op (C.FDiv, [ a; b ]), at))
            | _ -> assert false))
  | Compare (op, a, b) -> (
      let ty = type_of a in
      let ordered integer floating a b =
        match ty with
        | Con (("I64" | "Rune"), _) -> C.Op (integer, [ a; b ])
        | Con ("F64", _) -> C.Op (floating, [ a; b ])
        | _ when own_function s.program ty "<" <> None ->
            (* a ≤ b is: not b < a. One call, and with a < that is no proper order the evaluator gives the same. *)
            let less a b = Option.get (own s ty "<" [ a; b ]) in
            if integer = C.ILess then less a b else negate (less b a)
        | _ -> C.Op (integer, [ compare s ty a b; C.Int 0L ])
      in
      let compared a b =
        match op with
        | Eq -> equal s ty a b
        | Ne -> negate (equal s ty a b)
        | Lt -> ordered C.ILess C.FLess a b
        | Le -> ordered C.ILessEqual C.FLessEqual a b
        | Gt -> ordered C.ILess C.FLess b a
        | Ge -> ordered C.ILessEqual C.FLessEqual b a
      in
      (* Both have a name first, so that turning a > b into b < a does not change which one is worked out first. *)
      bind_all s [ lower env a; lower env b ] (function [ a; b ] -> compared a b | _ -> assert false))
  | Negative value when own s (type_of value) "0" [] <> None ->
      let ty = type_of value in
      let value = lower env value in
      Option.get (match own s ty Syntax.own_negative [ value ] with Some found -> Some found | None -> own s ty "-" [ Option.get (own s ty "0" []); value ])
  | Negative value ->
      if type_of value = f64 then C.Op (C.FNegative, [ lower env value ])
      else C.Checked (C.CSub, C.Int 0L, lower env value, place_in env e.pos)
  | ToFloat value -> C.Op (C.FromInt, [ lower env value ])
  | Try value ->
      (* Err is case 1, and it looks the same whatever the good value would be. *)
      let good = case_layout s 0 [ type_of e ] and bad = case_layout s 1 [ (match type_of value with Con (_, [ _; bad ]) -> bad | _ -> assert false) ] in
      bind s (lower env value) (fun value -> C.If (equal_int (C.Tag (value, 2)) (C.Int 0L), C.Part (value, 1, good), C.Return (C.Case (value, bad))))
  | Return value -> C.Return (lower env value)
  (* `start` has taken them out. *)
  | Keeps { value; _ } -> lower env value

and array env flag items =
  let rec go start = function
    | [] -> start
    | One x :: rest -> go (runtime ("Array_push", [ start; lower env x ])) rest
    | Spread xs :: rest -> go (runtime ("Array_append", [ start; lower env xs ])) rest
  in
  let rec leading found = function One x :: rest -> leading (lower env x :: found) rest | rest -> (List.rev found, rest) in
  match items with
  | Spread xs :: rest -> go (lower env xs) rest
  | _ ->
      let first, rest = leading [] items in
      go (C.Array (first, flag, mark "")) rest

(* The first word is the code, the others are what it takes along. `own`: the name by which it calls itself. That is no word of the
   object, which would hold itself for ever: whoever calls it hands it over anyway. *)
and lambda ?own:itself env params (body : expr) pos =
  let s = env.s in
  let body_type = body.ty in
  let bound = List.concat_map (fun (p, _) -> names p) params in
  let read = List.rev (free (Option.to_list itself @ bound) [] body) in
  let name = Printf.sprintf "%s, function in line %d #%d" env.name pos.line (fresh s) in
  let kind ty = kind_of s (concrete env.vars ty) in
  let along = List.map (fun (own, (ty, read)) -> (own, taken_along env own (concrete env.vars ty) read)) read in
  let taken = List.concat_map (fun (_, tree) -> leaves tree) along in
  (* Within a function that got a place as an argument, it goes along as the last value. *)
  let place = match env.stops_as with Some (C.Var _ as at) -> [ at ] | _ -> [] in
  let inside = layout ((C.Raw :: List.map snd taken) @ List.map (fun _ -> C.Raw) place) in
  let make () =
    let self = fresh s in
    let own = List.map (fun _ -> fresh s) params in
    let word i = C.Part (C.Var self, i, inside) in
    let load env body =
      bind_all s (List.mapi (fun i _ -> word (i + 1)) taken) (fun words ->
          let left = ref words in
          let next _ = match !left with word :: rest -> left := rest; word | [] -> assert false in
          let locals = List.fold_left (fun locals (own, tree) -> Names.add own (put_together next tree) locals) env.locals along in
          let env = { env with locals } in
          if place = [] then body env else bind s (word (List.length taken + 1)) (fun at -> body { env with stops_as = Some at }))
    in
    let rec open_params env params own body =
      match (params, own) with
      | (pattern, _) :: params, v :: own -> take env pattern (C.Var v) (fun env -> open_params env params own body)
      | _ -> body env
    in
    let inner =
      match itself with
      | Some own -> { env with locals = Names.singleton own (C.Var self); known = []; name; itself = Some (own, name) }
      | None -> { env with locals = Names.empty; known = []; name }
    in
    let body = load inner (fun env -> open_params env params own (fun env -> lower env body)) in
    { C.name; params = (self, C.Ref) :: List.map2 (fun v (_, ty) -> (v, kind ty)) own params; results = [ kind body_type ]; body }
  in
  C.Closure (ask s name make, List.map fst taken @ place, mark "")

(* What a function takes along of the local `own`: the value and its kind, or a record of which only some fields go along. *)
and taken_along env own ty read =
  let s = env.s in
  let rec go value whole read =
    match (read, parts_of s whole) with
    | Fields fields, `Product types ->
        let word i (_, ty) = Option.map (fun read -> go (part_of s whole value i) ty read) (List.assoc_opt i fields) in
        Some_of (List.mapi word types)
    | _ -> Whole (value, kind_of s whole)
  in
  if by_name own env.known <> None then Whole (value_of env own, kind_of s ty)
  else
  let value = value_of env own in
  let tree = go value ty read in
  let is_in_parts = match value with C.Object (_, _, mark) -> mark == in_parts | _ -> false in
  if is_in_parts || List.compare_length_with (leaves tree) most_fields <= 0 || leaves_an_array s ty read then tree else Whole (value, kind_of s ty)

(* Does it hold an array that is not read here? Whoever took all of it along would hold this array too, and a write to it would copy it. *)
and leaves_an_array s ty read =
  let seen = Hashtbl.create 16 in
  let rec holds ty =
    (not (Hashtbl.mem seen ty))
    &&
    match parts_of s ty with
    | `Array _ | `Dict _ -> true
    | `Product types -> Hashtbl.replace seen ty (); List.exists (fun (_, ty) -> holds ty) types
    | `Cases (_, cases) -> Hashtbl.replace seen ty (); List.exists (fun (_, parts) -> List.exists holds parts) cases
    | `Basic _ -> false
  in
  let rec left ty read =
    match (read, parts_of s ty) with
    | Fields fields, `Product types -> List.exists Fun.id (List.mapi (fun i (_, ty) -> match List.assoc_opt i fields with Some read -> left ty read | None -> holds ty) types)
    | _ -> false
  in
  left ty read

and value_of env name =
  match by_name name env.known with
  | None -> Names.find name env.locals
  | Some { what = Function (Written (there, f)); _ } -> lower there f
  | Some { what = Function (Value (f, _)); _ } -> f
  | Some { what = Items _; _ } -> failwith "this array is not made"

(* ---- functions ---- *)

(* A call of `name`, which was made for the function `id`. *)
and with_place env pos id name arguments = called (name, if in_name_of_caller id then arguments @ [ place_in env pos ] else arguments)

and call env pos id types arguments =
  match (id, arguments) with
  | ("Array.length" | "String.byteLength"), [ x ] -> C.Length x
  | ("Rune.codePoint" | "Rune.of"), [ rune ] -> rune
  | "F64.from", [ n ] -> C.Op (C.FromInt, [ n ])
  (* x // 7 cannot divide by zero and needs no place for that. In place of the call the processor's division goes too, since the 7 is known. *)
  | ("I64.floorDiv" | "I64.modulo"), [ a; C.Int n ] when n <> 0L && n <> -1L ->
      let f = Derived.find env.s.program id [] in
      let rec go inner = function
        | (pattern, _) :: rest, value :: left -> take inner pattern value (fun inner -> go inner (rest, left))
        | _ -> lower inner (Option.get (the_body f))
      in
      bind env.s a (fun a -> go { env with vars = []; locals = Names.empty; range = None; known = []; read = None; told = false; trusted = false; finite = false; name = id; library = C.in_library f.at; itself = None; stops_as = Some (place_in env pos) } (f.params, [ a; C.Int n ]))
  (* Numbers of the same type: into the array itself, which is copied first if somebody else still has it. *)
  | "Array.eachItem", [ xs; f ] when List.mem types [ [ i64; i64 ]; [ f64; f64 ] ] -> library env.s "Array.renewItems" [ List.hd types ] [ xs; f; C.Int 0L ]
  | _ -> (
      let s = env.s in
      let f = Derived.find s.program id types in
      let go arguments =
        match the_body f with
        | Some _ when Syntax.is_unnamed (String.sub id (1 + Option.value ~default:(-1) (String.rindex_opt id '.')) 1) -> own_call s id types arguments
        | Some _ -> with_place env pos id (func s id types) arguments
        (* Stands in place, no call. *)
        | None ->
            (* What the library says itself, as in must, says enough without the name. *)
            let at = match env.stops_as with Some (C.Message _) when id = ".stop" && not env.told -> C.Message "" | _ -> place_in env pos in
            bind_all s arguments (primitive s at id types)
      in
      if requires_when_built f = [] then go arguments
      else bind_all s arguments (fun values -> ignore_then s (called (owed s f types, place_in env pos :: values)) (go values)))

and division s at id a b =
  bind_all s [ a; b ] (function
    | [ a; b ] ->
        let quotient = id = "I64.quotient" in
        let usual = C.Op ((if quotient then C.IQuotient else C.IRemainder), [ a; b ]) in
        (* The processor cannot divide the smallest number by -1. *)
        let minus = if quotient then C.Checked (C.CSub, C.Int 0L, a, at) else C.Int 0L in
        let usual = match b with C.Int n when n <> -1L -> usual | _ -> C.If (equal_int b (C.Int (-1L)), minus, usual) in
        let zero = stop_at at "division by zero" in
        (match b with C.Int n when n <> 0L -> usual | _ -> C.If (equal_int b (C.Int 0L), zero, usual))
    | _ -> assert false)

(* The name of a function for these types. *)
and func s id types =
  let before = s.from in
  s.from <- (if types = [] then None else if before = None then Some (place_of_program s, id, types) else before);
  Fun.protect ~finally:(fun () -> s.from <- before) (fun () -> copy_of s id types)

and copy_of s id types =
  let f = Derived.find s.program id types in
  (* Not before it is known that the types are not too large: a name can have 810,000 parts in it. *)
  let name = lazy (named id types) in
  (* Each set of types gets a copy, so without this a function that calls itself with a larger type each time would be made for ever. *)
  if types <> [] && (List.exists is_too_large types || not (Hashtbl.mem s.made (Lazy.force name))) && grows s.program.types s.deep id types then
    if f.at.file = "library" then without_end s id (List.hd types)
    else (
      let first, asked = match s.from with Some (pos, first, types) -> ([ first ], if first = id then (pos, id, types) else (place_of_program s, id, types)) | None -> ([], (place_of_program s, id, types)) in
      let without_end id =
        Syntax.error (Hashtbl.find s.program.functions id).at "%s calls itself, or what leads back to it, with a larger type each time, and no code can be made for types without end" (Scope.title id)
      in
      match calls_itself_with_more s (id :: first) with
      | Some id -> without_end id
      | None when List.exists (Types.has_no_end s.program.types) types -> without_end id
      | None -> let pos, id, types = asked in too_large pos id types);
  let name = Lazy.force name and result = kind_of s (concrete (List.combine f.types types) f.result) in
  match the_body f with
  | None -> made s f types name result (fun _ values -> primitive s (C.Message (place s f.at)) id types values)
  | Some body ->
      let inside name = made s f types name result (fun env _ -> lower env (whole f body)) in
      let ensures = ensures_when_built f in
      if ensures = [] then inside name
      else
        (* Around the whole body, since a ? in it returns too. *)
        made s f types name result (fun env values ->
            bind s
              (with_place env f.at id (inside ("the body of " ^ name)) values)
              (fun value ->
                let one { fits = patterns; unless; holds = c; _ } rest =
                  let rec go env = function
                    | pattern :: patterns -> fits env pattern value (C.Int 0L) (fun env -> go env patterns)
                    | [] -> C.If (lower env c.test, C.Int 0L, broken env c (C.Message (place s c.test.pos)))
                  in
                  let above = List.fold_right (fun p rest -> C.If (fits env p value (truth false) (fun _ -> truth true), truth true, rest)) unless (truth false) in
                  ignore_then s (if unless = [] then go env patterns else C.If (above, C.Int 0L, go env patterns)) rest
                in
                List.fold_right one ensures value))

(* A function with the parameters of `f`, and the place behind them if `f` wants one; with `more`, these in front instead. *)
and made s f types name ?(more = []) result body =
  ask s name (fun () ->
      let last, stops_as = if more = [] then stops_as s f else ([], own_place f) in
      let vars = List.combine f.types types in
      let params = List.map (fun (_, ty) -> (fresh s, kind_of s (concrete vars ty))) f.params in
      let values = List.map (fun (v, _) -> C.Var v) params in
      let rec go env = function
        | (pattern, _) :: rest, value :: left -> take env pattern value (fun env -> go env (rest, left))
        | _ -> body env values
      in
      { C.name; params = more @ params @ last; results = [ result ]; body = go { s; vars; locals = Names.empty; range = None; known = []; read = None; told = false; trusted = false; finite = stays_finite f.id; name; stops_as; library = C.in_library f.at; itself = None } (f.params, values) })

(* The place as a parameter, if this function wants one, and what its stops name. It comes last, so that all others stay in their registers. *)
and stops_as s f =
  if in_name_of_caller f.id then
    let at = fresh s in
    ([ (at, C.Raw) ], Some (C.Var at))
  else ([], own_place f)

and own_place f = if f.at.file = "library" then Some (C.Message (Typed.within f.id)) else None

and is_range env own = match env.range with Some (name, _, _) -> name = own | None -> false

(* The same function for a range in place of its first argument. *)
and over_range s id types =
  let f = Derived.find s.program id types in
  let vars = List.combine f.types types in
  let name = named id types ^ " over a range" in
  let first, others = match f.params with ({ p = PName own; _ }, _) :: others -> (own, others) | _ -> assert false in
  ask s name (fun () ->
      let low = fresh s and count = fresh s in
      let last, stops_as = stops_as s f in
      let params = List.map (fun (_, ty) -> (fresh s, kind_of s (concrete vars ty))) others in
      let rec go env = function
        | (pattern, _) :: rest, (v, _) :: left -> take env pattern (C.Var v) (fun env -> go env (rest, left))
        | _ -> lower env (whole f (Option.get (the_body f)))
      in
      let env = { s; vars; locals = Names.empty; range = Some (first, C.Var low, C.Var count); known = []; read = None; told = false; trusted = false; finite = stays_finite f.id; name; stops_as; library = C.in_library f.at; itself = None } in
      { C.name; params = ((low, C.Raw) :: (count, C.Raw) :: params) @ last; results = [ kind_of s (concrete vars f.result) ]; body = go env (others, params) })

(* ---- arrays that are not made: joined.ml ---- *)

and items_of env own = match by_name own env.known with Some { what = Items source; _ } -> Some source | _ -> None

(* The function of the library that adds up the items of an array that is not made. *)
and sum_of_items env item = match concrete env.vars item with Con ("I64", _) -> Some "I64.sumEach" | Con ("F64", _) -> Some "F64.sumOf" | _ -> None

and count_of = function
  | Range (_, count) | View (_, _, count, _) -> count
  | Array_of (xs, _) -> C.Length xs
  | Mapped (below, _) | Mapped_by_index (below, _) | Filtered (below, _) | Picked (below, _, _) | Zipped (below, _) | Enumerated below -> count_of below

and leaves_out = function
  | Range _ | Array_of _ | View _ -> false
  | Filtered _ | Picked _ -> true
  | Mapped (below, _) | Mapped_by_index (below, _) | Enumerated below -> leaves_out below
  | Zipped (a, b) -> leaves_out a || leaves_out b

(* As in Joined.chain. *)
and is_still = function
  | Range _ | Array_of _ | View _ -> true
  | Mapped (below, f) | Mapped_by_index (below, f) | Filtered (below, f) | Picked (below, f, _) ->
      is_still below && (match f with Written (env, f) -> Joined.is_still_function f || env.trusted | Value _ -> false)
  | Zipped (a, b) -> is_still a && is_still b
  | Enumerated below -> is_still below

and was_cut = function
  | Range _ | Array_of _ -> false
  | View _ -> true
  | Mapped (below, _) | Mapped_by_index (below, _) | Filtered (below, _) | Picked (below, _, _) | Enumerated below -> was_cut below
  | Zipped (a, b) -> was_cut a || was_cut b

and is_quick = function
  | Range _ | Array_of _ | View _ -> true
  | Mapped (below, f) | Mapped_by_index (below, f) -> is_quick below && (match f with Written (_, f) -> Joined.is_quick_function f | Value _ -> false)
  | Filtered _ | Picked _ -> false
  | Zipped (a, b) -> is_quick a && is_quick b
  | Enumerated below -> is_quick below

(* A function of the library that gets a copy for this call: any that has a body. If it asks something of its arguments, it has to stand in the place of the call,
   and the question in front of it. *)
and is_copied s id =
  match Hashtbl.find_opt s.program.functions id with
  | Some ({ body = Some _; validates = []; ensures = []; at; _ } as f) -> at.file = "library" && (f.requires = [] || not (has_own_name f))
  | _ -> false

(* It calls itself, or a ? ends it. *)
and has_own_name (f : func) =
  let body = Option.get (the_body f) in
  Joined.count_of (fun e -> match e.e with Global (other, _) -> other = f.id | _ -> false) body > 0 || Joined.returns body

(* Goes on with item `i` of the source, or with `skip` if it is left out. *)
and item s source i ~skip next =
  match source with
  | Range (low, _) -> next (Made (C.Op (C.IAdd, [ low; i ])))
  | Array_of (xs, kind) -> next (Made (C.Item (xs, i, kind)))
  | View (xs, from, _, kind) -> next (Made (C.Item (xs, C.Op (C.IAdd, [ from; i ]), kind)))
  | Mapped (below, f) -> item s below i ~skip (fun x -> applied s f [ x ] next)
  | Mapped_by_index (below, f) -> item s below i ~skip (fun x -> applied s f [ Made i; x ] next)
  | Enumerated below -> item s below i ~skip (fun x -> atoms s x (fun x -> next (Apart ([ Made i; x ], mark "tuple"))))
  | Zipped (a, b) -> item s a i ~skip (fun x -> atoms s x (fun x -> item s b i ~skip (fun y -> atoms s y (fun y -> next (Apart ([ x; y ], mark "tuple"))))))
  | Filtered (below, keep) ->
      let twice x next = if wants_whole keep then bind s (whole_of s x) (fun x -> next (Made x)) else atoms s x next in
      item s below i ~skip (fun x -> twice x (fun x -> applied s keep [ x ] (fun kept -> C.If (whole_of s kept, next x, skip ()))))
  | Picked (below, f, ty) ->
      item s below i ~skip (fun x ->
          applied s f [ x ] (fun found ->
              bind s (whole_of s found) (fun found ->
                  let layout = case_layout s 1 [ ty ] in
                  C.If (equal_int (C.Tag (found, 2)) (C.Int 1L), next (Made (C.Part (found, 1, layout))), skip ()))))

and wants_whole f = match f with Written (_, { e = Lambda ([ ({ p = PProduct _ | PAny; _ }, _) ], _); _ }) -> false | _ -> true

(* The value itself, for whoever needs it. *)
and whole_of s = function Made value -> value | Apart (parts, mark) -> C.Object (false, List.map (whole_of s) parts, mark) | Unmade { made; _ } -> made ()

(* A tuple that stands here is taken apart before it is made. *)
and apart = function C.Object (false, parts, mark) when mark != in_parts -> Apart (List.map apart parts, mark) | value -> Made value

(* What may stand in several places: a variable, or a tuple of variables that is not made yet. *)
and atoms s value next =
  match value with
  | Made value -> bind s value (fun value -> next (Made value))
  | Apart (parts, mark) ->
      let rec go done_ = function part :: rest -> atoms s part (fun part -> go (part :: done_) rest) | [] -> next (Apart (List.rev done_, mark)) in
      go [] parts
  (* Its items lie somewhere already, or it is made now, for both. *)
  | Unmade { found = { is_there = true; _ }; _ } -> next value
  | Unmade { made; _ } -> bind s (made ()) (fun value -> next (Made value))

(* `e` as an argument of a function that is known. *)
and given_of env (e : expr) =
  match (e.e, env.read) with
  | (Index ({ e = Local own; _ }, _) | Call ({ e = Global ("Array.at", _); _ }, [ { e = Local own; _ }; _ ])), Some item when items_of env own <> None -> item
  | _ -> (
      match if !joins && Ranges.ends e = None then chain_of env e else None with
      | Some found when env.trusted || Joined.is_calm e -> Unmade { found; opened = (fun next -> source_of ~slices:false env e next); made = (fun () -> lower env e) }
      | _ -> apart (lower env e))

(* What a function gives that stands in the place of its call. Its lines come first. *)
and result_of env (body : expr) next =
  match body.e with
  | Let (pattern, value, rest) -> bind env.s (lower env value) (fun value -> take env pattern value (fun env -> result_of env rest next))
  | _ -> next (given_of env body)

(* One argument for a pattern. `inside`: where its names stand. *)
and take_argument env (pattern : pattern) given ~inside body =
  let s = env.s in
  match (pattern.p, given) with
  | PProduct parts, Apart (values, _) when List.length parts = List.length values ->
      let rec go env = function part :: parts, value :: values -> take_argument env part value ~inside (fun env -> go env (parts, values)) | _ -> body env in
      atoms s given (function Apart (values, _) -> go env (parts, values) | _ -> assert false)
  | PAny, Apart _ -> atoms s given (fun _ -> body env)
  | PAny, Unmade _ -> body env
  | PName own, Unmade { found; opened; _ } when is_passed env own found inside ->
      opened (fun source -> body { env with known = (own, { number = fresh s; what = Items source }) :: env.known; read = None })
  | _ -> bind s (whole_of s given) (fun value -> take env pattern value body)

(* Is the array that `own` stands for only gone through in `e`? Once, if its items would have to be made again. *)
and is_passed env own found e =
  let s = env.s in
  let found = { found with is_still = true } in
  let known name = if name = own then Some found else known_chain env name in
  let joined id first rest =
    match (id, first.ty) with
    | "Array.sum", ty -> ( match concrete env.vars ty with Con (_, [ item ]) -> Option.fold ~none:false ~some:(fun id -> is_joined env ~known id first rest) (sum_of_items env item) | _ -> false)
    | _ -> is_copied s id && is_joined env ~known id first rest
  in
  match Joined.passes ~joined found own e with Some n -> n <= 1 || found.is_there | None -> false

(* Calls a function that is known, in place if it can stand there. *)
and applied s f arguments next =
  let all next = bind_all s (List.map (whole_of s) arguments) next in
  match f with
  | Value (f, kind) -> all (fun arguments -> next (Made (C.Apply (f, arguments, kind, place_for_explain ()))))
  (* map(windows(xs, 3), sum): as if x ↦ sum(x) stood there. *)
  | Written (env, ({ e = Global (id, _); pos; _ } as f)) when List.exists (function Unmade _ -> true | _ -> false) arguments && C.in_library (Hashtbl.find s.program.functions id).at -> (
      match look f.ty with
      | Fun (types, result) ->
          let names = List.mapi (fun i ty -> (Printf.sprintf "argument %d" i, ty)) types in
          let params = List.map (fun (own, ty) -> ({ p = PName own; pty = ty }, ty)) names in
          let body = { e = Call (f, List.map (fun (own, ty) -> { e = Local own; ty; pos }) names); ty = result; pos } in
          applied s (Written (env, { f with e = Lambda (params, body) })) arguments next
      | _ -> assert false)
  | Written (env, { e = Global (id, types); pos; _ }) -> all (fun arguments -> next (Made (call env pos id (List.map (concrete env.vars) types) arguments)))
  | Written (env, { e = Lambda (params, body); _ }) when not (Joined.returns body) ->
      let rec go env = function
        | (pattern, _) :: params, value :: values -> take_argument env pattern value ~inside:body (fun env -> go env (params, values))
        | _ -> result_of env body next
      in
      go env (params, arguments)
  | Written (env, ({ e = Lambda (params, body); _ } as f)) ->
      (* It ends at a ?, so it needs a function of its own. What it takes apart, it gets in parts. *)
      let arguments = List.map (whole_of s) arguments in
      let shapes = List.map2 (fun ((p : pattern), _) value -> match (p.p, value) with PProduct _, C.Object (_, parts, _) -> Some (List.length parts) | _ -> None) params arguments in
      let flat = List.concat (List.map2 (fun shape value -> match (shape, value) with Some _, C.Object (_, parts, _) -> parts | _ -> [ value ]) shapes arguments) in
      let taken = captured_by (Written (env, f)) in
      let kinds =
        List.concat
          (List.map2
             (fun shape (_, ty) ->
               let ty = concrete env.vars ty in
               match (shape, ty) with Some _, Tuple parts -> List.map (kind_of s) parts | _ -> [ kind_of s ty ])
             shapes params)
      in
      let name = Printf.sprintf "%s, function in line %d #%d" env.name body.pos.line (fresh s) in
      let make () =
        let own = List.map (fun kind -> (fresh s, kind)) kinds in
        let rec go env params shapes own =
          match (params, shapes) with
          | (pattern, _) :: params, Some n :: shapes ->
              let parts = List.filteri (fun i _ -> i < n) own and rest = List.filteri (fun i _ -> i >= n) own in
              take_argument env pattern (Apart (List.map (fun (v, _) -> Made (C.Var v)) parts, mark "tuple")) ~inside:body (fun env -> go env params shapes rest)
          | (pattern, _) :: params, None :: shapes -> take env pattern (C.Var (fst (List.hd own))) (fun env -> go env params shapes (List.tl own))
          | _ -> lower env body
        in
        { C.name; params = taken @ own; results = [ kind_of s (concrete env.vars body.ty) ]; body = go { env with name } params shapes own }
      in
      bind_all s flat (fun flat -> next (Made (called (ask s name make, List.map (fun (v, _) -> C.Var v) taken @ flat))))
  | Written _ -> assert false

(* The variables that a copy needs for what it knows. They have the same names in there. Each once: with `xs ← zs` two names are one variable, and a function that has a
   parameter twice loses a hold at each call (bn-m2q6). *)
and captured_by f = each_once (captured_twice_by f)

and captured known = each_once (captured_twice known)

and each_once taken = List.rev (List.fold_left (fun all (v, kind) -> if List.mem_assoc v all then all else (v, kind) :: all) [] taken)

and captured_twice_by = function
  | Value (C.Var v, _) -> [ (v, C.Ref) ]
  | Value _ -> []
  | Written (env, f) ->
      let one (name, (ty, read)) =
        match by_name name env.known with
        | Some known -> captured known
        | None -> List.filter_map (function C.Var v, kind -> Some (v, kind) | _ -> None) (leaves (taken_along env name (concrete env.vars ty) read))
      in
      (match env.stops_as with Some (C.Var v) -> [ (v, C.Raw) ] | _ -> []) @ List.concat_map one (List.rev (free [] [] f))

and captured_twice known =
  let var kind = function C.Var v -> [ (v, kind) ] | _ -> [] in
  let rec go = function
    | Range (low, count) -> var C.Raw low @ var C.Raw count
    | Array_of (xs, _) -> var C.Ref xs
    | Mapped (below, f) | Mapped_by_index (below, f) | Filtered (below, f) | Picked (below, f, _) -> go below @ captured_by f
    | Zipped (a, b) -> go a @ go b
    | Enumerated below -> go below
    | View (xs, from, count, _) -> var C.Ref xs @ var C.Raw from @ var C.Raw count
  in
  match known.what with Function f -> captured_by f | Items source -> go source

(* The source that `e` describes. Goes on when all that comes before the first item has been worked out. *)
and source_of ~slices env (e : expr) next =
  let s = env.s in
  let item_type (e : expr) = match concrete env.vars e.ty with Con (_, [ item ]) -> item | _ -> assert false in
  let whole () = bind s (lower env e) (fun xs -> next (Array_of (xs, kind_of s (item_type e)))) in
  let below ?(by_index = false) (xs : expr) next =
    match chain_of env xs with
    | Some { leaves_out = true; _ } when by_index -> bind s (lower env xs) (fun array -> next (Array_of (array, kind_of s (item_type xs))))
    | _ -> source_of ~slices env xs next
  in
  match (e.e, Ranges.ends e) with
  | Local own, _ when items_of env own <> None -> next (Option.get (items_of env own))
  | _ when chain_of env e = None -> whole ()
  | _, Some (which, low, high) ->
      bind_all s [ lower env low; lower env high ] (fun ends ->
          bind s (with_place env e.pos (Ranges.count which) (func s (Ranges.count which) []) ends) (fun count -> next (Range (List.hd ends, count))))
  | Let (pattern, value, rest), _ -> bind s (lower env value) (fun value -> take env pattern value (fun env -> source_of ~slices env rest next))
  | Call ({ e = Global (id, types); _ }, arguments), _ -> (
      match (id, arguments) with
      | "Array.map", [ xs; f ] -> below xs (fun source -> func_value env f (fun f -> next (Mapped (source, f))))
      | "Array.eachItem", [ xs; f ] -> below ~by_index:true xs (fun source -> func_value env f (fun f -> next (Mapped_by_index (source, f))))
      | "Array.filter", [ xs; f ] -> below xs (fun source -> func_value env f (fun f -> next (Filtered (source, f))))
      | "Array.filterMap", [ xs; f ] -> below xs (fun source -> func_value env f (fun f -> next (Picked (source, f, item_type e))))
      | "Array.enumerate", [ xs ] -> below ~by_index:true xs (fun source -> next (Enumerated source))
      | "Array.zip", [ xs; ys ] ->
          below ~by_index:true xs (fun a -> below ~by_index:true ys (fun b -> zipped env e.pos types a b (fun () -> next (Zipped (a, b)))))
      | "Array.slice", [ _; _; _ ] when not slices ->
          bind_all s (List.map (lower env) arguments) (function
            | [ xs; from; until ] ->
                let view () = bind s (C.Op (C.ISub, [ until; from ])) (fun count -> next (View (xs, from, count, kind_of s (item_type e)))) in
                let at_most a b = C.Op (C.ILessEqual, [ a; b ]) in
                let fits = both (at_most (C.Int 0L) from) (both (at_most from until) (at_most until (C.Length xs))) in
                (* slice itself has the words for it. *)
                let stops = C.Length (call env e.pos "Array.slice" (List.map (concrete env.vars) types) [ xs; from; until ]) in
                if env.trusted then view () else ignore_then s (C.If (fits, C.Int 0L, stops)) (view ())
            | _ -> assert false)
      | "Array.slice", _ -> whole ()
      | _ -> given_by ~slices env e.pos id (List.map (concrete env.vars) types) arguments next)
  | _ -> whole ()

(* What a function of the library gives whose body says it: Joined.gives. *)
and given_by ~slices env pos id types arguments next =
  let s = env.s in
  let f = Derived.find s.program id types in
  bind_all s (List.map (lower env) arguments) (fun values ->
      let rec go env = function (pattern, _) :: params, value :: values -> take env pattern value (fun env -> go env (params, values)) | _ -> source_of ~slices env (Option.get (the_body f)) next in
      let inner = { env with vars = List.combine f.types types; locals = Names.empty; range = None; known = []; read = None; library = C.in_library f.at; itself = None; stops_as = own_place f; told = false; trusted = Joined.items_never_stop id; finite = false } in
      let items = go inner (f.params, values) in
      if requires_when_built f = [] then items else ignore_then s (called (owed s f types, place_in env pos :: values)) items)

(* What zip requires. It asks only for the lengths, so nothing has to be made for that either. *)
and zipped env pos types a b next =
  let s = env.s in
  let f = Hashtbl.find s.program.functions "Array.zip" and types = List.map (concrete env.vars) types in
  match (a, b) with
  | Array_of (xs, _), Array_of (ys, _) -> ignore_then s (called (owed s f types, [ place_in env pos; xs; ys ])) (next ())
  | _ ->
      let known = List.map2 (fun (p, _) source -> match p.p with PName own -> (own, { number = fresh s; what = Items source }) | _ -> assert false) f.params [ a; b ] in
      let inner = { env with vars = List.combine f.types types; locals = Names.empty; range = None; known; read = None; library = C.in_library f.at; itself = None; stops_as = own_place f; told = false; trusted = false; finite = false } in
      let check (c : condition) rest = ignore_then s (C.If (lower inner c.test, C.Int 0L, broken inner c (place_in env pos))) rest in
      List.fold_right check f.requires (next ())

and func_value env (f : expr) next =
  match f.e with
  | Lambda _ ->
      let one env (own, (ty, read)) next =
        if read = All || by_name own env.known <> None then next env
        else
          let tree = taken_along env own (concrete env.vars ty) read in
          bind_all env.s (List.map fst (leaves tree)) (fun words ->
              let left = ref words in
              let word _ = match !left with word :: rest -> left := rest; word | [] -> assert false in
              next { env with locals = Names.add own (put_together word tree) env.locals })
      in
      let rec go env = function [] -> next (Written (env, f)) | read :: rest -> one env read (fun env -> go env rest) in
      go env (List.rev (free [] [] f))
  | Global _ -> next (Written (env, f))
  | Local own when by_name own env.known <> None -> ( match (List.assoc own env.known).what with Function f -> next f | _ -> assert false)
  | _ ->
      let result = match concrete env.vars f.ty with Fun (_, result) -> kind_of env.s result | _ -> assert false in
      bind env.s (lower env f) (fun value -> next (Value (value, result)))

(* A call of a function of the library whose first argument is not made, or that hands on what is known. *)
and joined env pos id types arguments =
  let s = env.s in
  let rec all done_ = function
    | [] -> copy env pos id types (List.rev done_)
    | (a : expr) :: rest -> (
        let i = List.length done_ in
        let known what = all (`Known { number = fresh s; what } :: done_) rest in
        match a.e with
        | Local own when items_of env own <> None -> all (`Known (List.assoc own env.known) :: done_) rest
        | Local own when by_name own env.known <> None && s.in_place id i -> all (`Known (List.assoc own env.known) :: done_) rest
        | (Lambda _ | Global _) when (match look a.ty with Fun _ -> true | _ -> false) && s.in_place id i -> func_value env a (fun f -> known (Function f))
        | _ when i = 0 && chain_of env a <> None && items_can_go env id a (List.tl arguments) ->
            source_of ~slices:(keeps env a (List.tl arguments)) env a (fun source -> known (Items source))
        | _ -> bind s (lower env a) (fun value -> all (`Value value :: done_) rest))
  in
  all [] arguments

and known_chain env own =
  Option.map (fun source -> { Joined.made with is_still = is_still source; leaves_out = leaves_out source; is_quick = is_quick source; was_cut = was_cut source; is_there = (match source with View _ | Array_of _ -> true | _ -> false) }) (items_of env own)

and chain_of env e = Joined.chain ~gives:env.s.gives ~known:(known_chain env) e
and is_joined env ~known id first rest =
  let s = env.s in
  Joined.is_joined ~in_library:env.library ~holds:(holds_what_changes env rest) ~gives:s.gives ~known ~goes:s.goes ~goes_through:s.goes_through s.program.functions id first rest
and items_can_go env id first rest = !joins && is_joined env ~known:(known_chain env) id first rest
and keeps env first rest = match chain_of env first with Some found -> Joined.keeps_from found rest | None -> false

(* fold(map([0, 1, 2], i ↦ all[i]), all, (out, p) ↦ update(out, p, f)): a function of the chain holds `all` until the last item, so the loop would copy all of it. Then a few items are made
   first, and not a million: an array of those may cost more than the copy, and nobody knows here whether the two are the same array. But it can only be the same if what the function takes
   along and a later argument have arrays of one type in them, or functions are in there, which are not looked into (bn-ixi0). *)
and holds_what_changes env rest (found : Joined.chain) =
  found.is_short
  &&
  let arrays ty read = arrays_in env.s (concrete env.vars ty) read in
  let changed = List.concat_map (fun (e : expr) -> if Joined.names_objects e then arrays e.ty All else []) rest in
  let holds (f : expr) =
    match (look f.ty, f.e) with
    | Fun _, Lambda _ -> List.exists (fun (_, (ty, read)) -> List.exists (fun one -> List.mem one changed) (arrays ty read)) (free [] [] f)
    | Fun _, Global _ -> false
    (* Nobody knows what such a value holds: map([0, 1, 2], reader(all)). *)
    | Fun _, _ -> true
    | _ -> false
  in
  changed <> [] && List.exists holds found.work

(* The types of the arrays in such a value, or in what is read of it. Not of those in functions: no loop changes one of these in place. *)
and arrays_in s ty read =
  let seen = Hashtbl.create 8 and within = limit () in
  let rec go ty read =
    let all types = List.iteri (fun i ty -> match read with All -> go ty All | Fields fields -> Option.iter (go ty) (List.assoc_opt i fields)) types in
    if read <> All || not (Hashtbl.mem seen ty || not (within ty)) then
      match parts_of s ty with
      | `Array item -> Hashtbl.replace seen ty true; go item All
      | `Dict (key, value) -> Hashtbl.replace seen ty true; go key All; go value All
      | `Product types -> if read = All then Hashtbl.replace seen ty false; all (List.map snd types)
      | `Cases (_, cases) -> Hashtbl.replace seen ty false; List.iter (fun (_, parts) -> List.iter (fun ty -> go ty All) parts) cases
      | `Basic _ -> ()
  in
  go ty read;
  Hashtbl.fold (fun ty is_array all -> if is_array then ty :: all else all) seen []

(* The function for these arguments. One that does not call itself stands in the place of its call. *)
and copy env pos id types arguments =
  let s = env.s in
  let f = Derived.find s.program id types in
  let vars = List.combine f.types types in
  let body = Option.get (the_body f) in
  let stops_as = if in_name_of_caller id then Some (place_in env pos) else own_place f in
  let given = List.combine f.params arguments in
  let known = List.filter_map (function (({ p = PName own; _ }, _), `Known known) -> Some (own, known) | _ -> None) given in
  let plain = List.filter_map (function param, `Value value -> Some (param, value) | _ -> None) given in
  let inside ?(first = fun _ rest -> rest) name values =
    let rec go env = function (pattern, _) :: params, value :: values -> take env pattern value (fun env -> go env (params, values)) | _ -> first env (looped env f body) in
    go { s; vars; locals = Names.empty; range = None; known; read = None; name; stops_as; told = in_name_of_caller id; trusted = Joined.items_never_stop id; finite = stays_finite id; library = C.in_library f.at; itself = None } (List.map fst plain, values)
  in
  if not (has_own_name f) then (
    let values = List.map snd plain in
    let asks = requires_when_built f in
    if asks = [] then inside env.name values
    else if known = [] then ignore_then s (called (owed s f types, place_in env pos :: values)) (inside env.name values)
    else
      let at = place_in env pos in
      let check (c : condition) env rest = ignore_then s (C.If (lower env c.test, C.Int 0L, broken env c at)) rest in
      inside env.name values ~first:(fun env rest -> List.fold_right (fun c rest -> check c env rest) asks rest))
  else
    let name = String.concat " " ((named id types ^ ", joined") :: List.map (function `Known { number; _ } -> Printf.sprintf "#%d" number | `Value _ -> "_") arguments) in
    let place = match stops_as with Some (C.Var v) -> [ (v, C.Raw) ] | _ -> [] in
    let taken = each_once (List.concat_map (fun (_, known) -> captured known) known @ place) in
    let make () =
      let own = List.map (fun ((_, ty), _) -> (fresh s, kind_of s (concrete vars ty))) plain in
      { C.name; params = taken @ own; results = [ kind_of s (concrete vars f.result) ]; body = inside name (List.map (fun (v, _) -> C.Var v) own) }
    in
    called (ask s name make, List.map (fun (v, _) -> C.Var v) taken @ List.map snd plain)

(* The body of such a copy. In a loop over all items the item is worked out first, whatever is done with it: the array would have stopped the program. *)
and looped env f body =
  match Joined.loop_of f with
  | Some { array; index; next; last; _ } when items_of env array <> None ->
      let s = env.s in
      let source = Option.get (items_of env array) in
      let i = Names.find index env.locals in
      let again () =
        let one (p, ty) =
          let own = match p.p with PName own -> own | _ -> failwith "a loop with a pattern" in
          let local = { e = Local own; ty; pos = f.at } in
          if own = index then { local with e = Arithmetic (Add, local, { local with e = Int 1L }) } else local
        in
        lower env { body with e = Call ({ e = Global (f.id, List.map (fun name -> Var name) f.types); ty = body.ty; pos = f.at }, List.map one f.params) }
      in
      let each value = lower { env with read = Some value } next in
      C.If (equal_int i (count_of source), lower env last, item s source i ~skip:again each)
  | _ -> lower env body

(* A function that stops if the arguments break what `f` requires. It gets the place of the caller too. *)
and owed s f types =
  let at = fresh s in
  let check env _ = List.fold_right (fun (c : condition) rest -> C.If (lower env c.test, rest, broken env c (C.Var at))) (requires_when_built f) (C.Int 0L) in
  made s f types ("what is owed to " ^ named f.id types) ~more:[ (at, C.Raw) ] C.Raw check

(* The same words as in the evaluator. *)
and broken env (c : condition) at =
  let s = env.s in
  let one i (name, (e : expr)) =
    let ty = concrete env.vars e.ty in
    bind s (lower env e) (fun value ->
        let size, what =
          match ty with
          | Con ("Array", _) -> (C.Length value, "items")
          | Con ("String", _) -> (library s "String.length" [] [ value ], "characters")
          | _ -> (C.Int 0L, "")
        in
        join [ C.Message ((if i = 0 then ", but " else ", ") ^ name ^ " = "); library s "String.shortened" [] [ show ~made:true ?from:(view s c.test.pos) s ty value; size; C.Str what ] ])
  in
  runtime ("stop", [ at; join (C.Message c.words :: List.mapi one c.shown @ List.map (lower env) (Option.to_list c.advice)) ])

(* `at`: the place that is named if it stops. *)
and primitive s at id types arguments =
  match (id, arguments, types) with
  | ".compare", [ a; b ], [ ty ] -> compare s ty a b
  | ".hash", [ value ], [ ty ] -> C.Op (C.IShiftRight, [ hash s ty (C.Int 1L) value; C.Int 1L ])
  | ".shown", [ value ], [ ty ] -> show ~made:true s ty value
  | ".failed", [ why ], _ -> ignore_then s (runtime ("testFail", [ join [ at; C.Message "this does not hold"; why ] ])) (C.Int 0L)
  | ".randomBelow", _, _ -> runtime ("randomBelow", arguments)
  | ".stop", _, _ -> runtime ("stop", at :: arguments)
  | ".impossible", _, _ -> runtime ("stop", [ at; join (C.Message "this cannot happen: " :: arguments) ])
  | "Array.sum", [ xs ], [ Con ("I64", _) ] -> runtime ("I64_sumOf", [ xs; at ])
  | "Array.sum", [ xs ], [ Con ("F64", _) ] -> library s "F64.sumOf" [] [ xs; at ]
  | "Array.sum", [ xs ], [ ty ] -> sum_of s ty xs
  | "Array.product", [ xs ], [ Con ("I64", _) ] -> library s "I64.productOf" [] [ xs; at ]
  | "Array.product", [ xs ], [ ty ] -> library s "Array.productOf" [ ty ] [ xs; at ]
  | ("I64.quotient" | "I64.remainder"), [ a; b ], _ -> division s at id a b
  | ("Array.length" | "String.byteLength"), [ x ], _ -> C.Length x
  | "Array.at", [ xs; i ], [ item ] -> C.Item (xs, i, kind_of s item)
  (* Any object without parts will do: this text belongs to the program and is never freed. A number may just stay. *)
  | "Array.takeOut", [ xs; i ], _ -> runtime ("Array_exchange", [ xs; i; C.Str "" ])
  | "Array.isPlain", [ xs ], [ item ] -> ignore_then s xs (C.Int (if kind_of s item = C.Raw then 1L else 0L))
  | "Array.hasMadeOrder", _, [ item ] -> truth (orders s.program item = [])
  | "Array.sortInPlace", [ xs ], [ item ] -> runtime ("Array_sortInPlace", [ xs; order_in_runtime s item ])
  | "Array.sortByKeys", [ xs; keys ], [ _; key ] -> runtime ("Array_sortByKeys", [ xs; keys; order_in_runtime s key ])
  | "Array.repeat", [ n; item ], [ ty ] -> runtime ("Array_repeat", [ n; item; refs_flag s ty ])
  | "I64.bitAnd", [ a; b ], _ -> C.Op (C.IAnd, [ a; b ])
  | "I64.shiftRight", [ a; b ], _ -> C.Op (C.IShiftRight, [ a; b ])
  | "Array.withRoom", [ size ], [ item ] -> runtime ("Array_withRoom", [ size; refs_flag s item ])
  | ("Rune.codePoint" | "Rune.of"), [ rune ], _ -> rune
  | "F64.from", [ n ], _ -> C.Op (C.FromInt, [ n ])
  | "F64.whole", [ x ], _ -> C.Op (C.ToInt, [ x ])
  | "F64.root", [ x ], _ -> C.Op (C.FRoot, [ x ])
  (* An F64 is kept as its bits. *)
  | ("F64.bits" | "F64.ofBits"), [ x ], _ -> x
  (* The library gives an infinite one if the result is too large, so that the stop names the line of the caller. *)
  | "F64.exp", _, _ -> C.Finite (library s "F64.exponential" [] arguments, at)
  | "F64.pow", _, _ -> C.Finite (library s "F64.power" [] arguments, at)
  | "I64.pow", [ a; n ], _ ->
      C.If (library s "I64.powerFits" [] arguments, library s "I64.power" [] arguments, C.StopNumbers (at, a, " to the power of ", n, " does not fit into 64 bits"))
  (* The state of a stream, of whatever type: always an object, so that all streams of one type look the same. *)
  | "Stream.hide", [ state ], _ -> C.Object (false, [ state ], C.nowhere)
  | "Stream.open", [ hidden ], [ ty ] -> C.Part (hidden, 0, product_layout s [ ty ])
  | "String.byteAt", [ text; i ], _ ->
      let inside = both (C.Op (C.ILessEqual, [ C.Int 0L; i ])) (C.Op (C.ILess, [ i; C.Length text ])) in
      C.If (inside, C.Byte (text, i), C.Stop "a text ends before this place")
  | _ -> runtime (String.map (fun c -> if c = '.' then '_' else c) id, arguments)

(* ---- whole programs ---- *)

let entry = C.entry

(* All that somebody asked for, and what these ask for. *)
let made_functions s =
  let rec go found = match Queue.take_opt s.waiting with None -> List.rev found | Some make -> go (make () :: found) in
  go []

type lowered = Memory.lowered = { code : C.func list; last : int }

let counted = Planned.counted

let finish s body =
  let first = { C.name = entry; params = []; results = [ C.Raw ]; body } in
  let code = first :: made_functions s in
  { code; last = s.next }

let start (program : program) =
  let program = built_program program in
  { program; deep = Hashtbl.create 8; asked_by = C.nowhere.pos; from = None; made = Hashtbl.create 64; waiting = Queue.create (); next = 0; layouts = Hashtbl.create 64; goes_through = Ranges.goes_through program.functions; goes = Joined.goes program.functions; gives = Joined.gives program.functions; in_place = Joined.calls_in_one_place program.functions; hides = program.hides }

let main s (f : func) =
  (* `main() → Result Unit e` never fails: any type will do. *)
  let types = List.map (fun _ -> unit) f.types in
  let main = func s "main" types in
  let good = C.Int 0L in
  (* The words of an error go to stderr. Gives the exit code. *)
  let rec failed ty value =
    match (ty, parts_of s ty) with
    | Con ("cli.Exit", _), `Product fields ->
        let layout = product_layout s (List.map snd fields) in
        runtime ("exit", [ C.Part (value, 0, layout); C.Part (value, 1, layout) ])
    | _, `Cases (name, cases) when is_kinds name ->
        by_case s value cases (fun case (_, parts) -> bind s (C.Part (value, 1, case_layout s case parts)) (failed (List.hd parts)))
    | _ -> runtime ("failed", [ top_text ?from:(if s.hides then Some "" else None) s ty value ])
  in
  let ended =
    match (f.params, concrete (List.combine f.types types) f.result) with
    | [], Con ("Result", [ _; bad ]) ->
        bind s (called (main, [])) (fun value ->
            C.If (equal_int (C.Tag (value, 2)) (C.Int 0L), good, bind s (C.Part (value, 1, case_layout s 1 [ bad ])) (failed bad)))
    | [], _ -> ignore_then s (called (main, [])) good
    | _ -> ignore_then s (runtime ("print", [ called (main, [ runtime ("readInput", []) ]) ])) good
  in
  if List.mem "args" f.uses then ended else ignore_then s (runtime ("noWords", [])) ended

let run_lowered program =
  let s = start program in
  finish s (main s (Hashtbl.find s.program.functions "main"))

(* Is there a main, and of a form that can be run? *)
let can_run (program : Typed.program) =
  let is wanted ty = Types.look ty = wanted in
  match Hashtbl.find_opt program.functions "main" with
  | None -> false
  | Some f -> (
      match (List.map snd f.params, Types.look f.result) with
      | [ text ], result -> is Types.string text && is Types.string result
      | [], Con ("Result", [ good; _ ]) -> is Types.unit good
      | [], result -> is Types.unit result
      | _ -> false)

(* For Explain: the program with these functions in it, whether somebody calls them or not. Gives its functions, which parameters each of them takes over, and the
   names of those that were asked for, each with its types. Who else is in the program counts: it decides which records travel in registers. *)
let explained (program : program) wanted =
  let s = start program in
  let body = match Hashtbl.find_opt s.program.functions "main" with Some f -> main s f | _ -> C.Int 0L in
  (* In the order of `run_lowered`: once the copies for known functions are as large as the program, there are no more, so what comes first counts. *)
  let of_program = made_functions s in
  let names = List.map (fun (id, types) -> func s id types) wanted in
  let first = { C.name = entry; params = []; results = [ C.Raw ]; body } in
  let functions, kinds, modes = Planned.placed ~keep:names ((first :: of_program) @ made_functions s) (fun () -> fresh s) in
  (functions, kinds, modes, names)

let run program = counted (run_lowered program)

(* ---- tests ---- *)

(* `work`: a test from beginning to end. What it does depends only on this and the functions that it reaches, not on the tests
   before it. Unchanged needs that. *)
type test = { title : string; work : C.exp }
type tests = { state : state; functions : C.func list; tests : test list }

(* The same words as in the evaluator. *)
let all_tests program =
  let s = start program in
  let env name = { s; vars = []; locals = Names.empty; range = None; known = []; read = None; told = false; trusted = false; finite = false; name; stops_as = None; library = false; itself = None } in
  let fail pieces = runtime ("testFail", [ join pieces ]) in
  let nothing = C.Int 0L in
  let rec statements env = function
    | [] -> nothing
    | Bind (pattern, value) :: rest -> bind s (lower env value) (fun v -> take env pattern v (fun env -> statements env rest))
    | Assert (test, pos) :: rest -> (
        let show = show ~made:true ?from:(view s pos) in
        let failed = place s pos ^ "this does not hold" in
        match test.e with
        | _ when has_said test -> C.If (lower env test, statements env rest, nothing)
        | Compare (Eq, a, b) ->
            let ty_a = concrete [] a.ty and ty_b = concrete [] b.ty in
            bind_all s [ lower env a; lower env b ] (function
              | [ x; y ] ->
                  let report = fail [ C.Message (failed ^ ": "); show s ty_a x; C.Str " = "; show s ty_b y ] in
                  C.If (equal s ty_a x y, statements env rest, report)
              | _ -> assert false)
        | _ when tolerated test <> None ->
            let given, test = Option.get (tolerated test) in
            bind_all s (List.map (fun (_, e) -> lower env e) given) (fun values ->
                let said = List.map2 (fun (_, (e : expr)) value -> show s (concrete [] e.ty) value) given values in
                let inside = { env with locals = List.fold_left2 (fun locals (name, _) value -> Names.add name value locals) env.locals given values } in
                let parts = match said with [ a; b; tolerance ] -> [ C.Message (failed ^ ": "); a; C.Str " = "; b; C.Str " ± "; tolerance ] | _ -> assert false in
                C.If (lower inside test, statements env rest, fail parts))
        | _ -> C.If (lower env test, statements env rest, fail [ C.Message failed ]))
  in
  let one i given =
    let own = Printf.sprintf "test %d" i in
    let make name params body = ask s name (fun () -> { C.name; params; results = [ C.Raw ]; body = body () }) in
    (* The same random numbers for each test, whatever ran before it. *)
    let test title call = { title; work = ignore_then s (runtime ("startRandom", [ C.Int 1L ])) call } in
    match given with
    | Row { name; actual; expected } ->
        let ty = concrete [] actual.ty in
        let show = show ~made:true ?from:(view s actual.pos) in
        let body () =
          bind_all s [ lower (env own) actual; lower (env own) expected ] (function
            | [ got; wanted ] ->
                C.If (equal s ty got wanted, nothing, fail [ C.Str "got "; show s ty got; C.Str ", expected "; show s ty wanted ])
            | _ -> assert false)
        in
        test name (called (make own [] body, []))
    | Block { name; body } -> test name (called (make own [] (fun () -> statements (env own) body), []))
    | Property { name; draws; fitting; body } ->
        let params = List.map (fun (_, _, ty) -> (fresh s, kind_of s (concrete [] ty))) draws in
        let locals = List.fold_left2 (fun locals (_, local, _) (v, _) -> Names.add local (C.Var v) locals) Names.empty draws params in
        let holds = make (own ^ " for") params (fun () -> statements { (env own) with locals } body) in
        let round = fresh s in
        let types = List.map (fun (_, _, ty) -> concrete [] ty) draws in
        let size = Drawn.size_in_round (Derived.local "the round" i64) in
        let env_of_round = { (env own) with locals = Names.add "the round" (C.Var round) Names.empty } in
        let show = show ~made:true ?from:(Option.bind (List.nth_opt body 0) (function Assert (_, pos) | Bind (_, { pos; _ }) -> view s pos)) in
        let loop () =
          let values work =
            match fitting with
            | None -> bind_all s (List.map (fun ty -> lower env_of_round (Drawn.draw s.program size ty)) types) work
            | Some fitting ->
                let together = Drawn.together s.program size (List.map (fun (_, own, ty) -> (own, ty)) draws) fitting in
                bind s (lower env_of_round (built together)) (fun value -> work (match types with [ _ ] -> [ value ] | _ -> List.mapi (fun i _ -> part_of s (Tuple types) value i) types))
          in
          let draw =
            values (fun values ->
                let with_ (name, _, ty) value rest = ignore_then s (fail [ C.Message ("with " ^ name ^ " = "); show s (concrete [] ty) value ]) rest in
                (* smaller.ml says it better, if the compiler listens. *)
                let report = List.fold_right2 with_ draws values nothing in
                let next = called (own, [ C.Op (C.IAdd, [ C.Var round; C.Int 1L ]) ]) in
                ignore_then s (called (holds, values)) (C.If (runtime ("testFailed", []), report, next)))
          in
          C.If (equal_int (C.Var round) (C.Int (Int64.of_int Drawn.rounds)), nothing, ignore_then s (runtime ("testRound", [ C.Var round ])) draw)
        in
        test name (called (make own [ (round, C.Raw) ] loop, [ C.Int 0L ]))
  in
  let tests = List.mapi (fun i test -> one (i + 1) test) s.program.tests in
  { state = s; tests; functions = made_functions s }

(* The end of the last line of tessera test. *)
let unchanged_words unchanged = if unchanged = 0 then "\n" else Printf.sprintf "; %d unchanged since they passed\n" unchanged

(* A program of these tests, which need these functions. If one stops, the runtime goes on behind it in another process: see tes_tests. *)
let test_program_lowered { state = s; tests; functions } ~unchanged =
  let one { title; work } rest =
    let run = ignore_then s work (ignore_then s (runtime ("testEnd", [])) (C.Int 0L)) in
    ignore_then s (C.If (runtime ("testStart", [ C.Str title ]), run, C.Int 0L)) rest
  in
  (* Fifty in each function, since the time for a function grows faster than its size. *)
  let rec groups i tests =
    if tests = [] then []
    else
      let mine = List.take 50 tests and others = List.drop 50 tests in
      { C.name = Printf.sprintf "tests, part %d" i; params = []; results = [ C.Raw ]; body = List.fold_right one mine (C.Int 0L) } :: groups (i + 1) others
  in
  let groups = groups 1 tests in
  let count = List.length tests in
  let last = join [ C.Str (Printf.sprintf "%d tests run, " count); runtime ("I64_text", [ runtime ("testsFailed", []) ]); C.Str (" failed" ^ unchanged_words unchanged) ] in
  let ended = ignore_then s (runtime ("print", [ last ])) (runtime ("testsEnd", [])) in
  let body = List.fold_right (fun (f : C.func) rest -> ignore_then s (called (f.name, [])) rest) groups ended in
  let first = { C.name = entry; params = []; results = [ C.Raw ]; body = ignore_then s (runtime ("tests", [ C.Int (Int64.of_int count) ])) body } in
  { code = (first :: groups) @ functions; last = s.next }

let test_program made ~unchanged = counted (test_program_lowered made ~unchanged)
let tests_lowered program = test_program_lowered (all_tests program) ~unchanged:0
let tests program = counted (tests_lowered program)
