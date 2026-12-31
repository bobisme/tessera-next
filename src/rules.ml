(* Lengths and limits in types, as conditions. dot(a: Array F64 [n], b: Array F64 [n]) is what sizes.ml makes of a signature with this; here is the rest:
   ⟨names: Array String [n], age: I64[0..=150]⟩ and Sold(I64[1..]), the rule of a type.

   Every value of a type keeps its rule: Proven asks wherever one is made or copied with changes, and a program in which it cannot be told is refused. Hence
   wherever there is such a value the rule is known. A built program never looks at it, like at lengths and limits in a signature (Typed.requires_when_built).
   What comes from outside has to: JSON gives an Err (json.ml), and random values are drawn so that they fit (drawn.ml, compare.ml). The evaluator looks
   whenever it makes a value, so that random programs find a wrong proof. The type checker sees only the types without lengths and limits. *)

open Types
open Place
open Common
open Derived
module T = Typed

(* The error of Score.make: f"{why}" is the rule that is broken, such as 0 ≤ points ≤ most. *)
let broken = Con ("BrokenRule", [])

let length pos (xs : T.expr) = { (call "Array.length" (match look xs.ty with Con (_, parts) -> parts | _ -> []) [ xs ] i64) with pos }

(* ---- how long a value is ---- *)

(* The field of a type Table [n] that has the length n, or is the number n. *)
let measured (table : Types.table) key = match Hashtbl.find_opt table key with Some { length = Some (_, i); shape = Record fields; _ } when i >= 0 -> Some (i, List.nth fields i) | _ -> None

let is_counted (table : Types.table) ty =
  match look ty with Con ("Array", _) -> true | Con (key, _) -> ( match Hashtbl.find_opt table key with Some { length = Some _; _ } -> true | _ -> false) | _ -> false

(* The number that a length or limit in its type is about: length(xs), length(table.names), or an I64 itself. *)
let rec measure table (value : T.expr) =
  match look value.ty with
  | Con ("Array", _) -> length value.pos value
  | Con (key, arguments) -> (
      match (measured table key, shape table key arguments) with
      | Some (i, _), Record fields -> measure table { value with e = T.Part (value, i); ty = snd (List.nth fields i) }
      | _ -> value)
  | _ -> value

(* length(t.names), for a message about t. *)
let rec in_words table ty name =
  match look ty with
  | Con ("Array", _) -> "length(" ^ name ^ ")"
  | Con (key, _) -> ( match measured table key with Some (_, (field, ty)) -> in_words table ty (name ^ "." ^ field_text field) | None -> name)
  | _ -> name

(* ---- what stands in the brackets ---- *)

(* `value`: what a name in there stands for. 2 × n + 1 *)
let sum ~value pos (amount : amount) =
  let make e = { T.e; ty = i64; pos } in
  let number n = make (T.Int n) in
  let add sum (name, times, at) =
    let value : T.expr = value (name, at) in
    let part = if Int64.abs times = 1L then value else make (T.Arithmetic (Mul, number (Int64.abs times), value)) in
    match sum with
    | None -> Some (if times < 0L then make (T.Arithmetic (Sub, number 0L, part)) else part)
    | Some sum -> Some (make (T.Arithmetic ((if times < 0L then Sub else Add), sum, part)))
  in
  match List.fold_left add None amount.names with
  | None -> number amount.plus
  | Some sum when amount.plus = 0L -> sum
  | Some sum -> make (T.Arithmetic ((if amount.plus < 0L then Sub else Add), sum, number (Int64.abs amount.plus)))

(* From where to where they go, for values that are drawn. *)
let rec bounds ~value limits =
  let between { size; sat; _ } =
    let sum = sum ~value sat in
    match size with Any -> None | Exactly amount -> Some (sum amount, Some (sum amount)) | Between (low, high) -> Some (sum low, Option.map sum high)
  in
  { T.between = Option.bind limits.own between; parts = List.map (fun (i, limits) -> (i, bounds ~value limits)) limits.inside }

(* What has to be true of this value; None: nothing, as for [_]. *)
let test table ~value:of_name (value : T.expr) { size; sat = pos; _ } =
  let measured = measure table value and sum = sum ~value:of_name pos in
  let make e = { T.e; ty = bool; pos } in
  let compare op a b = make (T.Compare (op, a, b)) in
  match size with
  | Any -> None
  | Exactly amount -> Some (compare Eq measured (sum amount))
  | Between (low, high) ->
      let low = compare Le (sum low) measured in
      let below high = if high.plus = -1L && high.names <> [] then compare Lt measured (sum { high with plus = 0L }) else compare Le measured (sum high) in
      Some (match high with None -> low | Some high -> make (T.If (low, below high, make (T.Bool false))))

(* The type as it was written. *)
let rec wants table ty limits =
  let part i one =
    let text = wants table one (Option.value ~default:unlimited (List.assoc_opt i limits.inside)) in
    (* I64[0..<n] needs none, and a tuple has its own. *)
    let is_two_words = match String.index_opt text ' ' with Some space -> Option.fold ~none:true ~some:(fun bracket -> space < bracket) (String.index_opt text '[') | None -> false in
    match look one with Tuple _ -> text | Con _ when is_two_words -> "(" ^ text ^ ")" | Fun _ -> "(" ^ text ^ ")" | _ -> text
  in
  let bare () =
    match look ty with
    | Con (name, all) when limits.inside <> [] -> String.concat " " (plain name :: List.mapi part all)
    | Tuple all when limits.inside <> [] -> "(" ^ String.concat ", " (List.mapi (fun i one -> wants table one (Option.value ~default:unlimited (List.assoc_opt i limits.inside))) all) ^ ")"
    | _ -> show ty
  in
  match limits.own with
  | Some { title; _ } when title <> "" -> title
  | Some { swords; _ } -> Printf.sprintf "%s%s[%s]" (bare ()) (if is_counted table ty then " " else "") swords
  | None -> bare ()

let range_of sized = if sized.title = "" then "" else sized.swords

(* , which is [1..=7] *)
let range_in_words (limit : T.limit) =
  match limit.inside with
  | _ when limit.range = "" -> ""
  | None -> Printf.sprintf ", which is [%s]" limit.range
  | Some title -> Printf.sprintf ", where %s is [%s]" title limit.range

(* `words`: who says it of which value, from what the type is called there. *)
let condition table ~value:of_name ~words ~name ?(limits = unlimited) (value : T.expr) sized =
  let one test =
    let limit = { T.name; wants = wants table value.ty { limits with own = Some sized }; range = range_of sized; is_length = is_counted table value.ty; inside = None } in
    let shown = (in_words table value.ty name, match look value.ty with Con ("Array", _) -> length sized.sat value | _ -> measure table value) in
    { T.test; words = words limit.wants; shown = [ shown ]; advice = None; limit = Some limit }
  in
  Option.map one (test table ~value:of_name value sized)

(* ---- inside of a type ---- *)

(* What has to be true of a value with such limits inside of its type: a condition of this language like any other, so whoever proves or checks it needs to know nothing about
   them. days: Array Day is all(days, item ↦ 1 ≤ item ≤ 7), and for m: Option Day it is: if m is Some(value), then 1 ≤ value ≤ 7. Each with the limit that it comes from. *)
let rec tests_inside table ~value:of_name ~fresh (whole : T.expr) limits =
  (* Each place gets an expression of its own: one_value.ml tells them apart by that, and what is known in one test is not known in the test in front of it. *)
  let copy () = { whole with pos = whole.pos } in
  let make e = { T.e; ty = bool; pos = whole.pos } in
  let parts = match look whole.ty with Con (_, parts) | Tuple parts -> parts | _ -> [] in
  let inside (i, limits) =
    let ty = List.nth parts i in
    let held own around =
      let one () : T.expr = { (local own ty) with pos = whole.pos } in
      let own_test = match limits.own with Some sized -> List.map (fun test -> (sized, is_counted table ty, test)) (Option.to_list (test table ~value:of_name (one ()) sized)) | None -> [] in
      List.map (fun (sized, is_length, test) -> (sized, is_length, around test)) (own_test @ tests_inside table ~value:of_name ~fresh (one ()) limits)
    in
    let in_case tag = let own = fresh "value" in held own (fun test -> make (T.If (make (T.Is (copy (), case tag [ name own ty ] whole.ty)), test, make (T.Bool true)))) in
    let in_items (xs : unit -> T.expr) =
      let own = fresh "item" in
      let is_good test = { T.e = T.Lambda ([ (name own ty, ty) ], test); ty = Fun ([ ty ], bool); pos = whole.pos } in
      held own (fun test -> { (call "Array.all" [ ty ] [ xs (); is_good test ] bool) with pos = whole.pos })
    in
    match look whole.ty with
    | Tuple _ ->
        let one () = { whole with e = T.Part (copy (), i); ty } in
        let own_test = match limits.own with Some sized -> List.map (fun test -> (sized, is_counted table ty, test)) (Option.to_list (test table ~value:of_name (one ()) sized)) | None -> [] in
        own_test @ tests_inside table ~value:of_name ~fresh (one ()) limits
    | Con ("Option", _) -> in_case 1
    | Con ("Result", _) -> in_case i
    | Con ("Array", _) -> in_items copy
    | Con ("Set", _) -> in_items (fun () -> { (call "Set.items" parts [ copy () ] (array ty)) with pos = whole.pos })
    | Con ("Dict", _) -> in_items (fun () -> { (call (if i = 0 then "Dict.keys" else "Dict.values") parts [ copy () ] (array ty)) with pos = whole.pos })
    | _ -> failwith "Rules.tests_inside"
  in
  List.concat_map inside limits.inside

(* All conditions for a value with these limits in its type. *)
let conditions table ~value:of_name ~words ~name ~fresh (value : T.expr) limits =
  let own = match limits.own with Some sized -> Option.to_list (condition table ~value:of_name ~words ~name ~limits value sized) | None -> [] in
  let one (sized, is_length, test) =
    let limit = { T.name; wants = wants table value.ty limits; range = range_of sized; is_length; inside = Some sized.title } in
    { T.test; words = words limit.wants; shown = [ (name, value) ]; advice = None; limit = Some limit }
  in
  own @ List.map one (tests_inside table ~value:of_name ~fresh value limits)

(* ---- the rule of a type ---- *)

(* What it says about the part with this number. The parts are locals here, called as `own` says. `low` and `high` belong to it. `names`: what its names stand for;
   `needs`: those of them that are parts themselves, fields n: I64; and `weight`: how often such numbers are taken, all together. *)
type rule = { part : int; value : T.expr; low : T.expr; high : T.expr option; names : (string * T.expr) list; needs : int list; weight : int64; holds : T.condition }

let numbered i = "part." ^ string_of_int i
let number_of own = int_of_string (String.sub own 5 (String.length own - 5))

let parts_of table key arguments tag =
  match shape table key arguments with Record fields -> fields | Cases cases -> List.map (fun ty -> ("", ty)) (snd (List.nth cases tag)) | Basic -> []

let has_rule (table : Types.table) ty tag =
  match look ty with
  | Con (key, _) -> ( match Hashtbl.find_opt table key with Some { ruled = true; _ } -> true | Some { sizes = _ :: _ as sizes; _ } -> List.exists Option.is_some (List.nth sizes tag) | _ -> false)
  | _ -> false

(* Is there one for any of its cases? *)
let has_rules (table : Types.table) ty = match look ty with Con (key, _) -> ( match Hashtbl.find_opt table key with Some { sizes; ruled; _ } -> sizes <> [] || ruled | None -> false) | _ -> false
(* Goes through all types: once for a program, never for each file. Whoever needs it below that gets it as `has_rules`. *)
let any_rules (table : Types.table) = Hashtbl.fold (fun _ (d : Types.declared) found -> found || d.sizes <> [] || d.ruled) table false

(* The length n of the fields themselves: the first that has just this one. A field n: I64 is n as well. *)
let is_named n (fields : (string * ty) list) = List.find_index (fun (name, ty) -> name = n && look ty = i64) fields

let just_named table (_, ty) sized = match sized with Some { size = Exactly { names = [ (n, 1L, _) ]; plus = 0L }; _ } when is_counted table ty -> Some n | _ -> None

(* Its lengths and limits. `tag`: 0 for a record. What stands behind `requires` below the type is a function of its parts: `Types.rule_id`. *)
let of_type ?(own = numbered) (table : Types.table) ty tag =
  if (not (has_rule table ty tag)) || (match look ty with Con (key, _) -> (Hashtbl.find table key).sizes = [] | _ -> true) then []
  else
    let key, arguments = match look ty with Con (key, arguments) -> (key, arguments) | _ -> assert false in
    let fields = parts_of table key arguments tag and d = Hashtbl.find table key in
    let sizes = List.nth d.sizes tag in
    let local i pos = { T.e = T.Local (own i); ty = snd (List.nth fields i); pos } in
    let value (name, at) = match (is_named name fields, d.length) with Some i, _ -> local i at | None, Some (_, i) -> measure table (local i at) | None, None -> assert false in
    let who = match d.shape with Cases cases -> made_text table key (fst (List.nth cases tag)) | _ -> shown key in
    let one i ((name, _) as field) sized =
      match sized with
      | Some { size = Exactly _; _ } when just_named table field sized <> None && d.length = Some (Option.get (just_named table field sized), i) -> None
      | Some sized ->
          let named = if name <> "" then field_text name else if List.length fields = 1 then "" else Printf.sprintf "part %d" (i + 1) in
          let words wants = Printf.sprintf "%s wants %s%s" who (if named = "" then "" else named ^ ": ") wants in
          let name = if named = "" then "the value" else named in
          let sum = sum ~value sized.sat in
          let low, high, names =
            match sized.size with
            | Any -> (None, None, [])
            | Exactly a -> (Some (sum a), Some (sum a), a.names)
            | Between (low, high) -> (Some (sum low), Option.map sum high, low.names @ Option.fold ~none:[] ~some:(fun (a : amount) -> a.names) high)
          in
          let numbers = List.filter_map (fun (n, times, _) -> Option.map (fun i -> (i, times)) (is_named n fields)) names in
          let weight = List.fold_left (fun all (_, times) -> Int64.add all (Int64.abs times)) 0L numbers in
          let names = List.fold_left (fun found (n, _, at) -> if List.mem_assoc n found then found else found @ [ (n, value (n, at)) ]) [] names in
          Option.map
            (fun holds -> { part = i; value = local i sized.sat; low = Option.get low; high; names; needs = List.sort_uniq compare (List.map fst numbers); weight; holds })
            (condition table ~value ~words ~name (local i sized.sat) sized)
      | None -> None
    in
    List.filter_map Fun.id (List.mapi (fun i (field, sized) -> one i field sized) (List.combine fields sizes))

(* For a value from outside, of which nobody has proven anything. 2 × n has to fit into 64 bits, or this would stop. *)
let asked ~own (rule : rule) =
  let make ty e = { T.e; ty; pos = rule.holds.test.pos } in
  let yes a b = make bool (T.If (a, b, make bool (T.Bool false))) and at_most a b = make bool (T.Compare (Common.Le, a, b)) in
  let number n = make i64 (T.Int n) in
  let most = Int64.div 0x4000_0000_0000_0000L (Int64.max 1L rule.weight) in
  let is_small i = let n () = make i64 (T.Local (own i)) in yes (at_most (number (Int64.neg most)) (n ())) (at_most (n ()) (number most)) in
  List.fold_right (fun i test -> yes (is_small i) test) rule.needs rule.holds.test

(* ---- where a type is defined ---- *)

(* When all types are known: does everything in the brackets have a meaning? Gives the field that is as long as the type itself. *)
let settle (table : Types.table) key (length : (string * pos) option) =
  let d = Hashtbl.find table key in
  let used sized =
    let of_amount (a : amount) = List.map (fun (n, _, at) -> (n, at)) a.names in
    match sized with
    | Some { size = Exactly a; _ } -> of_amount a
    | Some { size = Between (low, high); _ } -> of_amount low @ Option.fold ~none:[] ~some:of_amount high
    | Some { size = Any; _ } | None -> []
  in
  match d.shape with
  | Record fields ->
      let sizes = match d.sizes with [ sizes ] -> sizes | _ -> List.map (fun _ -> None) fields in
      let first n = List.find_index (fun (field, sized) -> just_named table field sized = Some n) (List.combine fields sizes) in
      let found =
        Option.map
          (fun (n, at) ->
            match (is_named n fields, first n) with
            | Some i, _ | None, Some i -> (n, i)
            | None, None -> error at "nothing says what %s is: some field has to be an Array with the length [%s] alone, or %s: I64" n n n)
          length
      in
      let known (n, at) =
        if is_named n fields = None && Option.map fst found <> Some n then
          if List.mem_assoc n fields then error at "%s is no I64, so it cannot stand in a length or a limit" n
          else if found <> None && first n <> None then error at "%s is another length than %s; a type with two is not built yet" n (fst (Option.get found))
          else if first n <> None then error at "%s is the length of a field, so it stands behind the name of the type as well: type %s [%s] ← …" n (String.concat " " (plain key :: d.params)) n
          else error at "nothing says what %s is; it can be a field %s: I64, or the length of the type, as in type %s [%s] ← …" n n (String.concat " " (plain key :: d.params)) n
      in
      let not_itself (name, ty) (n, at) = if n = name && look ty = i64 then error at "%s is the number itself; its limits can only be numbers and other names" n in
      List.iter2 (fun field sized -> List.iter (not_itself field) (used sized); List.iter known (used sized)) fields sizes;
      Hashtbl.replace table key { d with length = found }
  | Cases _ ->
      let only_numbers (n, at) =
        error at "%s has no meaning in a case, where only numbers stand, as in Sold(I64[1..]); a record can say how its fields belong together, as in type Range ← ⟨low: I64, high: I64[low..]⟩" n
      in
      List.iter (fun sizes -> List.iter (fun sized -> List.iter only_numbers (used sized)) sizes) d.sizes
  | Basic -> ()

(* The length of a type can be that of a field with such a type, but not without an end. When all are settled. *)
let has_end table key pos =
  let rec go seen key =
    if List.mem key seen then error pos "%s would be as long as another %s inside of it, and that as another, without an end" (plain key) (plain key);
    match measured table key with Some (_, (_, ty)) -> ( match look ty with Con (inner, _) when inner <> "Array" -> go (key :: seen) inner | _ -> ()) | None -> ()
  in
  go [] key

(* `rest` if this rule holds, and else what `refuse` gives. In front of it what it asks for. *)
let unless_it_fits (program : T.program) ~own ~place ~refuse (rule : rule) (rest : T.expr) =
  let limit = Option.get rule.holds.limit and test = asked ~own rule in
  let shown e = make string (T.Show e) in
  let which = range_in_words limit in
  let expected = Printf.sprintf "expected %s%s, found %s" limit.wants which (if limit.is_length then "the length " else "") in
  let it = measure program.types rule.value in
  let names = List.concat_map (fun (name, value) -> [ text (Printf.sprintf ", and %s is " name); shown value ]) rule.names in
  (* A call, since a record can have a limit at each of 1,000 fields, and this stands there for each. *)
  let why = if names = [] then call "Json.unfit" [] [ text expected; it ] string else make string (T.Join (text expected :: shown it :: names)) in
  let refused : T.expr = refuse (place rule.part) why in
  ([ test; refused ], make rest.ty (T.If (test, rest, refused)))

(* What is read from a text is made only if it keeps the lengths and limits in its type: nobody has proven anything about it. `place`: that of each part, `own` its local, and
   `refuse` what comes instead, for a place and the reason. `from`: where each part is, if it has no local yet. Then it is read right in front of what asks for it: with
   1,000 of them read at once, Cranelift would look for a place for all of them all the time. *)
let if_it_fits ?from (program : T.program) ty tag ~own ~place ~refuse (body : T.expr) =
  let count = match look ty with Con (key, arguments) -> List.length (parts_of program.types key arguments tag) | _ -> 0 in
  let numbers = if from = None then Hashtbl.create 1 else Hashtbl.of_seq (Seq.init count (fun i -> (own i, i))) in
  let read asked (rest : T.expr) =
    match from with
    | None -> rest
    | Some from ->
        let found = ref [] in
        let rec go (e : T.expr) =
          (match e.e with T.Local name -> Option.iter (fun i -> if not (List.mem i !found) then found := i :: !found) (Hashtbl.find_opt numbers name) | _ -> ());
          List.iter go (T.children e)
        in
        List.iter go asked;
        List.fold_left (fun rest i -> bind (own i) (from i) rest) rest !found
  in
  let one rule rest = let asked, whole = unless_it_fits program ~own ~place ~refuse rule rest in read asked whole in
  let body =
    match look ty with
    | Con (key, arguments) when is_ruled program.types key ->
        let parts = List.mapi (fun i (_, ty) -> local (own i) ty) (parts_of program.types key arguments tag) and why = local "why" string in
        let result = result ty broken in
        let refused = make string (T.Join [ text (Printf.sprintf "the rule of %s is broken: " (told key)); why ]) in
        read parts
        @@ choose
          (call (maker_id key) arguments parts result)
          [ (case 0 [ any ty ] result, body); (case 1 [ { T.p = T.PProduct [ name "why" string ]; pty = broken } ] result, refuse "" refused) ]
          body.ty
    | _ -> body
  in
  List.fold_right one (of_type ~own program.types ty tag) body
