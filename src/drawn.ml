(* Random values for the properties of `tessera test`. They follow from the type, as checked code like that in json.ml, so the evaluator and the
   native code draw the same. smaller.ml makes one smaller that failed.

   A type that can contain itself gets a size: about how many parts of its own kind a value may have. Each value hands on what is left, in equal
   parts, to those of its parts that can grow, or 1 to a few of them if there are too many. At size 0 only cases are left that lead to an end, and arrays are empty. So drawing always ends. *)

open Types
open Typed
open Derived

(* Is this end of a length or limit surely above 0? [1..], [n + 1] and [n] with n: I64[1..] are. 1: yes, 0: it can be 0, -1: nobody knows. *)
let rec sign (rules : Rules.rule list) (e : expr) =
  match e.e with
  | Int n -> compare n 0L
  | Call _ -> 0
  | Arithmetic (Add, a, b) -> let a = sign rules a and b = sign rules b in if a < 0 || b < 0 then -1 else max a b
  | Arithmetic (Mul, a, b) -> let a = sign rules a and b = sign rules b in if a < 0 || b < 0 then -1 else a * b
  | Local own -> ( match List.find_opt (fun (rule : Rules.rule) -> own = Rules.numbered rule.part) rules with Some { low = { e = Int n; _ }; _ } -> compare n 0L | _ -> -1)
  | _ -> -1

(* What the cases or fields of a type hold. An array that cannot be empty, xs: Array Tree [1..], counts as its item: there is no end without one. *)
let shape program name arguments =
  let found = Types.shape program.types name arguments in
  let ty = Con (name, arguments) in
  if not (Rules.has_rules program.types ty) then found
  else
    let parts tag types =
      let rules = if Rules.has_rule program.types ty tag then Rules.of_type program.types ty tag else [] in
      let one i ty =
        match (look ty, List.find_opt (fun (rule : Rules.rule) -> rule.part = i) rules) with
        | Con ("Array", [ item ]), Some { low; _ } when sign rules low > 0 -> Tuple [ item ]
        | _ -> ty
      in
      List.mapi one types
    in
    match found with
    | Record fields -> Record (List.map2 (fun (name, _) ty -> (name, ty)) fields (parts 0 (List.map snd fields)))
    | Cases cases -> Cases (List.mapi (fun tag (name, types) -> (name, parts tag types)) cases)
    | Basic -> Basic

(* The types that a value of this one is put together from. None if it is drawn as a whole. *)
let inside program ty =
  match look ty with
  | _ when own_random program ty <> None -> []
  | Tuple parts -> parts
  | Con (name, arguments) -> (
      match shape program name arguments with
      | Record fields -> List.map snd fields
      | Cases cases -> List.concat_map snd cases
      | Basic -> arguments)
  | Fun _ | Var _ | Unknown _ -> []

(* Can its values grow without end, since it contains itself, or something that does? *)
let grows program ty =
  let ended = Hashtbl.create 16 and within = limit program.types in
  let rec go above ty =
    let ty = closed ty in
    List.mem ty above
    || (not (Hashtbl.mem ended ty))
       && ((not (within ty)) || List.exists (go (ty :: above)) (inside program ty)
          || (Hashtbl.replace ended ty (); false))
  in
  go [] ty

(* Is this type there inside of another one? *)
let reaches program wanted ty =
  let seen = Hashtbl.create 16 and within = limit program.types in
  let rec go ty =
    let ty = closed ty in
    ty = wanted || ((not (Hashtbl.mem seen ty)) && within ty && (Hashtbl.replace seen ty (); List.exists go (inside program ty)))
  in
  go ty

(* How deep the least value of a type is, for the types that this one can hold. A type without any value is not in the answer. *)
let least program ty =
  let all = Hashtbl.create 16 and least = Hashtbl.create 16 and within = limit program.types in
  let rec collect ty =
    let ty = closed ty in
    if (not (Hashtbl.mem all ty)) && within ty then (
      Hashtbl.replace all ty ();
      List.iter collect (inside program ty))
  in
  collect ty;
  let depth_of ty = Hashtbl.find_opt least (closed ty) in
  let deepest parts = List.fold_left (fun depth ty -> match (depth, depth_of ty) with Some a, Some b -> Some (max a b) | _ -> None) (Some 0) parts in
  let of_type ty =
    let below parts = Option.map succ (deepest parts) in
    match ty with
    | _ when own_random program ty <> None -> Some 0
    | Tuple parts -> below parts
    | Con (name, arguments) when not (List.mem name [ "Array"; "Dict" ]) -> (
        match shape program name arguments with
        | Record fields -> below (List.map snd fields)
        | Cases cases -> List.fold_left (fun best (_, parts) -> match (best, below parts) with Some a, Some b -> Some (min a b) | None, one | one, None -> one) None cases
        | Basic -> Some 0)
    | _ -> Some 0
  in
  let rec again () =
    let better = Hashtbl.fold (fun ty () better -> let now = of_type ty in if now <> Hashtbl.find_opt least ty then (ty, Option.get now) :: better else better) all [] in
    if better <> [] then (
      List.iter (fun (ty, depth) -> Hashtbl.replace least ty depth) better;
      again ())
  in
  again ();
  deepest

(* The cases that a value may have at all, each with its number, and those among them that surely lead to an end. *)
let possible program ty cases =
  let deepest = least program ty in
  let all = List.filter (fun (_, (_, parts)) -> deepest parts <> None) (List.mapi (fun tag case -> (tag, case)) cases) in
  match List.filter (fun (_, (_, parts)) -> not (List.exists (grows program) parts)) all with
  | [] ->
      let depth (_, (_, parts)) = deepest parts in
      let first = List.fold_left (fun best one -> min best (depth one)) (Some max_int) all in
      (all, List.filter (fun one -> depth one = first) all)
  | ends -> (all, ends)

(* ---- to draw a value ---- *)

let below n = call ".randomBelow" [] [ n ] i64
let from_nothing item body = make (Fun ([], item)) (Lambda ([], body))
let to_each own ty body = make (Fun ([ ty ], body.ty)) (Lambda ([ (name own ty, ty) ], body))

let rec draw program size ty =
  let ty = closed ty in
  match (own_random program ty, ty) with
  | Some own, _ -> call own [] [] ty
  | _, Con ("Array", [ item ]) when grows program item ->
      if least program item [ item ] = None then list item []
      else call "Array.randomSized" [ item ] [ size; to_each "own" i64 (draw program (local "own" i64) item) ] ty
  | _, Con ("Array", [ item ]) -> call "Array.randomWith" [ item ] [ from_nothing item (draw program size item) ] ty
  | _, Con ("Dict", [ key; value ]) -> call "Dict.from" [ key; value ] [ draw program size (array (Tuple [ key; value ])) ] ty
  | _, (Con ("Unit", _) | Fun _ | Unknown _ | Var _) -> make ty Unit
  | _ -> call ".randomOf" [ ty ] [ size ] ty

let size_of_parts program ty all =
  let growing = List.length (List.filter (grows program) all) in
  if grows program ty then call ".sizeOfPart" [] [ local "size" i64; int growing ] i64 else int 0

let parts program ty all = List.map (draw program (size_of_parts program ty all)) all

let one_of all ty = match all with [ only ] -> only | _ -> choose (below (int (List.length all))) (List.mapi (fun i e -> ((if i = List.length all - 1 then any i64 else number i), e)) all) ty

(* ---- a value that keeps the lengths and limits in its type ---- *)

let is_less a b = make bool (Compare (Syntax.Lt, a, b))
let plus a b = make i64 (Arithmetic (Add, a, b))
let if_ test yes no = make yes.ty (If (test, yes, no))

(* From low to high, or low if there is nothing between. Mostly small if there is no end, and often at one of the ends. An array has at most four items more
   than it has to. *)
let number_between ~is_length low high =
  let low' = local "low" i64 in
  let width = match high with None -> if is_length then int 4 else if_ (is_less (int 0) (below (int 4))) (int 10) (int 1000) | Some high -> plus (make i64 (Arithmetic (Sub, high, low'))) (int 1) in
  let width' = local "width" i64 in
  let width = if is_length && high <> None then bind "width" width (if_ (is_less (int 5) width') (int 5) width') else width in
  let any_of_them = plus low' (below width') in
  let some = choose (below (int 8)) [ (number 0, low'); (number 1, plus low' (make i64 (Arithmetic (Sub, width', int 1)))); (any i64, any_of_them) ] i64 in
  bind "low" low (bind "width" width (if_ (is_less width' (int 1)) low' some))

(* An array, or a value of a type Table [n], of this length. *)
let of_length program size ty count =
  match look ty with
  | Con ("Array", [ item ]) ->
      let count' = local "count" i64 and each = local "each" i64 in
      let items = call "Array.randomInto" [ item ] [ count'; from_nothing item (draw program each item); list item [] ] ty in
      bind "count" (bind "count" count (if_ (is_less count' (int 0)) (int 0) count')) (bind "each" (if grows program item then call ".sizeOfPart" [] [ size; count' ] i64 else int 0) items)
  | _ -> call ".randomOfLength" [ ty ] [ size; count; int 0 ] ty

(* At size 0 a tree is as short as it may be, or drawing would not end. *)
let at_an_end program ty shortest drawn = if grows program ty then if_ (is_less (int 0) (local "size" i64)) drawn shortest else drawn

(* `n`: the length of the type itself. `again`: what else to give if these do not fit together. *)
let keeping_rule program ty tag types ~n ~again =
  let rules = Rules.of_type program.types ty tag in
  let size = size_of_parts program ty types and own i = Rules.numbered i in
  let measured = match look ty with Con (key, _) -> Option.map fst (Rules.measured program.types key) | _ -> None in
  let is_needed i = List.exists (fun (rule : Rules.rule) -> List.mem i rule.needs) rules in
  let one i part =
    let is_number = look part = i64 in
    (* ⟨n: I64, kids: Array Tree [n]⟩ *)
    let counts_trees = List.exists (fun (rule : Rules.rule) -> List.mem i rule.needs && grows program (List.nth types rule.part)) rules in
    let number shortest drawn = if counts_trees then at_an_end program ty shortest drawn else drawn in
    match List.find_opt (fun (rule : Rules.rule) -> rule.part = i) rules with
    | _ when measured = Some i -> if is_number then n else of_length program size part n
    | Some { low; high; _ } when is_number -> number low (number_between ~is_length:false low high)
    | Some { low; high; _ } -> of_length program size part (at_an_end program part low (number_between ~is_length:true low high))
    | None -> if is_needed i then number (int 0) (below (int 10)) else draw program size part
  in
  (* What others are measured with comes first. In a circle, a: I64[b..] and b: I64[a..], somebody has to begin. *)
  let rec in_order made = function
    | [] -> List.rev made
    | left ->
        let is_ready i = match List.find_opt (fun (rule : Rules.rule) -> rule.part = i) rules with Some rule -> List.for_all (fun j -> List.mem j made) rule.needs | None -> true in
        let next = match measured with Some i when made = [] -> i | _ -> ( match List.find_opt is_ready left with Some i -> i | None -> List.hd left) in
        in_order (next :: made) (List.filter (( <> ) next) left)
  in
  let order = in_order [] (List.mapi (fun i _ -> i) types) in
  let is_late i needed = Option.get (List.find_index (( = ) needed) order) > Option.get (List.find_index (( = ) i) order) in
  let values = List.mapi (fun i ty -> local (own i) ty) types in
  let made = make ty (match look ty with Con (key, _) when (match (Hashtbl.find program.types key).shape with Record _ -> true | _ -> false) -> Product values | _ -> Case (tag, values)) in
  let checked = List.fold_right (fun (rule : Rules.rule) rest -> if_ rule.holds.test rest again) rules made in
  let value i =
    let part = List.nth types i in
    match List.find_opt (fun (rule : Rules.rule) -> rule.part = i) rules with
    | Some rule when measured <> Some i && List.exists (is_late i) rule.needs -> if look part = i64 then below (int 10) else draw program size part
    | _ -> one i part
  in
  List.fold_right (fun i body -> bind (own i) (value i) body) order checked

let no_value ty = call ".stop" [ ty ] [ text (Printf.sprintf "no random value of %s keeps the lengths and limits in this type" (Types.show ty)) ] ty

(* A record. *)
let draw_length program ty =
  let left = local "left" i64 and n = local "n" i64 in
  let another = call "I64.modulo" [] [ plus n (int 1); int 40 ] i64 in
  let again = if_ (is_less (int 0) left) (call ".randomOfLength" [ ty ] [ local "size" i64; another; make i64 (Arithmetic (Sub, left, int 1)) ] ty) (no_value ty) in
  match look ty with
  | Con (name, arguments) -> (
      match Types.shape program.types name arguments with
      | Record fields -> keeping_rule program ty 0 (List.map snd fields) ~n ~again
      | _ -> failwith "only a record has a length")
  | _ -> failwith "only a record has a length"

let draw_body program ty =
  let size = local "size" i64 in
  let endless = call ".stop" [ ty ] [ text (Printf.sprintf "%s has no value: each one would have to contain another" (Types.show ty)) ] ty in
  let or_endless all drawn = if least program ty all = None then endless else drawn in
  let product all = or_endless all (make ty (Product (parts program ty all))) in
  (* `held`: what each one holds, where `all` has the item in place of an array that cannot be empty. *)
  let cases all held =
    let possible, ends = possible program ty all in
    let made (tag, _) =
      let held = snd (List.nth held tag) in
      if Rules.has_rule program.types ty tag then keeping_rule program ty tag held ~n:(int 0) ~again:(no_value ty) else make ty (Case (tag, parts program ty held))
    in
    let tags which = one_of (List.map (fun (tag, _) -> int tag) which) i64 in
    let tag = if List.length possible = List.length all then below (int (List.length all)) else tags possible in
    if possible = [] then endless
    else
      let tag =
        if not (grows program ty) then tag
        else
          (* Those that end are drawn twice: most of the cases of a tree may have no parts, and there have to be deep ones. *)
          let again = choose tag [ ({ p = POr (List.map (fun (tag, _) -> number tag) ends); pty = i64 }, tag); (name "tag" i64, local "tag" i64) ] i64 in
          make i64 (If (make bool (Compare (Le, size, int 0)), tags ends, if List.length ends = List.length possible then tag else again))
      in
      let last = fst (List.nth possible (List.length possible - 1)) in
      if List.length possible = 1 then made (List.hd possible) else choose tag (List.map (fun one -> ((if fst one = last then any i64 else number (fst one)), made one)) possible) ty
  in
  match ty with
  | Tuple all -> product all
  | Con (name, arguments) -> (
      match (Types.shape program.types name arguments, shape program name arguments) with
      | Record _, Record fields when Rules.has_rule program.types ty 0 -> or_endless (List.map snd fields) (call ".randomOfLength" [ ty ] [ size; at_an_end program ty (int 0) (below (int 5)); int 40 ] ty)
      | Record fields, _ -> product (List.map snd fields)
      | Cases held, Cases all -> cases all held
      | _ -> failwith ("no random values for " ^ name))
  | Fun _ | Var _ | Unknown _ -> failwith "no random values for this type"

(* The simplest value of a type, and for a type with cases the number of that case. None: only a function of its file makes one. *)
let rec simplest program ty =
  let ty = closed ty in
  let all types whole =
    let values = List.map (simplest program) types in
    if List.mem None values then None else Some (make ty (whole (List.map Option.get values)))
  in
  match ty with
  | Con ("I64", _) -> Some (int 0)
  | Con ("F64", _) -> Some (make ty (Float 0.0))
  | Con ("Bool", _) -> Some (truth false)
  | Con ("String", _) -> Some (text "")
  | Con ("Rune", _) -> Some (make ty (Rune (Char.code 'a')))
  | Con ("Unit", _) -> Some (make ty Unit)
  | _ when own_random program ty <> None || Rules.has_rules program.types ty -> None
  | Tuple parts -> all parts (fun values -> Product values)
  | Con ("Array", [ item ]) -> Some (list item [])
  | Con (name, arguments) -> (
      match Types.shape program.types name arguments with
      | Record fields -> all (List.map snd fields) (fun values -> Product values)
      | Cases cases -> Option.bind (first_case program ty cases) (fun (tag, parts) -> all parts (fun values -> Case (tag, values)))
      | Basic -> None)
  | Fun _ | Var _ | Unknown _ -> None

and first_case program ty cases =
  let deepest = least program ty in
  let depth (_, (_, parts)) = Option.value ~default:max_int (deepest parts) in
  match List.mapi (fun tag case -> (tag, case)) cases with
  | [] -> None
  | one :: others ->
      let ((tag, (_, parts)) as best) = List.fold_left (fun best one -> if depth one < depth best then one else best) one others in
      if depth best = max_int then None else Some (tag, parts)

(* ---- what a property asks for ---- *)

(* The size in one of the hundred rounds: small values first. *)
let rounds = 100
let size_in round = round / 5
let size_in_round round = call "I64.quotient" [] [ round; int 5 ] i64

let () =
  let parameters = [ ("size", i64); ("n", i64); ("left", i64) ] in
  Hashtbl.replace makers ".randomOfLength" (fun program ty own _ -> define program own ~types:[ "a" ] parameters ty (draw_length program ty));
  Hashtbl.replace makers ".randomOf" (fun program ty own _ -> define program own ~types:[ "a" ] [ ("size", i64) ] ty (draw_body program ty))
