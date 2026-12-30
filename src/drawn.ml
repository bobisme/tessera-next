(* Random values for the properties of `tessera test`. They follow from the type, as checked code like that in json.ml, so the evaluator and the
   native code draw the same. smaller.ml makes one smaller that failed.

   A type that can contain itself gets a size: about how many parts of its own kind a value may have. Each value hands on what is left, in equal
   parts, to those of its parts that can grow, or 1 to a few of them if there are too many. At size 0 only cases are left that lead to an end, and arrays are empty. So drawing always ends. *)

open Types
open Typed
open Derived

(* The types that a value of this one is put together from. None if it is drawn as a whole. *)
let inside program ty =
  match look ty with
  | _ when own_random program ty <> None -> []
  | Tuple parts -> parts
  | Con (name, arguments) -> (
      match shape program.types name arguments with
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
        match shape program.types name arguments with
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

let parts program ty all =
  let growing = List.length (List.filter (grows program) all) in
  let left = if grows program ty then call ".sizeOfPart" [] [ local "size" i64; int growing ] i64 else int 0 in
  List.map (draw program left) all

let one_of all ty = match all with [ only ] -> only | _ -> choose (below (int (List.length all))) (List.mapi (fun i e -> ((if i = List.length all - 1 then any i64 else number i), e)) all) ty

let draw_body program ty =
  let size = local "size" i64 in
  let no_value = call ".stop" [ ty ] [ text (Printf.sprintf "%s has no value: each one would have to contain another" (Types.show ty)) ] ty in
  let product all = if least program ty all = None then no_value else make ty (Product (parts program ty all)) in
  let cases all =
    let possible, ends = possible program ty all in
    let made (tag, (_, held)) = make ty (Case (tag, parts program ty held)) in
    let tags which = one_of (List.map (fun (tag, _) -> int tag) which) i64 in
    let tag = if List.length possible = List.length all then below (int (List.length all)) else tags possible in
    if possible = [] then no_value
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
      match shape program.types name arguments with
      | Record fields -> product (List.map snd fields)
      | Cases all -> cases all
      | Basic -> failwith ("no random values for " ^ name))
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
  | _ when own_random program ty <> None -> None
  | Tuple parts -> all parts (fun values -> Product values)
  | Con ("Array", [ item ]) -> Some (list item [])
  | Con (name, arguments) -> (
      match shape program.types name arguments with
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
  Hashtbl.replace makers ".randomOf" (fun program ty own _ -> define program own ~types:[ "a" ] [ ("size", i64) ] ty (draw_body program ty))
