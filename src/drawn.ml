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
let minus a b = make i64 (Arithmetic (Sub, a, b))
let if_ test yes no = make yes.ty (If (test, yes, no))

(* From low to high, or low if there is nothing between. Mostly small if there is no end (`wide`: what is large there), and often at one of the ends. `most`: no further
   than so many from low, since it is a length: an array has at most four items more than it has to, and a number that others are as long as is at most nine more. *)
let number_between ?most ?(wide = int 1000) low high =
  let low' = local "low" i64 in
  let width = match (high, most) with
    | None, Some most -> most
    | None, None -> if_ (is_less (int 0) (below (int 4))) (int 10) wide
    | Some high, _ -> plus (minus high low') (int 1)
  in
  let width' = local "width" i64 in
  let width = match (most, high) with Some most, Some _ -> bind "width" width (if_ (is_less most width') most width') | _ -> width in
  let any_of_them = plus low' (below width') in
  let some = choose (below (int 8)) [ (number 0, low'); (number 1, plus low' (minus width' (int 1))); (any i64, any_of_them) ] i64 in
  bind "low" low (bind "width" width (if_ (is_less width' (int 1)) low' some))

let length_between = number_between ~most:(int 5)

(* The first number of a circle, a: I64[b..] and b: I64[a..=20]: only one of its ends may be known by now, or none. *)
let number_from ?most ?(wide = int 1000) ~is_known low high =
  let up low high = number_between ?most ~wide low high in
  match (high, most) with
  | _ when is_known low -> up low (match high with Some end_ when is_known end_ -> high | _ -> None)
  | Some high, _ when is_known high -> minus high (up (int 0) None)
  | _, Some most -> below most
  | _, None -> number_between (minus (int 0) wide) (Some wide)

(* What others are measured with comes first. If there is no such one left: one that needs others only for its items (`half`: without them), and otherwise one that is
   part of a circle, since what is measured with a circle can wait. *)
let rec in_order ~needs ~half made = function
  | [] -> List.rev made
  | left ->
      let is_ready needs x = List.for_all (fun y -> List.mem y made) (needs x) in
      let is_in_circle x =
        let rec leads_to seen y = List.exists (fun z -> z = x || ((not (List.mem z seen)) && leads_to (z :: seen) z)) (needs y) in
        leads_to [ x ] x
      in
      let next = Option.value (List.find_map (fun is_good -> List.find_opt is_good left) [ is_ready needs; is_ready half; is_in_circle ]) ~default:(List.hd left) in
      in_order ~needs ~half (next :: made) (List.filter (( <> ) next) left)

(* An array, or a value of a type Table [n], of this length; of another one if there is no such value, so whoever wants this one has to look. `draw_item`: each of its
   items, of this size. *)
let of_length ?draw_item program size ty count =
  match look ty with
  | Con ("Array", [ item ]) ->
      let count' = local "count" i64 and each = local "each" i64 in
      let draw_item = Option.value draw_item ~default:(fun size -> draw program size item) in
      let items = call "Array.randomInto" [ item ] [ count'; from_nothing item (draw_item each); list item [] ] ty in
      bind "count" (bind "count" count (if_ (is_less count' (int 0)) (int 0) count')) (bind "each" (if grows program item then call ".sizeOfPart" [] [ size; count' ] i64 else int 0) items)
  | _ -> call ".randomOfLength" [ ty ] [ size; count; int 60 ] ty

(* At size 0 a tree is as short as it may be, or drawing would not end. *)
let at_an_end program ty shortest drawn = if grows program ty then if_ (is_less (int 0) (local "size" i64)) drawn shortest else drawn

(* For a type with a rule of its own: numbers with which nobody gets too far, since a rule that stops would end the whole test. *)
let rec small_number program size ty =
  match look ty with
  | Con ("I64", _) -> choose (below (int 4)) [ (number 0, minus (below (int 2001)) (int 1000)); (any i64, below (int 12)) ] i64
  | Con ("F64", _) -> make f64 (Arithmetic (Div, make f64 (ToFloat (small_number program size i64)), choose (below (int 2)) [ (number 0, make f64 (Float 1.0)); (any i64, make f64 (Float 8.0)) ] f64))
  | Con ("Array", [ item ]) when not (grows program item) -> call "Array.randomWith" [ item ] [ from_nothing item (small_number program size item) ] ty
  | _ -> draw program size ty

(* The conditions of a chain or a ∧, each for itself. *)
let rec conjuncts (e : expr) =
  match e.e with
  | If (a, b, { e = Bool false; _ }) -> conjuncts a @ conjuncts b
  (* 0 ≤ points ≤ most: the one in the middle has a name of its own. *)
  | Let ({ p = PName own; _ }, ({ e = Local _; _ } as middle), body) ->
      let here (e : expr) = if e.e = Local own then middle else e in
      let one (e : expr) = match e.e with Compare (op, a, b) -> { e with e = Compare (op, here a, here b) } | _ -> e in
      let all = conjuncts body in
      if List.exists (fun e -> places_of own (one e) <> []) all then [ e ] else List.map one all
  | _ -> [ e ]

(* What a condition asks of a value that stands alone on one side of it: the value, and what else it could be. *)
let asks_of (e : expr) =
  match e.e with
  | Compare (op, ({ e = Local own; _ } as a), b) when places_of own b = [] -> Some (own, op, a, b)
  | Compare (op, a, ({ e = Local own; _ } as b)) when places_of own a = [] ->
      Some (own, (match op with Lt -> Gt | Le -> Ge | Gt -> Lt | Ge -> Le | same -> same), b, a)
  | _ -> None

(* The rule behind `requires` below the type of `made`, for its parts `values`. A number that breaks a line of it becomes what that line compares it with, or one close to that. *)
let keeping_own_rule program ty values made ~again =
  match look ty with
  | Con (key, arguments) when is_ruled program.types key ->
      let result = result ty Rules.broken in
      let ask values = choose (call (maker_id key) arguments values result) [ (case 0 [ name "good" ty ] result, local "good" ty); (any result, again) ] ty in
      if arguments <> [] then ask values
      else
        let f = Hashtbl.find program.functions (rule_id key) in
        let names = List.map (fun ((pattern : pattern), ty) -> match pattern.p with PName own -> (own, ty) | _ -> failwith "a rule takes fields") f.params in
        let by = below (int 3) in
        let near op (b : expr) =
          let is_whole = look b.ty = i64 in
          let far n = if is_whole then n else make f64 (ToFloat n) in
          let add op n = make b.ty (Arithmetic (op, b, far n)) in
          match (op : Syntax.compare) with Eq -> b | Le -> add Sub by | Lt -> add Sub (plus by (int 1)) | Ge -> add Add by | Gt | Ne -> add Add (plus by (int 1))
        in
        let one (test : expr) rest =
          let kept = if_ test rest again in
          match asks_of test with
          | Some (own, op, value, other) when List.mem_assoc own names && List.mem (look value.ty) [ i64; f64 ] -> bind own (if_ test value (near op other)) kept
          | _ -> kept
        in
        (* Copies: these are tried with one value after the other, and one_value.ml takes an expression of the program to have one value in each call. *)
        let tests = List.concat_map (fun (c : condition) -> if c.limit = None then conjuncts (built c.test) else []) f.requires in
        let mended = List.fold_right one tests (ask (List.map (fun (own, ty) -> local own ty) names)) in
        List.fold_right2 (fun (own, _) value body -> bind own value body) names values mended
  | _ -> made

(* `n`: the length of the type itself. `again`: what else to give if these do not fit together. *)
let keeping_rule program ty tag types ~n ~again =
  let rules = Rules.of_type program.types ty tag in
  let size = size_of_parts program ty types and own i = Rules.numbered i in
  let measured = match look ty with Con (key, _) -> Option.map fst (Rules.measured program.types key) | _ -> None in
  let is_own = match look ty with Con (key, _) -> is_ruled program.types key | _ -> false in
  let is_needed i = List.exists (fun (rule : Rules.rule) -> List.mem i rule.needs) rules in
  let is_number i = look (List.nth types i) = i64 and is_in i e = places_of (own i) e <> [] in
  (* Is something as long as this number says, or as another one that is no less? *)
  let rec is_length seen i =
    let by (rule : Rules.rule) = if is_number rule.part then (not (List.mem rule.part seen)) && is_in i rule.low && is_length (i :: seen) rule.part else List.mem i rule.needs in
    List.exists by rules
  in
  let needs i = match List.find_opt (fun (rule : Rules.rule) -> rule.part = i) rules with Some rule when measured <> Some i -> List.filter (( <> ) i) rule.needs | _ -> [] in
  let order = in_order ~needs ~half:needs [] (List.mapi (fun i _ -> i) types) in
  let is_known i e = not (List.exists (fun later -> is_in later e) (List.drop (Option.get (List.find_index (( = ) i) order)) order)) in
  let one i part =
    (* ⟨n: I64, kids: Array Tree [n]⟩ *)
    let counts_trees = List.exists (fun (rule : Rules.rule) -> List.mem i rule.needs && grows program (List.nth types rule.part)) rules in
    let number shortest drawn = if counts_trees then at_an_end program ty shortest drawn else drawn in
    let most = if is_length [] i then Some (int 10) else None in
    match List.find_opt (fun (rule : Rules.rule) -> rule.part = i) rules with
    | _ when measured = Some i -> if is_number i then n else of_length program size part n
    | Some { low; high; _ } when is_number i -> number low (number_from ?most ~is_known:(is_known i) low high)
    | Some { low; high; _ } -> of_length program size part (at_an_end program part low (length_between low high))
    | None -> if is_needed i then number (int 0) (below (int 10)) else if is_own then small_number program size part else draw program size part
  in
  let values = List.mapi (fun i ty -> local (own i) ty) types in
  let made = make ty (match look ty with Con (key, _) when (match (Hashtbl.find program.types key).shape with Record _ -> true | _ -> false) -> Product values | _ -> Case (tag, values)) in
  let checked = List.fold_right (fun (rule : Rules.rule) rest -> if_ rule.holds.test rest again) rules (keeping_own_rule program ty values made ~again) in
  List.fold_right (fun i body -> bind (own i) (one i (List.nth types i)) body) order checked

let no_value program ty =
  let why = match look ty with
    | Con (key, _) when is_ruled program.types key -> Printf.sprintf "no random value of %s keeps the rule of this type; draw its fields, and make it of them with %s.make" (Types.show ty) (plain key)
    | _ -> Printf.sprintf "no random value of %s keeps the lengths and limits in this type" (Types.show ty)
  in
  call ".stop" [ ty ] [ text why ] ty

(* A record. *)
let draw_length program ty =
  let left = local "left" i64 and n = local "n" i64 in
  (* Of a length that somebody wants, `of_length` gives 20 tries more. *)
  let another = if_ (is_less (int 40) left) n (call "I64.modulo" [] [ plus n (int 1); int 40 ] i64) in
  let again = if_ (is_less (int 0) left) (call ".randomOfLength" [ ty ] [ local "size" i64; another; make i64 (Arithmetic (Sub, left, int 1)) ] ty) (no_value program ty) in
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
      if Rules.has_rule program.types ty tag then keeping_rule program ty tag held ~n:(int 0) ~again:(no_value program ty) else make ty (Case (tag, parts program ty held))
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

(* ---- behind the for of a property ---- *)

let free = { between = None; parts = [] }

(* How long an array is of which nobody says it. *)
let any_length () = below (plus (below (int 16)) (int 1))

(* A value of this type with lengths and limits in it: days: Array Day. *)
let rec keeping program size (bounds : bounds) ty =
  let ty = closed ty in
  let part i = Option.value ~default:free (List.assoc_opt i bounds.parts) in
  let one i ty = keeping program size (part i) ty in
  let array_of draw_item item = of_length program size (array item) (any_length ()) ~draw_item in
  match (ty, bounds.between) with
  | _, None when bounds.parts = [] -> draw program size ty
  | Con ("I64", _), Some (low, high) -> number_between low high
  | Con ("Array", [ item ]), between -> (
      let draw_item size = keeping program size (part 0) item in
      match between with Some (low, high) -> of_length program size ty (length_between low high) ~draw_item | None -> array_of draw_item item)
  | Tuple parts, _ -> make ty (Product (List.mapi one parts))
  | Con ("Option", [ item ]), _ -> choose (below (int 2)) [ (number 0, make ty (Case (0, []))); (any i64, make ty (Case (1, [ one 0 item ]))) ] ty
  | Con ("Result", [ good; bad ]), _ -> choose (below (int 2)) [ (number 0, make ty (Case (0, [ one 0 good ]))); (any i64, make ty (Case (1, [ one 1 bad ]))) ] ty
  | Con ("Set", [ item ]), _ -> call "Set.from" [ item ] [ array_of (fun size -> keeping program size (part 0) item) item ] ty
  | Con ("Dict", [ key; value ]), _ -> call "Dict.from" [ key; value ] [ array_of (fun size -> keeping program size { free with parts = bounds.parts } (Tuple [ key; value ])) (Tuple [ key; value ]) ] ty
  | _, Some (low, high) -> of_length program size ty (length_between low high)
  | _, None -> draw program size ty

(* How many draws may not fit. *)
let most_draws = 1000

(* All values of a property, as a tuple or as the only one. The longer nothing fits, the further from 0 they may be: `more`, from 0 to 19. *)
let together program size draws { bounds; conditions } =
  let size' = local "size" i64 and more = local "more" i64 in
  let wide = make i64 (Arithmetic (Mul, plus more (int 1), int 1000)) and ten = plus (int 10) more in
  let all = List.combine draws bounds and names = List.map fst draws in
  let type_of own = List.assoc own draws and bounds_of own = snd (List.find (fun ((other, _), _) -> other = own) all) in
  let rec ends (b : bounds) = Option.fold ~none:[] ~some:(fun (low, high) -> low :: Option.to_list high) b.between @ List.concat_map (fun (_, b) -> ends b) b.parts in
  let rec lengths (b : bounds) ty =
    let parts = match look ty with Con (_, parts) | Tuple parts -> parts | _ -> [] in
    (if look ty = i64 then [] else ends { b with parts = [] }) @ List.concat_map (fun (i, b) -> lengths b (List.nth parts i)) b.parts
  in
  let is_in own e = places_of own e <> [] in
  let is_number own = look (type_of own) = i64 and is_array own = Rules.is_counted program.types (type_of own) in
  let is_needed own = List.exists (fun b -> List.exists (is_in own) (ends b)) bounds in
  (* Is something as long as this number says, or as another one that is no less? *)
  let rec is_length seen own =
    let is_above other = (not (List.mem other seen)) && is_number other && match (bounds_of other).between with Some (low, _) -> is_in own low | None -> false in
    List.exists (fun ((_, ty), b) -> List.exists (is_in own) (lengths b ty)) all || List.exists (fun other -> is_above other && is_length (own :: seen) other) names
  in
  let needs_of own b = List.filter (fun other -> other <> own && List.exists (is_in other) (ends b)) names in
  let needs own = needs_of own (bounds_of own) in
  let half own = if is_array own then needs_of own { (bounds_of own) with parts = [] } else needs own in
  let order = in_order ~needs ~half [] names in
  let is_known own e = not (List.exists (fun later -> is_in later e) (List.drop (Option.get (List.find_index (( = ) own) order)) order)) in
  (* next: Array (Index [n]) [n], or an array whose items need one that stands behind it. At first it is only as long as it will be; the items come when all lengths are there. *)
  let is_twice own = is_array own && not (List.for_all (is_known own) (ends { (bounds_of own) with between = None })) in
  let first own =
    let ty = type_of own and b = bounds_of own in
    match b.between with
    | between when is_number own && (between <> None || is_needed own) -> (
        let most = if is_length [] own then Some ten else None in
        match between with
        | Some (low, high) -> number_from ?most ~wide ~is_known:(is_known own) low high
        | None -> ( match most with Some most -> below most | None -> number_between (minus (int 0) wide) (Some wide)))
    | between when is_array own && (is_needed own || is_twice own) ->
        (* Three levels of [n] have n × n × n items. *)
        let count = match between with None when is_twice own -> below ten | None -> plus (any_length ()) (below (plus more (int 1))) | Some (low, high) -> number_between ~most:ten low high in
        let draw_item = match look ty with
          | Con ("Array", [ item ]) ->
              let short = match look item with Con ("Array", [ inner ]) -> list inner [] | _ -> draw program (int 0) item in
              Some (fun size -> if is_twice own then short else keeping program size (Option.value ~default:free (List.assoc_opt 0 b.parts)) item)
          | _ -> None
        in
        of_length ?draw_item program size' ty count
    | _ -> keeping program size' b ty
  in
  let second own =
    let length = Rules.measure program.types (local own (type_of own)) in
    keeping program size' { (bounds_of own) with between = Some (length, Some length) } (type_of own)
  in
  let values = List.map (fun (own, ty) -> local own ty) draws and pattern = List.map (fun (own, ty) -> name own ty) draws in
  let whole, pattern =
    match (values, pattern) with
    | [ value ], [ pattern ] -> (value, pattern)
    | _ -> let ty = Tuple (List.map snd draws) in (make ty (Product values), { p = PProduct pattern; pty = ty })
  in
  let drawn = List.fold_right (fun (own, value) body -> bind own value body) (List.map (fun own -> (own, first own)) order @ List.filter_map (fun own -> if is_twice own then Some (own, second own) else None) order) whole in
  let fits = List.fold_right (fun (c : condition) rest -> if_ c.test rest (truth false)) conditions (truth true) in
  let of_all body = make (Fun ([ whole.ty ], body.ty)) (Lambda ([ (pattern, whole.ty) ], body)) in
  let why (c : condition) =
    let what = match c.limit with Some limit -> Printf.sprintf "%s is not %s" limit.name limit.wants | None -> c.words ^ " is not so" in
    text (Printf.sprintf "%s%d random draws, and none keeps all lengths and limits behind this for. In the last one %s" (Syntax.place ~main:program.file c.test.pos) most_draws what)
  in
  let why = List.fold_right (fun (c : condition) rest -> if_ c.test rest (why c)) conditions (text "") in
  let draw = make (Fun ([ i64 ], whole.ty)) (Lambda ([ (name "more" i64, i64) ], drawn)) in
  bind "size" size (call ".randomThat" [ whole.ty ] [ draw; of_all fits; of_all why; int 0; int most_draws ] whole.ty)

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
