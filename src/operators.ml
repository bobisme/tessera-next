(* Operators: the types of their two sides, and what they work for. ∧, ∨ and ¬ become an `if` and stand in expressions.ml. *)

open Types
open Syntax
open Scope
open Fit
open Calls
module T = Typed

let is_literal (e : expr) = match e.e with Int _ | Float _ | Negative { e = Int _ | Float _; _ } -> true | _ -> false

let in_words = In_words.in_words

(* The same as one side of an × *)
let factor (e : expr) = match e.e with Range _ | Arithmetic _ -> "(" ^ in_words e ^ ")" | _ -> in_words e

let rec innermost ty = match Items.item_type ty with Some item -> innermost item | None -> look ty

(* Something written out of which a part does not say its type: [⟨a: 1⟩], (Dot, 2), Dict.from([("k", ⟨a: 1⟩)]). *)
let rec part_waits env (e : expr) =
  let one x = waits env x (fresh ()) || part_waits env x in
  match e.e with
  | Array items -> List.exists (function One x -> one x | Spread _ -> false) items
  | Tuple parts -> List.exists one parts
  | Call ({ e = Member ({ t = TName ("Dict", _); _ }, "from"); _ }, [ pairs ]) -> part_waits env pairs
  | _ -> false

let tries_inside = ref 0

(* Two values of one type. A number written out takes the type of the other side. `own`: what stands below the type of the left or of the right
   side for this sign; the other side may have another type then. `by_item`: an array on one side goes with the other side item by item. `known`: what
   was found out about the two sides before. Nothing here may be looked at twice where once is enough: at each step of a long chain, that would double. *)
let operands ?(known = (None, None)) ?(by_item = false) ?(own = fun ~right:_ _ -> None) ?(own_right = fun () -> false) ?(need_line = fun ~right:_ _ -> ()) env want a b =
  let is_decimal (x : expr) = match x.e with Float _ | Negative { e = Float _; _ } -> true | _ -> false in
  let do_not_mix left right whole = error b.pos "%s and %s do not mix; write F64.from(%s)" (show left) (show right) (in_words whole) in
  let same (a, b) = `Same (a, b) in
  let known_a, known_b = known in
  (* Of (points(1), None) = ([⟨x: 1⟩], origin) each side says a part. The left one goes first if it is good by itself, and only else the right one: hence a second look,
     and only four times inside of each other, since each such comparison in another one doubles the work. *)
  let known_a =
    if by_item || known_a <> None || !tries_inside = 4 || not (part_waits env a) then known_a
    else (
      incr tries_inside;
      Fun.protect ~finally:(fun () -> decr tries_inside) (fun () -> Result.to_option (attempt env (fun () -> expr env (fresh ()) a))))
  in
  let look_at known x = match known with Some value -> value | None -> expr env (fresh ()) x in
  (* Speed(3) × Seconds(4): for a sign the type of each side decides which line is meant, so what says its type is not made to fit the other side. *)
  let says_little x = waits env x (fresh ()) && not (by_item && is_short_case env x && says_its_type env x) in
  let waits known x = known = None && (says_little x || ((not by_item) && part_waits env x)) in
  let fits i (f : signature) ty = attempt env ~keep:(fun _ -> false) (fun () -> unify (substitute (instantiate f.tparams) (List.nth f.ptypes i)) ty) = Ok true in
  (* Both sides: in Box(1.5) + (1 - 2) with (Box(a): Box a) + (b: a) the right side alone fits as an I64, but the left one says F64. *)
  let fit_together (f : signature) left right =
    let types = substitute (instantiate f.tparams) in
    attempt env ~keep:(fun _ -> false) (fun () -> List.for_all2 (fun wanted ty -> unify (types wanted) ty) f.ptypes [ left; right ]) = Ok true in
  let is_array ty = by_item && Items.item_type ty <> None in
  (* What stands beside an array and says little about its type. A number can stand in the loop as it is, but a record is worked out once and before
     it, also for the sake of a ? in it. *)
  let beside ~right array (x : expr) =
    if is_literal x then `Open x
    else
      match own ~right:(not right) (innermost array) with
      | None -> `Open x
      | Some f -> (
          match open_signature env x.pos f with
          | _, [ left; other ], _ ->
              let its, mine = if right then (left, other) else (other, left) in
              if fits (if right then 0 else 1) f (innermost array) then ignore (unify its (innermost array));
              `Done (expr env mine x)
          | _ -> `Open x)
  in
  if is_literal a && is_literal b then
    let is_var = match look want with Var _ -> true | _ -> false in
    let ty = if is_var then want else if look want = f64 || is_decimal a || is_decimal b then f64 else i64 in
    let a = expr env ty a in
    same (a, expr env ty b)
  (* M(3) - l: the other side says nothing about this one, since it can be of another type. *)
  else if is_literal a || (waits known_a a && not (by_item && is_short_case env a)) then
    let second = b in
    let b = look_at known_b b in
    if is_array b.ty then `Items (beside ~right:false b.ty a, `Done b)
    else match own ~right:true b.ty with
    | Some f -> `Own (f, `Open a, `Done b)
    | None ->
        need_line ~right:true b.ty;
        if is_decimal a && look b.ty = i64 then do_not_mix f64 b.ty second;
        same (after env (Some b) b.ty a, b)
  else
    let left = look_at known_a a in
    let of_left = own ~right:false left.ty in
    if is_array left.ty && (is_literal b || waits known_b b) then `Items (`Done left, beside ~right:true left.ty b)
    else if is_literal b || waits known_b b || has_kinds env left.ty then (
      match of_left with Some f -> `Own (f, `Done left, `Open b) | None ->
          need_line ~right:false left.ty;
          if is_decimal b && look left.ty = i64 then do_not_mix left.ty f64 a;
          same (left, after env (Some left) left.ty b))
    else
      match of_left with
      | Some f when not (own_right ()) -> (
          (* price × quantities, unless the line below the type takes the array itself. *)
          let own = `Own (f, `Done left, `Open b) in
          let may_take_array = match f.ptypes with [ _; ty ] -> (match look ty with Var _ | Unknown _ -> true | ty -> Items.item_type ty <> None) | _ -> true in
          let takes () =
            let as_wanted () =
              match open_signature env b.pos f with
              | _, [ first; ty ], _ ->
                  if fits 0 f left.ty then ignore (unify first left.ty);
                  expr env ty b
              | _ -> look_at known_b b
            in
            attempt env as_wanted
          in
          (* Looks inside of each other can double at each step, so they are counted. When there were too many, only the look
             without a hint is left, and its mistake is the one that is said. *)
          let is_over () = !hints >= most_hints in
          let is_early = may_take_array && (not (knows_itself b)) && not (is_over ()) in
          let may_differ (right : T.expr) = (takes_hint right || has_kinds env (List.nth f.ptypes 1)) && near (List.nth f.ptypes 1) right.ty in
          let need_more () = if is_over () then raise (Too_many_hints b.pos) in
          (* What it was is decided before it is forgotten: afterwards its type may be unknown. *)
          let look () =
            let before = !hints in
            let was = ref `Neither in
            let keep (right : T.expr) = was := if fit_together f left.ty right.ty then `Fits else if is_array right.ty then `Array else `Neither; !was <> `Neither in
            match (attempt env ~keep (fun () -> look_at known_b b), !was) with
            | Ok right, `Fits -> `Own (f, `Done left, `Done right)
            (* Once more with the wanted type, but only if that could change something. *)
            | Ok right, `Array when may_take_array && (not is_early) && may_differ right -> (
                need_more ();
                let looked = !hints in
                incr hints;
                match takes () with
                | Ok right -> `Own (f, `Done left, `Done right)
                | Error _ ->
                    hints := (2 * looked) - before + 1;
                    `Items (`Done left, `Done right))
            | Ok right, `Array -> `Items (`Done left, `Done right)
            | Ok _, `Neither ->
                need_more ();
                incr hints;
                own
            | Error (pos, message), _ ->
                hints := before + looks_in env pos b + 1;
                (* A calculation does not get better by knowing what is wanted of it. *)
                if is_calculation b || is_over () then error pos "%s" message else own
          in
          if not by_item then own
          else if not is_early then look ()
          else
            let before = !hints in
            incr hints;
            match takes () with
            | Ok right -> `Own (f, `Done left, `Done right)
            | Error (pos, _) ->
                hints := before + looks_in ~whole:true env pos b + 1;
                look ())
      | _ -> (
          (* Length × Time can stand below Time, although Length has a × for something else. *)
          let right = look_at known_b b in
          let of_right = own ~right:true right.ty in
          let takes i f ty = match f with Some f -> fits i f ty | None -> false in
          match (of_right, of_left) with
          | _ when (is_array left.ty && not (takes 0 of_right left.ty)) || (is_array right.ty && not (takes 1 of_left right.ty)) -> `Items (`Done left, `Done right)
          | Some f, None -> `Own (f, `Done left, `Done right)
          | Some f, Some _ when fits 0 f left.ty -> `Own (f, `Done left, `Done right)
          | _, Some f -> `Own (f, `Done left, `Done right)
          | None, None -> (
              need_line ~right:false left.ty;
              need_line ~right:true right.ty;
              match (look left.ty, look right.ty) with
              | Con ("F64", _), Con ("I64", _) -> do_not_mix left.ty right.ty b
              | Con ("I64", _), Con ("F64", _) -> do_not_mix left.ty right.ty a
              | _, Con ("Result", [ good; bad ]) when kinds_in env bad <> [] -> same (fst (result_into_kinds env a.pos good bad left), right)
              | _ when kinds_in env right.ty <> [] -> same (into_kinds env a.pos right.ty left, right)
              | _ ->
                  if inside right.ty = None && not (is_unknown right.ty) then need_inside left;
                  expect b.pos left.ty right.ty;
                  same (left, right)))

(* What stands below a type is called as any other function. *)
let own_call env want pos f a b = apply env want pos f [ a; b ]

(* A type of the program without a line for this sign. Said first, since for prices × 2 it is not the 2 that is wrong. *)
let need_line env pos name ty =
  if of_program env ty then
    let own = match look ty with Con (key, _) -> type_name env key | _ -> "" in
    let sign = sign_text name and words () = match look ty with Con (key, _) -> own_words env key | _ -> "" in
    let is_there name = own_operator env name ty <> None in
    (* a - b is not b - a. *)
    let turned = if List.mem sign [ operator Add; operator Mul ] then "turn the two around, or " else "" in
    if is_there (from_right name) then error pos "%s stands on the right side of %s only; %swrite a line for it below the type" own sign turned
    else if String.starts_with ~prefix:"…" name && is_there (String.sub name (String.length "…") (String.length name - String.length "…")) then error pos "%s stands on the left side of %s only; %swrite a line for it below the type" own sign turned
    else error pos "there is no %s for %s; it needs a line below the type, such as (a: %s) %s (b: %s) ← …" sign own (words ()) sign (words ())

let rec depth ty = match Items.item_type ty with Some item -> 1 + depth item | None -> 0

(* An array of numbers written out, or of such arrays: each number takes the type that the other side has. *)
let rec is_literal_array (e : expr) =
  match e.e with Array (_ :: _ as items) -> List.for_all (function One x -> is_literal x || is_literal_array x | Spread _ -> false) items | _ -> false

let rec has_decimal (e : expr) =
  match e.e with Float _ | Negative { e = Float _; _ } -> true | Array items -> List.exists (function One x | Spread x -> has_decimal x) items | _ -> false

(* What an item of a side is called: no name of a program has a space. *)
let left_item = "left item"
let right_item = "right item"

let need_same_shape pos op (a : expr) (b : expr) left right =
  let deep_a = depth left and deep_b = depth right in
  if deep_a > 0 && deep_b > 0 && deep_a <> deep_b && not (is_unknown (innermost left) || is_unknown (innermost right)) then
    let sign = sign_text (operator op) in
    let grid, each = if deep_a > deep_b then (a, Printf.sprintf "row %s %s" sign (factor b)) else (b, Printf.sprintf "%s %s row" (factor a) sign) in
    error pos "%s and %s do not have the same shape, and nothing is repeated to make sizes fit; for each row write map(%s, row ↦ %s)" (show left) (show right) (in_words grid) each

let need_same_numbers (a : expr) (b : expr) left right =
  let rec map_all n from =
    if n = 0 then Printf.sprintf "F64.from(%s)" from
    else if n = 1 then Printf.sprintf "map(%s, F64.from)" from
    else Printf.sprintf "map(%s, row ↦ %s)" from (map_all (n - 1) "row")
  in
  let stop ty (whole : expr) = error b.pos "%s and %s do not mix; write %s" (show left) (show right) (map_all (depth ty) (in_words whole)) in
  match (innermost left, innermost right) with
  | Con ("F64", _), Con ("I64", _) -> stop right b
  | Con ("I64", _), Con ("F64", _) -> stop left a
  | _ -> ()

(* What is written out as an array gets its type here: F64 if there is one on any of the two sides, or if `wanted` says so. *)
let close env wanted a b left right =
  let is_f64 = function `Done (value : T.expr) -> innermost value.ty = f64 | `Open _ -> false in
  let decimal = has_decimal a || has_decimal b || is_f64 left || is_f64 right || wanted in
  let rec like (x : expr) = match x.e with Array (One first :: _) -> array (like first) | _ -> if decimal then f64 else fresh () in
  let one (x : expr) = function `Open _ when is_literal_array x -> `Done (expr env (like x) x) | side -> side in
  let left = one a left in
  (left, one b right)

let rec arithmetic env want (e : expr) op a b =
  let is_written x = is_literal x || is_literal_array x in
  let side x = if is_written x then `Open x else `Done (expr env (fresh ()) x) in
  let of_a_type = function `Done (value : T.expr) -> of_program env (innermost value.ty) | `Open _ -> false in
  let known = function `Done value -> Some value | `Open _ -> None in
  if not (is_literal_array a || is_literal_array b) then plain_arithmetic env want e op a b
  else (
    let left = side a in
    let right = side b in
    (* A type of the program may have a line for an array on the other side. *)
    if of_a_type left || of_a_type right then plain_arithmetic ~known:(known left, known right) env want e op a b
    else
      (* Not what is wanted of a quotient: of two whole numbers ÷ gives an F64, too, and // never does. *)
      let wanted = innermost want = f64 && op <> Div && op <> FloorDiv in
      let left, right = close env wanted a b left right in
      by_item env want e op a b left right)

and by_item env want (e : expr) op a b left right =
  let type_of (x : expr) = function `Done (value : T.expr) -> need_inside value; value.ty | `Open _ -> if has_decimal x then f64 else fresh () in
  let left_type = type_of a left in
  let right_type = type_of b right in
  need_same_shape e.pos op a b left_type right_type;
  (* // takes no F64 at all, so F64.from is no help. *)
  if op = FloorDiv then List.iter (fun ((x : expr), ty) -> if innermost ty = f64 then expect x.pos i64 f64) [ (a, left_type); (b, right_type) ];
  need_same_numbers a b left_type right_type;
  (* The lines before the loop, the array, the name for its item, and the side as it stands in the loop. *)
  let side own name (x : expr) = function
    | `Open x -> ([], [], [], x)
    | `Done (value : T.expr) -> (
        let x = { x with e = Name name } in
        match Items.item_type value.ty with
        | Some item -> let source = Items.read value in (source.lets, [ (source, own) ], [ (name, (own, item)) ], x)
        | None -> ([ (Items.name own value.ty, value) ], [], [ (name, (own, value.ty)) ], x))
  in
  let before, sources, names, a = side (made "left") left_item a left in
  let before', sources', names', b = side (made "right") right_item b right in
  let wanted = match Items.item_type want with Some item -> item | None -> fresh () in
  let body : T.expr = arithmetic (bind env (names @ names')) wanted { e with e = Arithmetic (op, a, b) } op a b in
  expect e.pos want (array body.ty);
  Items.loop e.pos (before @ before') (sources @ sources') body

and plain_arithmetic ?known env want (e : expr) op a b =
  let name = operator op in
  let named right = if right then from_right name else name in
  let own ~right ty = own_operator env (named right) ty and need_line ~right ty = need_line env e.pos (named right) ty in
  match operands ?known ~by_item:true ~own ~own_right:(fun () -> has_owner env (from_right name)) ~need_line env (if op = Div then fresh () else want) a b with
  | `Own (f, a, b) -> own_call env want e.pos f a b
  | `Items (left, right) -> by_item env want e op a b left right
  | `Same ((a : T.expr), (b : T.expr)) ->
      need_inside a;
      demand env e.pos "Num" a.ty
        (match look a.ty with Con ("String", _) -> "+ adds numbers; to join texts write f\"{a}{b}\". It" | _ -> "arithmetic");
      if op = Div then (
        (* Whole numbers are turned into F64 here, so it has to be known now what they are. *)
        let known = match look a.ty with Con (("I64" | "F64"), _) -> true | _ -> false in
        later env (fun () ->
            match look a.ty with
            | Var _ -> error e.pos "÷ for any type of number is not built yet"
            | Con ("I64", _) when not known -> error e.pos "the type of these numbers is not known here; give one of them a type"
            | _ -> ());
        let float (x : T.expr) = if look x.ty = i64 then { x with T.e = T.ToFloat x; ty = f64 } else x in
        is e want f64 (T.Arithmetic (Div, float a, float b)))
      else (
        if op = FloorDiv then expect e.pos i64 a.ty;
        is e want a.ty (T.Arithmetic (op, a, b)))

(* The same for each item of this array: `make` gets its name. *)
let each_item env want (e : expr) (value : T.expr) item make =
  let own = made "item" in
  let wanted = match Items.item_type want with Some item -> item | None -> fresh () in
  let body : T.expr = make (bind env [ (left_item, (own, item)) ]) wanted { e = Name left_item; pos = value.pos } in
  expect e.pos want (array body.ty);
  let source = Items.read value in
  Items.loop e.pos source.lets [ (source, own) ] body

(* value² is value × value, but the value is worked out once. *)
let rec square env want (e : expr) value =
  if is_literal value then arithmetic env want e Mul value value
  else
    let value = expr env (if Items.item_type want <> None then want else fresh ()) value in
    match Items.item_type value.ty with
    | Some item -> each_item env want e value item (fun env want x -> square env want { e with e = Square x } x)
    | None ->
        let own = made "value" in
        let x = { e = Name left_item; pos = value.pos } in
        let body = plain_arithmetic (bind env [ (left_item, (own, value.ty)) ]) want e Mul x x in
        Items.first [ (Items.name own value.ty, value) ] body

(* a @ b: for each row of a, the sum of row × b, or one such sum for each column of b. For F64 the library has a quicker way to the same numbers. *)
let product env want (e : expr) a b =
  let side x = if is_literal_array x then `Open x else `Done (expr env (fresh ()) x) in
  let left = side a in
  let right = side b in
  let left, right = match close env (innermost want = f64) a b left right with `Done left, `Done right -> (left, right) | _ -> assert false in
  need_inside left;
  need_inside right;
  (match (depth left.ty, depth right.ty) with
  | 2, (1 | 2) -> ()
  | 1, 1 -> error e.pos "@ is the product of a matrix and a matrix or an array; for two arrays write sum(%s × %s)" (factor a) (factor b)
  | 1, 2 -> error e.pos "@ has the matrix on its left side; write transpose(%s) @ %s" (in_words b) (in_words a)
  | _ -> error e.pos "@ is the product of a matrix, such as an Array (Array F64), and a matrix or an array, not of %s and %s" (show left.ty) (show right.ty));
  need_same_numbers a b left.ty right.ty;
  let item ty = Option.get (Items.item_type ty) in
  let local own ty = { T.e = T.Local own; ty; pos = e.pos } in
  let named what (value : T.expr) = let own = made what in ((Items.name own value.ty, value), local own value.ty) in
  let line id (arguments : T.expr list) = ({ T.p = T.PAny; pty = unit }, Items.call e.pos id [ item (item left.ty); item right.ty ] arguments unit) in
  let sum_of row column =
    let l = made "left" and r = made "right" in
    let x name (side : expr) = { side with e = Name name } in
    let names = [ (left_item, (l, item row.T.ty)); (right_item, (r, item column.T.ty)) ] in
    let body = plain_arithmetic (bind env names) (fresh ()) e Mul (x left_item a) (x right_item b) in
    library_call env (fresh ()) e.pos "Array.sum" [ `Done (Items.loop ~check:false e.pos [] [ (Items.read row, l); (Items.read column, r) ] body) ]
  in
  let each lets (all : T.expr) make = let own = made "row" in Items.loop e.pos lets [ (Items.read all, own) ] (make (local own (item all.ty))) in
  let rows_are, rows = named "rows" left in
  let other_is, other = named "other" right in
  let lets = [ rows_are; other_is; line "Array.canMultiply" [ rows; other ] ] in
  let value =
    if depth right.ty = 1 then each lets rows (fun row -> sum_of row other)
    else
      let numbers = item (item right.ty) in
      let even = ({ T.p = T.PAny; pty = unit }, Items.call e.pos "Array.isEven" [ numbers ] [ other ] unit) in
      if look numbers = f64 then each (lets @ [ even ]) rows (fun row -> Items.call e.pos "F64.timesLines" [] [ row; { other with pos = e.pos } (* a node of its own *) ] (array f64))
      else
      let columns_are, columns = named "columns" (Items.call e.pos "Array.columns" [ numbers ] [ other ] right.ty) in
      each (lets @ [ even; columns_are ]) rows (fun row -> each [] columns (fun column -> sum_of row column))
  in
  expect e.pos want value.ty;
  value

let rec negative env want (e : expr) value =
  let value = expr env want value in
  match Items.item_type value.ty with
  | Some item -> each_item env want e value item (fun env want x -> negative env want { e with e = Negative x } x)
  | None -> negative_number env want e value

and negative_number env want e (value : T.expr) =
  match own_operator env own_negative value.ty with
  | Some f -> apply env want e.pos f [ `Done value ]
  | None ->
      if of_program env value.ty then error e.pos "there is no - in front of %s; it needs a line below the type, such as -(a: %s) ← …" (show value.ty) (show value.ty);
      need_inside value;
      demand env e.pos "Num" value.ty "-";
      make e value.ty (T.Negative value)

let signs = [ (Eq, "="); (Ne, "≠"); (Lt, "<"); (Le, "≤"); (Gt, ">"); (Ge, "≥") ]

(* xs < 2 compares no items. *)
let need_no_array (e : expr) first rest (array : expr) ty =
  let others = List.filter (fun x -> x != array) (first :: List.map snd rest) in
  if depth ty = 1 && List.exists is_literal others then (
    let side x = if x == array then "x" else in_words x in
    let test = side first ^ String.concat "" (List.map (fun (op, x) -> Printf.sprintf " %s %s" (List.assoc op signs) (side x)) rest) in
    error e.pos "%s does not work item by item; for each item write map(%s, x ↦ %s)" (List.assoc (fst (List.hd rest)) signs) (in_words array) test)

let compare_chain env want e first rest =
  expect e.pos want bool;
  let make d = { T.e = d; ty = bool; pos = e.pos } in
  let one op (a : T.expr) b =
    let sign = List.assoc op signs in
    if op <> Eq && op <> Ne then need_inside a;
    demand env e.pos (if op = Eq || op = Ne then "Eq" else "Ord") a.ty sign;
    make (T.Compare (op, a, b))
  in
  match rest with
  | [ (op, second) ] ->
      let need_line ~right ty = need_no_array e first rest (if right then second else first) ty in
      (match beside_each_other env first second (fun () -> operands ~need_line env (fresh ()) first second) with `Same (a, b) -> one op a b | `Own _ | `Items _ -> assert false)
  | [ (op1, second); (op2, third) ] ->
      (* The one in the middle is worked out once. *)
      let hint = if is_short_case env second then List.find_opt (fun x -> not (is_short_case env x || is_literal x)) [ first; third ] else None in
      let earlier = Option.map (expr env (fresh ())) hint in
      let middle = match earlier with Some (found : T.expr) -> after env earlier found.ty second | None -> expr env (fresh ()) second in
      need_no_array e first rest second middle.ty;
      let a = after env (Some middle) middle.ty first in
      let c = after env (Some middle) middle.ty third in
      let own = made "middle" in
      let local = { middle with T.e = T.Local own } in
      let test = make (T.If (one op1 a local, one op2 local c, make (T.Bool false))) in
      make (T.Let ({ T.p = T.PName own; pty = middle.ty }, middle, test))
  | _ -> error e.pos "compare two or three values, such as 1 ≤ n ≤ 9"

(* a = b ± tolerance, for F64 and for arrays of them. The library compares: F64.isWithin(a, b, tolerance), and for an array item by item. *)
let near env want e first second tolerance =
  expect e.pos want bool;
  let need_line ~right ty = need_no_array e first [ (Eq, second) ] (if right then second else first) ty in
  let a, b = match operands ~need_line env f64 first second with `Same (a, b) -> (a, b) | `Own _ | `Items _ -> assert false in
  let below_zero () = error tolerance.pos "a tolerance cannot be below zero" in
  (* Whatever is not written out here is checked when the program runs, so a form that is forgotten here stops and does not pass. *)
  let is_checked = match tolerance.e with
    | Int n -> if n < 0L then below_zero () else true
    | Float x -> if x < 0.0 then below_zero () else true
    | Negative { e = Int n; _ } when n > 0L -> below_zero ()
    | Negative { e = Float x; _ } when x > 0.0 -> below_zero ()
    | _ -> false
  in
  let given = expr env f64 tolerance in
  let make ty d = { T.e = d; ty; pos = e.pos } in
  let library id types params = make (Fun (params, bool)) (T.Global (id, types)) in
  let rec test ty =
    match look ty with
    | Con ("F64", _) -> library "F64.isWithin" [] [ f64; f64; f64 ]
    | Con ("Array", [ item ]) ->
        let of_item = test item in
        let params = [ ty; ty; f64; of_item.ty ] in
        let locals = List.map (fun ty -> (made "near", ty)) [ ty; ty; f64 ] in
        let arguments = List.map (fun (own, ty) -> make ty (T.Local own)) locals @ [ of_item ] in
        let body = make bool (T.Call (library "Array.isWithin" [ item ] params, arguments)) in
        make (Fun ([ ty; ty; f64 ], bool)) (T.Lambda (List.map (fun (own, ty) -> ({ T.p = T.PName own; pty = ty }, ty)) locals, body))
    | Con ("I64", _) -> error e.pos "± compares F64; an I64 is exact, so write = alone, or a range such as 48 ≤ n ≤ 52"
    | Unknown _ -> expect e.pos f64 ty; test ty
    | _ -> error e.pos "± compares an F64 or arrays of them, not %s; compare the numbers in it one by one" (show ty)
  in
  let tested = test a.ty in
  let given = if is_checked then given else { T.e = T.Call ({ (library "F64.tolerance" [] [ f64 ]) with ty = Fun ([ f64 ], f64) }, [ given ]); ty = f64; pos = tolerance.pos } in
  match tested.e with
  | T.Lambda (_, ({ e = T.Call (f, arguments); _ } as body)) -> { body with e = T.Call (f, [ a; b; given; List.nth arguments 3 ]) }
  | _ -> make bool (T.Call (tested, [ a; b; given ]))

(* item ∈ all *)
let contains env want (e : expr) item all =
  let all =
    try expr env (fresh ()) all
    with Mistake _ as mistake when not !asks ->
      asks := true;
      (match Fun.protect ~finally:(fun () -> asks := false) (fun () -> attempt env (fun () -> (expr env (fresh ()) item).ty)) with
      | Ok ty -> need_said env ty (array ty) all
      | Error _ -> ());
      raise mistake
  in
  match look all.ty with
  | Con (name, _) when library_function env (name ^ ".contains") <> None ->
      (* The item comes first in the program, so it is worked out first. *)
      let ty = fresh () in
      let own = made "item" in
      let local = { T.e = T.Local own; ty; pos = item.pos } in
      let found = library_call env want e.pos (name ^ ".contains") [ `Done all; `Done local ] in
      let item = try expr env ty item with Mistake _ as mistake -> need_other_case ~is_said:true env all item; raise mistake in
      make e bool (T.Let ({ T.p = T.PName own; pty = ty }, item, found))
  | _ ->
      need_inside all;
      error e.pos "∈ asks an Array, a Dict or a text, not %s" (show all.ty)
