(* Operators: the types of their two sides, and what they work for. ∧, ∨ and ¬ become an `if` and stand in expressions.ml. *)

open Types
open Syntax
open Scope
open Fit
open Calls
module T = Typed

let is_literal (e : expr) = match e.e with Int _ | Float _ | Negative { e = Int _ | Float _; _ } -> true | _ -> false

(* A short expression in the words of the program, for a repair in a message: length(xs), order.count, (a + b) × 2. *)
let in_words (e : expr) =
  let exception Too_long in
  let rec go (e : expr) =
    let all es = String.concat ", " (List.map go es) in
    match e.e with
    | Name name -> name
    | Int n -> Int64.to_string n
    | Text text -> quoted text
    | Field (whole, name) -> front whole ^ "." ^ name
    | Part (whole, i) -> Printf.sprintf "%s.%d" (match whole.e with Part _ -> "(" ^ go whole ^ ")" | _ -> front whole) i
    | Index (whole, i) -> Printf.sprintf "%s[%s]" (front whole) (go i)
    | Call (f, arguments) -> Printf.sprintf "%s(%s)" (go f) (all arguments)
    | Each (list, read) -> front list ^ "[]" ^ go read
    | Reads read -> go read
    | It -> "" (* only what is read from it has words *)
    | Try value -> front value ^ "?"
    | Arithmetic (op, a, b) -> Printf.sprintf "%s %s %s" (side a) (match op with FloorDiv -> "//" | op -> operator op) (side b)
    | _ -> raise Too_long
  and side e = match e.e with Arithmetic _ -> "(" ^ go e ^ ")" | _ -> go e
  (* In front of a dot, an index or a ?, which bind closer than any sign. *)
  and front e = match e.e with Each _ -> "(" ^ go e ^ ")" | _ -> side e in
  match go e with text when String.length text <= 60 -> text | _ | (exception Too_long) -> "…"

(* Two values of one type. A number written out takes the type of the other side. `own`: what stands below the type of the left or of the right
   side for this sign; the other side may have another type then. *)
let operands ?(own = fun ~right:_ _ -> None) ?(own_right = fun () -> false) ?(need_line = fun ~right:_ _ -> ()) env want a b =
  let is_decimal (x : expr) = match x.e with Float _ | Negative { e = Float _; _ } -> true | _ -> false in
  let do_not_mix left right whole = error b.pos "%s and %s do not mix; write F64.from(%s)" (show left) (show right) (in_words whole) in
  let same (a, b) = `Same (a, b) in
  let fits_first (f : signature) ty = attempt env ~keep:(fun _ -> false) (fun () -> unify (substitute (instantiate f.tparams) (List.hd f.ptypes)) ty) = Ok true in
  if is_literal a && is_literal b then
    let is_var = match look want with Var _ -> true | _ -> false in
    let ty = if is_var then want else if look want = f64 || is_decimal a || is_decimal b then f64 else i64 in
    let a = expr env ty a in
    same (a, expr env ty b)
  else if is_literal a || waits a (fresh ()) then
    let second = b in
    let b = expr env (fresh ()) b in
    match own ~right:true b.ty with
    | Some f -> `Own (f, `Open a, `Done b)
    | None ->
        need_line ~right:true b.ty;
        if is_decimal a && look b.ty = i64 then do_not_mix f64 b.ty second;
        same (after env (Some b) b.ty a, b)
  else
    let left = expr env (fresh ()) a in
    let of_left = own ~right:false left.ty in
    if is_literal b || waits b (fresh ()) || has_kinds env left.ty then (
      match of_left with Some f -> `Own (f, `Done left, `Open b) | None ->
          need_line ~right:false left.ty;
          if is_decimal b && look left.ty = i64 then do_not_mix left.ty f64 a;
          same (left, after env (Some left) left.ty b))
    else
      match of_left with
      | Some f when not (own_right ()) -> `Own (f, `Done left, `Open b)
      | _ -> (
          (* Length × Time can stand below Time, although Length has a × for something else. *)
          let right = expr env (fresh ()) b in
          match (own ~right:true right.ty, of_left) with
          | Some f, None -> `Own (f, `Done left, `Done right)
          | Some f, Some _ when fits_first f left.ty -> `Own (f, `Done left, `Done right)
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
    if is_there (from_right name) then error pos "%s stands on the right side of %s only; turn the two around, or write a line for it below the type" own sign
    else if String.starts_with ~prefix:"…" name && is_there (String.sub name (String.length "…") (String.length name - String.length "…")) then error pos "%s stands on the left side of %s only; turn the two around, or write a line for it below the type" own sign
    else error pos "there is no %s for %s; it needs a line below the type, such as (a: %s) %s (b: %s) ← …" sign own (words ()) sign (words ())

let arithmetic env want (e : expr) op a b =
  let name = operator op in
  let named right = if right then from_right name else name in
  let own ~right ty = own_operator env (named right) ty and need_line ~right ty = need_line env e.pos (named right) ty in
  match operands ~own ~own_right:(fun () -> types_with_own env (from_right name) <> []) ~need_line env (if op = Div then fresh () else want) a b with
  | `Own (f, a, b) -> own_call env want e.pos f a b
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

let negative env want (e : expr) value =
  let value = expr env want value in
  match own_operator env own_negative value.ty with
  | Some f -> apply env want e.pos f [ `Done value ]
  | None ->
      if of_program env value.ty then error e.pos "there is no - in front of %s; it needs a line below the type, such as -(a: %s) ← …" (show value.ty) (show value.ty);
      need_inside value;
      demand env e.pos "Num" value.ty "-";
      make e value.ty (T.Negative value)

let compare_chain env want e first rest =
  expect e.pos want bool;
  let make d = { T.e = d; ty = bool; pos = e.pos } in
  let one op (a : T.expr) b =
    let sign = List.assoc op [ (Eq, "="); (Ne, "≠"); (Lt, "<"); (Le, "≤"); (Gt, ">"); (Ge, "≥") ] in
    if op <> Eq && op <> Ne then need_inside a;
    demand env e.pos (if op = Eq || op = Ne then "Eq" else "Ord") a.ty sign;
    make (T.Compare (op, a, b))
  in
  match rest with
  | [ (op, second) ] ->
      (match operands env (fresh ()) first second with `Same (a, b) -> one op a b | `Own _ -> assert false)
  | [ (op1, second); (op2, third) ] ->
      (* The one in the middle is worked out once. *)
      let middle = expr env (fresh ()) second in
      let a = after env (Some middle) middle.ty first in
      let c = after env (Some middle) middle.ty third in
      let own = rename "middle" in
      let local = { middle with T.e = T.Local own } in
      let test = make (T.If (one op1 a local, one op2 local c, make (T.Bool false))) in
      make (T.Let ({ T.p = T.PName own; pty = middle.ty }, middle, test))
  | _ -> error e.pos "compare two or three values, such as 1 ≤ n ≤ 9"

(* item ∈ all *)
let contains env want (e : expr) item all =
  let all = expr env (fresh ()) all in
  match look all.ty with
  | Con (name, _) when library_function env (name ^ ".contains") <> None ->
      (* The item comes first in the program, so it is worked out first. *)
      let ty = fresh () in
      let own = rename "item" in
      let local = { T.e = T.Local own; ty; pos = item.pos } in
      let found = library_call env want e.pos (name ^ ".contains") [ `Done all; `Done local ] in
      let item = expr env ty item in
      make e bool (T.Let ({ T.p = T.PName own; pty = ty }, item, found))
  | _ ->
      need_inside all;
      error e.pos "∈ asks an Array, a Dict or a text, not %s" (show all.ty)
