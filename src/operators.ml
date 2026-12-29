(* Operators: the types of their two sides, and what they work for. ∧, ∨ and ¬ become an `if` and stand in expressions.ml. *)

open Types
open Syntax
open Scope
open Fit
open Calls
module T = Typed

let is_literal (e : expr) = match e.e with Int _ | Float _ | Negative { e = Int _ | Float _; _ } -> true | _ -> false

(* Two values of one type. A number written out takes the type of the other side. *)
let operands env want a b =
  let is_length (x : expr) = match x.e with Call ({ e = Name "length"; _ }, _) -> true | _ -> false in
  if is_literal a && is_literal b then
    let is_var = match look want with Var _ -> true | _ -> false in
    let ty = if is_var then want else if look want = f64 || List.exists (fun (x : expr) -> match x.e with Float _ -> true | _ -> false) [ a; b ] then f64 else i64 in
    let a = expr env ty a in
    (a, expr env ty b)
  else if is_literal a || waits a (fresh ()) then
    let b = expr env (fresh ()) b in
    (after env (Some b) b.ty a, b)
  else
    let left = expr env (fresh ()) a in
    if is_literal b || waits b (fresh ()) || has_kinds env left.ty then (left, after env (Some left) left.ty b)
    else
      let right = expr env (fresh ()) b in
      let float (x : T.expr) = { x with T.e = T.ToFloat x; ty = f64 } in
      match (look left.ty, look right.ty) with
      | Con ("F64", _), Con ("I64", _) when is_length b -> (left, float right)
      | Con ("I64", _), Con ("F64", _) when is_length a -> (float left, right)
      | Con ("F64", _), Con ("I64", _) | Con ("I64", _), Con ("F64", _) ->
          error b.pos "%s and %s do not mix; write F64.from(...) around the I64" (show left.ty) (show right.ty)
      | _, Con ("Result", [ good; bad ]) when kinds_in env bad <> [] -> (fst (result_into_kinds env a.pos good bad left), right)
      | _ when kinds_in env right.ty <> [] -> (into_kinds env a.pos right.ty left, right)
      | _ ->
          if inside right.ty = None && not (is_unknown right.ty) then need_inside left;
          expect b.pos left.ty right.ty;
          (left, right)

let arithmetic env want (e : expr) op a b =
  let (a : T.expr), (b : T.expr) = operands env (if op = Div then fresh () else want) a b in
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
      let a, b = operands env (fresh ()) first second in
      one op a b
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
