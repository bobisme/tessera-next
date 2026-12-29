(* Arithmetic with whole arrays, as checked code: xs × 2 + ys goes through xs once, with a call of Array.eachItem in the library. What stands on the
   two sides is worked out first, then their lengths are compared, and then comes one item after the other. How the types of the two sides are found
   stands in operators.ml. *)

open Types
module T = Typed
open Scope

let each = "Array.eachItem"
let make pos ty e = { T.e; ty; pos }
let name own ty = { T.p = T.PName own; pty = ty }

let call pos id types arguments result =
  make pos result (T.Call (make pos (Fun (List.map (fun (a : T.expr) -> a.ty) arguments, result)) (T.Global (id, types)), arguments))

let item_type ty = match look ty with Con ("Array", [ item ]) -> Some item | _ -> None

(* An array and what the loop makes of it: `lets` come first, then the array has the name `own`, and `item` makes the item of the value from its index and
   the item of `own` there. If the value is itself such a loop, it gets none of its own and no array. *)
type source = { lets : (T.pattern * T.expr) list; own : string; from : ty; item : T.expr -> T.expr -> T.expr }

let rec read (value : T.expr) =
  let pos = value.pos in
  let rec loop lets (value : T.expr) =
    match value.e with
    | Let (p, a, b) -> loop ((p, a) :: lets) b
    | Call ({ e = Global (id, _); _ }, [ { e = Local own; ty; _ }; { e = Lambda ([ (i, _); (x, _) ], body); _ } ]) when id = each ->
        let item index one = make pos body.ty (T.Let (i, index, make pos body.ty (T.Let (x, one, body)))) in
        Some { lets = List.rev lets; own; from = Option.get (item_type ty); item }
    | _ -> None
  in
  match (loop [] value, value.e) with
  | Some found, _ -> found
  (* items[].price: no array of prices. Nothing can stop there, so no other mistake comes first. *)
  | None, Call ({ e = Global ("Array.map", _); _ }, [ xs; { e = Lambda ([ (x, _) ], body); _ } ]) when Joined.only_reads body ->
      let below = read xs in
      { below with item = (fun index one -> make pos body.ty (T.Let (x, below.item index one, body))) }
  | None, Local own -> { lets = []; own; from = Option.get (item_type value.ty); item = (fun _ one -> one) }
  | None, _ ->
      let own = rename "items" in
      { lets = [ (name own value.ty, value) ]; own; from = Option.get (item_type value.ty); item = (fun _ one -> one) }

(* The lines `lets`, and then `body`. *)
let first lets (body : T.expr) = List.fold_right (fun (p, value) (rest : T.expr) -> { rest with T.e = T.Let (p, value, rest) }) lets body

(* One loop over all `sources`; `body` is what it gives for each index, and knows an item of a source by the name that stands beside it. `lets` are the
   lines before it: those of the sources, too. `check`: is it still open whether they are equally long? *)
let loop ?(check = true) pos lets sources (body : T.expr) =
  let whole s = make pos (Con ("Array", [ s.from ])) (T.Local s.own) in
  let is_new (s, _) = List.exists (fun ((p : T.pattern), _) -> p.p = T.PName s.own) lets in
  (* That of an array which only this loop knows, so that it is written in place. *)
  let main = fst (match List.find_opt is_new sources with Some found -> found | None -> List.hd sources) in
  let i = rename "i" and x = rename "x" in
  let index = make pos i64 (T.Local i) in
  let one s = if s.own = main.own then make pos s.from (T.Local x) else call pos "Array.at" [ s.from ] [ whole s; index ] s.from in
  let inner = first (List.map (fun (s, own) -> let value = s.item index (one s) in (name own value.T.ty, value)) sources) body in
  let act = make pos (Fun ([ i64; main.from ], body.ty)) (T.Lambda ([ (name i i64, i64); (name x main.from, main.from) ], inner)) in
  let equal =
    match sources with
    | [ (a, _); (b, _) ] when check && a.own <> b.own -> [ ({ T.p = T.PAny; pty = unit }, call pos "Array.sameLength" [ a.from; b.from ] [ whole a; whole b ] unit) ]
    | _ -> []
  in
  first (lets @ equal) (call pos each [ main.from; body.ty ] [ whole main; act ] (Con ("Array", [ body.ty ])))

(* sum(xs × ys) without an array for xs × ys. `pos`: where the sum stands, which is what a stop names. *)
let sum pos (value : T.expr) =
  let rec go (e : T.expr) =
    match e.e with
    | Let (p, a, b) -> Option.map (fun (b : T.expr) -> { b with T.e = T.Let (p, a, b) }) (go b)
    | Call ({ e = Global (id, [ from; into ]); _ }, arguments) when id = each -> (
        match look into with Con (("I64" | "F64") as kind, _) -> Some (call pos (kind ^ ".sumItems") [ from ] arguments into) | _ -> None)
    | _ -> None
  in
  go value
