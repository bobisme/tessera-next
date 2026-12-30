(* Lengths and limits in the types of a signature: dot(a: Array F64 [n], b: Array F64 [n]) → I64[0..=9]. The type checker sees only Array F64 and I64.
   Here the rest becomes conditions, which the caller owes or the function promises, like those behind requires and ensures: b is as long as a. So all
   that looks at those looks at these as well. But they have a `limit`, and what has one is refused if Proven cannot prove it. So a built program does
   not check it again (Typed.requires_when_built); only the evaluator does. notes/lengths-design.md has the reasons. *)

open Types
open Syntax
open Scope
open Derived
module T = Typed

(* What a signature says about sizes. `lengths`: the names such as n that an array brings, each with the length of that array. *)
type t = { requires : T.condition list; ensures : T.promise list; lengths : (string * (string * T.expr)) list }

let nothing = { requires = []; ensures = []; lengths = [] }
let length pos (xs : T.expr) = { (call "Array.length" (match look xs.ty with Con (_, parts) -> parts | _ -> []) [ xs ] i64) with pos }
let is_array ty = match look ty with Con ("Array", _) -> true | _ -> false

(* `params`: each pattern with its type, and the size in the type. *)
let of_signature env ~own params (result : (ty * sized) option) =
  if result = None && List.for_all (fun (_, _, sized) -> sized = None) params then nothing
  else
    let named = List.filter_map (fun ((pattern : T.pattern), ty, sized) -> match pattern.p with T.PName own -> Some (own, ty, sized) | _ -> None) params in
    let written own = List.find_map (fun (name, (other, _)) -> if other = own then Some name else None) env.locals |> Option.value ~default:own in
    let value own ty pos = { T.e = T.Local own; ty; pos } in
    let numbers = List.filter_map (fun (own, ty, _) -> if look ty = i64 then Some (written own, own) else None) named in
    let others = List.concat_map (fun ((pattern : T.pattern), _, _) -> List.map (fun (own, ty) -> (written own, ty)) (T.bound pattern)) params in
    let no_number at n what =
      if look (List.assoc n others) = i64 then error at "%s stands inside of a pattern here; %s names a parameter of its own, as in %s: I64" n what n
      else error at "%s is no I64, so it cannot %s" n (if what = "a length" then "be a length" else "stand in a length or a limit")
    in
    (* The first [n] alone says what n is, wherever it stands. *)
    let lengths =
      let one found (own, ty, sized) =
        match sized with
        | Some { size = Exactly { names = [ (n, 1L, at) ]; plus = 0L }; _ } when is_array ty && not (List.mem_assoc n numbers || List.mem_assoc n found) ->
            if List.mem_assoc n others then no_number at n "a length";
            if Hashtbl.mem env.world.program.constants n || Hashtbl.mem env.world.imports ("value " ^ n) then
              error at "%s is a name of this file already, and here it would mean the length of %s; take another name, or write requires" n (written own);
            (n, (rename n, length at (value own ty at))) :: found
        | _ -> found
      in
      List.rev (List.fold_left one [] named)
    in
    let one_of ~in_result (n, times, at) =
      let value =
        match (List.assoc_opt n numbers, List.assoc_opt n lengths) with
        | Some own, _ -> value own i64 at
        | None, Some (_, length) -> { length with pos = at }
        | None, None ->
            if List.mem_assoc n others then no_number at n "a length or a limit"
            else if in_result then error at "%s stands only in the result, so nothing says what it is; a length that nobody knows is written [_]" n
            else error at "nothing says what %s is: some parameter has to be an Array with the length [%s] alone, or %s: I64" n n n
      in
      (times, value)
    in
    let sum ~in_result pos (amount : amount) =
      let make e = { T.e; ty = i64; pos } in
      let number n = make (T.Int n) in
      let add sum (times, (value : T.expr)) =
        let part = if Int64.abs times = 1L then value else make (T.Arithmetic (Mul, number (Int64.abs times), value)) in
        match sum with
        | None -> Some (if times < 0L then make (T.Arithmetic (Sub, number 0L, part)) else part)
        | Some sum -> Some (make (T.Arithmetic ((if times < 0L then Sub else Add), sum, part)))
      in
      match List.fold_left add None (List.map (one_of ~in_result) amount.names) with
      | None -> number amount.plus
      | Some sum when amount.plus = 0L -> sum
      | Some sum -> make (T.Arithmetic ((if amount.plus < 0L then Sub else Add), sum, number (Int64.abs amount.plus)))
    in
    (* What has to be true of this value; None: nothing, as for [_]. *)
    let test ~in_result (value : T.expr) { size; sat = pos; _ } =
      let measured = if is_array value.ty then length pos value else value in
      let make e = { T.e; ty = bool; pos } in
      let compare op a b = make (T.Compare (op, a, b)) in
      match size with
      | Any -> None
      | Exactly amount -> Some (compare Eq measured (sum ~in_result pos amount))
      | Between (low, high) ->
          let low = compare Le (sum ~in_result pos low) measured in
          let below high = if high.plus = -1L && high.names <> [] then compare Lt measured (sum ~in_result pos { high with plus = 0L }) else compare Le measured (sum ~in_result pos high) in
          Some (match high with None -> low | Some high -> make (T.If (low, below high, make (T.Bool false))))
    in
    let wants ty { swords; title; _ } = if title = "" then Printf.sprintf "%s%s[%s]" (show ty) (if is_array ty then " " else "") swords else title in
    let condition ~in_result name (value : T.expr) sized =
      let limit test =
        let limit = { T.name; wants = wants value.ty sized; range = (if sized.title = "" then "" else sized.swords) } in
        let words = if in_result then Printf.sprintf "%s gives back %s" own limit.wants else Printf.sprintf "%s wants %s: %s" own name limit.wants in
        { T.test; words; shown = [ (if is_array value.ty then ("length(" ^ name ^ ")", length sized.sat value) else (name, value)) ]; advice = None; limit = Some limit }
      in
      Option.map limit (test ~in_result value sized)
    in
    let parameter ((pattern : T.pattern), ty, sized) =
      match (sized, pattern.p) with
      | None, _ | Some { size = Any; _ }, _ -> None
      | Some { size = Exactly { names = [ (n, 1L, at) ]; plus = 0L }; _ }, T.PName own when List.exists (fun (m, (_, (length : T.expr))) -> m = n && length.pos = at && is_array ty && own <> "") lengths -> None
      | Some sized, T.PName own -> condition ~in_result:false (written own) (value own ty sized.sat) sized
      | Some { sat; _ }, _ -> error sat "give this parameter a name, since its type says something about its value"
    in
    (* zeros(n: I64) → Array F64 [n]: a length is never below zero, and only the caller can see to that. In [n - 1] it is n - 1 that must not be below zero:
       the function has to see to that, or to say it. *)
    let counts =
      match result with
      | Some (ty, { size = Exactly { names = [ (n, 1L, _) ]; plus = 0L }; sat; _ }) when is_array ty ->
          let is_above_zero = function Some { size = Between ({ names = []; plus }, _); _ } -> plus >= 0L | _ -> false in
          let one (own, ty, sized) =
            if look ty <> i64 || is_above_zero sized || written own <> n then None
            else
              let zero = { size = Between ({ names = []; plus = 0L }, None); swords = "0.."; title = "I64[0..], since it is a length"; sat } in
              Option.map (fun (c : T.condition) -> { c with limit = Option.map (fun limit -> { limit with T.range = "" }) c.limit }) (condition ~in_result:false (written own) (value own ty sat) zero)
          in
          List.filter_map one named
      | _ -> []
    in
    let requires = List.filter_map parameter params @ counts in
    let promise (ty, sized) =
      let own = rename "result" in
      Option.map (fun holds -> { T.fits = [ name own ty ]; unless = []; holds; line = None }) (condition ~in_result:true "the result" (value own ty sized.sat) sized)
    in
    { requires; ensures = Option.to_list (Option.bind result promise); lengths }

(* The names of lengths, as values for the body and for the other conditions. *)
let bind_lengths env sizes = if sizes.lengths = [] then env else Scope.bind env (List.map (fun (n, (own, _)) -> (n, (own, i64))) sizes.lengths)

let mentions own e = T.places_of own e <> []

(* n ← length(xs) in front of what mentions n. *)
let within sizes (e : T.expr) =
  let one (_, (own, length)) (e : T.expr) = if mentions own e then { e with e = T.Let (name own i64, length, e) } else e in
  if sizes.lengths = [] then e else List.fold_right one sizes.lengths e

let in_condition sizes (c : T.condition) =
  if sizes.lengths = [] then c
  else
    let shown (name, (e : T.expr)) = match e.e with T.Local own -> (match List.find_opt (fun (_, (other, _)) -> other = own) sizes.lengths with Some (_, (_, length)) -> (name, length) | None -> (name, e)) | _ -> (name, e) in
    { c with test = within sizes c.test; shown = List.map shown c.shown }
