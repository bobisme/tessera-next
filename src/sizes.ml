(* Lengths and limits in the types of a signature: dot(a: Array F64 [n], b: Array F64 [n]) → I64[0..=9]. The type checker sees only Array F64 and I64.
   Here the rest becomes conditions, which the caller owes or the function promises, like those behind requires and ensures: b is as long as a. So all
   that looks at those looks at these as well. But they have a `limit`, and what has one is refused if Proven cannot prove it. So a built program does
   not check it again (Typed.requires_when_built); only the evaluator does. What stands in the type of a field is in rules.ml, and notes/lengths-design.md
   has the reasons. *)

open Types
open Syntax
open Scope
open Derived
module T = Typed

(* What a signature says about sizes. `lengths`: the names such as n that an array brings, each with the length of that array. *)
type t = {
  requires : T.condition list;
  ensures : T.promise list;
  lengths : (string * (string * T.expr)) list;
  bounds : T.bounds list Lazy.t; (* of each parameter: for the values that a property draws *)
}

let nothing = { requires = []; ensures = []; lengths = []; bounds = lazy [] }

(* `params`: each pattern with its type, and the lengths and limits in the type. *)
let of_signature env ~own params ((_, in_result) as result : ty * limits) =
  if List.for_all (( = ) unlimited) (in_result :: List.map (fun (_, _, limits) -> limits) params) then nothing
  else
    let table = env.world.table in
    let is_counted = Rules.is_counted table in
    let named = List.filter_map (fun ((pattern : T.pattern), ty, limits) -> match pattern.p with T.PName own -> Some (own, ty, limits.own) | _ -> None) params in
    let written own = Option.value (Names.find_opt own env.written) ~default:own in
    let value own ty pos = { T.e = T.Local own; ty; pos } in
    let numbers = List.filter_map (fun (own, ty, _) -> if look ty = i64 then Some (written own, own) else None) named in
    let others = List.concat_map (fun ((pattern : T.pattern), _, _) -> List.map (fun (own, ty) -> (written own, ty)) (T.bound pattern)) params in
    let no_number at n what =
      if look (List.assoc n others) = i64 then error at "%s stands inside of a pattern here; %s names a parameter of its own, as in %s: I64" n what n
      else error at "%s is no I64, so it cannot %s" n (if what = "a length" then "be a length" else "stand in a length or a limit")
    in
    (* The first [n] alone says what n is, wherever it stands. If there is none, the first [n + 1] does: then n is one less, and the array has an item. *)
    let lengths =
      let one ~alone found (own, ty, sized) =
        match sized with
        | Some { size = Exactly { names = [ (n, 1L, at) ]; plus }; _ } when (plus = 0L) = alone && is_counted ty && not (List.mem_assoc n numbers || List.mem_assoc n found) ->
            if List.mem_assoc n others then no_number at n "a length";
            if Hashtbl.mem env.world.program.constants n || Hashtbl.mem env.world.imports ("value " ^ n) then
              error at "%s is a name of this file already, and here it would mean %s; take another name, or write requires" n
                (if alone then "the length of " ^ written own else Printf.sprintf "length(%s) %s %Ld" (written own) (if plus < 0L then "+" else "-") (Int64.abs plus));
            (* Made anew for each place where n stands: one_value.ml tells expressions apart by themselves, and the same one can stand in the lambda of a condition and outside of it. *)
            let number () =
              let length = Rules.measure table (value own ty at) in
              if alone then length else { length with e = T.Arithmetic (Sub, length, { length with e = T.Int plus }) }
            in
            (n, (rename n, number)) :: found
        | _ -> found
      in
      List.rev (List.fold_left (one ~alone:false) (List.fold_left (one ~alone:true) [] named) named)
    in
    let is_itself own name (n, _, at) = if List.assoc_opt n numbers = Some own then error at "%s is the number itself; its limits can only be numbers and other names" name in
    let one_of ~in_result (n, at) =
      match (List.assoc_opt n numbers, List.assoc_opt n lengths) with
      | Some own, _ -> value own i64 at
      | None, Some (_, number) -> { (number ()) with pos = at }
      | None, None ->
          if List.mem_assoc n others then no_number at n "a length or a limit"
          else if in_result then error at "%s stands only in the result, so nothing says what it is; a length that nobody knows is written [_]" n
          else error at "nothing says what %s is: some parameter has to be an Array with the length [%s] alone or [%s + 1], or %s: I64" n n n n
    in
    let conditions ~in_result name (value : T.expr) limits =
      (match (value.e, limits.own) with
      | T.Local own, Some { size = Exactly a | Between (a, None); _ } when look value.ty = i64 -> List.iter (is_itself own name) a.names
      | T.Local own, Some { size = Between (a, Some b); _ } when look value.ty = i64 -> List.iter (is_itself own name) (a.names @ b.names)
      | _ -> ());
      let words wants = if in_result then Printf.sprintf "%s gives back %s" own wants else Printf.sprintf "%s wants %s: %s" own name wants in
      Rules.conditions table ~value:(one_of ~in_result) ~words ~name ~fresh:rename value limits
    in
    (* Where n comes from there is nothing to compare; but n is no less than 0. *)
    let without_n ty = function
      | Some ({ size = Exactly { names = [ (n, 1L, at) ]; plus }; _ } as sized) when List.exists (fun (m, (_, number)) -> m = n && (number () : T.expr).pos = at && is_counted ty) lengths ->
          if plus <= 0L then None else Some { sized with size = Between ({ names = []; plus }, None) }
      | sized -> sized
    in
    let rec parameter ((pattern : T.pattern), ty, limits) =
      match pattern.p with
      | _ when says_nothing limits -> []
      | T.PName own ->
          let at = (List.hd (all_sized limits)).sat in
          conditions ~in_result:false (written own) (value own ty at) { limits with own = without_n ty limits.own }
      (* (day, minute): (Day, I64) is about day. *)
      | T.PProduct parts when limits.own = None ->
          let types = match look ty with Tuple types -> types | _ -> invalid_arg "Sizes: a tuple in front of a type that is none" in
          let part i (pattern, ty) = parameter (pattern, ty, Option.value ~default:unlimited (List.assoc_opt i limits.inside)) in
          List.concat (List.mapi part (List.combine parts types))
      | T.PAny -> error (List.hd (all_sized limits)).sat "give this a name instead of _, since its type says something about its value"
      | _ -> error (List.hd (all_sized limits)).sat "give this parameter a name, since its type says something about its value"
    in
    (* zeros(n: I64) → Array F64 [n]: a length is never below zero, and only the caller can see to that. In [n - 1] it is n - 1 that must not be below zero:
       the function has to see to that, or to say it. The same for each part of a tuple. *)
    let rec counts (ty, limits) =
      let here =
        match limits.own with
        | Some { size = Exactly { names = [ (n, 1L, _) ]; plus = 0L }; sat; _ } when is_counted ty ->
            let is_above_zero = function Some { size = Between ({ names = []; plus }, _); _ } -> plus >= 0L | _ -> false in
            let one (own, ty, sized) =
              if look ty <> i64 || is_above_zero sized || written own <> n then []
              else
                let zero = { size = Between ({ names = []; plus = 0L }, None); swords = "0.."; title = "I64[0..], since it is a length"; sat } in
                List.map (fun (c : T.condition) -> { c with limit = Option.map (fun limit -> { limit with T.range = "" }) c.limit })
                  (conditions ~in_result:false (written own) (value own ty sat) { unlimited with own = Some zero })
            in
            List.map (fun one -> (n, one)) (List.concat_map one named)
        | _ -> []
      in
      here @ match look ty with Tuple parts -> List.concat_map (fun (i, limits) -> counts (List.nth parts i, limits)) limits.inside | _ -> []
    in
    let once found (n, one) = if List.mem_assoc n found then found else found @ [ (n, one) ] in
    let requires = List.concat_map parameter params @ List.map snd (List.fold_left once [] (counts result)) in
    let ensures =
      if says_nothing in_result then []
      else
        let own = rename "result" and ty = fst result in
        let promise holds = { T.fits = [ name own ty ]; unless = []; holds; line = None } in
        List.map promise (conditions ~in_result:true "the result" (value own ty (List.hd (all_sized in_result)).sat) in_result)
    in
    let bounds = lazy (List.map (fun (_, ty, limits) -> Rules.bounds ~value:(one_of ~in_result:false) { limits with own = without_n ty limits.own }) params) in
    { requires; ensures; bounds; lengths = List.map (fun (n, (own, number)) -> (n, (own, number ()))) lengths }

(* days: Array Day ← value, in a body or as a constant: what the type says of the value has to be proven here, and is known from here on. The names in the brackets are
   numbers that have a value here. *)
let at_binding env ~name ty limits (value : T.expr) =
  if says_nothing limits then value
  else
    let number (n, at) =
      match Names.find_opt n env.locals with
      | Some (own, ty) when unify ty i64 -> { T.e = T.Local own; ty = i64; pos = at }
      | Some _ -> error at "%s is no I64, so it cannot stand in a length or a limit" n
      | None when Hashtbl.mem env.world.program.constants n || Hashtbl.mem env.world.imports ("value " ^ n) -> error at "%s is a constant. In the brackets of a type stand numbers, and names of the function around it" n
      | None -> error at "nothing says what %s is here; it has to be an I64 that has a value above this line. A length that nobody knows is written [_]" n
    in
    let own = made "value" in
    let words wants = Printf.sprintf "%s has to be %s" name wants in
    let limits = Rules.conditions env.world.table ~value:number ~words ~name ~fresh:rename { T.e = T.Local own; ty; pos = (List.hd (all_sized limits)).sat } limits in
    T.some_kept := true;
    { value with e = T.Keeps { value; own; limits } }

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
