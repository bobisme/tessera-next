(* A stream can be used once: behind the first use nothing, or only the rest, would come out of it. So its name may stand once on each way through a
   function, and not in a lambda or a local function around which it was there before, since these may run several times.

   Nobody may copy one unseen either. So for now a stream is no part of a tuple, a record, a case or an array, no constant, and no type parameter stands for one.
   The library follows other rules: it takes streams apart. *)

open Types
open Typed

let is_stream ty = match look ty with Con ("Stream", _) -> true | _ -> false
let rec holds ty = is_stream ty || match look ty with Con (_, parts) | Tuple parts -> List.exists holds parts | _ -> false
(* A name that the compiler made says nothing to whoever reads the message. *)
let written own = if own.[0] = '?' then "this stream" else match String.rindex_opt own '.' with Some i -> String.sub own 0 i | None -> own
let advice = "a stream can be used once; go through it once with fold, or keep its items with toArray"

(* What a function ensures is looked at before it gives its result to the caller. *)
let check_promises ~found (promises : promise list) =
  let one (promise : promise) =
    let names = List.filter (fun (_, ty) -> is_stream ty) (List.concat_map bound promise.fits) in
    let used (own, _) = List.map (fun pos -> (pos, "a promise about a stream would use it up, and nothing would be left for the caller")) (places_of own promise.holds.test) in
    List.concat_map used names
  in
  found := List.concat_map one promises @ !found

(* The parts of one definition, in the order in which they run. *)
let check ~found expressions =
  let say pos words = found := (pos, words) :: !found in
  (* In how many lambdas a stream is bound. Those that are not here are parameters. *)
  let bound_in = Hashtbl.create 4 in
  let binds depth pattern = List.iter (fun (own, ty) -> if is_stream ty then Hashtbl.replace bound_in own depth) (bound pattern) in
  let no_part (e : expr) = if holds e.ty then say e.pos "a stream cannot be a part of a tuple, a record, a case or an array yet; hand it on by itself, or keep its items with toArray" in
  (* `used`: the streams used so far on this way, with the lines. *)
  let rec go depth used e =
    match e.e with
    | Local own when is_stream e.ty -> (
        if Option.value (Hashtbl.find_opt bound_in own) ~default:0 <> depth then (
          say e.pos (Printf.sprintf "%s comes from outside of this function, which may run more than once, and %s" (written own) advice);
          used)
        else
          match List.assoc_opt own used with
          | Some line -> say e.pos (Printf.sprintf "%s is used up by line %d: %s" (written own) line advice); used
          | None -> (own, e.pos.line) :: used)
    | Global (id, types) when List.exists holds types ->
        say e.pos (Printf.sprintf "%s takes values of any type, but no stream yet; %s" (plain (snd (Common.split_name id))) advice);
        used
    | Constant _ when holds e.ty -> say e.pos ("a constant cannot be a stream: " ^ advice); used
    | Show a when holds a.ty -> say a.pos "a stream has no text; keep its items with toArray"; go depth used a
    | Case (_, parts) | Product parts -> List.iter no_part parts; List.fold_left (go depth) used parts
    | Array items -> List.iter (function One a | Spread a -> no_part a) items; List.fold_left (go depth) used (children e)
    | Lambda (params, body) -> List.iter (fun (p, _) -> binds (depth + 1) p) params; ignore (go (depth + 1) [] body); used
    | Is (a, p) -> binds depth p; go depth used a
    | Let (p, a, b) -> let used = go depth used a in binds depth p; go depth used b
    | If (a, b, c) -> let used = go depth used a in either used [ go depth used b; go depth used c ]
    | Match (a, arms) ->
        let used = go depth used a in
        (* If a guard says no, the next ones are asked. *)
        let one (used, all) (arm : arm) =
          binds depth arm.pattern;
          let used = Option.fold ~none:used ~some:(go depth used) arm.guard in
          (used, go depth used arm.body :: all)
        in
        let used, all = List.fold_left one (used, []) arms in
        either used all
    | _ -> List.fold_left (go depth) used (children e)
  and either used ways = List.fold_left (fun all way -> List.filter (fun one -> not (List.mem one all)) way @ all) used ways in
  ignore (List.fold_left (go 0) [] expressions)
