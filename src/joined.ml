(* Arrays that need not be made: sum(map(xs, f)) goes through xs once. The rule and its reasons: notes/joined-loops.md. This file says which calls that are;
   lower.ml makes the loop. The evaluator makes every array. *)

open Typed

(* ---- which functions of the library go through their first argument once, from its beginning to its end ---- *)

(* `i_only_reads`: the index is there for nothing but reading. Then an item can be left out by going on with the next one. `to_the_end`: it never ends before the
   last item. *)
type loop = { array : string; index : string; at : int; (* which parameter the index is *) last : expr; next : expr; i_only_reads : bool; to_the_end : bool }

let is_local own (e : expr) = match e.e with Local name -> name = own | _ -> false
let rec count_of f e = (if f e then 1 else 0) + List.fold_left (fun n e -> n + count_of f e) 0 (children e)
let is_length_of xs (e : expr) = match e.e with Call ({ e = Global ("Array.length", _); _ }, [ one ]) -> is_local xs one | _ -> false

let reads xs (e : expr) =
  match e.e with Index (one, i) when is_local xs one -> Some i | Call ({ e = Global ("Array.at", _); _ }, [ one; i ]) when is_local xs one -> Some i | _ -> None

let is_next i (e : expr) = match e.e with Arithmetic (Add, one, { e = Int 1L; _ }) -> is_local i one | _ -> false

(* Does it end the function around it, or only the part of it that stands here? *)
let rec returns (e : expr) = match e.e with Try _ | Return _ -> true | Lambda _ | Itself _ -> false | _ -> List.exists returns (children e)

(* if i = length(xs) then last else next, where `next` reads xs[i] once and ends in a call of itself with i + 1, or without one where the loop ends early. *)
let loop_of (f : func) =
  match (f, the_body f) with
  | { params = ({ p = PName xs; _ }, _) :: _; requires = []; validates = []; ensures = []; _ }, Some { e = If ({ e = Compare (Eq, { e = Local i; _ }, long); _ }, last, next); _ }
    when is_length_of xs long -> (
      let is_index (p, _) = p.p = PName i in
      match List.find_index is_index f.params with
      | None -> None
      | Some at ->
          let is_self (e : expr) = match e.e with Call ({ e = Global (id, _); _ }, _) -> id = f.id | _ -> false in
          let rec last_steps (e : expr) =
            match e.e with Let (_, _, b) -> last_steps b | If (_, b, c) -> last_steps b @ last_steps c | Match (_, arms) -> List.concat_map (fun (arm : arm) -> last_steps arm.body) arms | _ -> [ e ]
          in
          let again, ends = List.partition is_self (last_steps next) in
          let goes_on (e : expr) = match e.e with Call (_, (first :: _ as all)) -> is_local xs first && is_next i (List.nth all at) | _ -> false in
          let calls = List.length again in
          let is_read e = match reads xs e with Some at -> is_local i at | None -> false in
          let rec in_lambda (e : expr) = match e.e with Lambda _ | Itself _ -> count_of (is_local xs) e + count_of (is_local i) e > 0 | _ -> List.exists in_lambda (children e) in
          if
            calls > 0 && List.for_all goes_on again && count_of is_self next = calls
            && count_of is_read next = 1
            && count_of (is_local xs) next = 1 + calls
            && count_of (is_local xs) last = 0
            && (not (returns next)) && not (in_lambda next)
          then Some { array = xs; index = i; at; last; next; i_only_reads = count_of (is_local i) next = 1 + calls && count_of (is_local i) last = 0; to_the_end = ends = [] }
          else None)
  | _ -> None

type goes = { all : bool; (* through all of it, once *) can_skip : bool (* each item once, one after the other, and maybe not to the end *) }

let no = { all = false; can_skip = false }

(* Asked for the same functions again and again. *)
let goes functions =
  let known = Hashtbl.create 32 in
  let rec ask id =
    match Hashtbl.find_opt known id with
    | Some found -> found
    | None ->
        (* One that calls itself is a loop, or it is none. *)
        Hashtbl.replace known id no;
        let found =
          match Hashtbl.find_opt functions id with
          | Some (f : func) when f.at.file = "library" -> ( match loop_of f with Some loop -> { all = loop.to_the_end; can_skip = loop.i_only_reads } | None -> hands_on f)
          | _ -> no
        in
        Hashtbl.replace known id found;
        found
  (* It hands xs to one of those, on every way, and asks for its length only to make room. The limits in the type of its result are proven, so nothing checks them. *)
  and hands_on f =
    match (f, the_body f) with
    | { params = ({ p = PName xs; _ }, _) :: _; requires = []; validates = []; _ }, Some body when ensures_when_built f = [] && not (returns body) -> (
        let rooms = count_of (fun e -> match e.e with Call ({ e = Global ("Array.withRoom", _); _ }, [ long ]) -> is_length_of xs long | _ -> false) body in
        if count_of (is_local xs) body <> 1 + rooms then no
        else
          let taker (e : expr) =
            match e.e with
            | Call ({ e = Global (id, _); _ }, (first :: _ as all)) when is_local xs first && id <> "Array.length" ->
                let from_start = match Option.bind (Hashtbl.find_opt functions id) loop_of with Some loop -> (List.nth all loop.at).e = Int 0L | None -> true in
                if from_start then Some (ask id) else None
            | _ -> None
          in
          (* Where it is worked out in any case. *)
          let rec find (e : expr) =
            match taker e with
            | Some found -> Some found
            | None -> (
                match e.e with
                | Lambda _ | Itself _ -> None
                | If (a, _, _) | Match (a, _) -> find a
                | _ -> List.find_map find (children e))
          in
          match find body with Some found -> found | None -> no)
    | _ -> no
  in
  ask

(* Does this function of the library call its parameter number `i`, a function, in one place only, itself or in the one that it hands it to? Then what
   was written at the call can stand there. In two places it would be there twice, and one inside of the other four times. *)
let calls_in_one_place functions =
  let known = Hashtbl.create 32 in
  let rec ask id i =
    match Hashtbl.find_opt known (id, i) with
    | Some found -> found
    | None ->
        Hashtbl.replace known (id, i) true;
        let found =
          match Option.bind (Hashtbl.find_opt functions id) (fun f -> Option.map (fun body -> (f.params, body)) (the_body f)) with
          | Some (params, body) when i < List.length params -> (
              match (fst (List.nth params i)).p with
              | PName own ->
                  let places = ref 0 and good = ref true in
                  let rec go (e : expr) =
                    match e.e with
                    | Local name when name = own -> incr places
                    | Call ({ e = Global (g, _); _ }, all) ->
                        let one j a =
                          if not (is_local own a) then go a
                          else if g <> id then (incr places; if not (ask g j) then good := false)
                          else if j <> i then good := false
                        in
                        List.iteri one all
                    | _ -> List.iter go (children e)
                  in
                  go body;
                  !good && !places <= 1
              | _ -> false)
          | _ -> false
        in
        Hashtbl.replace known (id, i) found;
        found
  in
  ask

(* ---- which arrays need not be made ---- *)

(* `is_still`: nothing can stop, end or print while its items are made. `leaves_out`: some items. `is_there`: its items lie in an array, so they can be read twice.
   `is_quick`: working an item out twice costs next to nothing. `is_short`: a few items, whatever the program is given. `has_slices`: see `keeps_from`;
   `was_cut`: the same, but in a name that stands for such items, so it is too late to make the slice. *)
type chain = { is_still : bool; leaves_out : bool; is_there : bool; is_quick : bool; is_short : bool; has_slices : bool; was_cut : bool; work : expr list (* what is worked out behind the first array, and its functions *) }

let made = { is_still = true; leaves_out = false; is_there = true; is_quick = true; is_short = false; has_slices = false; was_cut = false; work = [] }

let rec only_reads (e : expr) =
  match e.e with Local _ | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit -> true | Part _ | Product _ -> List.for_all only_reads (children e) | _ -> false

(* Functions of the library that cannot stop where it calls them: their places are in the array, and their sums fit. It says so itself, above each of them. *)
let never_stops id = List.mem id Never_stops.functions

(* And those that can stop only before their first item, if what they get does not fit what they require. *)
let items_never_stop id = never_stops id || List.mem id Never_stops.items

(* Nothing in it can stop, and it has no effect. *)
let rec is_calm (e : expr) =
  match e.e with
  | Call ({ e = Global (id, _); _ }, all) when never_stops id -> List.for_all is_calm all
  | Call ({ e = Global (("Array.map" | "Array.filter" | "Array.filterMap" | "Array.eachItem"), _); _ }, [ xs; f ]) -> is_calm xs && is_still_function f
  | Call ({ e = Global ("Array.enumerate", _); _ }, [ xs ]) -> is_calm xs
  | Part _ | Product _ | Case _ -> List.for_all is_calm (children e)
  | _ -> only_reads e

and is_still_function (e : expr) = match e.e with Lambda (_, body) -> is_calm body | Global (id, _) -> never_stops id | _ -> false

(* Two numbers that stand there, at most 64 apart. *)
let is_few (low : expr) (high : expr) = match (low.e, high.e) with Int low, Int high -> high <= Int64.add low 64L | _ -> false

let is_quick_function (e : expr) = match e.e with Lambda (_, body) -> only_reads body | _ -> false

(* What `map`, `filter` and so on make, if it stands here itself; None for any other expression. `known`: a parameter of a function of the library that is
   such an array itself and is not made, as in the enumerate(grid) of `cells`. `gives`: what a function of the library makes whose body is such an expression. *)
let rec chain ~gives ?(known = fun _ -> None) (e : expr) =
  let under ?by_index e = under ~gives ~known ?by_index e in
  match e.e with
  | Let (_, _, rest) -> chain ~gives ~known rest
  | Call ({ e = Global (id, _); _ }, arguments) -> (
      match (id, arguments) with
      | _, [ low; high ] when Ranges.ends e <> None -> Some { made with is_there = false; is_short = is_few low high }
      | ("Array.map" | "Array.eachItem"), [ xs; f ] ->
          let below = under ~by_index:(id = "Array.eachItem") xs in
          Some { below with is_still = below.is_still && is_still_function f; is_there = false; is_quick = below.is_quick && is_quick_function f; work = f :: below.work }
      | ("Array.filter" | "Array.filterMap"), [ xs; f ] ->
          let below = under xs in
          Some { below with is_still = below.is_still && is_still_function f; leaves_out = true; is_there = false; is_quick = false; work = f :: below.work }
      | "Array.enumerate", [ xs ] -> Some { (under ~by_index:true xs) with is_there = false }
      | "Array.zip", [ xs; ys ] ->
          let a = under ~by_index:true xs and b = under ~by_index:true ys in
          (* The arrays of ys are worked out behind those of xs. *)
          Some { made with is_still = a.is_still && b.is_still; is_there = false; is_quick = a.is_quick && b.is_quick; is_short = a.is_short || b.is_short; has_slices = a.has_slices || b.has_slices; was_cut = a.was_cut || b.was_cut; work = ys :: (a.work @ b.work) }
      (* A view: nothing is made for its items, and where it ends is asked before the first one. *)
      | "Array.slice", [ _; from; until ] -> Some { made with is_short = is_few from until; has_slices = true; work = [ from; until ] }
      | _ -> ( match gives id with Some found when found.is_still -> Some { found with work = List.tl arguments } | _ -> None))
  | _ -> None

(* The one that it goes through itself. If the index of an item counts, nothing below may leave one out: then that array is made. *)
and under ~gives ~known ?(by_index = false) e =
  match (chain ~gives ~known e, e.e) with
  | Some found, _ when not (by_index && found.leaves_out) -> found
  | None, Local own -> ( match known own with Some found when not (by_index && found.leaves_out) -> found | _ -> made)
  | None, Array items -> { made with is_short = List.for_all (function One _ -> true | Spread _ -> false) items }
  | _ -> made

(* What the functions of the library give whose body is nothing but such an expression: `pairs`, `windows`, `zipWith`, `gridStencil`. *)
let gives functions =
  let known = Hashtbl.create 32 in
  let rec ask id =
    match Hashtbl.find_opt known id with
    | Some found -> found
    | None ->
        Hashtbl.replace known id None;
        let found =
          match Hashtbl.find_opt functions id with
          | Some (f : func) when f.at.file = "library" && f.uses = [] && f.validates = [] && ensures_when_built f = [] && List.for_all (fun (p, _) -> match p.p with PName _ -> true | _ -> false) f.params -> (
              match the_body f with
              | Some body when not (returns body) -> Option.map (fun found -> { found with is_still = found.is_still || items_never_stop id }) (chain ~gives:ask body)
              | _ -> None)
          | _ -> None
        in
        Hashtbl.replace known id found;
        found
  in
  ask

(* Has nothing of this an effect? A function that has come from somewhere else might have one. *)
let is_quiet functions all =
  let rec quiet (e : expr) =
    (match e.e with
    | Global (id, _) -> ( match Hashtbl.find_opt functions id with Some (f : func) -> f.uses = [] | None -> true)
    | Local _ -> ( match Types.look e.ty with Fun _ -> false | _ -> true)
    | _ -> true)
    && List.for_all quiet (children e)
  in
  List.for_all quiet all

(* A function written at the call, which can stand in the loop. Its array may be there: map(xs, x ↦ x + 1). *)
let has_function ~in_place ~goes ~goes_through ~gives id rest =
  let one i (f : expr) = match f.e with Lambda _ -> in_place id (i + 1) | _ -> false in
  List.exists Fun.id (List.mapi one rest) && (goes_through id || (goes id).all || gives id <> None)

(* fold(take(all, 3), all, (out, p) ↦ update(out, p, f)): a slice of three items is copied, and lets go of `all` before the loop, which then changes it in place. Three that are
   read out of `all` itself would keep it, and the loop had to copy all of it. So the slice is made if a later argument could hold the same array: whenever it names an object,
   since `b ← all`, a record with the array in it and one of its rows are all the same one, and a function that is no name of the program may hold it. That costs one slice for a loop.
   Nobody changes a text in place. *)
let rec names_objects (e : expr) =
  match Types.look e.ty with
  | Con (("I64" | "F64" | "Bool" | "Rune" | "String" | "Unit"), _) | Fun _ -> false
  | _ -> ( match e.e with Local _ -> true | Call ({ e = Global _; _ }, all) -> List.exists names_objects all | Call _ -> true | _ -> List.exists names_objects (children e))

let keeps_from found rest = found.has_slices && List.exists names_objects rest

(* The first argument of a call of `id` need not be made. `in_library`: the question about what is kept was there at the call from the program. `holds`: see `holds_what_changes` in lower.ml. *)
let is_joined ~in_library ~holds ~gives ?known ~goes ~goes_through functions id (first : expr) rest =
  let found = match first.e with Local own -> Option.bind known (fun known -> known own) | _ -> chain ~gives ?known first in
  match found with
  | None -> false
  | Some found when (not in_library) && ((found.was_cut && List.exists names_objects rest) || holds found) -> false
  | Some { is_still; leaves_out; is_quick; work; _ } ->
      if is_still then if leaves_out then (goes id).can_skip else (is_quick && goes_through id) || (goes id).all
      else
        let found = goes id in
        (* A ? in a later argument could end the function where the array has stopped the program before. *)
        found.all && (found.can_skip || not leaves_out) && is_quiet functions (work @ rest) && not (List.exists returns (work @ rest))

(* ---- items that are arrays ---- *)

(* `near ↦ sum(near) ÷ 8.0` needs no array `near` if what gives the items says what is in it: each place where the name stands only asks for the length or for one item,
   or hands it straight to a function that goes through it. How often is it gone through then, on one way through `e`? None if somebody needs the array.
   `found`: what it is. `joined id first rest`: is_joined, where the name is known to be that. *)
let passes ~joined (found : chain) own e =
  let exception Needed in
  let rec go (e : expr) =
    match e.e with
    | Local name when name = own -> raise Needed
    | Call ({ e = Global ("Array.length", _); _ }, [ one ]) when is_local own one -> if found.leaves_out then raise Needed else 0
    | Index (one, i) when is_local own one -> if found.leaves_out then raise Needed else 1 + go i
    | Call ({ e = Global (id, _); _ }, first :: rest) when count_of (is_local own) first > 0 && joined id first rest -> through first + all rest
    | Lambda _ | Itself _ -> if count_of (is_local own) e > 0 then raise Needed else 0
    | Let (p, a, b) -> binds p; go a + go b
    | If (a, b, c) -> go a + max (go b) (go c)
    | Match (a, arms) ->
        let arm most (arm : arm) = binds arm.pattern; max most (Option.fold ~none:0 ~some:go arm.guard + go arm.body) in
        go a + List.fold_left arm 0 arms
    | Is (_, p) -> binds p; all (children e)
    | _ -> all (children e)
  and all es = List.fold_left (fun n e -> n + go e) 0 es
  (* The name means something else from there on. *)
  and binds p = if List.mem_assoc own (bound p) then raise Needed
  (* What `source_of` in lower.ml takes as a source. *)
  and through (e : expr) =
    match e.e with
    | Local name when name = own -> 1
    | Call ({ e = Global (("Array.map" | "Array.filter" | "Array.filterMap"), _); _ }, [ xs; f ]) -> through xs + go f
    | Call ({ e = Global ("Array.eachItem", _); _ }, [ xs; f ]) when not found.leaves_out -> through xs + go f
    | Call ({ e = Global ("Array.enumerate", _); _ }, [ xs ]) when not found.leaves_out -> through xs
    | Call ({ e = Global ("Array.zip", _); _ }, [ xs; ys ]) when not found.leaves_out -> through xs + through ys
    | _ -> go e
  in
  match go e with n -> Some n | exception Needed -> None
