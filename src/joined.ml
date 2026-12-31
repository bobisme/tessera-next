(* Arrays that need not be made: sum(map(xs, f)) goes through xs once. The rule and its reasons: notes/joined-loops.md. This file says which calls that are;
   lower.ml makes the loop. The evaluator makes every array. *)

open Typed

(* ---- which functions of the library go through their first argument once, from its beginning to its end ---- *)

(* `i_only_reads`: the index is there for nothing but reading. Then an item can be left out by going on with the next one. *)
type loop = { array : string; index : string; at : int; (* which parameter the index is *) last : expr; next : expr; i_only_reads : bool }

let is_local own (e : expr) = match e.e with Local name -> name = own | _ -> false
let rec count_of f e = (if f e then 1 else 0) + List.fold_left (fun n e -> n + count_of f e) 0 (children e)
let is_length_of xs (e : expr) = match e.e with Call ({ e = Global ("Array.length", _); _ }, [ one ]) -> is_local xs one | _ -> false

let reads xs (e : expr) =
  match e.e with Index (one, i) when is_local xs one -> Some i | Call ({ e = Global ("Array.at", _); _ }, [ one; i ]) when is_local xs one -> Some i | _ -> None

let is_next i (e : expr) = match e.e with Arithmetic (Add, one, { e = Int 1L; _ }) -> is_local i one | _ -> false

(* Does it end the function around it, or only the part of it that stands here? *)
let rec returns (e : expr) = match e.e with Try _ | Return _ -> true | Lambda _ | Itself _ -> false | _ -> List.exists returns (children e)

(* if i = length(xs) then last else next, where `next` reads xs[i] once and ends in a call of itself with i + 1 on every way. *)
let loop_of (f : func) =
  match (f, the_body f) with
  | { params = ({ p = PName xs; _ }, _) :: _; requires = []; validates = []; ensures = []; _ }, Some { e = If ({ e = Compare (Eq, { e = Local i; _ }, long); _ }, last, next); _ }
    when is_length_of xs long -> (
      let is_index (p, _) = p.p = PName i in
      match List.find_index is_index f.params with
      | None -> None
      | Some at ->
          let is_self (e : expr) = match e.e with Call ({ e = Global (id, _); _ }, _) -> id = f.id | _ -> false in
          let rec goes_on (e : expr) =
            match e.e with
            | Call ({ e = Global (id, _); _ }, (first :: _ as all)) when id = f.id -> is_local xs first && is_next i (List.nth all at)
            | Let (_, _, b) -> goes_on b
            | If (_, b, c) -> goes_on b && goes_on c
            | Match (_, arms) -> List.for_all (fun (arm : arm) -> goes_on arm.body) arms
            | _ -> false
          in
          let rec ends (e : expr) = match e.e with Let (_, _, b) -> ends b | If (_, b, c) -> ends b + ends c | Match (_, arms) -> List.fold_left (fun n (arm : arm) -> n + ends arm.body) 0 arms | _ -> 1 in
          let calls = count_of is_self next in
          let is_read e = match reads xs e with Some at -> is_local i at | None -> false in
          let rec in_lambda (e : expr) = match e.e with Lambda _ | Itself _ -> count_of (is_local xs) e + count_of (is_local i) e > 0 | _ -> List.exists in_lambda (children e) in
          if
            goes_on next && calls = ends next
            && count_of is_read next = 1
            && count_of (is_local xs) next = 1 + calls
            && count_of (is_local xs) last = 0
            && (not (returns next)) && not (in_lambda next)
          then Some { array = xs; index = i; at; last; next; i_only_reads = count_of (is_local i) next = 1 + calls && count_of (is_local i) last = 0 }
          else None)
  | _ -> None

type goes = { all : bool; (* through all of it, once *) can_skip : bool }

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
          | Some (f : func) when f.at.file = "library" -> ( match loop_of f with Some loop -> { all = true; can_skip = loop.i_only_reads } | None -> hands_on f)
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

(* `is_still`: nothing can stop, end or print while its items are made. `leaves_out`: some items. *)
type chain = { is_still : bool; leaves_out : bool; work : expr list (* what is worked out behind the first array, and its functions *) }

let made = { is_still = true; leaves_out = false; work = [] }

let rec only_reads (e : expr) =
  match e.e with Local _ | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit -> true | Part _ | Product _ -> List.for_all only_reads (children e) | _ -> false

let is_still_function (e : expr) = match e.e with Lambda (_, body) -> only_reads body | _ -> false

(* What `map`, `filter` and so on make, if it stands here itself; None for any other expression. `known`: a parameter of a function of the library that is
   such an array itself and is not made, as in the enumerate(grid) of `cells`. *)
let rec chain ?(known = fun _ -> None) (e : expr) =
  let under ?by_index e = under ~known ?by_index e in
  match e.e with
  | Let (_, _, rest) -> chain ~known rest
  | Call ({ e = Global (id, _); _ }, arguments) -> (
      match (id, arguments) with
      | _ when Ranges.ends e <> None -> Some made
      | ("Array.map" | "Array.eachItem"), [ xs; f ] ->
          let below = under ~by_index:(id = "Array.eachItem") xs in
          Some { below with is_still = below.is_still && is_still_function f; work = f :: below.work }
      | ("Array.filter" | "Array.filterMap"), [ xs; f ] ->
          let below = under xs in
          Some { is_still = false; leaves_out = true; work = f :: below.work }
      | "Array.enumerate", [ xs ] -> Some (under ~by_index:true xs)
      | "Array.zip", [ xs; ys ] ->
          let a = under ~by_index:true xs and b = under ~by_index:true ys in
          (* The arrays of ys are worked out behind those of xs. *)
          Some { made with is_still = a.is_still && b.is_still; work = ys :: (a.work @ b.work) }
      | _ -> None)
  | _ -> None

(* The one that it goes through itself. If the index of an item counts, nothing below may leave one out: then that array is made. *)
and under ~known ?(by_index = false) e =
  match (chain ~known e, e.e) with
  | Some found, _ when not (by_index && found.leaves_out) -> found
  | None, Local own -> Option.value (known own) ~default:made
  | _ -> made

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
let has_function ~in_place ~goes ~goes_through id rest =
  let one i (f : expr) = match f.e with Lambda _ -> in_place id (i + 1) | _ -> false in
  List.exists Fun.id (List.mapi one rest) && (goes_through id || (goes id).all)

(* The first argument of a call of `id` need not be made. *)
let is_joined ?known ~goes ~goes_through functions id (first : expr) rest =
  match chain ?known first with
  | None -> false
  | Some { is_still; leaves_out; work } ->
      if is_still && not leaves_out then goes_through id || (goes id).all
      else
        let found = goes id in
        (* A ? in a later argument could end the function where the array has stopped the program before. *)
        found.all && (found.can_skip || not leaves_out) && is_quiet functions (work @ rest) && not (List.exists returns (work @ rest))
