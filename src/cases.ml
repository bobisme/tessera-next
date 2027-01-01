(* A case that is looked at where it was just made: the arms go to where it is made. Core to Core, between `Memory.norm` and the counting.

   `match set(xs, i, x)  Some(new) → …  None → xs` is, with `set` in its place,

       found ← if there is a place i then Some(put(xs, i, x)) else None
       if found.case = Some then … else xs

   Whoever looks at `found` needs xs, so it has two holders when `put` writes, and is copied. With the arms where the cases are made,

       if there is a place i then (new ← put(xs, i, x); …) else xs

   nobody needs xs behind the write any more. The same for getOr(set(…), xs), for okOr(set(…), …)?, and for functions of one's own like them.
   This is done where a case is made behind a write to an array, and for functions that do so little that the call and the test of what it gives are a
   good part of it, such as getOr(get(xs, i), 0). In both only if the code does not grow by more than a little.

   Nothing changes its order that could stop or have an effect: what makes the case may move down to where it is looked at first only if it is
   `calm`, and otherwise only what is calm may move in front of it. *)

open Core
module M = Map.Make (Int)

exception Give_up

type t = {
  fresh : unit -> int;
  norm : exp -> exp; (* names for everything again *)
  functions : (string, func) Hashtbl.t; (* with names for everything *)
  finished : (string, func) Hashtbl.t;
  small : (string, bool) Hashtbl.t;
  makers : (string, func option) Hashtbl.t;
  mutable changed : bool;
}

let small_size = 60 (* of a function that may stand in place of its call *)
let growth = 80 (* behind a write, where it saves a copy of the array *)
let little = 30 (* where it saves a call and a test *)

let parts e =
  match e with
  | Var _ | Int _ | Str _ | Message _ | Plain _ | Fixed _ | Jump _ | Stop _ -> []
  | Let (_, a, b) | Many (_, a, b) | Block (_, a, b) -> [ a; b ]
  | If (a, b, c) -> [ a; b; c ]
  | Return a | Once (_, a, _) | Sure (_, a) | Gone (_, a) -> [ a ]
  (* These are most of them, and `operands` also makes the function that puts others in their place. *)
  | Call (_, es, _) | Runtime (_, es, _) | Closure (_, es, _) | Object (_, es, _) | Words es | Array (es, _, _) | Join (es, _) | Op (_, es) -> es
  | Case (a, _) | Tag (a, _) | Length a | Part (a, _, _) -> [ a ]
  | _ -> fst (operands e)

let rec exists test e = test e || List.exists (exists test) (parts e)

let rec jumps_to l e =
  match e with
  | Jump m -> l = m
  | Let (_, a, b) | Many (_, a, b) | Block (_, a, b) -> jumps_to l a || jumps_to l b
  | If (a, b, c) -> jumps_to l a || jumps_to l b || jumps_to l c
  | Return a | Once (_, a, _) | Sure (_, a) | Gone (_, a) -> jumps_to l a
  | _ -> false

(* Not more than `most` + 1. *)
let size most e =
  let left = ref (most + 1) in
  let rec go e = if !left > 0 then (decr left; List.iter go (parts e)) in
  go e;
  most + 1 - !left

(* Adds the uses of variables in this piece. *)
let rec tally uses by e =
  match e with
  | Var v -> Table.replace uses v (by + Option.value (Table.find_opt uses v) ~default:0)
  | _ -> List.iter (tally uses by) (parts e)

let count v e =
  let n = ref 0 in
  let rec go = function Var w -> if v = w then incr n | e -> List.iter go (parts e) in
  go e;
  !n

let writes = function Runtime (("Array_put" | "Array_exchange" | "Array_push" | "Array_append" | "Array_sortInPlace" | "Array_sortByKeys"), _, _) -> true | _ -> false

(* Does not stop the program, has no effect and does not leave the function: the same at any time. *)
let calm e =
  not
    (exists
       (function
         | Call _ | Apply _ | Checked _ | Finite _ | Stop _ | StopNumbers _ | Return _ | Once _ -> true
         | Runtime ("I64_text", _, _) -> false
         | Runtime _ as e -> not (writes e)
         | _ -> false)
       e)

(* May also be done before something that it stood behind: it does not count on a test there. *)
let calm_anywhere e = calm e && not (exists (function Item _ | Byte _ -> true | Part (_, _, layout) -> not layout.always | _ -> false) e)

(* It does little besides, so the call counts. With three calls, programs that start others and read folders took 4 % more to build, for nothing. *)
let is_light e =
  let calls = ref 0 in
  let rec go e =
    (match e with Call _ | Apply _ | Runtime _ | Closure _ | Array _ | Join _ -> incr calls | _ -> ());
    if !calls <= 2 then List.iter go (parts e)
  in
  go e;
  !calls <= 2 && size small_size e <= small_size

let is_worth_it maker = exists writes maker || is_light maker

(* Does this give a new case on every way that gives something? *)
let rec makes_cases e =
  match e with
  | Object (true, _, _) | Plain _ | Jump _ | Stop _ | StopNumbers _ | Return _ | Runtime ("stop", _, _) -> true
  | Let (_, _, b) -> makes_cases b
  | If (_, b, c) | Block (_, b, c) -> makes_cases b && makes_cases c
  | _ -> false

let is_small t name =
  match Hashtbl.find_opt t.small name with
  | Some known -> known
  | None ->
      let { body; _ } = Hashtbl.find t.functions name in
      let found = size small_size body <= small_size && not (exists (function Call (g, _, _) -> g = name | Return _ | Once _ -> true | _ -> false) body) in
      Hashtbl.replace t.small name found;
      found

type env = {
  put : exp M.t; (* variables, numbers and places in the place of variables *)
  known : (exp list * mark) M.t; (* the words of a case, for each variable that is one *)
  labels : int M.t;
  by : Place.pos; (* where the call is in whose place this stands: only for Explain *)
}

(* For Explain: this comes from the function that is called there. *)
let written_at by e =
  if !told = None || in_library by then e
  else
    let at (mark : mark) = { mark with by } in
    match e with
    | Call (f, es, _) -> Call (f, es, by)
    | Apply (f, es, kind, _) -> Apply (f, es, kind, by)
    | Runtime (f, es, mark) -> Runtime (f, es, at mark)
    | Closure (f, es, mark) -> Closure (f, es, at mark)
    | Object (case, es, mark) -> Object (case, es, at mark)
    | Array (es, flag, mark) -> Array (es, flag, at mark)
    | Join (es, mark) -> Join (es, at mark)
    | e -> e

let is_of_another_case tag layout = (not layout.always) && match tag with Int n -> Int64.to_int n <> layout.case | _ -> false

let made = function [ Int n ], _ -> Plain (Int64.to_int n) | words, mark -> Object (true, words, mark)

(* A copy with names of its own, in which the tests of what is known are decided. `left`: how large it may get. `decided`: was there one? *)
let copy t ~left ~decided env e =
  let jumps = Table.create 8 in
  let rec go env e =
    decr left;
    if !left < 0 then raise Give_up;
    let atom e = match e with Var v -> Option.value (M.find_opt v env.put) ~default:e | _ -> e in
    let words e = match atom e with Var v -> M.find_opt v env.known | _ -> None in
    match e with
    | Var _ -> ( match words e with Some words -> made words | None -> atom e)
    | Int _ | Str _ | Message _ | Plain _ | Stop _ -> e
    | Let (v, Var w, b) -> go { env with put = M.add v (atom (Var w)) env.put } b
    | Let (v, a, b) -> (
        match go env a with
        | Stop _ as a -> a
        | (Var _ | Int _ | Message _) as a -> go { env with put = M.add v a env.put } b
        | a ->
            let own = t.fresh () in
            Let (own, a, go { env with put = M.add v (Var own) env.put } b))
    | If (a, b, c) -> ( match go env a with Int 0L -> go env c | Int _ -> go env b | a -> let b = go env b in If (a, b, go env c))
    | Block (l, a, b) -> (
        let own = t.fresh () in
        let a = go { env with labels = M.add l own env.labels } a in
        match a with
        | Jump l when l = own -> go env b
        | _ -> if Table.mem jumps own then Block (own, a, go env b) else a)
    | Jump l ->
        let l = Option.value (M.find_opt l env.labels) ~default:l in
        Table.replace jumps l ();
        Jump l
    | Return a -> Return (go env a)
    | Once _ -> raise Give_up
    | Tag (a, _) when words a <> None -> (
        decided := true;
        match words a with Some (tag :: _, _) -> tag | _ -> raise Give_up)
    | Part (a, _, layout) when (match words a with Some (tag :: _, _) -> is_of_another_case tag layout | _ -> false) -> Stop no_test
    | Part (a, i, _) when words a <> None -> ( match List.nth_opt (fst (Option.get (words a))) i with Some word -> word | None -> raise Give_up)
    | Call (name, es, pos) when List.exists (fun e -> words e <> None) es && is_small t name ->
        let f = Hashtbl.find t.functions name in
        let put = List.fold_left2 (fun put (v, _) e -> M.add v (atom e) put) M.empty f.params es in
        go { put; known = env.known; labels = M.empty; by = (if in_library env.by then pos else env.by) } f.body
    | _ -> (
        let es, rebuild = operands (written_at env.by e) in
        (* Whoever gets the case itself gets one that is made for that. *)
        let rec all done_ = function
          | [] -> rebuild (List.rev done_)
          | e :: rest -> (
              match words e with
              | Some words ->
                  let own = t.fresh () in
                  Let (own, made words, all (Var own :: done_) rest)
              | None -> all (atom e :: done_) rest)
        in
        match all [] es with
        | Op (IEqual, [ Int a; Int b ]) -> Int (if a = b then 1L else 0L)
        | Op (INotEqual, [ Int a; Int b ]) -> Int (if a = b then 0L else 1L)
        | Op (ILess, [ Int a; Int b ]) -> Int (if Int64.compare a b < 0 then 1L else 0L)
        | Op (ILessEqual, [ Int a; Int b ]) -> Int (if Int64.compare a b <= 0 then 1L else 0L)
        | e -> e)
  in
  go env e

(* Behind so many other names nobody looks for it any more: with each of 800 cases looked at behind all the others, that took 51 s. *)
let most_between = 100

let nothing = { put = M.empty; known = M.empty; labels = M.empty; by = nowhere.pos }

(* Are these names used in this piece only? *)
let are_hidden uses names piece =
  let inside = Table.create 16 in
  tally inside 1 piece;
  let times table w = Option.value (Table.find_opt table w) ~default:0 in
  List.for_all (fun (w, _) -> times inside w = times uses w) names

(* What looks at `v`, out of what stands behind it: (what may stand in front of `v`, what looks at it, and the name of that and the rest). *)
let split uses v made rest =
  let all = Option.value (Table.find_opt uses v) ~default:0 in
  let made_calm = calm made in
  let rec before n front e =
    match e with
    | Let (w, a, b) when n > 0 && count v a = 0 && (made_calm || calm_anywhere a) -> before (n - 1) ((w, a) :: front) b
    | _ -> (List.rev front, e)
  in
  (* `inner`: names within what looks at it. Nobody behind it may need them. *)
  let rec look n inner found e =
    match e with
    | Let _ when n = 0 -> None
    | Let (w, a, b) ->
        let found = found + count v a in
        if found < all then look (n - 1) ((w, a) :: inner) found b
        else
          let piece = List.fold_left (fun e (w, a) -> Let (w, a, e)) a inner in
          if inner = [] || are_hidden uses inner piece then Some (piece, Some (w, b)) else None
    | _ -> Some (List.fold_left (fun e (w, a) -> Let (w, a, e)) e inner, None)
  in
  if all = 0 then None
  else
    let front, rest = before most_between [] rest in
    Option.map (fun (piece, more) -> (front, piece, more)) (look most_between [] 0 rest)

let rec finish t name =
  match Hashtbl.find_opt t.finished name with
  | Some f -> f
  | None ->
      let f = Hashtbl.find t.functions name in
      (* If it is needed for itself, it is taken as it is. *)
      Hashtbl.replace t.finished name f;
      (* Most functions have nothing to do with it. *)
      let concerned = function Call (g, _, _) -> g <> name && maker_of t g <> None | e -> writes e in
      if not (exists concerned f.body) then f
      else
        let uses = lazy (let uses = Table.create 64 in tally uses 1 f.body; uses) in
        let f = { f with body = t.norm (go t uses f.body) } in
        Hashtbl.replace t.finished name f;
        Hashtbl.replace t.functions name f;
        Hashtbl.remove t.small name;
        Hashtbl.remove t.makers name;
        f

(* The function, if it can stand in place of its call and makes a case, and if that is worth it. *)
and maker_of t name =
  match Hashtbl.find_opt t.makers name with
  | Some known -> known
  | None ->
      (* Two functions that call each other are not brought into each other. *)
      Hashtbl.replace t.makers name None;
      let found =
        if not (is_small t name) then None
        else
          let f = finish t name in
          let f = if is_small t name then { f with body = with_its_last_calls t f.body } else f in
          if is_small t name && makes_cases f.body && is_worth_it f.body then Some f else None
      in
      Hashtbl.replace t.makers name found;
      found

(* What a function hands on from another one, `placed(xs, i) ← set(xs, i, 0)`, it makes itself. *)
and with_its_last_calls t e =
  match e with
  | Let (v, a, b) -> Let (v, a, with_its_last_calls t b)
  | If (a, b, c) -> let b = with_its_last_calls t b in If (a, b, with_its_last_calls t c)
  | Block (l, a, b) -> let a = with_its_last_calls t a in Block (l, a, with_its_last_calls t b)
  | Call (name, es, pos) -> Option.value (in_place t name es pos) ~default:e
  | _ -> e

(* None also if it got too large by what it hands on itself: small functions that call each other in several places. *)
and in_place t name es by =
  Option.bind (maker_of t name) (fun f ->
      let put = List.fold_left2 (fun put (v, _) e -> M.add v e put) M.empty f.params es in
      match copy t ~left:(ref (4 * small_size)) ~decided:(ref false) { nothing with put; by } f.body with e -> Some e | exception Give_up -> None)

and go t uses e =
  match e with
  | Let (v, a, b) ->
      let a = go t uses a in
      join t uses v a (go t uses b)
  | If (a, b, c) ->
      let a = go t uses a in
      let b = go t uses b in
      If (a, b, go t uses c)
  | Block (l, a, b) ->
      let a = go t uses a in
      Block (l, a, go t uses b)
  | Return a -> Return (go t uses a)
  | _ -> e

(* `v` is `a`, and `b` stands behind it. *)
and join t uses v a b =
  let as_it_was = Let (v, a, b) in
  let maker =
    match a with
    | Call (name, es, pos) -> in_place t name es pos
    | (If _ | Block _ | Let _) when makes_cases a && is_worth_it a -> Some a
    | _ -> None
  in
  match maker with
  | None -> as_it_was
  | Some maker -> (
      let uses = Lazy.force uses in
      match split uses v maker b with
      | None -> as_it_was
      | Some (front, piece, more) -> (
          let decided = ref false and left = ref (size 5000 piece + if exists writes maker then growth else little) in
          let rec push e =
            match e with
            | Object (true, words, mark) -> copy t ~left ~decided { nothing with known = M.singleton v (words, mark) } piece
            | Plain n -> copy t ~left ~decided { nothing with known = M.singleton v ([ Int (Int64.of_int n) ], nowhere) } piece
            | Let (w, a, b) -> Let (w, a, push b)
            | If (a, b, c) -> let b = push b in If (a, b, push c)
            | Block (l, a, b) -> let a = push a in Block (l, a, push b)
            | e -> e
          in
          match push maker with
          | exception Give_up -> as_it_was
          | _ when not !decided -> as_it_was
          | whole ->
              t.changed <- true;
              tally uses (-1) a;
              tally uses (-1) piece;
              tally uses 1 whole;
              let rest = match more with None -> whole | Some (w, more) -> join t (Lazy.from_val uses) w whole more in
              List.fold_right (fun (w, a) e -> Let (w, a, e)) front rest))

(* Whom does this function call or hand on? How large is it, and does it make functions that a program calls? Known asks that of all, so it is one walk. *)
type look = { size : int; calls : string list; makes_functions : bool }

let look (f : func) =
  let size = ref 0 and calls = ref [] and makes_functions = ref false in
  let also g = match !calls with last :: _ when last == g -> () | _ -> calls := g :: !calls in
  let rec go e =
    incr size;
    match e with
    | Let (_, a, b) -> go a; go b
    | If (a, b, c) -> go a; go b; go c
    | Call (g, es, _) -> also g; List.iter go es
    | Closure (g, es, _) -> also g; if not (is_for_the_runtime g) then makes_functions := true; List.iter go es
    | _ -> List.iter go (parts e)
  in
  go f.body;
  { size = !size; calls = !calls; makes_functions = !makes_functions }

(* The first function is where the program starts. Those that nobody calls any more are left out. *)
let needed ?(keep = []) ?(calls = fun f -> (look f).calls) functions =
  let all = Hashtbl.create 256 in
  let functions = List.map (fun (f : func) -> let one = (f, ref false) in Hashtbl.replace all f.name one; one) functions in
  let rec reach (f, is_needed) = if not !is_needed then (is_needed := true; List.iter reach_name (calls f))
  and reach_name name = reach (Hashtbl.find all name) in
  (match functions with first :: _ -> reach first | [] -> ());
  List.iter reach_name keep;
  List.filter_map (fun (f, is_needed) -> if !is_needed then Some f else None) functions

let tables fresh norm functions =
  let t = { fresh; norm; functions = Hashtbl.create 256; finished = Hashtbl.create 256; small = Hashtbl.create 256; makers = Hashtbl.create 256; changed = false } in
  List.iter (fun f -> Hashtbl.replace t.functions f.name f) functions;
  t

let program ?keep fresh norm functions =
  let t = tables fresh norm functions in
  let functions = List.map (fun (f : func) -> finish t f.name) functions in
  if t.changed then needed ?keep functions else functions
