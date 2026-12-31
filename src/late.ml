(* A value that only one branch needs is made only there. Core to Core, between `Cases` and `Flat`.

   `number ← context(numberOf(cell), f"{path}: line {line}")?` would make the text for each cell, also for the good ones. Whoever writes it means the error.
   A small function that needs an argument only on some ways, as `context`, `okOr` and `getOr` do, comes into the place of its call for that: then the branch
   and the text stand in one function.

   - Only what cannot stop the program and has no effect moves (`is_made_quietly`). `context(x, f"{a + 1}")` stops if the sum does not fit, also for a good x: the
     sum stays where it is, and only the text around it moves.
   - Nothing is made twice: a value that both sides need stays.
   - Nothing is held for longer than before: see `may_stand_behind` and `gives_all`. But a value that is made later is made beside what was made in the meantime. While
     that lasts, the program may need as much more memory as the value is large. *)

open Core
open Cases

(* So many pieces are looked at for one value: whoever makes something for one branch makes it right in front of that. Without this, 1000 calls would cost the square. *)
let most_looked_at = 200

(* So many pieces of others come into one function: with thousands of branches in one, Memory takes the square of their number. *)
let most_added = 1000

type tables = {
  cases : Cases.t;
  quiet : (string, bool) Hashtbl.t; (* functions: `is_quiet_function` *)
  parents : int Table.t; (* an object that was read out of another one, and that one: an item and its array *)
  own : unit Table.t; (* numbers, and what was made in this function or given to it by a call, so nobody else holds it on account of its name *)
  uses : int Table.t; (* how often each variable of this function stands in it *)
  mutable left : int; (* pieces that may still be looked at *)
  mutable room : int; (* pieces that may still come into this function *)
  mutable swapped : (exp * exp) list; (* calls, and the code that came into their place *)
  mutable changed : bool;
}

(* ---- what may move ---- *)

(* What the runtime makes and what it only asks. It lists what cannot stop: `String_byteSlice` does if there is no such place. *)
let makes_text f es =
  match (f, es) with
  | ("I64_text" | "F64_text" | "Rune_text" | "String_upper" | "String_lower" | "Array_join"), _ -> true
  | "F64_formatFixed", [ _; Int places ] -> 0L <= places && places <= 1000L
  | _ -> false

let only_asks = function "String_equal" | "String_compare" | "Rune_isLetter" | "Rune_isUpper" | "Rune_isLower" -> true | _ -> false

(* No stop, no effect, and an end: the same at any time, and nobody can see whether it was done at all. *)
let rec is_quiet t e =
  match e with
  | Checked _ | Finite _ | Stop _ | StopNumbers _ | Apply _ -> false
  | Runtime (f, es, _) -> makes_text f es || only_asks f
  | Call (f, _, _) -> is_quiet_function t f
  | e -> List.for_all (is_quiet t) (parts e)

(* One that calls itself need not come to an end. *)
and is_quiet_function t f =
  match Hashtbl.find_opt t.quiet f with
  | Some known -> known
  | None ->
      Hashtbl.replace t.quiet f false;
      let found = is_quiet t (Hashtbl.find t.cases.functions f).body in
      Hashtbl.replace t.quiet f found;
      found

(* Is it worth to move? To read a part costs next to nothing, and what it is read from would be held for longer. *)
let is_made_quietly t e =
  match e with
  | Join _ | Object _ | Array _ | Closure (_, _ :: _, _) -> true (* their operands have names *)
  | Runtime (f, es, _) -> makes_text f es
  | Call (f, _, _) -> is_quiet_function t f
  | _ -> false

(* ---- where it goes ---- *)

let all_uses t v = Option.value (Table.find_opt t.uses v) ~default:0

let rec size e = List.fold_left (fun n e -> n + size e) 1 (parts e)

let uses t v e =
  let rec go n e =
    t.left <- t.left - 1;
    if t.left < 0 then raise Give_up;
    match e with Var w -> if v = w then n + 1 else n | e -> List.fold_left go n (parts e)
  in
  go 0 e

(* May `a` be made only behind `e`? As long as it is not made, what it is made of is held.
   - A tuple, a case, an array and a function hold that themselves, and a text is at least as large as its pieces. Nobody writes to a text.
   - But the first item of an array may be the last thing that is needed of it: `why ← f"first {xs[0]}"`. If it is made later, the array stays in memory for
     longer, and who writes to it in `e` has to copy it. The same for what a function gives or `Array_join`: it may be small and made of something large.
     So then `e` may only look at things. *)
let may_stand_behind t a e =
  let rec held v = v :: (match Table.find_opt t.parents v with Some parent -> held parent | None -> []) in
  let all = List.concat_map (function Var v -> held v | _ -> []) (parts a) in
  let holds_it_itself = match a with Join _ | Object _ | Array _ | Closure _ -> true | Runtime (f, _, _) -> f <> "Array_join" | _ -> false in
  let is_part = function Var v -> Table.mem t.parents v | _ -> false in
  let rec only_looks e =
    t.left <- t.left - 1;
    match e with
    | Call _ | Apply _ | Runtime _ -> false
    | Tag (Var _, _) | Length (Var _) | Byte (Var _, _) | Item (Var _, _, Raw) -> true
    | Part (Var _, i, layout) when not (is_ref layout i) -> true
    | Var v -> not (List.mem v all)
    | e -> List.for_all only_looks (parts e)
  in
  all = [] || (holds_it_itself && not (List.exists is_part (parts a))) || only_looks e

(* What holds something of somebody else is not own: `getOr(Some(head), …)` in place of its call is `head` itself, and an item holds its array. *)
let is_own t a =
  let is_known = function Var v -> Table.mem t.own v | _ -> true in
  match a with
  | Object (_, es, _) | Array (es, _, _) | Closure (_, es, _) -> List.for_all is_known es
  | Join _ | Call _ | Apply _ | Runtime _ | Str _ | Message _ | Plain _ | Fixed _ -> true
  | Int _ | Op _ | Checked _ | Finite _ | Length _ | Tag _ | Byte _ | Item (_, _, Raw) -> true
  | Part (_, i, layout) -> not (is_ref layout i)
  | _ -> false

(* A function that is called takes over what it gets, and lets go of it as soon as it can. In its place all of it would stay until its last use, or until the end of the
   function around it. So each object that it gets has to be made here and used for nothing else. *)
let gives_all t f es =
  let is_given (_, kind) e = kind <> Ref || match e with Var v -> Table.mem t.own v && all_uses t v = 1 | _ -> true in
  List.for_all2 is_given (Hashtbl.find t.cases.functions f).params es

(* `e` with `v`, which is `a`, made in a branch of it. `n`: how often `v` stands in `e`. None: it is needed on each way, or on more than one.
   `inside`: of a function that came into the place of its call. No other one comes in there: with a chain of them each would hold all behind it. *)
let rec place t ?(inside = false) v a n e =
  let place = place t ~inside v a and put = put t ~inside v a in
  match e with
  | Let (w, x, rest) ->
      let here = uses t v x in
      (* If nobody needs what a function gives, nothing of it would be left in its place, and what it got would stay. *)
      if here = n && all_uses t w > 0 then Option.map (fun x -> Let (w, x, rest)) (place n x)
      else if here = 0 && may_stand_behind t a x then Option.map (fun rest -> Let (w, x, rest)) (place n rest)
      else None
  | If (test, yes, no) ->
      let here = uses t v test in
      if here = n then Option.map (fun test -> If (test, yes, no)) (place n test)
      else if here > 0 || not (may_stand_behind t a test) then None
      else
        let here = uses t v yes in
        if here = n then Some (If (test, put n yes, no)) else if here = 0 then Some (If (test, yes, put n no)) else None
  | Block (l, first, second) ->
      let here = uses t v first in
      if here = n then Option.map (fun first -> Block (l, first, second)) (place n first)
      else if here = 0 && may_stand_behind t a first then Some (Block (l, first, put n second))
      else None
  | Return x -> Option.map (fun x -> Return x) (place n x)
  | Call (f, es, by) when not inside -> Option.bind (in_place t f es by) (fun body ->
      (* What nobody needs any more is not made, and then the function around it only borrows what it is made of, and holds that until its end. *)
      let is_needed (_, kind) e = kind <> Ref || match e with Var w -> uses t w body > 0 | _ -> true in
      let n = uses t v body in
      if n = 0 || not (List.for_all2 is_needed (Hashtbl.find t.cases.functions f).params es) then None
      else (
        t.swapped <- (e, body) :: t.swapped;
        place_inside t v a n body))
  | _ -> None

and place_inside t v a n e = place t ~inside:true v a n e

(* As far down as it goes. *)
and put t ~inside v a n e =
  let before = t.swapped in
  match place t ~inside v a n e with Some e -> e | None -> t.swapped <- before; Let (v, a, e)

(* The code of a small function, with these arguments. *)
and in_place t f es by =
  let { params; body; _ } = Hashtbl.find t.cases.functions f in
  if not (t.room > 0 && gives_all t f es && is_small t.cases f && exists (function If _ | Block _ -> true | _ -> false) body) then None
  else
    let put = List.fold_left2 (fun put (v, _) e -> M.add v e put) M.empty params es in
    match copy t.cases ~left:(ref growth) ~decided:(ref false) { nothing with put; by } body with e -> Some e | exception Give_up -> None

let rec go t e =
  match e with
  | Let (v, a, b) -> (
      let a = go t a in
      if is_own t a then Table.replace t.own v ();
      (match a with Part (Var x, i, layout) when is_ref layout i -> Table.replace t.parents v x | Item (Var x, _, Ref) -> Table.replace t.parents v x | _ -> ());
      let b = go t b in
      if not (is_made_quietly t a) then Let (v, a, b)
      else (
        t.left <- most_looked_at;
        t.swapped <- [];
        match all_uses t v with
        (* What it is made of would only be lent to this function then, and stay until its end. *)
        | 0 -> Let (v, a, b)
        | n ->
        match place t v a n b with
        | Some b ->
            t.changed <- true;
            List.iter (fun (call, code) -> tally t.uses (-1) call; tally t.uses 1 code; t.room <- t.room - size code) t.swapped;
            b
        | None | (exception Give_up) -> Let (v, a, b)))
  | If (a, b, c) ->
      let a = go t a in
      let b = go t b in
      If (a, b, go t c)
  | Block (l, a, b) ->
      let a = go t a in
      Block (l, a, go t b)
  | Return a -> Return (go t a)
  | Once (name, a, kind) -> Once (name, go t a, kind)
  | _ -> e

let program ?keep fresh norm functions =
  let t = { cases = Cases.tables fresh norm functions; quiet = Hashtbl.create 256; parents = Table.create 256; own = Table.create 256; uses = Table.create 256; left = 0; room = 0; swapped = []; changed = false } in
  let one (f : func) =
    let before = t.changed in
    t.changed <- false;
    Table.reset t.uses;
    t.room <- most_added;
    List.iter (fun (v, kind) -> if kind <> Ref then Table.replace t.own v ()) f.params;
    let body = if exists (function Let (_, a, _) -> is_made_quietly t a | _ -> false) f.body then (tally t.uses 1 f.body; go t f.body) else f.body in
    let f = if t.changed then { f with body = norm body } else f in
    t.changed <- before || t.changed;
    f
  in
  let functions = List.map one functions in
  if t.changed then Cases.needed ?keep functions else functions
