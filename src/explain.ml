(* tessera explain memory FILE FUNCTION: which arrays are copied and what new memory is taken, in which line and why. See notes/explain.md.

   It reads the finished code (Core, behind Memory), in which each holder of an object is counted, and follows who holds what. Nothing here changes what is
   built. The rule: it never says that nothing is copied or made where a run would count one (test/explained.ml looks after that). What it cannot tell
   it calls unknown.

   A *description* says of a value, and of everything in it, who else holds it: other variables here, the caller, a constant, … A variable that is
   nowhere else has an empty one, and then it is written in place. If an object is in two places, each describes the other one, directly or over a third; so when
   one of them goes, its description takes its place in the others.

   Each function is looked at once for each way in which it gets its arguments: which of them, and of their parts, somebody else holds. *)

open Core
module M = Map.Make (Int)
module S = Set.Make (Int)

(* ---- descriptions ---- *)

(* The way from a value to something in it: which word, or `items`. At most `deep` long, and then it means there or below. *)
type path = int list

let items = -1
let somewhere = -2
let deep = 4
let short path = List.filteri (fun i _ -> i < deep) path
let is_exact path = List.length path < deep && not (List.mem somewhere path)
let one_of_many path = List.mem items path || not (is_exact path)

type holder =
  | At of int * path (* it is also in this variable, there *)
  | Outer of int * path (* whoever else holds argument i at this place, seen from inside of the function *)
  | Under of int * path (* the same, of anything below that *)
  | Program (* it is a constant or stands in the program *)
  | Empty (* no holder: an array without items has no memory of its own *)
  | Cut (* no holder: something in front of these items was left out, so an array cannot simply grow *)
  | Outer_cut of int * path
  | Under_cut of int * path
  | Handed of int * path (* a function that was handed in gave it *)
  | Unclear of string
  (* Only in what is written down for the answer: *)
  | Keeps of int (* argument i holds it: who that is, the caller knows *)
  | Said of string

(* Sorted. true: surely, false: perhaps. *)
type holders = (holder * bool) list

(* `Mixed` is no function: it says that the others come from calls that were put together (node_for), so whoever calls one of them may in truth never call it. *)
type code = Function of string | Handed_in of int * path | Any | Mixed

(* `text`: surely a text. It is never written to and has no parts, so nobody asks who holds it, and `h` is empty.
   `maybe`: on some ways the value around it has nothing here, as None in place of Some(x). What `h` says is so whenever there is something. *)
type info = { h : holders; code : code list (* if it is a function: which *); text : bool; maybe : bool }

(* `below`: what is so of everything that is not among the parts. If that is nothing, there is nothing else in it. *)
type shape = { i : info; parts : (int * shape) list; below : info }

let nothing = { h = []; code = []; text = false; maybe = false }
let leaf = { i = nothing; parts = []; below = nothing }
let a_text = { leaf with i = { nothing with text = true } }
let of_holders h = { leaf with i = { nothing with h } }

let rec merge both one a b =
  match (a, b) with
  | [], rest | rest, [] -> List.filter_map (fun (k, v) -> Option.map (fun v -> (k, v)) (one v)) rest
  | (k, v) :: a', (l, w) :: b' ->
      let c = compare k l in
      if c = 0 then (k, both v w) :: merge both one a' b'
      else
        let k, v, a, b = if c < 0 then (k, v, a', b) else (l, w, a, b') in
        (match one v with Some v -> (k, v) :: merge both one a b | None -> merge both one a b)

(* All of these hold it; and: on one way these do, on the other way those. *)
let add_h : holders -> holders -> holders = fun a b -> if a = [] then b else if b = [] then a else merge ( || ) Option.some a b
let join_h : holders -> holders -> holders = fun a b -> if a = b then a else merge ( && ) (fun _ -> Some false) a b
let holders_of list =
  let rec once = function (a, s) :: (b, t) :: rest when a = b -> once ((a, s || t) :: rest) | one :: rest -> one :: once rest | [] -> [] in
  match list with [] | [ _ ] -> list | _ -> once (List.sort compare list)
let perhaps h = List.map (fun (holder, _) -> (holder, false)) h
let change f h = holders_of (List.concat_map f h)
let join_code a b = if a = b then a else List.sort_uniq compare (a @ b)
let join_info a b =
  let maybe = a.maybe || b.maybe in
  if a == b then a else if a.text && not b.text then { b with h = perhaps b.h; maybe } else if b.text && not a.text then { a with h = perhaps a.h; maybe } else { h = join_h a.h b.h; code = join_code a.code b.code; text = a.text; maybe }

let refined k info =
  let one = function
    | Under (i, path), sure -> let path = path @ [ k ] in ((if is_exact path then Outer (i, path) else Under (i, short path)), sure)
    | Under_cut (i, path), sure -> let path = path @ [ k ] in ((if is_exact path then Outer_cut (i, path) else Under_cut (i, short path)), sure)
    | other -> other
  and below = function
    | Under (i, path), sure -> (Under (i, short (path @ [ k ])), sure)
    | Under_cut (i, path), sure -> (Under_cut (i, short (path @ [ k ])), sure)
    | other -> other
  in
  { i = { info with h = holders_of (List.map one info.h) }; parts = []; below = { info with h = holders_of (List.map below info.h) } }

(* Two trees that share many parts would list all paths into the other one at each place. More than a few become: somewhere in it. *)
let most_paths = 3

let most_holders = 10
let too_many = Unclear "too many values share it to tell"

let few h =
  if List.compare_length_with h 1 <= 0 then h
  (* Whoever they are, from here on it counts as held. *)
  else if List.compare_length_with h most_holders > 0 || List.mem_assoc too_many h then [ (too_many, false) ]
  else
    let below = function
      | At (v, _ :: _) -> Some (At (v, [ somewhere ]))
      | Outer (i, _ :: _) | Under (i, _) -> Some (Under (i, []))
      | Outer_cut (i, _ :: _) | Under_cut (i, _) -> Some (Under_cut (i, []))
      | _ -> None
    in
    (* Those of one group stand side by side, or in two rows. What stands for all of them takes in the others, so that it stays that way. *)
    let count one = List.fold_left (fun n (other, _) -> if other = one then most_paths + 1 else if below other = Some one then n + 1 else n) 0 h in
    let groups = List.sort_uniq compare (List.filter_map (fun (holder, _) -> below holder) h) in
    let crowded = if List.compare_lengths groups h = 0 then [] else List.filter (fun one -> count one > most_paths) groups in
    if crowded = [] then h else holders_of (List.map (fun (holder, sure) -> match below holder with Some one when List.mem one crowded -> (one, false) | _ -> (holder, sure)) h)

(* These hold it too. *)
let also info more = if info.text || more = [] then info else { info with h = few (add_h info.h more) }

let part_of shape k = match List.assoc_opt k shape.parts with Some part -> part | None -> if shape.below = nothing then leaf else refined k shape.below
let has_part shape k = List.mem_assoc k shape.parts || shape.below <> nothing

(* Whoever reads `maybe` (tie) asks only about variables that surely hold something. Where there are none it is left out: each way to say the same costs a look at the function. *)
let rec has_sure shape = List.exists (function (At _ | Outer _ | Under _), sure -> sure | _ -> false) shape.i.h || List.exists (fun (_, part) -> has_sure part) shape.parts
let not_always part = if part.i.maybe || not (has_sure part) then part else { part with i = { part.i with maybe = true } }
let is_there part = if part.i.maybe then { part with i = { part.i with maybe = false } } else part

let rec join a b =
  if a == b || a = b then a
  else
    let keys = List.sort_uniq compare (List.map fst a.parts @ List.map fst b.parts) in
    let one k =
      (* A case without this word says nothing about who holds it. *)
      (k, if not (has_part a k) then not_always (part_of b k) else if not (has_part b k) then not_always (part_of a k) else join (part_of a k) (part_of b k))
    in
    { i = join_info a.i b.i; parts = List.map one keys; below = join_info a.below b.below }

let rec all_below shape =
  (* Nothing of this is sure, so nobody has to know that it is there on some ways only. If that stood here, no part would be `Said by below` (at_most), and this would grow for ever. *)
  let weak info = { info with h = perhaps info.h; maybe = false } in
  List.fold_left (fun found (_, part) -> join_info found (join_info (weak part.i) (all_below part))) (weak shape.below) shape.parts

(* The same for calls that are not told apart from here on. *)
let rec together a b =
  if a == b || a = b then a
  else
    let mark info = if info.code = [] then info else { info with code = join_code info.code [ Mixed ] } in
    let rec marked shape = { i = mark shape.i; parts = List.map (fun (k, part) -> (k, marked part)) shape.parts; below = mark shape.below } in
    let info a b = let all = join_info a b in if a.code = b.code then all else mark all in
    let keys = List.sort_uniq compare (List.map fst a.parts @ List.map fst b.parts) in
    let one k = (k, if not (has_part a k) then not_always (marked (part_of b k)) else if not (has_part b k) then not_always (marked (part_of a k)) else together (part_of a k) (part_of b k)) in
    { i = info a.i b.i; parts = List.map one keys; below = info a.below b.below }

let rec at_most depth shape =
  let i = { shape.i with h = few shape.i.h } and below = { shape.below with h = few shape.below.h } in
  if shape.parts = [] then { shape with i; below }
  else
    match List.filter (function Unclear _, _ -> true | _ -> false) i.h with
    (* Whatever is in it stays held too, so nobody has to tell its parts apart. What else was known of them stays: a value without parts keeps it too, and if the two
       differed there, a function that calls itself would be looked at for ever. *)
    | _ :: _ as unclear -> { i; parts = []; below = (let all = all_below shape in { all with h = few (add_h unclear all.h) }) }
    | [] when depth = 0 -> { i; parts = []; below = (let all = all_below shape in { all with h = few all.h }) }
    | [] ->
        let part (k, part) =
          let part = at_most (depth - 1) part in
          (* Who surely held it is gone: see not_always. *)
          let part = if part.i.maybe && not (has_sure part) then is_there part else part in
          (* Said by `below` already. Nobody surely holds that, so it does not matter that it is there on some ways only. *)
          if below <> nothing && is_there part = refined k below then None else Some (k, part)
        in
        { i; parts = List.filter_map part shape.parts; below }

let limited = at_most deep

(* What stands in the program is held by it. *)
let rec fixed = function
  | Core.Number _ -> leaf
  | Text _ -> a_text
  | Bare _ -> of_holders [ (Program, true) ]
  | Function f -> { leaf with i = { h = [ (Program, true) ]; code = [ Function f ]; text = false; maybe = false } }
  | Fields all ->
      let parts = List.filter (fun (_, x) -> match x with Core.Number _ -> false | _ -> true) (List.mapi (fun i x -> (i, x)) all) in
      limited { (of_holders [ (Program, true) ]) with parts = List.map (fun (i, x) -> (i, fixed x)) parts }
  | Items ([], _) -> of_holders [ (Empty, true) ]
  | Items (all, _) -> (
      match List.sort_uniq compare (List.map fixed (List.filter (function Core.Number _ -> false | _ -> true) all)) with
      | [] -> of_holders [ (Program, true) ]
      | first :: rest -> limited { (of_holders [ (Program, true) ]) with parts = [ (items, List.fold_left join first rest) ] })

(* Whoever asks this has something there. *)
let rec inside shape = function
  | [] -> is_there shape
  | k :: _ when k = somewhere -> let all = all_below shape in { i = all; parts = []; below = all }
  | k :: rest -> inside (part_of shape k) rest

(* Whoever holds an object holds what is in it. *)
let lift h path =
  if path = [] then h
  else
    change
      (function
        | At (v, p), sure -> [ (At (v, short (p @ path)), sure) ]
        | Outer (i, p), sure -> [ (Outer (i, short (p @ path)), sure) ]
        | Under (i, p), sure -> [ (Under (i, short (p @ path)), sure) ]
        | (Empty | Cut | Outer_cut _ | Under_cut _), _ -> []
        | other -> [ other ])
      h

(* Who else holds what is there, also over something around it. *)
let holders_at shape path =
  let rec go shape rest =
    match rest with
    | [] -> if is_exact path then shape.i.h else perhaps (add_h shape.i.h (all_below shape).h)
    | k :: _ when k = somewhere -> add_h (perhaps (lift shape.i.h rest)) (all_below shape).h
    | k :: below -> add_h (lift shape.i.h rest) (go (part_of shape k) below)
  in
  go shape path

(* [f] gets where something is, and who holds it. *)
let map_holders f shape =
  (* What stays the same stays the very same value, so that nobody has to look at it again. *)
  let rec go at shape =
    let info at info =
      if info.h = [] then info else let h = f at info.h in if h == info.h || h = info.h then info else { info with h = few h }
    in
    let one ((k, part) as old) = let now = go (at @ [ k ]) part in if now == part then old else (k, now) in
    let i = info at shape.i and parts = List.map one shape.parts and below = info (at @ [ somewhere ]) shape.below in
    if i == shape.i && below == shape.below && List.for_all2 ( == ) parts shape.parts then shape else { i; parts; below }
  in
  go [] shape

let fold_holders f shape start =
  let rec go at shape found =
    let found = if shape.i.h = [] then found else f at shape.i.h found in
    let found = List.fold_left (fun found (k, part) -> go (at @ [ k ]) part found) found shape.parts in
    if shape.below.h = [] then found else f (at @ [ somewhere ]) shape.below.h found
  in
  go [] shape start

let rec everywhere more shape =
  { i = also shape.i more; parts = List.map (fun (k, part) -> (k, everywhere more part)) shape.parts; below = (if shape.below = nothing then nothing else also shape.below more) }

let add_at shape path more =
  let rec go shape = function
    | [] when is_exact path -> { shape with i = also shape.i more }
    | [] -> everywhere (perhaps more) shape
    | k :: _ when k = somewhere -> { (everywhere (perhaps more) shape) with i = shape.i }
    | k :: rest ->
        let part = go (part_of shape k) rest in
        { shape with parts = List.merge (fun (a, _) (b, _) -> compare a b) [ (k, part) ] (List.remove_assoc k shape.parts) }
  in
  go shape path

let is_holder = function (Empty | Cut | Outer_cut _ | Under_cut _), _ -> false | _ -> true
let is_cut = function (Cut | Outer_cut _ | Under_cut _), _ -> true | _ -> false

(* ---- the variables at one place of a function ---- *)

type kind = Owned | Lent | Static

(* `more`: so many Dup were there that nobody has taken yet. *)
type variable = { shape : shape; about : S.t (* the variables that it names *); kind : kind; more : int }

let about shape = fold_holders (fun _ h found -> List.fold_left (fun found -> function At (v, _), _ -> S.add v found | _ -> found) found h) shape S.empty
let variable ?(more = 0) shape kind = { shape; about = about shape; kind; more }
let with_ own shape = if shape == own.shape then own else { own with shape; about = about shape }
type part = { root : int; path : path; again : int (* as `more` *) }

(* `memory`: for the memory of an object that was taken apart, who else held it: then there is none. *)
type state = { vars : variable M.t; read : part M.t; memory : holders M.t }

let shape_of st v = match M.find_opt v st.vars with Some own -> own.shape | None -> failwith (Printf.sprintf "explain: v%d is not known here" v)
let with_shape st v shape = { st with vars = M.add v (with_ (M.find v st.vars) shape) st.vars }
let place_of st v = match M.find_opt v st.read with Some part -> (part.root, part.path) | None -> (v, [])

(* Those that name one of these variables. *)
let change_all st those f =
  let is_one = match those with [ v ] -> S.mem v | _ -> S.exists (fun v -> List.mem v those) in
  { st with vars = M.mapi (fun v own -> if is_one own.about then with_ own (f v own.shape) else own) st.vars }

(* These variables are now something in others: v is what stands at `path` in t. *)
let rename st moves =
  let one = function
    | (At (v, path), sure) as holder -> (
        match List.assoc_opt v moves with
        | Some (t, front) -> let path = short (front @ path) in (At (t, path), sure && not (one_of_many path))
        | None -> holder)
    | other -> other
  in
  let st = change_all st (List.map fst moves) (fun _ shape -> map_holders (fun _ h -> holders_of (List.map one h)) shape) in
  { st with read = M.map (fun part -> match List.assoc_opt part.root moves with Some (t, front) -> { part with root = t; path = short (front @ part.path) } | None -> part) st.read }

(* This variable holds nothing any more. What was in it is held by those that its description names. *)
let forget st v =
  let gone = shape_of st v in
  let st = { st with vars = M.remove v st.vars } in
  let instead own at = function
    | At (w, path), sure when w = v ->
        List.filter_map
          (function
            | At (w, _), _ when w = v -> None
            | At (w, path), _ when w = own && path = at && is_exact at -> None
            | holder, surely when is_holder (holder, surely) -> Some (holder, surely && sure)
            | _ -> None)
          (holders_at gone path)
    | other -> [ other ]
  in
  change_all st [ v ] (fun own shape -> map_holders (fun at -> change (instead own at)) shape)

(* Has something around this place, or it itself, nothing there on some ways? *)
let rec is_maybe shape = function
  | [] -> shape.i.maybe
  | k :: rest -> shape.i.maybe || ( match List.assoc_opt k shape.parts with Some part -> is_maybe part rest | None -> false)

(* What `t` shares with others, these share with `t`; and not always, if `t` has something there on some ways only. *)
let tie st t =
  let shape = shape_of st t in
  fold_holders
    (fun at h st ->
      List.fold_left
        (fun st holder ->
          match holder with
          | At (v, path), sure when v <> t && M.mem v st.vars -> with_shape st v (add_at (shape_of st v) path [ (At (t, short at), sure && not (one_of_many at || one_of_many path || is_maybe shape at)) ])
          | _ -> st)
        st h)
    shape st

let give st t shape = tie { st with vars = M.add t (variable (limited shape) Owned) st.vars } t

(* One more holder of what stands at this place. *)
let shared st root path t =
  let own = inside (shape_of st root) path in
  let st = { st with vars = M.add t (variable { own with i = also own.i [ (At (root, path), true) ] } Owned) st.vars } in
  tie st t

(* `t` gets what the variable holds, or one more hold of it. *)
let hand_on st v t =
  match M.find_opt v st.vars with
  | Some ({ kind = Static; shape; more; _ } as own) -> give { st with vars = M.add v { own with more = max 0 (more - 1) } st.vars } t shape
  | Some ({ kind; more; _ } as own) when kind = Lent || more > 0 -> shared { st with vars = M.add v { own with more = max 0 (more - 1) } st.vars } v [] t
  | Some own -> rename { st with vars = M.add t own (M.remove v st.vars) } [ (v, (t, [])) ]
  | None -> (
      match M.find_opt v st.read with
      | Some part -> shared { st with read = M.add v { part with again = max 0 (part.again - 1) } st.read } part.root part.path t
      | None -> failwith (Printf.sprintf "explain: v%d is not known here" v))

(* A part of something that goes. If somebody holds it on its own, it is a value of its own from here on. *)
let part_alone st v part =
  let st = { st with read = M.remove v st.read } in
  if part.again = 0 then st
  else
    let st = shared st part.root part.path v in
    { st with vars = M.add v { (M.find v st.vars) with more = part.again - 1 } st.vars }

let parts_alone st root = M.fold (fun v part st -> if part.root = root then part_alone st v part else st) st.read st

let dropped st v =
  match M.find_opt v st.vars with
  | Some own when own.more > 0 -> { st with vars = M.add v { own with more = own.more - 1 } st.vars }
  | Some _ -> forget (parts_alone st v) v
  | None -> (
      match M.find_opt v st.read with
      | Some part when part.again > 0 -> { st with read = M.add v { part with again = part.again - 1 } st.read }
      | _ -> st)

let opened st v parts memory =
  (* What was read of a part that is still there is now a part of that one. *)
  let inner part =
    match part.path with i :: rest when part.root = v && List.mem_assoc i parts -> { part with root = List.assoc i parts; path = rest } | _ -> part
  in
  let moved, rest = M.partition (fun _ part -> inner part != part) st.read in
  let st = parts_alone { st with read = rest } v in
  let st = { st with read = M.union (fun _ part _ -> Some part) (M.map inner moved) st.read } in
  let whole = shape_of st v in
  let others = List.filter is_holder whole.i.h in
  let st = match memory with Some m -> { st with memory = M.add m others st.memory } | None -> st in
  let one st (i, own) =
    let part = inside whole [ i ] in
    let st = { st with vars = M.add own (variable { part with i = also part.i (lift others [ i ]) } Owned) st.vars } in
    tie st own
  in
  let st = List.fold_left one st parts in
  (* What each of them was in there, it is itself. *)
  let moved = function
    | At (w, i :: path), sure when w = v && List.mem_assoc i parts -> [ (At (List.assoc i parts, path), sure) ]
    | At (w, i :: _), _ as one when w = v && i = somewhere -> one :: List.concat_map (fun (_, own) -> [ (At (own, []), false); (At (own, [ somewhere ]), false) ]) parts
    | other -> [ other ]
  in
  let st = change_all st [ v ] (fun _ -> map_holders (fun _ -> change moved)) in
  let itself own at h = List.filter (function At (w, path), _ -> not (w = own && path = at && List.exists (fun (_, part) -> part = own) parts && is_exact at) | _ -> true) h in
  forget (List.fold_left (fun st (_, own) -> with_shape st own (map_holders (itself own) (shape_of st own))) st parts) v

let join_state a b =
  (* What is a part here and a value of its own there. *)
  let alone a b = M.fold (fun v part a -> if M.mem v b.vars && not (M.mem v a.vars) then part_alone a v { part with again = max 1 part.again } else a) a.read a in
  let a = alone a b and b = alone b a in
  {
    vars = M.union (fun _ x y -> if x == y then Some x else Some { (with_ x (join x.shape y.shape)) with more = max x.more y.more }) a.vars b.vars;
    read = M.merge (fun _ x y -> match (x, y) with Some x, Some y when x.root = y.root && x.path = y.path -> Some { x with again = max x.again y.again } | _ -> None) a.read b.read;
    memory = M.union (fun _ x y -> Some (join_h x y)) a.memory b.memory;
  }

let join_ways a b = match (a, b) with None, other | other, None -> other | Some a, Some b -> Some (join_state a b)

(* ---- what is written down ---- *)

(* `Again`: all items of an array are written into another one, whoever holds what. TESSERA_CHECK=copies does not count that. *)
type about = Copies | Again | New

(* When it happens: always; if somebody else holds it; the same, or if this is so of its length; the same, and only if this is so. `Joined`: the array for all items, if there are some to write behind it. `Grows`: items go behind the others. Whoever shares the room
   there may use it, but `Cut` and `Empty` count here. *)
type condition = Whatever | Held | Held_or of string | Held_and of string | Joined | Grows

type site = { about : about; op : string (* as Clif calls it *); pos : Syntax.pos; by : Syntax.pos (* as in a mark *); condition : condition; holders : holders; why : string; mixed : bool (* as in a call *) }

type node = {
  number : int;
  func : func;
  mutable given : shape list; (* one for each parameter *)
  mutable result : shape list option; (* None: as far as is known it never comes back *)
  mutable sites : site list;
  mutable calls : call list;
  mutable looks : int;
  users : (int, node) Hashtbl.t;
}

(* `who`: of each argument, who that is for somebody who hears that it holds something. `mixed`: perhaps another call calls it, and not this one. *)
and call = { at : Syntax.pos; callee : node; arguments : shape list; who : holders list; mixed : bool }

type t = {
  program : Typed.program;
  told : told;
  functions : (string, func) Hashtbl.t;
  modes : (string, bool array) Hashtbl.t;
  kinds : Core.kind Table.t;
  nodes : (string, node list) Hashtbl.t;
  mutable count : int;
  left : int ref; (* so often may functions be looked at *)
  mutable noting : bool; (* only now is written down what happens: once all is known *)
  mutable next : int; (* variables that Core does not have *)
  mutable waiting : node M.t; (* by number: the newest is looked at first, since those that wait for it called it *)
  made_by : (int * string) Table.t; (* a variable, and what made its value, for words: the line *)
  from_array : unit Table.t; (* a variable that was read as an item of an array *)
  is : (int * path) Table.t; (* a variable that Core does not have: which one it was *)
}

(* So many ways of getting its arguments are told apart for each function, fewer in a large program. *)
let most_ways count = if count < 1000 then 12 else 3

type env = {
  node : node;
  top : bool;
  labels : (int * state option ref) list;
  behind : exp list; (* what is done after this *)
  first : bool; (* a constant: only the first time *)
}

(* The words of a result, inside of the function that gives it. *)
let result_word i = -(i + 1)
let fresh t = t.next <- t.next - 1; t.next
let is_library = in_library

(* Where it is for whoever looks at the program. *)
let place_in_program (mark : mark) = if is_library mark.pos then mark.by else mark.pos

(* ---- words ---- *)

let own_name name = match String.index_opt name '.' with Some i when i > 0 -> String.sub name 0 i | _ -> name

let line_of t (pos : Syntax.pos) = if pos.file = t.program.file then Printf.sprintf "line %d" pos.line else Printf.sprintf "%s:%d" pos.file pos.line

(* What stands at `path` in a value of this name. *)
let type_of (own : Core.named) = match own.ty with Lower.Type ty -> ty | _ -> assert false

let part_named t name ty path =
  let rec go text ty path =
    match (path, Types.look ty) with
    | [], _ -> text
    | k :: _, _ when k = somewhere -> "something in " ^ text
    | k :: _, Types.Con ("Array", _) when k = items -> "an item of " ^ text
    | k :: rest, Types.Tuple parts when k >= 0 && k < List.length parts -> go (Printf.sprintf "%s.%d" text k) (List.nth parts k) rest
    | k :: rest, Types.Con (name, arguments) when k >= 0 && Hashtbl.mem t.program.types name -> (
        match Types.shape t.program.types name arguments with
        | Types.Record fields when k < List.length fields -> let field, ty = List.nth fields k in go (text ^ "." ^ field) ty rest
        | _ -> "something in " ^ text)
    | _ -> "something in " ^ text
  in
  go (own_name name) ty path

(* What a variable, or something in it, is called in the program. *)
let rec name_of t v path =
  match (Table.find_opt t.told.names v, Table.find_opt t.told.words v, Table.find_opt t.is v) with
  | _, _, Some (w, front) -> name_of t w (front @ path)
  | Some { name; _ }, _, _ when String.contains name ' ' -> None
  | Some { from_library = true; _ }, _, _ -> (
      (* A name in the library says nothing to whoever wrote the program. But in fold(…, ((a, b), x) ↦ …) the lambda has names for the parts of the state. *)
      match path with
      | part :: rest -> Option.map (fun (own : Core.named) -> part_named t own.name (type_of own) rest) (List.assoc_opt part (Table.find_all t.told.parts v))
      | [] -> None)
  | Some own, _, _ -> Some (part_named t own.name (type_of own) path)
  | None, Some (record, field), _ -> name_of t record (field :: path)
  | None, None, None -> None

(* Where what stands at `path` in this variable is used next, and in which function that is called there. None: nowhere behind this. *)
let next_use st v path behind =
  let is_front a b = List.length a <= List.length b && List.for_all2 ( = ) a (List.filteri (fun i _ -> i < List.length a) b) in
  let rest a b = List.filteri (fun i _ -> i >= List.length a) b in
  let same = Table.create 8 in
  Table.replace same v path;
  M.iter (fun w part -> if part.root = v then if is_front path part.path then Table.replace same w [] else if is_front part.path path then Table.replace same w (rest part.path path)) st.read;
  let read own a i = match Table.find_opt same a with Some [] -> Table.replace same own [] | Some (k :: rest) when k = i || k = somewhere -> Table.replace same own rest | _ -> () in
  let exception Found of Syntax.pos * string in
  let nowhere = nowhere.pos in
  let rec go e =
    let among ?(called = "") pos es = List.iter (function Var v when Table.mem same v -> raise (Found (pos, called)) | Var _ -> () | e -> go e) es in
    match e with
    | Var _ -> among nowhere [ e ]
    | Let (own, Part (Var a, i, _), b) -> read own a i; go b
    | Let (own, Item (Var a, _, Ref), b) -> read own a items; go b
    | Let (_, a, b) | Many (_, a, b) | Block (_, a, b) -> go a; go b
    | If (a, b, c) -> go a; go b; go c
    | Dup (_, e) | Drop (_, e) | Release (_, e) | Sure (_, e) | Gone (_, e) | Return e | Once (_, e, _) -> go e
    | Open (a, _, parts, _, e) -> List.iter (fun (i, own) -> read own a i) parts; go e
    | Tag (Var a, _) | Length (Var a) | Part (Var a, _, _) | Item (Var a, _, _) -> if Table.find_opt same a = Some [] then raise (Found (nowhere, ""))
    | Call (called, es, pos) -> among ~called pos es
    | Apply (f, es, _, pos) -> among pos (f :: es)
    | Runtime (_, es, mark) | Closure (_, es, mark) | Object (_, es, mark) | Array (es, _, mark) | Join (es, mark) | Reuse (_, es, mark) -> among (place_in_program mark) es
    | Int _ | Str _ | Message _ | Plain _ | Fixed _ | Jump _ | Stop _ -> ()
    | e -> among nowhere (Cases.parts e)
  in
  match List.iter go behind with () -> None | exception Found (pos, called) -> Some (pos, called)

let rec told_var t v = match Table.find_opt t.is v with Some (w, _) -> told_var t w | None -> ( match Table.find_opt t.told.words v with Some (w, _) -> told_var t w | None -> v)

(* That it is in this variable too, in words. *)
let in_words t (env : env) st (pos : Syntax.pos) v path =
  match Table.find_opt t.made_by v with
  | Some (line, what) when line > 0 -> Printf.sprintf "the %s in line %d still holds it" what line
  | _ -> (
      let name = Option.value (name_of t v path) ~default:"something else" in
      match next_use st v path env.behind with
      (* A loop of the library, as fold: it calls itself for the next item. *)
      | Some (next, called) when is_library next && called = env.node.func.name -> name ^ " is used again in the next round of the loop"
      | Some (next, _) ->
          let later =
            if not (is_library next) then Some next
            else
              let reads = List.sort_uniq compare (Table.find_all t.told.read_at (told_var t v)) in
              (* `pos` is where update(xs, …) begins. What it is given, as in update(xs, length(xs) - 1, …), was read before the copy. *)
              let pos = Option.value (Hashtbl.find_opt t.told.ends pos) ~default:pos in
              List.nth_opt (List.filter (fun (read : Syntax.pos) -> (not (is_library read)) && read.file = pos.file && (read.line, read.col) > (pos.line, pos.col)) reads) 0
          in
          (match later with Some at -> Printf.sprintf "%s is used again in %s" name (line_of t at) | None -> name ^ " is still needed behind it")
      | None -> name ^ " still holds it")

(* The holders at a place, as whoever reads the answer has to hear of them. *)
let written t env st pos h =
  let params = env.node.func.params in
  let only_lent v path = match M.find_opt v st.vars with Some { kind = Lent; _ } -> next_use st v path env.behind = None | _ -> false in
  change
    (function
      | At (v, path), sure -> (
          match List.find_index (fun (p, _) -> p = v) params with
          (* If this function needs it once more, that is what has to change, and not something in the one that calls it. *)
          | Some i when (not env.top) && (only_lent v path || name_of t v [] = None) -> [ (Keeps i, sure) ]
          | Some _ when only_lent v path ->
              [ (Said (Printf.sprintf "whoever calls it keeps %s" (Option.value (name_of t v []) ~default:"it")), sure) ]
          | _ -> [ (Said (in_words t env st pos v path), sure) ])
      | other -> [ other ])
    h

let note t env st about op condition ?(why = "") (mark : mark) h =
  if t.noting then
  let h = match condition with Grows -> h | _ -> List.filter is_holder h in
  (* Also where nobody holds anything: on another way to the same place somebody may. *)
  let site = { about; op; pos = mark.pos; by = mark.by; condition; holders = (if env.first then [] else written t env st (if is_library mark.by then mark.pos else mark.by) h); why = (if env.first then "first" else why); mixed = false } in
  env.node.sites <- site :: env.node.sites

(* ---- calls ---- *)

(* Whoever was looked at so often is described with less detail, so that it comes to an end. *)
let settled t node shape =
  let slow = if t.count < 1000 then 3 else 1 in
  at_most (if node.looks < 3 * slow then deep else if node.looks < 6 * slow then 2 else 1) shape

let wait t node = t.waiting <- M.add node.number node t.waiting

(* The function, for arguments like these. *)
let node_for t name given =
  let nodes = Option.value (Hashtbl.find_opt t.nodes name) ~default:[] in
  match List.find_opt (fun node -> node.given = given) nodes with
  | Some node -> node
  | None when List.length nodes >= most_ways t.count ->
      (* The last one stands for all others. *)
      let node = List.hd nodes in
      let all = List.map2 (fun a b -> settled t node (together a b)) node.given given in
      if all <> node.given then (node.given <- all; wait t node);
      node
  | None ->
      let node = { number = t.count; func = Hashtbl.find t.functions name; given; result = None; sites = []; calls = []; looks = 0; users = Hashtbl.create 4 } in
      t.count <- t.count + 1;
      Hashtbl.replace t.nodes name (node :: nodes);
      wait t node;
      node

type argument = Number | Taken of int | Borrowed of int * path

let is_ref t = function Var v -> ( match Table.find_opt t.kinds v with Some kind -> is_object kind | None -> false) | _ -> false

(* What each operand becomes for whoever takes it over, or only looks at it. *)
let arguments t st es modes =
  let one (st, found) e takes =
    match e with
    | Var v when is_ref t e ->
        if takes then (
          let own = fresh t in
          let root, path = place_of st v in
          Table.replace t.is own (root, path);
          (match Table.find_opt t.made_by v with Some made when path = [] -> Table.replace t.made_by own made | _ -> ());
          (hand_on st v own, Taken own :: found))
        else let root, path = place_of st v in (st, Borrowed (root, path) :: found)
    | _ -> (st, Number :: found)
  in
  let st, found = List.fold_left2 one (st, []) es modes in
  (st, List.rev found)

let argument_shape st = function Number -> leaf | Taken own -> shape_of st own | Borrowed (root, path) -> inside (shape_of st root) path

let without_taken st arguments = List.fold_left (fun st argument -> match argument with Taken own -> forget st own | _ -> st) st arguments

(* A call of a function that is known, in one of the ways in which it can be called here. *)
let call ?(mixed = false) t env st targets name arguments pos =
  let func : func = Hashtbl.find t.functions name in
  let params = List.map fst func.params in
  let shapes = List.map (argument_shape st) arguments in
  let index own = List.find_index (function Taken other -> other = own | _ -> false) arguments in
  let seen_from_inside i shape =
    let one at = function
      | At (v, path), sure when index v <> None -> (At (List.nth params (Option.get (index v)), path), sure)
      | (Cut | Outer_cut _ | Under_cut _), sure -> ((if is_exact at then Outer_cut (i, at) else Under_cut (i, List.filter (( <> ) somewhere) at)), sure)
      | Empty, sure -> (Empty, sure)
      | _, sure -> ((if is_exact at then Outer (i, at) else Under (i, List.filter (( <> ) somewhere) at)), sure && is_exact at)
    in
    map_holders (fun at h -> holders_of (List.map (one at) h)) (limited shape)
  in
  let node = node_for t name (List.mapi seen_from_inside shapes) in
  Hashtbl.replace node.users env.node.number env.node;
  if t.noting then (
  (* The other arguments are no news in there: it is told of them by their names. *)
  let outside = List.filter (function At (v, _), _ -> index v = None | _ -> true) in
  let who =
    List.map
      (function
        | Number -> []
        | Taken own -> written t env st pos [ (At (own, []), true) ]
        | Borrowed (root, path) -> written t env st pos [ (At (root, path), true) ])
      arguments
  in
  env.node.calls <- { at = pos; callee = node; arguments = List.map (map_holders (fun _ h -> written t env st pos (outside h))) shapes; who; mixed } :: env.node.calls);
  match node.result with
  | None -> None
  | Some results ->
      let from_inside = function
        | (Outer (i, path) | Under (i, path)) as holder, sure ->
            let shape = List.nth shapes i in
            let path = match holder with Under _ -> path @ [ somewhere ] | _ -> path in
            List.filter_map
              (function At (v, _), _ when index v <> None -> None | (_, surely) as one when is_holder one -> Some (fst one, surely && sure) | _ -> None)
              (holders_at shape path)
        | (Outer_cut (i, path) | Under_cut (i, path)) as holder, _ ->
            let path = match holder with Under_cut _ -> path @ [ somewhere ] | _ -> path in
            perhaps (List.filter is_cut (inside (List.nth shapes i) path).i.h)
        | At (v, path), sure when v < 0 -> [ (At (fst (List.nth targets (-v - 1)), path), sure) ]
        | At (v, path), sure -> (
            match Option.map (List.nth arguments) (List.find_index (( = ) v) params) with
            | Some (Borrowed (root, front)) -> [ (At (root, short (front @ path)), sure) ]
            | _ -> [ (Unclear "who holds it is not known here", false) ])
        | other -> [ other ]
      in
      let place st (target, is_ref) result = if is_ref then { st with vars = M.add target (variable (map_holders (fun _ -> change from_inside) result) Owned) st.vars } else st in
      let st = if List.length targets = List.length results then List.fold_left2 place st targets results else st in
      let st = List.fold_left (fun st (target, is_ref) -> if is_ref && M.mem target st.vars then tie st target else st) st targets in
      Some (without_taken st arguments)

(* What a function gives that nobody can look into: anything that it got, or something else. *)
let unknown_call st targets arguments holder code =
  let every shape =
    fold_holders (fun at h found -> add_h found (perhaps (List.filter is_holder (if List.mem somewhere at then h else add_h h (lift h [ somewhere ]))))) shape [] in
  let taken = List.filter_map (function Taken own -> Some own | _ -> None) arguments in
  let outside = List.filter (function At (v, _), _ -> not (List.mem v taken) | _ -> true) in
  let h = List.fold_left (fun h argument -> add_h h (outside (every (argument_shape st argument)))) [ (holder, false); (Cut, false); (Empty, false) ] arguments in
  (* Where exactly it stands in one of these nobody can tell. *)
  let roughly = function
    | At (v, _ :: _) -> At (v, [ somewhere ])
    | Outer (i, _ :: _) | Under (i, _) -> Under (i, [])
    | Outer_cut (i, _ :: _) | Under_cut (i, _) -> Under_cut (i, [])
    | other -> other
  in
  let info = { h = holders_of (List.map (fun (holder, sure) -> (roughly holder, sure)) h); code = [ code ]; text = false; maybe = false } in
  let st = List.fold_left (fun st (target, is_ref) -> if is_ref then give st target { i = info; parts = []; below = info } else st) st targets in
  without_taken st arguments

(* ---- one function ---- *)

let into_another = "its items are written into another array"
let when_full = "there is no room behind its last item"

(* This way always ends the program. What the message needs does not count. *)
let rec stops = function
  | Stop _ | StopNumbers _ | Runtime ("stop", _, _) -> true
  | Let (_, a, b) | Many (_, a, b) -> stops a || stops b
  | If (_, a, b) -> stops a && stops b
  | Dup (_, e) | Drop (_, e) | Open (_, _, _, _, e) | Release (_, e) | Sure (_, e) | Gone (_, e) | Return e -> stops e
  | _ -> false

(* Is this value an item of an array, as it stands there, a part of one, or a new object with one in it? As in keys, entries, enumerate. *)
let rec is_item t = function
  | Item _ -> true
  | Var v -> Table.mem t.from_array v
  | Part (x, _, _) -> is_item t x
  | Object (_, es, _) -> List.exists (is_item t) es
  | Let (_, _, e) | Many (_, _, e) | Dup (_, e) | Drop (_, e) | Release (_, e) | Sure (_, e) | Gone (_, e) | Open (_, _, _, _, e) -> is_item t e
  | If (_, a, b) -> if stops a then is_item t b else is_item t a && (stops b || is_item t b)
  | _ -> false

let rec eval t env st targets e =
  let target = match targets with [ (own, true) ] -> Some own | _ -> None in
  let gives st shape = Some (match target with Some own -> give st own shape | None -> st) in
  let made what (mark : mark) = Option.iter (fun own -> let pos = place_in_program mark in Table.replace t.made_by own ((if is_library pos then 0 else pos.line), what)) target in
  (* An object of these values: `key` says which word of it each of them is. *)
  let put_together st info taken key =
    match target with
    | None -> Some (without_taken st taken)
    | Some own ->
        let parts = List.concat (List.mapi (fun i -> function Taken v -> [ (key i, v) ] | _ -> []) taken) in
        let add found (k, v) =
          let shape = shape_of st v in
          match List.assoc_opt k found with Some old -> (k, join old shape) :: List.remove_assoc k found | None -> (k, shape) :: found
        in
        let shape = { i = info; parts = List.sort compare (List.fold_left add [] parts); below = nothing } in
        let vars = List.fold_left (fun vars (_, v) -> M.remove v vars) st.vars parts in
        let st = { st with vars = M.add own (variable (limited shape) Owned) vars } in
        Some (rename st (List.map (fun (k, v) -> (v, (own, [ k ]))) parts))
  in
  let object_of es (mark : mark) =
    made (if mark.what = "tuple" then "tuple" else if mark.what = "" then "value" else mark.what) mark;
    let st, taken = arguments t st es (List.map (fun _ -> true) es) in
    put_together st nothing taken Fun.id
  in
  let after v a = if is_item t a then Table.replace t.from_array v () in
  match e with
  | Var _ when is_ref t e -> ( match (e, target) with Var v, Some own -> Some (hand_on st v own) | _ -> Some st)
  | Str _ | Message _ -> Option.map (as_static target) (gives st a_text)
  | Plain _ -> Option.map (as_static target) (gives st (of_holders [ (Program, true) ]))
  | Closure (f, [], _) -> Option.map (as_static target) (gives st (fixed (Function f)))
  | Fixed x -> Option.map (as_static target) (gives st (fixed x))
  | Var _ | Int _ -> gives st leaf
  | Let (v, (Part (Var x, i, _) as part), b) when is_ref t (Var v) -> after v part; eval t env (reads st v x i) targets b
  | Let (v, Item (Var x, _, _), b) when is_ref t (Var v) -> Table.replace t.from_array v (); eval t env (reads st v x items) targets b
  | Let (v, Var x, b) when is_ref t (Var x) ->
      let root, path = place_of st x in
      after v (Var x);
      eval t env { st with read = M.add v { root; path; again = 0 } st.read } targets b
  | Let (v, a, b) -> Option.bind (eval t { env with behind = b :: env.behind } st [ (v, is_ref t (Var v)) ] a) (fun st -> after v a; eval t env st targets b)
  | Many (vs, a, b) -> Option.bind (eval t { env with behind = b :: env.behind } st (List.map (fun v -> (v, is_ref t (Var v))) vs) a) (fun st -> eval t env st targets b)
  | Words es ->
      let one st (own, is_target) e = if is_target then if is_ref t e then match e with Var v -> hand_on st v own | _ -> st else give st own leaf else st in
      Some (List.fold_left2 one st targets es)
  | If (a, b, c) -> Option.bind (eval t { env with behind = b :: c :: env.behind } st [] a) (fun st -> (let way e = if stops e then None else eval t env st targets e in
      join_ways (way b) (way c)))
  | Block (l, a, b) ->
      let jumped = ref None in
      let first = if stops a then None else eval t { env with labels = (l, jumped) :: env.labels; behind = b :: env.behind } st targets a in
      join_ways first (Option.bind !jumped (fun st -> if stops b then None else eval t env st targets b))
  | Jump l ->
      let jumped = List.assoc l env.labels in
      jumped := join_ways !jumped (Some st);
      None
  | Return a -> returns t env st a
  | Once (_, a, _) -> returns t { env with first = true } st a
  | Dup (v, e) ->
      let st =
        match M.find_opt v st.vars with
        | Some own -> { st with vars = M.add v { own with more = own.more + 1 } st.vars }
        | None -> ( match M.find_opt v st.read with Some part -> { st with read = M.add v { part with again = part.again + 1 } st.read } | None -> st)
      in
      eval t env st targets e
  | Drop (v, e) -> eval t env (dropped st v) targets e
  | Open (v, layout, parts, memory, e) ->
      if Table.mem t.from_array v then List.iter (fun (_, own) -> Table.replace t.from_array own ()) parts;
      let parts = List.filter (fun (i, _) -> Core.is_ref layout i) parts in
      List.iter (fun (i, own) -> if not (Table.mem t.told.names own || Table.mem t.told.words own) then Table.replace t.is own (v, [ i ])) parts;
      eval t env (opened st v parts memory) targets e
  | Release (_, e) | Sure (_, e) | Gone (_, e) -> eval t env st targets e
  | Call (f, es, pos) ->
      let st, given = arguments t st es (Array.to_list (Hashtbl.find t.modes f)) in
      call t env st targets f given pos
  | Apply (f, es, _, pos) ->
      let es = f :: es in
      let st, given = arguments t st es (List.map (fun _ -> true) es) in
      let mixed, codes = List.partition (( = ) Mixed) (argument_shape st (List.hd given)).i.code in
      let mixed = mixed <> [] in
      let one = function
        (* The codes of several values can be mixed up; one with other arguments is not meant. *)
        | Function name when List.compare_lengths (Hashtbl.find t.functions name).params given <> 0 -> None
        | Function name -> call ~mixed t env st targets name given pos
        | (Handed_in _ | Any | Mixed) as code ->
            let holder = match code with Handed_in (i, path) -> Handed (i, path) | _ -> Unclear "a function that is found only when it runs" in
            List.iter (fun about -> env.node.sites <- { about; op = "call"; pos; by = pos; condition = Held; holders = [ (holder, false) ]; why = "called"; mixed } :: env.node.sites) [ Copies; Again; New ];
            Some (unknown_call st targets given holder code)
      in
      (* None: it is not known yet which one. *)
      List.fold_left (fun found code -> join_ways found (one code)) None codes
  | Closure (f, es, mark) ->
      made "function" mark;
      let named = List.sort_uniq compare (List.filter_map (function Var v -> name_of t v [] | _ -> None) es) in
      note t env st New "function" Whatever ~why:(if named = [] then "a function that holds a value" else "a function that holds " ^ String.concat ", " named) mark [];
      let st, taken = arguments t st es (List.map (fun _ -> true) es) in
      put_together st { nothing with code = [ Function f ] } taken (fun i -> i + 1)
  | Object (_, es, mark) -> note t env st New "object" Whatever mark []; object_of es mark
  | Reuse (m, es, mark) -> note t env st New "object" Held mark (Option.value (M.find_opt m st.memory) ~default:[]); object_of es mark
  | Array ([], _, mark) -> note t env st New "array" Whatever mark []; gives st (of_holders [ (Empty, true) ])
  | Array (es, _, mark) ->
      made "array" mark;
      note t env st New "array" Whatever mark [];
      let st, taken = arguments t st es (List.map (fun _ -> true) es) in
      put_together st nothing taken (fun _ -> items)
  | Join (_, mark) -> note t env st New "text" Whatever ~why:"a text" mark []; gives st a_text
  | Runtime (name, es, mark) -> runtime t env st targets name es mark
  | Stop _ | StopNumbers _ -> None
  | Op _ | Checked _ | Finite _ | Tag _ | Length _ | Part _ | Item _ | Byte _ | Case _ -> gives st leaf

and as_static target st = match target with Some own -> { st with vars = M.add own { (M.find own st.vars) with kind = Static } st.vars } | None -> st

and reads st v x i =
  let root, path = place_of st x in
  { st with read = M.add v { root; path = short (path @ [ i ]); again = 0 } st.read }

and returns t env st e =
  let targets = List.mapi (fun i kind -> (result_word i, is_object kind)) env.node.func.results in
  let st = eval t env st targets e in
  Option.iter
    (fun st ->
      let result = List.map (fun (own, is_ref) -> if is_ref then match M.find_opt own st.vars with Some own -> own.shape | None -> leaf else leaf) targets in
      let held shape = { (everywhere [ (Program, true) ] shape) with below = { shape.below with h = add_h shape.below.h [ (Program, false) ] } } in
      let result = if env.first then List.map2 (fun (_, is_ref) shape -> if is_ref then held shape else shape) targets result else result in
      let result = match env.node.result with Some old -> List.map2 (fun a b -> settled t env.node (join a b)) old result | None -> result in
      if env.node.result <> Some result then (
        env.node.result <- Some result;
        Hashtbl.iter (fun _ node -> wait t node) env.node.users))
    st;
  None

(* The arrays of the runtime: backend/runtime/src/lib.rs says when they copy. *)
and runtime t env st targets name es mark =
  let target = match targets with [ (own, true) ] -> Some own | _ -> None in
  let modes, kind = Core.runtime name in
  let modes = List.mapi (fun i _ -> match List.nth_opt modes i with Some takes -> takes | None -> false) es in
  let st, given = arguments t st es modes in
  let makes ?why condition h = note t env st New name condition ?why mark h and copies condition h = note t env st Copies name condition mark h in
  let finish st shape = Some (without_taken (match target with Some own -> give st own shape | None -> st) given) in
  let has_none = match es with Int n :: _ when n > 0L -> [] | _ -> [ (Empty, false) ] in
  let item_of i = match List.nth_opt given i with Some (Taken own) -> Some (shape_of st own) | _ -> None in
  (* The array in argument 0 goes into the target, there. *)
  let into st front = match (given, target) with Taken own :: _, Some target -> rename { st with vars = M.remove own st.vars } [ (own, (target, front)) ] | _ -> st in
  (* The same, but the target may as well have items of its own by now, or share no more than the room. *)
  let perhaps_into st =
    let st = into st [] in
    match target with
    | Some target -> change_all st [ target ] (fun _ -> map_holders (fun _ -> List.map (fun (one, sure) -> (one, sure && one <> At (target, [])))))
    | None -> st
  in
  let array () = match given with Taken own :: _ -> shape_of st own | _ -> leaf in
  (* An item that is taken over, into the items. *)
  let item_into st i front =
    match (List.nth_opt given i, target) with Some (Taken own), Some target -> rename { st with vars = M.remove own st.vars } [ (own, (target, front @ [ items ])) ] | _ -> st
  in
  let renamed st own shape front =
    (* The description itself moves too. *)
    let inner = { vars = M.singleton own (variable shape Owned); read = M.empty; memory = M.empty } in
    match target with Some target -> shape_of (rename inner (List.concat (List.mapi (fun i -> function Taken v -> [ (v, (target, if i = 0 then front else front @ [ items ])) ] | _ -> []) given))) own | None -> st
  in
  let with_items shape item copied = 
    let old = if copied <> [] && has_part shape items then let own = part_of shape items in [ { own with i = also own.i (perhaps (lift copied [ items ])) } ] else if has_part shape items then [ part_of shape items ] else [] in
    match old @ Option.to_list item with [] -> [] | first :: rest -> [ (items, List.fold_left join first rest) ]
  in
  match (name, given) with
  | ("Array_put" | "Array_exchange"), Taken own :: _ ->
      let shape = array () in
      let others = List.filter is_holder shape.i.h in
      copies Held others;
      (* A copy needs new memory too: that is not said again. *)
      let is_pair = name = "Array_exchange" in
      if is_pair then makes ~why:"the item with the array" Whatever [];
      let front = if is_pair then [ 1 ] else [] in
      let new_ = { i = { shape.i with h = List.filter is_cut shape.i.h }; parts = with_items shape (item_of 2) others; below = nothing } in
      let new_ = renamed leaf own new_ front in
      let out = renamed leaf own (match with_items shape None others with [ (_, item) ] -> item | _ -> leaf) front in
      let st = into (item_into st 2 front) front in
      let st = { st with vars = List.fold_left (fun vars -> function Taken v -> M.remove v vars | _ -> vars) st.vars given } in
      (* If somebody else held the array, that is another one now. *)
      let gone = match target with
        | Some target when others <> [] -> change_all st [ target ] (fun _ -> map_holders (fun _ h -> List.filter (fun (one, _) -> one <> At (target, front)) h))
        | _ -> st
      in
      Some
        (match target with
        | None -> gone
        | Some own -> give gone own (if is_pair then { leaf with parts = (if has_part shape items then [ (0, out) ] else []) @ [ (1, new_) ] } else new_))
  | ("Array_sortInPlace" | "Array_sortByKeys"), Taken own :: _ ->
      let shape = array () in
      let others = List.filter is_holder shape.i.h in
      copies (Held_and "it is not empty") others;
      note t env st Again name Whatever ~why:"all its items are put in order" mark [];
      (match (name, List.rev es) with
      | "Array_sortInPlace", Int 0L :: _ -> () (* whole numbers *)
      | "Array_sortInPlace", Int 1L :: _ -> makes (Held_or "it has more than 512 items and one of them is -0.0") []
      | "Array_sortInPlace", _ -> makes (Held_or "it has more than 512 items") []
      | _ -> makes (Held_or "it is not empty") []);
      let new_ = { i = { shape.i with h = List.filter is_cut shape.i.h }; parts = with_items shape None others; below = nothing } in
      let new_ = renamed leaf own new_ [] in
      let st = into st [] in
      let st = { st with vars = List.fold_left (fun vars -> function Taken v -> M.remove v vars | _ -> vars) st.vars given } in
      let gone = match target with
        | Some target when others <> [] -> change_all st [ target ] (fun _ -> map_holders (fun _ h -> List.filter (fun (one, _) -> one <> At (target, [])) h))
        | _ -> st
      in
      Some (match target with None -> gone | Some own -> give gone own new_)
  | ("Array_push" | "Array_append"), Taken own :: _ ->
      let shape = array () in
      let others = List.filter is_holder shape.i.h in
      let is_append = name = "Array_append" in
      copies Grows shape.i.h;
      makes (if is_append then Joined else Held_or when_full) others;
      let item, st =
        match (is_append, given) with
        | false, _ ->
            (* As in reverse and filter. In the program itself the push says so. *)
            if is_library mark.pos && is_item t (List.nth es 1) then note t env st Again name Whatever ~why:into_another mark [];
            (item_of 1, st)
        | true, [ _; Borrowed (root, path) ] ->
            (* `[x, ..all]`: all of `all`, each time. *)
            let why =
              if is_library mark.pos then into_another
              else match name_of t root path with Some name -> Printf.sprintf "all items of %s are written behind the others" name | None -> "all items of what stands behind the .. are written behind the others"
            in
            note t env st Again name Whatever ~why mark [];
            let more = inside (shape_of st root) path in
            if has_part more items then
              let one = part_of more items in
              (Some { one with i = also one.i [ (At (root, short (path @ [ items ])), true) ] }, st)
            else (None, st)
        | _ -> (None, st)
      in
      let new_ = { i = { shape.i with h = perhaps (List.filter (fun (one, _) -> one <> Empty) shape.i.h) }; parts = with_items shape item others; below = nothing } in
      let new_ = renamed leaf own new_ [] in
      let st = perhaps_into (item_into st (if is_append then 9 else 1) []) in
      let st = { st with vars = List.fold_left (fun vars -> function Taken v -> M.remove v vars | _ -> vars) st.vars given } in
      Some (match target with None -> st | Some own -> give st own new_)
  | "Array_slice", Taken own :: _ ->
      let shape = array () in
      let others = List.filter is_holder shape.i.h in
      let few = "it is less than a quarter of an array with room for more than 16" in
      copies (Held_or few) [];
      makes (Held_or few) others;
      let cut = match es with _ :: Int 0L :: _ -> [] | _ -> [ (Cut, false) ] in
      let new_ = { i = { shape.i with h = add_h (perhaps shape.i.h) cut }; parts = with_items shape None others; below = nothing } in
      let new_ = renamed leaf own new_ [] in
      let st = perhaps_into st in
      Some (match target with None -> st | Some own -> give st own new_)
  | "Array_repeat", _ ->
      makes Whatever [];
      let st, item =
        match (given, target) with
        | [ _; Taken own; _ ], Some target ->
            let st = rename { st with vars = M.add target (M.find own st.vars) (M.remove own st.vars) } [ (own, (target, [ items ])) ] in
            let item = [ (items, shape_of st target) ] in
            ({ st with vars = M.remove target st.vars }, List.map (fun (k, one) -> (k, { one with i = also one.i [ (At (target, [ items ]), false) ] })) item)
        | [ _; Taken own; _ ], None -> (forget st own, [])
        | _ -> (st, [])
      in
      Some (match target with Some own -> give st own { i = { nothing with h = has_none }; parts = item; below = nothing } | None -> st)
  | "task_all", _ ->
      (* It calls the function many times, with others in between. What that one does stands with it. *)
      let holder = Unclear "what several calls have made" in
      makes Whatever [];
      List.iter (fun about -> note t env st about name Held ~why:"called" mark [ (holder, false) ]) [ Copies; Again ];
      Some (unknown_call st targets given holder Any)
  | ("Array_withRoom" | "F64_sumsOfLines"), _ -> makes Whatever []; finish st (of_holders has_none)
  | ("fs_entries" | "cli_args" | "env_values" | "process_heldBack" | "http_ask"), _ -> makes Whatever []; finish st { (of_holders [ (Empty, false) ]) with parts = [ (items, a_text) ] }
  | ( ("Array_join" | "String_byteSlice" | "String_from" | "Rune_text" | "I64_text" | "F64_text" | "F64_formatFixed" | "readInput" | "String_upper" | "String_lower" | "fs_loaded" | "fs_open" | "fs_line"
    | "process_open" | "process_errors" | "hash_add" | "hash_finish" | "io_reason"), _ ) ->
      makes ~why:"a text" Whatever []; finish st a_text
  (* A new one that gives an array must not pass for a text, which nobody can copy. *)
  | _ when kind = Ref -> failwith (Printf.sprintf "explain: what does %s give?" name)
  | _ -> finish st leaf

exception Too_large

let look t node ~top =
  decr t.left;
  if !(t.left) < 0 then raise Too_large;
  node.sites <- [];
  if not t.noting then node.looks <- node.looks + 1;
  node.calls <- [];
  let modes = Hashtbl.find t.modes node.func.name in
  let add (st, i) ((v, kind), shape) =
    ((if is_object kind then { st with vars = M.add v (variable shape (if modes.(i) then Owned else Lent)) st.vars } else st), i + 1)
  in
  let st, _ = List.fold_left add ({ vars = M.empty; read = M.empty; memory = M.empty }, 0) (List.combine node.func.params node.given) in
  ignore (returns t { node; top; labels = []; behind = []; first = false } st node.func.body)

(* ---- the answer ---- *)

type known = Always | Caller | Handed_function | Length_of | Unknown | No_items (* only as long as the array has no items: new memory, but nothing is copied *)

(* `place`: where it happens, if that is in another function: its name and the place. *)
type row = { what : about; line : Syntax.pos; place : (string * Syntax.pos) option; handed : string (* the function handed in that is called there *); known : known; reasons : string list }

(* The function or the constant of the program that a place is in. *)
let around (program : Typed.program) =
  let all = Hashtbl.fold (fun id (f : Typed.func) all -> if is_library f.at || Types.is_smaller id then all else (f.at, id) :: all) program.functions [] in
  let all = Hashtbl.fold (fun id (value : Typed.expr) all -> if is_library value.pos then all else (value.pos, id) :: all) program.constants all in
  let all = Array.of_list (List.sort compare all) in
  fun (pos : Syntax.pos) ->
    (* The last one that does not begin behind it. *)
    let rec find low high =
      if low = high then low else let half = (low + high) / 2 in if compare (fst all.(half)) pos <= 0 then find (half + 1) high else find low half
    in
    match find 0 (Array.length all) with 0 -> None | n -> let (at : Syntax.pos), id = all.(n - 1) in if at.file = pos.file then Some id else None

(* What a place in a function that was called says to the one who asked. `arguments` and `who`: those of the call, in its words. *)
let resolved arguments who h =
  change
    (function
      | (Outer (i, path) | Under (i, path)) as holder, sure ->
          let path = match holder with Under _ -> path @ [ somewhere ] | _ -> path in
          List.map (fun (holder, surely) -> (holder, sure && surely)) (List.filter is_holder (holders_at (List.nth arguments i) path))
      | (Outer_cut (i, path) | Under_cut (i, path)) as holder, _ ->
          let path = match holder with Under_cut _ -> path @ [ somewhere ] | _ -> path in
          perhaps (List.filter is_cut (inside (List.nth arguments i) path).i.h)
      | Keeps i, sure -> List.map (fun (holder, surely) -> (holder, sure && surely)) (List.nth who i)
      | other -> [ other ])
    h

let verdict t (top : func) site h =
  let name i path = Option.value (name_of t (fst (List.nth top.params i)) path) ~default:(Printf.sprintf "argument %d" (i + 1)) in
  let others = List.filter is_holder h in
  let callers =
    let rec fronts done_ = function [] -> [ List.rev done_ ] | k :: rest -> List.rev done_ :: fronts (k :: done_) rest in
    let paths = List.concat_map (function Outer (i, path), _ -> List.map (fun path -> (i, path)) (fronts [] path) | Under (i, path), _ -> [ (i, path); (i, path @ [ somewhere ]) ] | _ -> []) others in
    List.fold_left (fun found (i, path) -> let name = name i path in if List.mem name found then found else found @ [ name ]) [] paths
  in
  let said = List.filter_map (function Said text, sure -> Some (text, sure) | Program, sure -> Some ("it stands in the program", sure) | Unclear text, _ -> Some (text, false) | Keeps _, _ | At _, _ -> Some ("something else holds it", false) | _ -> None) others in
  let handed = List.sort_uniq compare (List.filter_map (function Handed (i, path), _ -> Some (name i path) | _ -> None) others) in
  let surely = List.filter_map (fun (text, sure) -> if sure then Some text else None) said in
  let either names = match List.rev names with last :: (_ :: _ as rest) -> String.concat ", " (List.rev rest) ^ " or " ^ last | _ -> String.concat "" names in
  let only known reason = Some (known, [ reason ]) in
  if site.why = "first" then only Caller "only the first time that somebody needs this constant"
  else if site.why = "called" then if handed <> [] then only Handed_function "each time it is called" else Some (Unknown, List.map fst said)
  else
    (* Not surely one of these holders. `also`: what else has to be so, or would do. *)
    let by_holders also =
      if said <> [] then Some (Unknown, List.map (fun (text, _) -> "perhaps " ^ text ^ also) said)
      else if handed <> [] then only Handed_function (Printf.sprintf "only if somebody else holds what %s gives%s" (either handed) also)
      else if callers <> [] then only Caller (Printf.sprintf "only if somebody else holds %s%s" (either callers) also)
      else None
    in
    match site.condition with
    | Whatever -> Some (Always, if site.why = "" then [] else [ site.why ])
    | Held -> if surely <> [] then Some (Always, surely) else by_holders ""
    | Held_or length -> if surely <> [] then Some (Always, surely) else if others = [] then only Length_of ("only if " ^ length) else by_holders (", or if " ^ length)
    | Joined ->
        if surely <> [] then Some (Length_of, List.map (fun text -> text ^ ", and only if there is something to write behind it") surely)
        else if others = [] then only Length_of ("only if " ^ when_full)
        else by_holders (", or if " ^ when_full)
    | Held_and length -> if surely <> [] then Some (Length_of, List.map (fun text -> text ^ ", and only if " ^ length) surely) else by_holders (", and only if " ^ length)
    | Grows ->
        if surely <> [] then Some (Length_of, List.map (fun text -> text ^ ", and only if " ^ when_full) surely)
        else if others <> [] then by_holders (", and only if " ^ when_full)
        else if List.exists is_cut h then only Length_of ("only if something in front of it was left out and " ^ when_full)
        else if List.mem_assoc Empty h then Some (No_items, [])
        else None

(* One place in the machine code, reached in one way. For the judge (test/explained.ml), which compares it with what is counted there. *)
type found = { inside : string; site : site; row_line : Syntax.pos; said : known option }

(* `calls`: the functions that it calls by itself, also through the library: where, what they get, as for `resolved`, and whether it is
   perhaps not this one that calls them there. *)
type answer = { t : t; id : string; types : Types.ty list; func : func; rows : row list; all : found list; calls : (Syntax.pos * node * (shape list * holders list) * bool) list }

let strength = function Always -> 0 | Unknown -> 1 | Handed_function -> 2 | Length_of -> 3 | Caller -> 4 | No_items -> 5

(* Functions that are called through a value which several calls have in common (Mixed). They may belong to the line of another call, so nothing is certain there.
   To ask for the function in which it happens helps: that one says who calls it. *)
let too_many_ways place = "called in too many ways to tell apart" ^ match place with Some (id, _) -> ": ask for " ^ Scope.title id | None -> ""

(* All that happens in this function and in those that it calls, each place once. `asker`: who asks, with what `top` gets from there, if it is not `top` itself. *)
let rows ?asker t (top : node) id =
  let heard = match asker with Some (_, (arguments, who)) -> resolved arguments who | None -> Fun.id in
  let asker = match asker with Some (func, _) -> func | None -> top.func in
  let around = t.told.around in
  let found = Hashtbl.create 64 in
  let default = (Hashtbl.find t.program.functions id).at in
  let within pos = (not (is_library pos)) && around pos = Some id in
  (* Whose line it is: what stands in this function itself is in its own line, whoever calls it. *)
  let is_mixed before pos by ~here = here || (before && not (within pos || within by)) in
  let move (line, place) pos by =
    let pos = if is_library pos then by else pos in
    if within pos then (pos, None)
    else
      let line = if within by then by else line in
      if is_library pos then (line, place) else (line, Option.map (fun other -> (other, pos)) (around pos))
  in
  let all = ref [] in
  let add where mixed (node : node) (site : site) h =
    let line, place = move where site.pos site.by in
    let said =
      match verdict t asker site h with
      | Some (known, _) when known <> No_items && is_mixed mixed site.pos site.by ~here:site.mixed ->
          Some (Unknown, [ too_many_ways place ])
      | said -> said
    in
    all := { inside = Core.original node.func.name; site; row_line = line; said = Option.map fst said } :: !all;
    match said with
    | None -> ()
    | Some (known, reasons) ->
        let handed = match (site.why, h) with "called", (Handed (i, path), _) :: _ -> Option.value (name_of t (fst (List.nth asker.params i)) path) ~default:"" | _ -> "" in
        let key = (site.about, line, place, handed) in
        let row =
          match Hashtbl.find_opt found key with
          | Some old when old.known = known -> { old with reasons = old.reasons @ List.filter (fun one -> not (List.mem one old.reasons)) reasons }
          | Some old when strength old.known <= strength known -> old
          | _ -> { what = site.about; line; place; handed; known; reasons }
        in
        Hashtbl.replace found key row
  in
  let reached = Hashtbl.create 256 and waiting = Queue.create () in
  let reach where mixed (call : call) arguments who =
    let where = move where call.at call.at and mixed = is_mixed mixed call.at call.at ~here:call.mixed in
    let key = (call.callee.number, where, mixed) in
    let more = match Hashtbl.find_opt reached key with Some (_, a, w) -> (List.map2 (fun a b -> limited (join a b)) a arguments, List.map2 join_h w who) | None -> (arguments, who) in
    match Hashtbl.find_opt reached key with
    | Some (_, a, w) when (a, w) = more -> ()
    | _ -> Hashtbl.replace reached key (call.callee, fst more, snd more); Queue.add key waiting
  in
  let start = (default, None) in
  List.iter (fun (call : call) -> reach start false call (List.map (map_holders (fun _ h -> heard h)) call.arguments) (List.map heard call.who)) top.calls;
  while not (Queue.is_empty waiting) do
    let ((_, where, mixed) as key) = Queue.pop waiting in
    let node, arguments, who = Hashtbl.find reached key in
    let one (call : call) =
      let inner = resolved arguments who in
      reach where mixed call (List.map (map_holders (fun _ h -> inner h)) call.arguments) (List.map inner call.who)
    in
    List.iter one node.calls
  done;
  List.iter (fun site -> add start false top site (heard site.holders)) top.sites;
  Hashtbl.iter (fun (_, where, mixed) (node, arguments, who) -> List.iter (fun site -> add where mixed node site (resolved arguments who site.holders)) node.sites) reached;
  let order row = (row.what, row.line.line, row.line.col, row.handed, row.place) in
  let calls = Hashtbl.fold (fun (_, (line, place), mixed) (node, arguments, who) calls -> if place = None then (line, node, (arguments, who), mixed) :: calls else calls) reached [] in
  (List.sort (fun a b -> compare (order a) (order b)) (Hashtbl.fold (fun _ row all -> row :: all) found []), !all, calls)

(* `functions` and so on: from Lower. `outside i path`: what is known of the arguments of the first call; Explain itself knows nothing of them. *)
let analyzed ?(left = ref max_int) (program : Typed.program) told (functions, kinds, modes) name =
  let t =
    {
      program; told; functions = Hashtbl.create 256; modes; kinds; nodes = Hashtbl.create 256; count = 0; left; noting = false; next = -100; waiting = M.empty;
      made_by = Table.create 64; from_array = Table.create 256; is = Table.create 256;
    }
  in
  List.iter (fun (f : func) -> Hashtbl.replace t.functions f.name f) functions;
  let func = Hashtbl.find t.functions name in
  let anything i =
    {
      i = { h = holders_of [ (Outer (i, []), false); (Outer_cut (i, []), false); (Empty, false) ]; code = [ Handed_in (i, []) ]; text = false; maybe = false };
      parts = [];
      below = { h = holders_of [ (Under (i, []), false); (Under_cut (i, []), false); (Empty, false) ]; code = [ Handed_in (i, []) ]; text = false; maybe = false };
    }
  in
  let top = node_for t name (List.mapi (fun i (_, kind) -> if is_object kind then anything i else leaf) func.params) in
  let rec settle () =
    match M.max_binding_opt t.waiting with
    | None -> ()
    | Some (number, node) ->
        t.waiting <- M.remove number t.waiting;
        look t node ~top:(node == top);
        settle ()
  in
  let rec write_down done_ node =
    if not (Hashtbl.mem done_ node.number) then (
      Hashtbl.replace done_ node.number ();
      look t node ~top:(node == top);
      List.iter (fun call -> write_down done_ call.callee) node.calls)
  in
  (* Where arguments are put together, that can still say something new. *)
  let rec all () =
    settle ();
    t.noting <- true;
    write_down (Hashtbl.create 256) top;
    t.noting <- false;
    if not (M.is_empty t.waiting) then all ()
  in
  all ();
  (t, top)

(* What stands for a, b, … in a function that has them: a text, or a number if it has to be one. *)
let lowered (program : Typed.program) told ids =
  let with_types ty =
    let wanted = List.map (fun id -> (id, List.map (fun _ -> ty) (Hashtbl.find program.functions id).types)) ids in
    Core.told := Some told;
    let functions, kinds, modes, names = Fun.protect ~finally:(fun () -> Core.told := None) (fun () -> Lower.explained program wanted) in
    ((functions, kinds, modes), List.map2 (fun (id, types) name -> (id, types, name)) wanted names)
  in
  if List.for_all (fun id -> (Hashtbl.find program.functions id).types = []) ids then with_types Types.string
  else try with_types Types.string with Failure _ | Not_found | Syntax.Mistake _ | Invalid_argument _ -> with_types Types.i64

let told_of program = { names = Table.create 256; parts = Table.create 64; words = Table.create 64; read_at = Table.create 256; ends = Hashtbl.create 256; around = around program }

let answer ?left program told made (id, types, name) =
  let t, top = analyzed ?left program told made name in
  let rows, all, calls = rows t top id in
  { t; id; types; func = top.func; rows; all; calls }

let memory program id =
  let told = told_of program in
  let made, asked = lowered program told [ id ] in
  answer program told made (List.hd asked)

(* ---- who calls it ---- *)

(* `Once`: a constant. `Too_large`: that function was not looked at to the end. *)
type says = Copied of known * string list | Nobody | Once | Too_large_to_say
type caller = { by : string; at : Syntax.pos; says : says }

(* So often functions may be looked at for this, for all who call it: about a second. *)
let most_looks = 6_000

(* Where it is named: the call, and true; if it is handed to somebody else, the call of that one, and false. *)
let named_in id (body : Typed.expr) =
  let rec go found (at : Syntax.pos) (e : Typed.expr) =
    match e.e with
    | Global (other, _) -> if other = id then (at, false) :: found else found
    | Call ({ e = Global (other, _); _ }, given) when other = id -> List.fold_left (fun found inner -> go found e.pos inner) ((e.pos, true) :: found) given
    | Call _ -> List.fold_left (fun found inner -> go found e.pos inner) found (Typed.children e)
    | _ -> List.fold_left (fun found (inner : Typed.expr) -> go found inner.pos inner) found (Typed.children e)
  in
  go [] body.pos body

let rec has_lambda (e : Typed.expr) = match e.e with Lambda _ | Itself _ -> true | _ -> List.exists has_lambda (Typed.children e)

let called_elsewhere = "the call stands in a lambda or a limit that is not run there"

(* For copies that depend on the caller: what they do for each one who calls it. *)
let callers ?(most = most_looks) (program : Typed.program) asked =
  let same (a : row) (b : row) = a.what = b.what && a.line = b.line && a.place = b.place in
  let all_copies = List.filter (fun (row : row) -> row.what = Copies && row.known <> No_items) asked.rows in
  let copies, others = List.partition (fun (row : row) -> row.known = Caller) all_copies in
  let seen_from_outside (row : row) = Option.value row.place ~default:(asked.id, row.line) in
  let left = ref most in
  let first_of by at rows =
    match List.sort (fun (a : row) (b : row) -> compare (strength a.known) (strength b.known)) rows with
    | [] -> { by; at; says = Nobody }
    | first :: _ -> { by; at; says = Copied (first.known, List.sort_uniq compare (List.concat_map (fun (row : row) -> if row.known = first.known then row.reasons else []) rows)) }
  in
  if copies = [] || is_library (Hashtbl.find program.functions asked.id).at then []
  else
    let own = Hashtbl.fold (fun id (f : Typed.func) all -> if id = asked.id || is_library f.at then all else match Typed.the_body f with
      | Some body ->
          let limits = List.map (fun (c : Typed.condition) -> c.test) (f.requires @ List.map (fun (p : Typed.promise) -> p.holds) f.ensures) in
          (id, f.types, List.concat_map (named_in asked.id) (Typed.whole f body :: limits)) :: all
      | None -> all) program.functions [] in
    let own = List.sort compare (List.filter (fun (_, _, places) -> places <> []) own) in
    let look told made ((id, _, _) as one) places =
      match answer ~left program told made one with
      | exception Too_large -> List.map (fun (at, _) -> { by = id; at; says = Too_large_to_say }) places
      | { t; func; calls; rows = in_caller; all; _ } ->
          let is_it (_, (node : node), _, _) = let name = Core.original node.func.name in name = asked.id || String.starts_with ~prefix:(asked.id ^ "<") name in
          let calls = List.filter is_it calls in
          let one (at, node, given, mixed) =
            if mixed then { by = id; at; says = Copied (Unknown, [ too_many_ways None ]) } else
            let rows, _, _ = rows ~asker:(func, given) t node asked.id in
            let rows = List.filter (fun (row : row) -> row.known <> No_items && List.exists (same row) copies) rows in
            first_of id at rows
          in
          (* A small one stands in the place of the call, so there is none. Then its places are among those of the caller, with the line of the call. *)
          let elsewhere = List.filter (fun ((at : Syntax.pos), _) -> not (List.exists (fun ((found : Syntax.pos), _, _, _) -> found.line = at.line) calls)) places in
          let sites = List.map seen_from_outside copies in
          let found = List.filter (fun (row : row) -> row.what = Copies && row.known <> No_items && match row.place with Some place -> List.mem place sites | None -> false) in_caller in
          (* Also where nobody holds anything it was looked at. If not, a lambda has the call that somebody else calls, or a limit, which is checked elsewhere. *)
          let was_looked_at (at : Syntax.pos) =
            List.exists (fun (one : found) -> one.site.about = Copies && one.row_line.line = at.line && List.exists (fun (_, pos) -> pos = if is_library one.site.pos then one.site.by else one.site.pos) sites) all
          in
          let in_its_place ((at : Syntax.pos), is_call) =
            match List.filter (fun (row : row) -> row.line = at) found with
            | _ when not is_call -> { by = id; at; says = Copied (Unknown, [ "there it is handed to another function" ]) }
            | [] when not (was_looked_at at) -> { by = id; at; says = Copied (Unknown, [ called_elsewhere ]) }
            | here when (here <> [] || found = []) && not (List.exists (fun row -> List.mem (seen_from_outside row) sites) others) -> first_of id at here
            | _ -> { by = id; at; says = Copied (Unknown, [ "its code stands in the place of the call" ]) }
          in
          List.map one calls @ List.map in_its_place elsewhere
    in
    (* All at once, since each time the whole program is made. Those with type parameters by themselves: not every type fits all of them. *)
    let some all =
      if all = [] then []
      else
        let told = told_of program in
        let made, names = lowered program told (List.map (fun (id, _, _) -> id) all) in
        List.concat (List.map2 (fun name (_, _, places) -> look told made name places) names all)
    in
    let plain, others = List.partition (fun (_, types, _) -> types = []) own in
    let constants = Hashtbl.fold (fun by value all -> if is_library value.Typed.pos then all else List.map (fun (at, _) -> { by; at; says = (if has_lambda value then Copied (Unknown, [ called_elsewhere ]) else Once) }) (named_in asked.id value) @ all) program.constants [] in
    let first (a : caller) = ((match a.says with Copied (known, _) -> strength known | Too_large_to_say -> 7 | Once -> 8 | Nobody -> 9), a.at.file, a.at.line, a.at.col) in
    let found = List.sort (fun a b -> compare (first a) (first b)) (some plain @ List.concat_map (fun one -> some [ one ]) others @ constants) in
    (* One for each line: the one that copies first. *)
    List.rev (List.fold_left (fun all (a : caller) -> if List.exists (fun (b : caller) -> b.by = a.by && b.at.line = a.at.line) all then all else a :: all) [] found)

(* ---- which function ---- *)

exception Not_there of string

let wanted (program : Typed.program) name =
  let own = Hashtbl.fold (fun id (f : Typed.func) all -> if is_library f.at || f.body = None || Types.made_for program.types id <> None || Types.is_smaller id then all else (Scope.title id, id) :: (Scope.title ~full:true id, id) :: all) program.functions [] in
  let own = List.sort_uniq compare own in
  match List.assoc_opt name own with
  | Some id -> id
  | None when Hashtbl.mem program.functions name && Typed.the_body (Hashtbl.find program.functions name) <> None -> name
  | None -> (
      let last text = match String.rindex_opt text '.' with Some i -> String.sub text (i + 1) (String.length text - i - 1) | None -> text in
      let away (title, _) = min (Nearest.distance name title) (1 + Nearest.distance (last name) (last title)) in
      let near = List.filter (fun one -> away one <= max 1 ((String.length name + 2) / 3)) own in
      let missing = Printf.sprintf "%s: there is no function %s" program.file name in
      (* map, without the type that it stands below. *)
      let in_library = Hashtbl.fold (fun id (f : Typed.func) all -> if is_library f.at && last id = name && id <> name && String.index_opt id '.' <> Some 0 then (if Typed.the_body f = None then id ^ " (built in)" else id) :: all else all) program.functions [] in
      if in_library <> [] then raise (Not_there (Printf.sprintf "%s in the program; the library has %s" missing (String.concat ", " (List.sort compare in_library))));
      match List.stable_sort (fun a b -> compare (away a) (away b)) near with
      | (title, _) :: _ -> raise (Not_there (Printf.sprintf "%s; the nearest is %s" missing title))
      | [] -> raise (Not_there missing))

(* ---- how it is shown: only here ---- *)

let words_of = function
  | Always -> "always"
  | Caller -> "depends on the caller"
  | Handed_function -> "depends on the function handed in"
  | Length_of -> "depends on the length"
  | Unknown -> "unknown"
  | No_items -> "only without items"

(* The code at this place, as far as it fits: to the end of the line or of the brackets around it. *)
let code_at texts (pos : Syntax.pos) =
  match Option.map (String.split_on_char '\n') (List.assoc_opt pos.file texts) with
  | Some lines when pos.line >= 1 && pos.line <= List.length lines ->
      let runes = Array.map Syntax.utf8 (Letters.runes (List.nth lines (pos.line - 1))) in
      let rec go i depth found =
        if i >= Array.length runes then found
        else if List.length found >= 26 then "…" :: found
        else
          match runes.(i) with
          | "(" | "[" | "⟨" | "{" -> go (i + 1) (depth + 1) (runes.(i) :: found)
          | ")" | "]" | "⟩" | "}" -> if depth = 0 then found else go (i + 1) (depth - 1) (runes.(i) :: found)
          | "," when depth = 0 -> found
          | one -> go (i + 1) depth (one :: found)
      in
      String.trim (String.concat "" (List.rev (go (max 0 (pos.col - 1)) 0 [])))
  | _ -> ""

let what_at texts row = if row.handed <> "" then row.handed ^ "(…)" else code_at texts row.line

let heading answer =
  let f = Hashtbl.find answer.t.program.functions answer.id in
  let name (p : Typed.pattern) = match p.p with Typed.PName name -> own_name name | _ -> "_" in
  let types = if f.types = [] then "" else Printf.sprintf "  with %s" (String.concat ", " (List.map2 (fun name ty -> name ^ " = " ^ Types.show ty) f.types answer.types)) in
  (Printf.sprintf "%s(%s)" (Scope.title answer.id) (String.concat ", " (List.map (fun (p, _) -> name p) f.params)), types, f.at)

let most_rows = 20

(* More that it cannot tell than this say nothing any more: then only how many, and which functions to ask for. *)
let most_unknown = 10

let most_callers = 10

let words_of_caller (one : caller) =
  match one.says with
  | Nobody -> ("nobody else holds it", [])
  | Once -> ("only once, for this constant", [])
  | Too_large_to_say -> (Printf.sprintf "too large to look at from here: ask for %s" (Scope.title one.by), [])
  | Copied (Always, why) -> ("copies", why)
  | Copied (Caller, why) -> ("depends on its own caller", why)
  | Copied (known, why) -> (words_of known, why)

let show ?(all = false) ?(most_unknown = most_unknown) ?callers ~texts answer =
  let title, types, at = heading answer in
  let out = Buffer.create 1024 in
  Printf.bprintf out "%s  %s:%d%s\n" title at.file at.line types;
  let section about name =
    let rows, no_items = List.partition (fun row -> row.known <> No_items) (List.filter (fun row -> row.what = about) answer.rows) in
    let unknown, others = List.partition (fun row -> row.known = Unknown) rows in
    let rows, left_out = if all || List.length unknown <= most_unknown then (rows, []) else (others, unknown) in
    if rows = [] then Printf.bprintf out "  %s: none%s\n" name (if left_out = [] then "" else " that is certain")
    else (
      Printf.bprintf out "  %s\n" name;
      (* If they do not all fit, those that say most, still in the order of their lines. *)
      let says row = match row.known with Always -> 0 | Unknown -> 2 | _ -> 1 in
      let shown = if all then rows else
        let best = List.filteri (fun i _ -> i < most_rows) (List.stable_sort (fun a b -> compare (says a) (says b)) rows) in
        List.filter (fun row -> List.memq row best) rows
      in
      let cells = List.map (fun row -> (line_of answer.t row.line, what_at texts row, row)) shown in
      let widest f = List.fold_left (fun n cell -> max n (Array.length (Letters.runes (f cell)))) 0 cells in
      let pad width text = text ^ String.make (width - Array.length (Letters.runes text)) ' ' in
      let first = widest (fun (a, _, _) -> a) and second = widest (fun (_, b, _) -> b) in
      List.iter
        (fun (line, code, row) ->
          let place = match row.place with Some (id, pos) -> Printf.sprintf " in %s, %s" (Scope.title id) (line_of answer.t pos) | None -> "" in
          let reasons = if row.reasons = [] then "" else ": " ^ String.concat "; " row.reasons in
          Printf.bprintf out "    %s  %s  %s%s%s\n" (pad first line) (pad second code) (words_of row.known) place reasons)
        cells;
      if List.length rows > List.length shown then Printf.bprintf out "    and %d more: --all\n" (List.length rows - List.length shown));
    if left_out <> [] then (
      let count = Hashtbl.create 16 in
      List.iter (fun row -> Option.iter (fun (id, _) -> if id <> answer.id then Hashtbl.replace count id (1 + Option.value (Hashtbl.find_opt count id) ~default:0)) row.place) left_out;
      let most = List.sort (fun (a, n) (b, m) -> compare (m, a) (n, b)) (List.of_seq (Hashtbl.to_seq count)) in
      let names = List.filteri (fun i _ -> i < 5) (List.map (fun (id, _) -> Scope.title id) most) in
      Printf.bprintf out "    and %d that it cannot tell from here%s\n" (List.length left_out) (if names = [] then ": --all" else "; ask for one of these by itself: " ^ String.concat ", " names));
    if no_items <> [] then
      Printf.bprintf out "    left out: the first item of an array without items, which copies nothing: %s\n" (String.concat ", " (List.fold_left (fun found row -> let line = line_of answer.t row.line in if List.mem line found then found else found @ [ line ]) [] no_items))
  in
  section Copies "copies";
  let nobody = callers = Some [] and callers = Option.value callers ~default:[] in
  if callers <> [] then (
    let shown = if all then callers else List.filteri (fun i _ -> i < most_callers) callers in
    let place (one : caller) = Printf.sprintf "%s:%d" (Scope.title one.by) one.at.line in
    let width = List.fold_left (fun n one -> max n (Array.length (Letters.runes (place one)))) 0 shown in
    Printf.bprintf out "    called from\n";
    List.iter (fun one -> Printf.bprintf out "      %s%s  %s\n" (place one) (String.make (width - Array.length (Letters.runes (place one))) ' ') (match words_of_caller one with words, [] -> words | words, why -> words ^ ": " ^ String.concat "; " why)) shown;
    if List.length callers > List.length shown then Printf.bprintf out "      and %d more: --all\n" (List.length callers - List.length shown));
  if nobody && (not (is_library at)) && List.exists (fun (row : row) -> row.what = Copies && row.known = Caller) answer.rows then
    Printf.bprintf out "    called from: no function of the program calls it by name\n";
  if List.exists (fun row -> row.what = Again) answer.rows then section Again "all items written again, whoever holds them";
  section New "new memory";
  Buffer.contents out

let json ?(callers = []) ~texts answer =
  let _, _, at = heading answer in
  let text s = Syntax.quoted s in
  let record fields = "{" ^ String.concat ", " (List.map (fun (name, value) -> text name ^ ": " ^ value) fields) ^ "}" in
  let place (pos : Syntax.pos) = [ ("file", text pos.file); ("line", string_of_int pos.line) ] in
  let one row =
    let inner = match row.place with Some (id, pos) -> [ ("in", record (("function", text (Scope.title id)) :: place pos)) ] | None -> [] in
    record (place row.line @ [ ("code", text (what_at texts row)); ("known", text (words_of row.known)); ("why", "[" ^ String.concat ", " (List.map text row.reasons) ^ "]") ] @ inner)
  in
  let list about = match List.filter (fun row -> row.what = about) answer.rows with [] -> "[]" | rows -> "[\n  " ^ String.concat ",\n  " (List.map one rows) ^ "\n]" in
  let called (one : caller) =
    let words, why = words_of_caller one in
    record ((("function", text (Scope.title one.by)) :: place one.at) @ [ ("known", text words); ("why", "[" ^ String.concat ", " (List.map text why) ^ "]") ])
  in
  let types = "[" ^ String.concat ", " (List.map (fun ty -> text (Types.show ty)) answer.types) ^ "]" in
  record ([ ("function", text (Scope.title answer.id)) ] @ place at @ [ ("types", types); ("copies", list Copies); ("writtenAgain", list Again); ("newMemory", list New); ("calledFrom", "[" ^ String.concat ", " (List.map called callers) ^ "]") ]) ^ "\n"

(* ---- a run that counted (counted.ml): also only here ---- *)

type amount = { copies : int; copied : int; news : int; allocated : int } (* copied and allocated: bytes *)

let no_amount = { copies = 0; copied = 0; news = 0; allocated = 0 }
let more a b = { copies = a.copies + b.copies; copied = a.copied + b.copied; news = a.news + b.news; allocated = a.allocated + b.allocated }

(* `inside`: the lines of the library that did it for this line, or a function of it that stands in no line. Only for --json: nobody can change those. *)
type run_line = { at : Syntax.pos; sum : amount; inside : (string * amount) list }

let added_up key list =
  let all = Hashtbl.create 64 in
  List.iter (fun one -> let k, amount = key one in Hashtbl.replace all k (more amount (Option.value (Hashtbl.find_opt all k) ~default:no_amount))) list;
  List.sort compare (List.of_seq (Hashtbl.to_seq all))

let run_lines (found : Counted.counts) =
  (* What stands around main, as reading the input, is in none of its lines. *)
  let main = match Hashtbl.find_opt found.program.functions "main" with Some f -> { f.at with col = 0 } | None -> Core.nowhere.pos in
  let line (one : Counted.line) = if one.line.line = 0 && one.at.func = Core.entry then main else one.line in
  let amount (one : Counted.line) = { copies = one.copies; copied = one.copied_bytes; news = one.made; allocated = one.bytes } in
  let inside (one : Counted.line) =
    let pos = one.at.mark.pos and func = one.at.func in
    let cut = List.fold_left min (String.length func) (List.filter_map (String.index_opt func) [ '<'; ',' ]) in
    if func = Core.entry then "the start of the program"
    else if pos.line = 0 then if Counted.is_library found.program func then String.sub func 0 cut else ""
    else if is_library pos then Printf.sprintf "%s:%d" pos.file pos.line else ""
  in
  let all = added_up (fun (one : Counted.line) -> ((line one, inside one), amount one)) (List.filter (fun one -> amount one <> no_amount) found.lines) in
  List.map
    (fun (at, sum) -> { at; sum; inside = List.filter_map (fun ((other, name), amount) -> if other = at && name <> "" then Some (name, amount) else None) all })
    (added_up (fun ((at, _), amount) -> (at, amount)) all)

let most_lines = 10 (* and none below 1 % *)

let bytes n =
  let f = float n in
  if n < 1000 then Printf.sprintf "%d B" n
  else
    let value, unit_ = if f < 999.5e3 then (f /. 1e3, "KB") else if f < 999.5e6 then (f /. 1e6, "MB") else (f /. 1e9, "GB") in
    Printf.sprintf (if value < 9.95 then "%.1f %s" else "%.0f %s") value unit_

let thousands n =
  let digits = string_of_int n in
  let length = String.length digits in
  String.concat "" (List.init length (fun i -> (if i > 0 && (length - i) mod 3 = 0 then "," else "") ^ String.make 1 digits.[i]))

let share part whole =
  if part = 0 || whole = 0 then "0 %" else let p = 100. *. float part /. float whole in if p < 0.1 then "< 0.1 %" else Printf.sprintf "%.1f %%" p

(* Which function to ask for: of the line that copies most, among those that stand in a function. If copies are less than a tenth of what is allocated, of the line that
   allocates most: [x, ..all] and sort(all) in a loop are no copies, but as slow. *)
let to_ask (program : Typed.program) lines =
  let around = around program in
  let sum = List.fold_left (fun sum line -> more sum line.sum) no_amount lines in
  let by_copies = sum.copied > 0 && sum.copied >= sum.allocated / 10 in
  let size line = if by_copies then line.sum.copied else line.sum.allocated in
  let first = List.filter (fun line -> size line > 0) (List.stable_sort (fun a b -> compare (size b) (size a)) lines) in
  let one line =
    match around { line.at with col = max_int } with
    | Some id when line.at.line > 0 && Hashtbl.mem program.functions id -> Some (line, Scope.title id)
    | _ -> None
  in
  let quoted text = if String.exists (fun c -> not ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || Char.code c >= 128 || String.contains "/._-" c)) text then Filename.quote text else text in
  Option.map (fun (line, name) -> (line, Printf.sprintf "tessera explain memory %s %s" (quoted program.file) (quoted name), by_copies)) (List.find_map one first)

let signal_name n = if n = Sys.sigint then "INT" else if n = Sys.sigterm then "TERM" else if n = Sys.sigkill then "KILL" else "a signal"

let show_run ?(all = false) ~texts (found : Counted.counts) (ended : Counted.ended) =
  let program = found.program and lines = run_lines found in
  let sum = List.fold_left (fun sum line -> more sum line.sum) no_amount lines in
  let out = Buffer.create 1024 in
  Printf.bprintf out "%s: copied %s, allocated %s; copied is %s of allocated\n" program.file (bytes sum.copied) (bytes sum.allocated) (share sum.copied sum.allocated);
  Printf.bprintf out "  counts of this run with this input; they say nothing about time\n";
  (match ended with
  | Code 0 -> ()
  | Code code -> Printf.bprintf out "  the program ended with code %d: counts up to there\n" code
  | By_signal n -> Printf.bprintf out "  the program was ended by %s: counts up to there\n" (signal_name n));
  let place (at : Syntax.pos) = if at.line = 0 then "not told apart" else Printf.sprintf "%s:%d" at.file at.line in
  let text_of (at : Syntax.pos) =
    match Option.map (String.split_on_char '\n') (List.assoc_opt at.file texts) with
    | Some rows when at.line >= 1 && at.line <= List.length rows ->
        let runes = Letters.runes (String.trim (List.nth rows (at.line - 1))) in
        let shown = Array.to_list (Array.map Syntax.utf8 (Array.sub runes 0 (min 44 (Array.length runes)))) in
        String.concat "" shown ^ if Array.length runes > 44 then "…" else ""
    | _ -> ""
  in
  let table title times size =
    let rows = List.stable_sort (fun a b -> compare (size b.sum, times b.sum) (size a.sum, times a.sum)) (List.filter (fun line -> times line.sum > 0 || size line.sum > 0) lines) in
    let shown = if all then rows else List.filteri (fun i line -> i < most_lines && size line.sum * 100 >= sum.allocated) rows in
    let cells line = [ place line.at; thousands (times line.sum) ^ " times"; bytes (size line.sum); share (size line.sum) sum.allocated; text_of line.at ] in
    let cells = List.map cells shown in
    let width i = List.fold_left (fun n row -> max n (Array.length (Letters.runes (List.nth row i)))) 0 cells in
    let widths = List.init 5 width in
    let row cells =
      let one i cell = let space = String.make (List.nth widths i - Array.length (Letters.runes cell)) ' ' in if i >= 1 && i <= 3 then space ^ cell else cell ^ space in
      "    " ^ String.concat "  " (List.mapi one cells)
    in
    if rows = [] then Printf.bprintf out "  %s: nothing\n" title
    else (
      Printf.bprintf out "  %s, with its share of all that is allocated\n" title;
      List.iter (fun cells -> let text = row cells in let rec last i = if i > 0 && text.[i - 1] = ' ' then last (i - 1) else i in Printf.bprintf out "%s\n" (String.sub text 0 (last (String.length text)))) cells;
      let others = List.filteri (fun i _ -> i >= List.length shown) rows in
      let part = share (List.fold_left (fun n line -> n + size line.sum) 0 others) sum.allocated in
      match others with
      | [] -> ()
      | [ _ ] -> Printf.bprintf out "    1 more line, %s: --all\n" part
      | _ -> Printf.bprintf out "    %d more lines, together %s: --all\n" (List.length others) part)
  in
  table "copied" (fun a -> a.copies) (fun a -> a.copied);
  table "allocated" (fun a -> a.news) (fun a -> a.allocated);
  Option.iter (fun (line, words, by_copies) -> Printf.bprintf out "  why %s %s: %s\n" (place line.at) (if by_copies then "copies" else "allocates") words) (to_ask program lines);
  Buffer.contents out

let json_run (found : Counted.counts) (ended : Counted.ended) =
  let lines = run_lines found in
  let sum = List.fold_left (fun sum line -> more sum line.sum) no_amount lines in
  let text s = Syntax.quoted s in
  let record fields = "{" ^ String.concat ", " (List.map (fun (name, value) -> text name ^ ": " ^ value) fields) ^ "}" in
  let amount a = [ ("copies", string_of_int a.copies); ("copiedBytes", string_of_int a.copied); ("allocations", string_of_int a.news); ("allocatedBytes", string_of_int a.allocated) ] in
  let one line =
    let place = if line.at.line = 0 then [ ("file", "null"); ("line", "null") ] else [ ("file", text line.at.file); ("line", string_of_int line.at.line) ] in
    record (place @ amount line.sum @ [ ("inLibrary", "[" ^ String.concat ", " (List.map (fun (name, a) -> record (("place", text name) :: amount a)) line.inside) ^ "]") ])
  in
  let end_ = match ended with Code code -> ("code", string_of_int code) | By_signal n -> ("endedBy", text (signal_name n)) in
  let ask = match to_ask found.program lines with Some (_, words, _) -> text words | None -> "null" in
  record ([ ("program", text found.program.file); end_ ] @ amount sum @ [ ("lines", "[\n  " ^ String.concat ",\n  " (List.map one lines) ^ "\n]"); ("askNext", ask) ]) ^ "\n"
