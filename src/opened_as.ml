(* As which layouts each object is made or taken apart, for the table that the checker of memory plans gets (`opened` in Core.shape). Only if somebody asks for the shapes.

   Read from the program as Flat gets it, and by itself: Flat follows an object only until it knows that it stays one, so it does not see all that is done with it. Here all values
   that flow into each other are one group, through calls too, and what stands in them along with them. What goes through an array, a function value or the runtime begins a new group:
   the checker does not know there what it has either.

   Values of two types can meet in one group, as the states of streams in toArray. Then nothing is said of it, nor of what stands in it: `mixed`. *)

open Core

(* A group is a number: twice that of a variable, or an odd one. `up` leads to the one that stands for all of a group, which leads to itself; `none`: nobody has asked for this one yet.
   Most groups are a text or an array of which nothing is said, so what there is to say stands in tables. With a record for each, the collector of memory had most of the work. *)
type t = {
  mutable up : int array;
  mutable last : int; (* the last odd one *)
  parts : (int * int array) list Table.t; (* as in Flat: the words of each case behind its number. `none`: a number *)
  mixed : unit Table.t;
  of_results : (string, int) Hashtbl.t;
  said : layout list option Table.t; (* what `layouts` has found *)
}

let product = -1
let none = -1

let touch t n =
  let size = Array.length t.up in
  if n >= size then (
    let up = Array.make (max (n + 1) (2 * size)) none in
    Array.blit t.up 0 up 0 size;
    t.up <- up);
  if t.up.(n) = none then t.up.(n) <- n

let node t =
  t.last <- t.last + 2;
  touch t t.last;
  t.last

let rec find t n =
  let up = Array.unsafe_get t.up n in
  if up = n then n
  else
    let top = find t up in
    if top <> up then t.up.(n) <- top;
    top

let parts_of t n = Option.value (Table.find_opt t.parts n) ~default:[]
let is_mixed t n = Table.mem t.mixed n

let rec mix t n =
  let n = find t n in
  if not (is_mixed t n) then (
    Table.replace t.mixed n ();
    List.iter (fun (_, words) -> mix_all t words) (parts_of t n))

and mix_all t words = Array.iter (fun n -> if n <> none then mix t n) words

let rec join t a b =
  let a = find t a and b = find t b in
  if a <> b then (
    t.up.(b) <- a;
    let parts = parts_of t b in
    if is_mixed t a || is_mixed t b then (
      Table.remove t.mixed a;
      Table.remove t.mixed b;
      List.iter (fun (key, words) -> learn t a key words) parts;
      mix t a)
    else List.iter (fun (key, words) -> learn t a key words) parts)

(* One of this group has these words in this case. *)
and learn t n key words =
  let n = find t n in
  let parts = parts_of t n in
  match List.assoc_opt key parts with
  | None ->
      Table.replace t.parts n ((key, words) :: parts);
      if is_mixed t n then mix_all t words
  | Some known ->
      let fits = Array.length known = Array.length words && Array.for_all2 (fun a b -> (a = none) = (b = none)) known words in
      if fits then Array.iter2 (fun a b -> if a <> none then join t a b) known words else (mix t n; mix_all t words)

(* The words of `n` if it is read with this layout. Mostly they are known: a record of 1,000 fields is read 1,000 times. *)
let of_layout t n key layout =
  let from = if layout.always then 0 else 1 in
  let rec fit words i = i = Array.length words || ((words.(i) <> none) = layout.refs.(i + from) && fit words (i + 1)) in
  let n = find t n in
  match List.assoc_opt key (parts_of t n) with
  | Some known when (not (is_mixed t n)) && Array.length known = layout.size - from && fit known 0 -> known
  | _ ->
      let words = Array.init (layout.size - from) (fun i -> if layout.refs.(i + from) then node t else none) in
      learn t n key words;
      words

let read (kinds : kind Table.t) functions =
  let t = { up = Array.make 4096 none; last = -1; parts = Table.create 256; mixed = Table.create 16; of_results = Hashtbl.create 64; said = Table.create 64 } in
  let params = Hashtbl.create 64 in
  let of_variable v = touch t (2 * v); 2 * v in
  let word = function Var v when is_object (Table.find kinds v) -> of_variable v | _ -> none in
  let key_of layout = if layout.always then product else layout.case in
  let apart v layout = of_layout t (of_variable v) (key_of layout) layout in
  List.iter (fun (f : func) -> Hashtbl.replace t.of_results f.name (node t); Hashtbl.replace params f.name f.params) functions;
  (* The object of a function value: only its own code reads what it took along, and another function of the same type took along something else. So that says nothing of the group.
     Its code can stand in the place of a call too, and there the object has the name that it got when it was made. *)
  let own_objects = Table.create 16 in
  let own v = Table.replace own_objects v () in
  let rec note e =
    match e with
    | Var _ | Int _ | Str _ | Jump _ -> ()
    | Closure (g, es, _) -> (match Hashtbl.find_opt params g with Some ((v, _) :: _) -> own v | _ -> ()); List.iter note es
    | Let (v, a, b) -> (match a with Closure _ -> own v | _ -> ()); note a; note b
    | If (a, b, c) -> note a; note b; note c
    | Case (a, _) | Tag (a, _) | Length a | Part (a, _, _) | Sure (_, a) | Gone (_, a) -> note a
    | _ -> List.iter note (Cases.parts e)
  in
  List.iter (fun (f : func) -> note f.body) functions;
  let walk (f : func) =
    let result = Hashtbl.find t.of_results f.name in
    let rec go target e =
      let is what = if target <> none && what <> none then join t target what in
      match e with
      | Let (v, a, b) -> go (word (Var v)) a; go target b
      | If (a, b, c) -> go none a; go target b; go target c
      | Block (_, a, b) -> go target a; go target b
      | Return a | Once (_, a, _) -> go result a
      | Sure (_, a) | Gone (_, a) -> go target a
      | Var _ -> is (word e)
      | Object (case, words, _) when target <> none -> (
          let all words = Array.of_list (List.map word words) in
          match words with Int key :: words when case -> learn t target (Int64.to_int key) (all words) | _ -> learn t target product (all words))
      | Plain key when target <> none -> learn t target key [||]
      (* Only this case: Err(e) of one Result goes on as that of another one, whose Ok holds something else. *)
      | Case (Var v, layout) -> let words = apart v layout in if target <> none then learn t target (key_of layout) words
      | Part (Var v, _, _) when Table.mem own_objects v -> ()
      | Part (Var v, i, layout) -> let words = apart v layout in is words.(if layout.always then i else i - 1)
      | Call (f, es, _) ->
          List.iter2 (fun e (param, _) -> let a = word e and b = word (Var param) in if a <> none && b <> none then join t a b) es (Hashtbl.find params f);
          is (Hashtbl.find t.of_results f)
      | _ -> ()
    in
    go result f.body
  in
  List.iter walk functions;
  t

(* For Flat: a value, by its group. None: nothing is known of it. *)
type value = t * int

let of_variable t v : value option = if 2 * v < Array.length t.up && t.up.(2 * v) <> none then Some (t, 2 * v) else None
let of_result t name : value option = Option.map (fun n -> (t, n)) (Hashtbl.find_opt t.of_results name)

(* What stands in the words of this case. *)
let words (value : value option) key =
  Option.bind value (fun (t, n) ->
      let n = find t n in
      if is_mixed t n then None else Option.map (Array.map (fun n -> if n = none then None else Some (t, n))) (List.assoc_opt key (parts_of t n)))

(* None: not all of them are known. *)
let layouts ((t, n) : value) =
  let one (key, words) =
    let refs = Array.map (( <> ) none) words in
    let refs = if key = product then refs else Array.append [| false |] refs in
    { size = Array.length refs; refs; always = key = product; case = max 0 key }
  in
  let n = find t n in
  match Table.find_opt t.said n with
  | Some all -> all
  | None ->
      let all = if is_mixed t n then None else Some (List.map one (parts_of t n)) in
      Table.replace t.said n all;
      all

(* Of how many objects in such a table it is not known, and of how many it is. For tests: a table that knows nothing refuses nothing either, so all others would pass. Counted are the
   words that may be 0, since the table names those apart from this. *)
let unknown shapes =
  let of_shape counts shape = List.fold_left (fun (unknown, known) i -> if List.mem_assoc i shape.opened then (unknown, known + 1) else (unknown + 1, known)) counts shape.there in
  let all table counts = Hashtbl.fold (fun _ values counts -> List.fold_left (fun counts one -> List.fold_left of_shape counts one.shapes) counts values) table counts in
  all shapes.of_params (all shapes.of_results (all shapes.of_many (0, 0)))
