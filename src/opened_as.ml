(* As which layouts each object is made or taken apart, for the table that the checker of memory plans gets (`opened` in Core.shape). Only if somebody asks for the shapes.

   Read from the program as Flat gets it, and by itself: Flat follows an object only until it knows that it stays one, so it does not see all that is done with it. Here all values
   that flow into each other are one group, through calls too, and what stands in them along with them. What goes through an array, a function value or the runtime begins a new group:
   the checker does not know there what it has either.

   Values of two types can meet in one group, as the states of streams in toArray. Then nothing is said of it, nor of what stands in it: `mixed`. *)

open Core

(* A group is a number: that of a variable, or one behind all variables. `up` leads to the one that stands for all of a group. Of that one it says `n` itself, or where in `infos` it stands what
   there is to say. Most groups are a text or an array of which nothing is said. All in one place, since each step of the program asks for two or three of them: with tables beside it,
   and with a record for each group, this took twice as long. Four bytes for each, and not an array, which the collector of memory would read through. *)
type info = { mutable parts : (int * int array) list (* as in Flat: the words of each case behind its number. `none`: a number *); mutable mixed : bool; mutable said : layout list option option (* what `layouts` has found *) }

type t = {
  mutable up : Bytes.t;
  mutable last : int; (* the last one that is no variable *)
  variables : int; (* all of them are below *)
  mutable infos : info array;
  mutable count : int; (* of them *)
  of_functions : (int * (int * kind) list) Texts.t; (* which one it is, and its parameters. Their results are the first groups behind the variables *)
}

let product = -1

(* Nobody has asked for this one yet; and a variable that is known to be a number. Below that: the place in `infos`. *)
let none = -1
let number = -2
let first_info = -3

external get_32 : Bytes.t -> int -> int32 = "%caml_bytes_get32"
external set_32 : Bytes.t -> int -> int32 -> unit = "%caml_bytes_set32"

let[@inline] up t n = Int32.to_int (get_32 t.up (4 * n))
let[@inline] set_up t n other = set_32 t.up (4 * n) (Int32.of_int other)

(* All bits are set, so each is `none`. *)
let room_for n = Bytes.make (4 * n) '\255'

let touch t n = if up t n = none || up t n = number then set_up t n n

let node t =
  t.last <- t.last + 1;
  let size = Bytes.length t.up in
  if 4 * t.last >= size then (
    let wider = room_for (size / 2) in
    Bytes.blit t.up 0 wider 0 size;
    t.up <- wider);
  set_up t t.last t.last;
  t.last

let result_of t i = t.variables + i

let rec find t n =
  let next = up t n in
  if next = n || next < 0 then n
  else
    let top = find t next in
    if top <> next then set_up t n top;
    top

(* Both of a group by the one that stands for it. *)
let nothing = { parts = []; mixed = false; said = None }
let info_of t n = let at = up t n in if at <= first_info then t.infos.(first_info - at) else nothing

let own_info t n =
  let at = up t n in
  if at <= first_info then t.infos.(first_info - at)
  else (
    if t.count = Array.length t.infos then t.infos <- Array.append t.infos (Array.make t.count nothing);
    let info = { parts = []; mixed = false; said = None } in
    t.infos.(t.count) <- info;
    set_up t n (first_info - t.count);
    t.count <- t.count + 1;
    info)

let rec words_of (key : int) = function [] -> None | (other, words) :: rest -> if other = key then Some words else words_of key rest

let rec mix t n =
  let info = own_info t (find t n) in
  if not info.mixed then (
    info.mixed <- true;
    List.iter (fun (_, words) -> mix_all t words) info.parts)

and mix_all t words = Array.iter (fun n -> if n <> none then mix t n) words

let rec join t a b =
  let a = find t a and b = find t b in
  if a <> b then (
    let from = info_of t b in
    set_up t b a;
    if from != nothing || (info_of t a).mixed then
      if from.mixed || (info_of t a).mixed then (
        (own_info t a).mixed <- false;
        List.iter (fun (key, words) -> learn t a key words) from.parts;
        mix t a)
      else List.iter (fun (key, words) -> learn t a key words) from.parts)

(* One of this group has these words in this case. *)
and learn t n key words =
  let info = own_info t (find t n) in
  match words_of key info.parts with
  | None ->
      info.parts <- (key, words) :: info.parts;
      if info.mixed then mix_all t words
  | Some known ->
      let fits = Array.length known = Array.length words && Array.for_all2 (fun a b -> (a = none) = (b = none)) known words in
      if fits then Array.iter2 (fun a b -> if a <> none then join t a b) known words else (mix t n; mix_all t words)

(* The words of `n` if it is read with this layout. Mostly they are known: a record of 1,000 fields is read 1,000 times. *)
let rec fits words refs from i = i = Array.length words || ((words.(i) <> none) = refs.(i + from) && fits words refs from (i + 1))

let of_layout t n key layout =
  let from = if layout.always then 0 else 1 in
  let n = find t n in
  let info = info_of t n in
  match words_of key info.parts with
  | Some known when (not info.mixed) && Array.length known = layout.size - from && fits known layout.refs from 0 -> known
  | _ ->
      let words = Array.init (layout.size - from) (fun i -> if layout.refs.(i + from) then node t else none) in
      learn t n key words;
      words

(* What the walk through the program has at hand. No functions inside of it: each step would make them anew. *)
type walk = { t : t; kinds : kind Table.t; own_objects : unit Table.t }

let of_known t v = touch t v; v

let first_time { t; kinds; _ } v =
  let is = is_object (Table.find kinds v) in
  set_up t v (if is then v else number);
  if is then v else none

(* The group of a variable, or `none` if it is a number. *)
let of_word w v =
  let up = up w.t v in
  if up = none then first_time w v else if up = number then none else v

let word w = function Var v -> of_word w v | _ -> none
let key_of layout = if layout.always then product else layout.case
let apart w v layout = of_layout w.t (of_known w.t v) (key_of layout) layout
let is w target what = if target <> none && what <> none then join w.t target what

let rec hand_over w es params =
  match (es, params) with
  | e :: es, (param, _) :: params -> let a = word w e and b = of_word w param in is w a b; hand_over w es params
  | _ -> ()

let rec go w result target e =
  match e with
  | Let (v, a, b) ->
      (match a with Op _ | Length _ | Tag _ | Byte _ | Checked _ -> () (* numbers *) | _ -> go w result (of_word w v) a);
      go w result target b
  | If (a, b, c) -> go w result none a; go w result target b; go w result target c
  | Block (_, a, b) -> go w result target a; go w result target b
  | Return a | Once (_, a, _) -> go w result result a
  | Sure (_, a) | Gone (_, a) -> go w result target a
  | Var v -> if target <> none then is w target (of_word w v)
  | Object (case, words, _) when target <> none -> (
      let all words = Array.of_list (List.map (word w) words) in
      match words with Int key :: words when case -> learn w.t target (Int64.to_int key) (all words) | _ -> learn w.t target product (all words))
  | Plain key when target <> none -> learn w.t target key [||]
  (* Only this case: Err(e) of one Result goes on as that of another one, whose Ok holds something else. *)
  | Case (Var v, layout) -> let words = apart w v layout in if target <> none then learn w.t target (key_of layout) words
  | Part (Var v, _, _) when Table.mem w.own_objects v -> ()
  | Part (Var v, i, layout) -> let words = apart w v layout in is w target words.(if layout.always then i else i - 1)
  | Call (f, es, _) ->
      let gives, params = Texts.find w.t.of_functions f in
      hand_over w es params;
      if target <> none then is w target (result_of w.t gives)
  | _ -> ()

(* What the first walk finds: the largest variable, and the objects of function values. Only its own code reads what such a one took along, and another function of the same type took
   along something else. So that says nothing of the group. Its code can stand in the place of a call too, and there the object has the name that it got when it was made. *)
type first = { functions : (int * (int * kind) list) Texts.t; own : unit Table.t; mutable most : int }

let see w v = if v > w.most then w.most <- v

let rec note w e =
  match e with
  | Var v -> see w v
  | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ | Fixed _ -> ()
  | Closure (g, es, _) -> (match Texts.find_opt w.functions g with Some (_, (v, _) :: _) -> Table.replace w.own v () | _ -> ()); note_all w es
  | Let (v, a, b) -> see w v; (match a with Closure _ -> Table.replace w.own v () | _ -> ()); note w a; note w b
  | If (a, b, c) | Checked (_, a, b, c) -> note w a; note w b; note w c
  | Many (vs, a, b) -> List.iter (see w) vs; note w a; note w b
  | Block (_, a, b) | Item (a, b, _) | Byte (a, b) | Finite (a, b) -> note w a; note w b
  | Case (a, _) | Tag (a, _) | Length a | Part (a, _, _) | Sure (_, a) | Gone (_, a) | Return a | Once (_, a, _) -> note w a
  | Op (_, es) | Object (_, es, _) | Words es | Call (_, es, _) | Runtime (_, es, _) | Array (es, _, _) | Join (es, _) -> note_all w es
  | _ -> note_all w (Cases.parts e)

and note_all w = function [] -> () | Var v :: es -> see w v; note_all w es | Int _ :: es -> note_all w es | e :: es -> note w e; note_all w es

let read (kinds : kind Table.t) functions =
  let of_functions = Texts.create 256 and own = Table.create 16 in
  let first = { functions = of_functions; own; most = 0 } in
  List.iteri (fun i (f : func) -> Texts.replace of_functions f.name (i, f.params); List.iter (fun (v, _) -> see first v) f.params) functions;
  List.iter (fun (f : func) -> note first f.body) functions;
  let variables = first.most + 1 and count = List.length functions in
  let t = { up = room_for (variables + count + (variables / 8) + 1024); last = variables - 1; variables; infos = Array.make 256 nothing; count = 0; of_functions } in
  for _ = 1 to count do ignore (node t) done;
  let w = { t; kinds; own_objects = own } in
  List.iter (fun (f : func) -> let result = result_of t (fst (Texts.find of_functions f.name)) in go w result result f.body) functions;
  t

(* For Flat: a value, by its group. None: nothing is known of it. *)
type value = t * int

let of_variable t v : value option = if v < t.variables && up t v <> none && up t v <> number then Some (t, v) else None
let of_result t name : value option = Option.map (fun (i, _) -> (t, result_of t i)) (Texts.find_opt t.of_functions name)

(* Two values of one group have the same number here. *)
let group ((t, n) : value) = find t n

(* What stands in the words of this case. *)
let words (value : value option) key =
  Option.bind value (fun (t, n) ->
      let info = info_of t (find t n) in
      if info.mixed then None else Option.map (Array.map (fun n -> if n = none then None else Some (t, n))) (words_of key info.parts))

(* None: not all of them are known. *)
let layouts ((t, n) : value) =
  let one (key, words) =
    let refs = Array.map (( <> ) none) words in
    let refs = if key = product then refs else Array.append [| false |] refs in
    { size = Array.length refs; refs; always = key = product; case = max 0 key }
  in
  let info = info_of t (find t n) in
  match info.said with
  | Some all -> all
  | None ->
      let all = if info.mixed then None else Some (List.map one info.parts) in
      if info != nothing then info.said <- Some all;
      all

(* Of how many objects in such a table it is not known, and of how many it is. For tests: a table that knows nothing refuses nothing either, so all others would pass. Counted are the
   words that may be 0, since the table names those apart from this. *)
let unknown shapes =
  let of_shape counts shape = List.fold_left (fun (unknown, known) i -> if List.mem_assoc i shape.opened then (unknown, known + 1) else (unknown + 1, known)) counts shape.there in
  let all table counts = Hashtbl.fold (fun _ values counts -> List.fold_left (fun counts one -> List.fold_left of_shape counts one.shapes) counts values) table counts in
  all shapes.of_params (all shapes.of_results (all shapes.of_many (0, 0)))
