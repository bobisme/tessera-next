(* The tables of the standard library for keys that are whole numbers, as variables are. Hashtbl.Make calls a function for each hash and each comparison, and most of
   what the compiler does behind the checker is to look up a variable: that was a twentieth of all it does there. What was added last comes first in `find_all`, as there. *)

type 'v t = { mutable size : int; mutable cells : 'v cells array; at_first : int }
and 'v cells = Empty | Cell of { key : int; mutable value : 'v; mutable next : 'v cells }

let create n =
  let rec above x = if x >= n then x else above (2 * x) in
  let at_first = above 8 in
  { size = 0; cells = Array.make at_first Empty; at_first }

let length t = t.size

let reset t =
  if t.size > 0 || Array.length t.cells > t.at_first then (
    t.size <- 0;
    t.cells <- Array.make t.at_first Empty)

let[@inline] place t (key : int) = key land (Array.length t.cells - 1)

(* The array is as long as the last place that `place` can give, plus one. *)
let[@inline] first t key = Array.unsafe_get t.cells (place t key)
let rec cell (key : int) = function Empty -> Empty | Cell c as here -> if c.key = key then here else cell key c.next

let find t key = match cell key (first t key) with Cell c -> c.value | Empty -> raise Not_found
let find_opt t key = match cell key (first t key) with Cell c -> Some c.value | Empty -> None
let mem t key = match cell key (first t key) with Cell _ -> true | Empty -> false

let find_all t key =
  let rec all = function Empty -> [] | Cell c -> if c.key = key then c.value :: all c.next else all c.next in
  all (first t key)

let grow t =
  let old = t.cells in
  let n = Array.length old in
  let rec part bit = function
    | Empty -> Empty
    | Cell c -> if c.key land n = bit then Cell { c with next = part bit c.next } else part bit c.next
  in
  let cells = Array.make (2 * n) Empty in
  Array.iteri
    (fun i all ->
      if all != Empty then (
        cells.(i) <- part 0 all;
        cells.(i + n) <- part n all))
    old;
  t.cells <- cells

let add t key value =
  let i = place t key in
  t.cells.(i) <- Cell { key; value; next = t.cells.(i) };
  t.size <- t.size + 1;
  if t.size > 2 * Array.length t.cells then grow t

let replace t key value = match cell key (first t key) with Cell c -> c.value <- value | Empty -> add t key value

let remove t key =
  let i = place t key in
  let rec go before = function
    | Empty -> ()
    | Cell c as here ->
        if c.key = key then (
          t.size <- t.size - 1;
          match before with Empty -> t.cells.(i) <- c.next | Cell before -> before.next <- c.next)
        else go here c.next
  in
  go Empty t.cells.(i)

let iter f t =
  let rec go = function
    | Empty -> ()
    | Cell { key; value; next; _ } -> f key value; go next
  in
  Array.iter go t.cells
