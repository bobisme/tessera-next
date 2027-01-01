(* The tables of the standard library with the hash beside each key: so only a key that is found gets compared, and one that is the same value not at all.
   Comparing keys was a twentieth of all that the tests cost. The order of the items is that of the standard library, since code is made in this order. *)

type ('k, 'v) t = { mutable size : int; mutable cells : ('k, 'v) cells array; at_first : int; mutable shared : bool (* another table may have the same cells: nothing is written into them *); mutable heard : 'k heard }
and 'k heard = Nobody | Somebody of { one : 'k -> int -> unit (* with its hash *); all : unit -> unit }
and ('k, 'v) cells = Empty | Cell of { key : 'k; hash : int; mutable value : 'v; mutable next : ('k, 'v) cells }

external same_text : 'k -> 'k -> int = "tessera_same_text" [@@noalloc]
external hash_of : int -> int -> int -> 'k -> int = "caml_hash" [@@noalloc]

let hash key = hash_of 10 100 0 key

(* So many items were gone through, one after the other. Only a test looks at it: test/walks.ml. *)
let walked = ref 0

module Make = Stdlib.Hashtbl.Make

let create n =
  let rec above x = if x >= n then x else above (2 * x) in
  let at_first = above 16 in
  { size = 0; cells = Array.make at_first Empty; at_first; shared = false; heard = Nobody }

(* From now on `one` hears each key that somebody asks for, also one that is not there, and `all` that somebody goes through all of them. For src/asked.ml. *)
let hear t ~one ~all = t.heard <- Somebody { one; all }
let[@inline] tell t key hash = match t.heard with Nobody -> () | Somebody { one; _ } -> one key hash
let[@inline] tell_all t = match t.heard with Nobody -> () | Somebody { all; _ } -> all ()

(* How many there are says something of all of them. *)
let length t = tell_all t; t.size

(* Only to see whether something has come since the last time. *)
let length_unheard t = t.size

let reset t =
  if t.size > 0 || Array.length t.cells > t.at_first then (
    t.size <- 0;
    t.shared <- false;
    t.cells <- Array.make t.at_first Empty)

(* From here on it is left as it is by whatever is done to a copy, and copies cost next to nothing. Each program that is checked gets copies of the tables of the library, and puts
   in front of the cells what is its own: to copy the cells too was two thirds of the work for a small program.
   Who changes such a table while it is gone through may still see an old value. Nobody does. *)
let share t = t.shared <- true

let copy t =
  share t;
  { t with cells = Array.copy t.cells; heard = Nobody }

(* Whoever is going through the table goes on through the old cells. *)
let grow t =
  let old = t.cells in
  let n = Array.length old in
  let rec part bit = function
    | Empty -> Empty
    | Cell c -> if c.hash land n = bit then Cell { c with next = part bit c.next } else part bit c.next
  in
  let cells = Array.make (2 * n) Empty in
  Array.iteri
    (fun i all ->
      if all != Empty then (
        cells.(i) <- part 0 all;
        cells.(i + n) <- part n all))
    old;
  t.shared <- false;
  t.cells <- cells

let[@inline] place t hash = hash land (Array.length t.cells - 1)
let equal key other = match same_text key other with 2 -> compare key other = 0 | same -> same = 1
(* Without `int` here the hashes were compared in general, through a call of C: 3 % of a build. *)
let[@inline] same key (hash : int) other its_hash = key == other || (hash = its_hash && equal key other)

let rec cell key hash = function
  | Empty -> Empty
  | Cell c as found -> if same key hash c.key c.hash then found else cell key hash c.next

let look t key =
  let hash = hash key in
  tell t key hash;
  cell key hash t.cells.(place t hash)

let find t key = match look t key with Cell c -> c.value | Empty -> raise Not_found
let find_opt t key = match look t key with Cell c -> Some c.value | Empty -> None
let mem t key = look t key != Empty

(* For whoever asks several tables for one key: `hash` is that of the key. *)
let find_hashed t key hash =
  tell t key hash;
  match cell key hash t.cells.(place t hash) with Cell c -> Some c.value | Empty -> None

let find_all t key =
  let hash = hash key in
  tell t key hash;
  let rec all = function Empty -> [] | Cell c -> if same key hash c.key c.hash then c.value :: all c.next else all c.next in
  all t.cells.(place t hash)

let add_with t key hash value =
  let i = place t hash in
  t.cells.(i) <- Cell { key; hash; value; next = t.cells.(i) };
  t.size <- t.size + 1;
  if t.size > 2 * Array.length t.cells then grow t

let add t key value = add_with t key (hash key) value

(* The same cells with another value for this key, which is there. *)
let rec with_value key hash value = function
  | Empty -> Empty
  | Cell c -> if same key hash c.key c.hash then Cell { c with value } else Cell { c with next = with_value key hash value c.next }

let rec without key hash = function Empty -> Empty | Cell c -> if same key hash c.key c.hash then c.next else Cell { c with next = without key hash c.next }

let replace t key value =
  let hash = hash key in
  let i = place t hash in
  match cell key hash t.cells.(i) with
  | Cell _ when t.shared -> t.cells.(i) <- with_value key hash value t.cells.(i)
  | Cell c -> c.value <- value
  | Empty -> add_with t key hash value

let remove t key =
  let hash = hash key in
  let i = place t hash in
  let rec go before = function
    | Empty -> ()
    | Cell c as here ->
        if same key hash c.key c.hash then (
          t.size <- t.size - 1;
          match before with Empty -> t.cells.(i) <- c.next | Cell before -> before.next <- c.next)
        else go here c.next
  in
  if t.shared then (if cell key hash t.cells.(i) != Empty then (t.size <- t.size - 1; t.cells.(i) <- without key hash t.cells.(i))) else go Empty t.cells.(i)

let iter f t =
  tell_all t;
  walked := !walked + t.size;
  let rec go = function
    | Empty -> ()
    | Cell { key; value; next; _ } -> f key value; go next
  in
  Array.iter go t.cells

let fold f t from =
  tell_all t;
  walked := !walked + t.size;
  let rec go found = function Empty -> found | Cell { key; value; next; _ } -> go (f key value found) next in
  Array.fold_left go from t.cells

let to_seq t =
  tell_all t;
  walked := !walked + t.size;
  let cells = t.cells in
  let rec go i all () =
    match all with
    | Empty -> if i = Array.length cells then Seq.Nil else go (i + 1) cells.(i) ()
    | Cell { key; value; next; _ } -> Seq.Cons ((key, value), go i next)
  in
  go 0 Empty

let to_seq_keys t = Seq.map fst (to_seq t)
let to_seq_values t = Seq.map snd (to_seq t)

let of_seq all =
  let t = create 0 in
  Seq.iter (fun (key, value) -> replace t key value) all;
  t
