(* Tuples, records and cases that travel as their words, in registers, and are not made. Core to Core, between `Cases` and the counting.

   Values that flow into each other form a group: the results of a function on all its ways out, what its callers do with them, a parameter
   and all that is handed over for it. A group is in words if each value in it is made right there and nobody needs one whole. So nothing is
   ever put together again from its words, except where a function is called by its address: there every value is one word.

   One that is only handed on, from function to function, is cheaper as one word. So a value of more than three words is in words only if a function
   gives one back, or makes a new one where it got one: a state that changes.

   Needed whole is what goes into an object that is made, into an array or into the runtime, or to a function that is called by its address.
   What stands in a case, a tuple or a record may be in words along with it, as in Ok((value, state)) or Ok(Some((value, state))).

   In words, a case has its number first, then numbers and references, each as many as the case with the most of them: Ok((value, state))
   and Err(text) are ⟨0, value, state⟩ and ⟨1, text, nothing⟩. A case in it has its own number among the numbers: Ok(Some((value, state))), Ok(None) and Err(text)
   are ⟨0, 1, value, state⟩, ⟨0, 0, nothing, nothing⟩ and ⟨1, 0, text, nothing⟩. So whoever has tested only the outer case knows nothing yet of the words of the inner one:
   see `certain`.

   A value that would have more than `most` words gives one part to the memory, as one object, and then the next one: see `largest_part`. *)

open Core

(* Off for tests that compare: TESSERA_FLAT=0. *)
let on = ref (Sys.getenv_opt "TESSERA_FLAT" <> Some "0")

let most = 8 (* words of one value: as many results as go into registers *)
let few = 3 (* that cost no more than one, even if they are only handed on *)

type node = {
  mutable up : node option; (* it was found to be the same group as this one *)
  mutable whole : bool;
  mutable asked : bool; (* does somebody take it apart? *)
  mutable renewed : bool; (* does a function give one back, or make one where it got one? *)
  mutable parts : (int * word array) list; (* the words of each case behind its number, or of a tuple with the key `product` *)
  mutable made_as : mark;
  mutable kinds : kind list option; (* of all words, as they were found at the time `counted`. None: too many *)
  mutable counted : int;
  mutable listed : bool; (* see `decide` *)
}

and word = Number | Reference of node

let product = -1
let node () = { up = None; whole = false; asked = false; renewed = false; parts = []; made_as = nowhere; kinds = None; counted = 0; listed = false }

let rec find n =
  match n.up with
  | None -> n
  | Some up ->
      let top = find up in
      if top != up then n.up <- Some top;
      top

(* What was counted of the words before the last value became whole holds no more. *)
let time = ref 1

let rec make_whole n =
  let n = find n in
  if not n.whole then (
    n.whole <- true;
    incr time;
    List.iter (fun (_, words) -> Array.iter (function Reference n -> make_whole n | Number -> ()) words) n.parts)

let rec unify a b =
  let a = find a and b = find b in
  if a != b then (
    b.up <- Some a;
    if b.asked then a.asked <- true;
    if b.renewed then a.renewed <- true;
    if a.made_as == nowhere then a.made_as <- b.made_as;
    let whole = a.whole || b.whole in
    a.whole <- false;
    let theirs = b.parts in
    List.iter (fun (key, words) -> merge a key words) theirs;
    if whole then make_whole a)

(* The words of this case of `n`: those that are known, or these. *)
and merge n key words =
  let n = find n in
  match List.assoc_opt key n.parts with
  | None ->
      if (key = product) <> List.for_all (fun (key, _) -> key = product) n.parts && n.parts <> [] then make_whole n;
      let n = find n in
      n.parts <- (key, words) :: n.parts;
      if n.whole then Array.iter (function Reference one -> make_whole one | Number -> ()) words
  | Some known ->
      let word_whole = function Reference one -> make_whole one | Number -> () in
      if Array.length known <> Array.length words then (make_whole n; Array.iter word_whole words)
      else Array.iter2 (fun a b -> match (a, b) with Reference a, Reference b -> unify a b | Number, Number -> () | _ -> make_whole n; word_whole b) known words

type t = {
  kinds : kind Table.t;
  fresh : unit -> int;
  nodes : node Table.t; (* of the variables that are references *)
  results : (string, node) Hashtbl.t;
  functions : (string, func) Hashtbl.t;
  by_address : (string, unit) Hashtbl.t;
  mutable all : node list; (* of all variables, and of all results *)
  mutable here : node list; (* that this function has to do with *)
  mutable folds : bool; (* is there something in this function that `rewrite` changes even if nothing is in words? *)
  mutable makers : (node * func) list; (* where an object is made *)
}

let is_reference t v = is_object (Table.find t.kinds v)

let node_of t v =
  match Table.find_opt t.nodes v with
  | Some n -> n
  | None ->
      let n = node () in
      Table.replace t.nodes v n;
      t.all <- n :: t.all;
      t.here <- n :: t.here;
      n

let key_of layout = if layout.always then product else layout.case

(* The words behind the number of the case, as this layout has them. *)
let words_of_layout layout =
  let from = if layout.always then 0 else 1 in
  Array.init (layout.size - from) (fun i -> if is_ref layout (i + from) then Reference (node ()) else Number)

let the_words n key layout =
  let from = if layout.always then 0 else 1 in
  let fits words =
    let rec go i = i = Array.length words || ((match words.(i) with Reference _ -> is_ref layout (i + from) | Number -> not (is_ref layout (i + from))) && go (i + 1)) in
    Array.length words = layout.size - from && go 0
  in
  match List.assoc_opt key (find n).parts with
  | Some words when fits words -> words
  | _ -> (
      let own = words_of_layout layout in
      merge n key own;
      (* Values of two types can be in one group: toArray gets streams with states of different types. It is whole then, and knows the words of only one of them. *)
      match List.assoc_opt key (find n).parts with Some words when fits words -> words | _ -> own)

(* ---- 1. what flows where ---- *)

let whole_operand t = function Var v when is_reference t v -> make_whole (node_of t v) | _ -> ()

(* `target`: the group that the value of this piece belongs to, None for a number. `result`: that of the function. *)
let flow t ~func ~by_address ~result e =
  let rec go ~last target e =
    let target_whole () = Option.iter make_whole target in
    match e with
    | Var v -> ( match target with Some target when is_reference t v -> unify (node_of t v) target | _ -> ())
    | Int _ | Jump _ | Stop _ -> ()
    | Str _ | Message _ -> target_whole ()
    | Let (v, a, b) ->
        (match a with Var _ | Int _ -> t.folds <- true | _ -> ());
        go ~last:false (if is_reference t v then Some (node_of t v) else None) a;
        go ~last target b
    | If (a, b, c) ->
        (match a with Int _ -> t.folds <- true | _ -> ());
        go ~last:false None a; go ~last target b; go ~last target c
    | Block (_, a, b) -> go ~last target a; go ~last target b
    | Return a -> go ~last:true result a
    | Once (_, a, _) -> target_whole (); Option.iter make_whole result; go ~last:false result a
    | Object (case, words, mark) -> (
        match target with
        | None -> List.iter (whole_operand t) words
        | Some target ->
            let key, words = match words with Int n :: words when case -> (Int64.to_int n, words) | words -> (product, words) in
            let one = function Var v when is_reference t v -> Reference (node_of t v) | _ -> Number in
            t.makers <- (target, func) :: t.makers;
            if (find target).made_as == nowhere then (find target).made_as <- mark;
            merge target key (Array.of_list (List.map one words)))
    | Plain n -> Option.iter (fun target -> merge target n [||]) target
    | Case (Var v, layout) -> (
        t.folds <- true;
        match target with
        | Some target ->
            let from = node_of t v in
            let words = the_words from (key_of layout) layout in
            merge target (key_of layout) words;
            (* The words of what is whole already stay whole. *)
            if (find from).whole then Array.iter (function Reference n -> make_whole n | Number -> ()) words
        | None -> ())
    | Tag (Var v, _) when is_reference t v -> (find (node_of t v)).asked <- true
    | Part (Var v, i, layout) ->
        let n = node_of t v in
        (find n).asked <- true;
        let words = the_words n (key_of layout) layout in
        let i = if layout.always then i else i - 1 in
        (match (words.(i), target) with
        | Reference part, Some target ->
            unify part target;
            if (find n).whole then make_whole target
        | _ -> ())
    | Call (f, es, _) ->
        let give e (param, kind) =
          if kind = Ref then (
            let its = node_of t param in
            t.here <- its :: t.here;
            match e with Var v -> unify (node_of t v) its | _ -> ())
        in
        List.iter2 give es (Hashtbl.find t.functions f).params;
        let gives = Hashtbl.find t.results f in
        t.here <- gives :: t.here;
        (* A function that is called by its address puts together what it gets in the last place. *)
        if not (last && by_address) then Option.iter (unify gives) target
    | Op ((IEqual | INotEqual), [ Int _; Int _ ]) -> t.folds <- true
    | _ ->
        List.iter (whole_operand t) (Cases.parts e);
        target_whole ()
  in
  go ~last:true result e

(* ---- 2. which groups are in words ---- *)

let is_product n = match (find n).parts with [ (key, _) ] -> key = product | _ -> false
let in_words n = not (find n).whole

exception Large

(* The kinds of all words. `Large`: more than `most`, but only before all is decided. With a record in a record in a record they could double each time, so nobody counts
   further, and nobody counts the same one twice until another value becomes whole. *)
let rec kinds_of n =
  let n = find n in
  if n.counted <> !time then (
    let found = match count_kinds n with kinds -> Some kinds | exception Large -> None in
    n.kinds <- found;
    n.counted <- !time);
  match n.kinds with Some kinds -> kinds | None -> raise Large

and count_kinds n =
  let of_words words =
    let add (count, found) word =
      let kinds = match word with Number -> [ Raw ] | Reference n when in_words n -> kinds_of n | Reference _ -> [ Ref ] in
      let count = count + List.length kinds in
      if count > most then raise Large;
      (count, List.rev_append kinds found)
    in
    List.rev (snd (Array.fold_left add (0, []) words))
  in
  match n.parts with
  | [ (key, words) ] when key = product -> of_words words
  | cases ->
      let references, numbers = List.split (List.map (fun (_, words) -> List.partition is_object (of_words words)) cases) in
      let largest all = List.fold_left (fun most one -> max most (List.length one)) 0 all in
      (* A case in this one may itself have no use for a word. *)
      let is_there i = List.for_all (fun kinds -> List.nth_opt kinds i = Some Ref) references in
      (Raw :: List.init (largest numbers) (fun _ -> Raw)) @ List.init (largest references) (fun i -> if is_there i then Ref else Maybe)

let size n = try List.length (kinds_of n) with Large -> most + 1

(* So many words are left if all parts are objects, but those that are one number: a case of which nobody needs more than which one it is. *)
let least n =
  let is_number = function Number -> true | Reference part -> in_words part && size part = 1 && kinds_of part = [ Raw ] in
  match (find n).parts with
  | [ (key, words) ] when key = product -> Array.length words
  | cases ->
      let numbers words = Array.fold_left (fun count word -> if is_number word then count + 1 else count) 0 words in
      let largest count = List.fold_left (fun most (_, words) -> max most (count words)) 0 cases in
      1 + largest numbers + largest (fun words -> Array.length words - numbers words)

let decide nodes =
  let changed = ref true and nodes = ref nodes in
  let whole n = if in_words n then (make_whole n; changed := true) in
  let each f = List.iter (fun n -> if in_words n then f n) !nodes in
  (* What nobody takes apart is not made for nothing: its words would only be put aside. *)
  each (fun n -> if (find n).parts = [] || (not (find n).asked) || not !on then whole n);
  (* A part that is neither made nor read anywhere has no variable, so it is not among `nodes`: Err((n, text)) of a function that gives only Ok, with a caller that asks for n. *)
  each (fun n -> List.iter (fun (_, words) -> Array.iter (function Reference part when (find part).parts = [] -> whole part | _ -> ()) words) (find n).parts);
  (* Only a few are left. Each group once. *)
  let left n =
    let n = find n in
    if n.whole || n.listed then None else (n.listed <- true; Some n)
  in
  nodes := List.filter_map left !nodes;
  (* A record that holds another one of its type, and so on: such a value does not exist, but there can be code for it. *)
  let holds_itself n =
    let seen = ref [] in
    let rec go one = List.exists (fun (_, words) -> Array.exists (function Reference part when in_words part -> reached (find part) | _ -> false) words) one.parts
    and reached part = part == n || ((not (List.memq part !seen)) && (seen := part :: !seen; go part)) in
    go n
  in
  each (fun n -> let n = find n in if holds_itself n then whole n);
  (* The largest part of `n` that has no other part in words and more than one word. First come cases in `n` and what stands in them: they are made anew each time, while a tuple
     beside them may be the state of a loop, of which each round would then make an object. Of two that are as large the last one: that does not hang on the order of `nodes`. *)
  let largest_part n =
    let seen = ref [] and best = ref None in
    let rec go in_case n =
      let parts = List.sort (fun (a, _) (b, _) -> Int.compare a b) (find n).parts in
      List.iter (fun (_, words) -> Array.iter (function Reference part when in_words part && not (List.memq (find part) !seen) -> one (in_case || not (is_product part)) (find part) | _ -> ()) words) parts
    and one in_case part =
      seen := part :: !seen;
      if List.exists (fun (_, words) -> Array.exists (function Reference part -> in_words part | Number -> false) words) part.parts then go in_case part
      else match !best with Some (_, largest) when (in_case, size part) < largest -> () | _ -> if size part > 1 then best := Some (part, (in_case, size part))
    in
    go false n;
    Option.map fst !best
  in
  while !changed do
    changed := false;
    (* `nodes` stand in the order of a hash table, which is another one after each edit. So all that a step changes is found before it changes anything. *)
    let those test = List.filter (fun n -> in_words n && test n) !nodes in
    let has_inner test n = List.exists (fun (_, words) -> Array.exists (function Reference n -> in_words n && test n | Number -> false) words) (find n).parts in
    (* One that has too many words even with all parts as objects goes at once: a record with 1,000 parts would give them up one by one. *)
    let give_up room test = List.iter whole (List.map (fun n -> if least n > room then n else Option.value (largest_part n) ~default:n) (those (fun n -> size n > room && test n))) in
    give_up few (fun n -> not (find n).renewed);
    (* The innermost first: with an object in it, the one around it may fit. *)
    if not !changed then give_up most (fun n -> not (has_inner (fun part -> size part > most) n))
  done

(* ---- 3. words in place of objects ---- *)

type words = {
  t : t;
  values : (exp list) Table.t; (* the words of a variable that is in words *)
  names : exp Table.t; (* other variables that are such a word *)
  mutable decided : int; (* tests whose answer is known *)
  marks : bool; (* what goes away leaves a mark *)
  shapes : shapes option; (* to be filled in *)
}

let gone w because lost e = if w.marks then Gone ({ because; lost }, e) else e

let named w kind =
  let v = w.t.fresh () in
  Table.replace w.t.kinds v kind;
  v

let atom w e = match e with Var v when Table.length w.names > 0 -> ( match Table.find_opt w.names v with Some other -> other | None -> e) | _ -> e
let words_of w v = Table.find w.values v
let group w v = match Table.find_opt w.t.nodes v with Some n when in_words n -> Some (find n) | _ -> None

(* Which of all words are those of this case, for each of its own; and the kinds of all. *)
let arranged n key =
  let n = find n in
  let leaves = function Number -> [ Raw ] | Reference n when in_words n -> kinds_of n | Reference _ -> [ Ref ] in
  let words = List.map leaves (Array.to_list (Option.value (List.assoc_opt key n.parts) ~default:[||])) in
  let all = kinds_of n in
  let next = ref 0 and raw = ref 1 in
  let reference = ref (List.length (List.filter (( = ) Raw) all)) in
  let place at = let i = !at in incr at; i in
  let one kind = if key = product then place next else if kind = Raw then place raw else place reference in
  (List.map (List.map one) words, all)

(* For Explain: which field of the record `v` each of its words is, or is a part of. *)
let tell_words w v =
  tell (fun told ->
      match group w v with
      | Some n when is_product n ->
          let all = Array.of_list (words_of w v) in
          let one field i = match all.(i) with Var own when not (Table.mem told.names own || Table.mem told.words own) -> Table.replace told.words own (v, field) | _ -> () in
          List.iteri (fun field -> List.iter (one field)) (fst (arranged n product))
      | _ -> ())

(* All words for this case, whose own ones are `leaves`. Where another case has more of them, there is a 0. *)
let filled n key leaves k =
  let places, all = arranged n key in
  let given = List.concat (List.map2 List.combine places leaves) in
  let word i _ =
    match List.assoc_opt i given with
    | Some e -> e
    | None when key <> product && i = 0 -> Int (Int64.of_int key)
    | None -> Int 0L
  in
  k (List.mapi word all)

(* All shapes of a value of this group: the values of its numbers of cases, and its words that are objects. A case in a case has its number only where the outer one is there;
   its place is another number, or 0, in the others. *)
let rec shapes_in n =
  let n = find n in
  let one (key, words) =
    let with_word shapes (word, places) =
      match (word, places) with
      | Number, _ -> shapes
      | Reference part, _ when in_words part ->
          let at = Array.of_list places in
          let moved (numbers, objects) = (List.map (fun (i, value) -> (at.(i), value)) numbers, List.map (fun i -> at.(i)) objects) in
          let own = List.map moved (shapes_in part) in
          List.concat_map (fun (numbers, objects) -> List.map (fun (more, others) -> (numbers @ more, objects @ others)) own) shapes
      | Reference _, _ -> List.map (fun (numbers, objects) -> (numbers, objects @ places)) shapes
    in
    let start = if key = product then ([], []) else ([ (0, Int64.of_int key) ], []) in
    List.fold_left with_word [ start ] (List.combine (Array.to_list words) (fst (arranged n key)))
  in
  List.concat_map one n.parts

(* The cases among the words of this value, which stand from `first` on. The parts of a tuple stand one behind the other, so each is a value of its own. *)
let rec shaped n first =
  let n = find n in
  match n.parts with
  | [ (key, words) ] when key = product ->
      let one (first, found) = function
        | Reference part when in_words part -> (first + List.length (kinds_of part), List.rev_append (shaped part first) found)
        | _ -> (first + 1, found)
      in
      List.rev (snd (Array.fold_left one (first, []) words))
  | _ ->
      let all = Array.of_list (kinds_of n) in
      let shape (numbers, objects) = { numbers; there = List.sort Int.compare (List.filter (fun i -> all.(i) = Maybe) objects) } in
      [ { first; last = first + Array.length all - 1; shapes = List.map shape (shapes_in n) } ]

let tell_many w n vs = Option.iter (fun shapes -> match shaped n 0 with [] -> () | all -> Hashtbl.replace shapes.of_many (List.hd vs) all) w.shapes

(* The words of this case, out of all of `v`. *)
let taken w v key =
  let all = Array.of_list (words_of w v) in
  List.map (List.map (fun i -> all.(i))) (fst (arranged (node_of w.t v) key))

let part w v i layout = List.nth (taken w v (key_of layout)) (if layout.always then i else i - 1)

(* Those words of `n` that are what they are in any case that may stand in it. Of a case that is only its number: the others are there only behind a test of that. *)
let rec certain n words =
  let n = find n in
  if not (is_product n) then List.take 1 words
  else
    let one (found, words) = function
      | Reference part when in_words part ->
          let count = List.length (kinds_of part) in
          (List.rev_append (certain part (List.take count words)) found, List.drop count words)
      | _ -> (List.hd words :: found, List.tl words)
    in
    List.rev (fst (Array.fold_left one ([], words) (snd (List.hd n.parts))))

(* These were read from a case, so it has been tested. `all`: the words of the whole value; the number of the case is the first one. *)
let sure all layout words e =
  let named = List.filter_map (function Var v -> Some v | _ -> None) words in
  let tested = match all with Var tag :: _ -> Some (tag, Int64.of_int layout.case) | _ -> None in
  if layout.always || named = [] then e else Sure ({ words = named; tested }, e)

(* The object of these words, for one who knows only a function's address. *)
let rec put_together w n all =
  let n = find n in
  let own = Array.of_list all in
  let one (key, words) =
    let leaves = List.map (List.map (fun i -> own.(i))) (fst (arranged n key)) in
    let rec go done_ = function
      | [] -> if key = product then Object (false, List.rev done_, n.made_as) else if done_ = [] then Plain key else Object (true, Int (Int64.of_int key) :: List.rev done_, n.made_as)
      | (Reference inner, leaves) :: rest when in_words inner ->
          let v = named w Ref in
          Let (v, put_together w inner leaves, go (Var v :: done_) rest)
      | (_, leaves) :: rest -> go (List.hd leaves :: done_) rest
    in
    go [] (List.combine (Array.to_list words) leaves)
  in
  let rec cases = function
    | [] -> assert false
    | [ last ] -> one last
    | ((key, _) as case) :: rest -> If (Op (IEqual, [ own.(0); Int (Int64.of_int key) ]), one case, cases rest)
  in
  cases n.parts

(* What is made or taken apart here for the group `n`, as words: they go to `k`. None: they come from somewhere else. *)
let made_here w n e =
  let leaves e = match atom w e with Var v when group w v <> None -> words_of w v | e -> [ e ] in
  match e with
  | Var v -> Some (fun k -> k (words_of w v))
  | Object (case, words, _) ->
      let key, words = match words with Int n :: words when case -> (Int64.to_int n, words) | words -> (product, words) in
      Some (filled n key (List.map leaves words))
  | Plain key -> Some (filled n key [])
  | Part (Var v, i, layout) when group w v <> None -> let words = part w v i layout in Some (fun k -> sure (words_of w v) layout (certain n words) (k words))
  | Case (Var v, layout) when group w v <> None -> Some (filled n (key_of layout) (taken w v (key_of layout)))
  | Case (v, layout) ->
      let own = List.init (layout.size - 1) (fun i -> (named w (if is_ref layout (i + 1) then Ref else Raw), i + 1)) in
      Some (fun k -> List.fold_right (fun (one, i) e -> Let (one, Part (atom w v, i, layout), e)) own (filled n layout.case (List.map (fun (v, _) -> [ Var v ]) own) k))
  | _ -> None

(* `target`: the group that the value goes to, if that one is in words. `result`: that of the function. *)
let rec rewrite w ~result target e =
  let go = rewrite w ~result in
  match e with
  (* A word of another case than the one that was made: never reached. *)
  | Let (_, Part (Var x, _, layout), _) when group w x <> None && Cases.is_of_another_case (List.hd (words_of w x)) layout ->
      w.decided <- w.decided + 1;
      let value = List.hd (words_of w x) in
      gone w (Is_not { value; asked = Int64.of_int layout.case; found = (match value with Int n -> n | _ -> assert false) }) [ e ] (Stop no_test)
  | Let (v, a, b) -> (
      match group w v with
      | Some n -> (
          match made_here w n a with
          | Some give -> give (fun words -> Table.replace w.values v words; tell_words w v; go target b)
          | None ->
              let vs = List.map (named w) (kinds_of n) in
              Table.replace w.values v (List.map (fun v -> Var v) vs);
              tell_words w v;
              tell_many w n vs;
              before_marks (go (Some n) a) (fun a -> Many (vs, a, go target b)))
      | None -> (
          before_marks (go None a) @@ fun now ->
          match (a, now) with
          | _, ((Var _ | Int _) as value) ->
              Table.replace w.names v value;
              let b = go target b in
              (match a with Part (Var x, _, layout) when is_reference w.t v && group w x <> None -> sure (words_of w x) layout [ value ] b | _ -> b)
          | _, a -> Let (v, a, go target b)))
  | If (a, b, c) -> (
      before_marks (go None a) @@ function
      (* The case is known here. The way that is never taken asks for words that are not there. *)
      | Int n -> w.decided <- w.decided + 1; let why = Is { value = Int n; found = n } in let stays, lost = arms why b c in gone w why [ lost ] (go target stays)
      | a -> let b = go target b in If (a, b, go target c))
  | Block (l, a, b) ->
      let before = w.decided in
      let a = go target a in
      if w.decided > before && not (Cases.jumps_to l a) then gone w (No_jump l) [ b ] a else Block (l, a, go target b)
  | Return a -> before_marks (go result a) (fun a -> Return a)
  | Once (name, a, k) -> Once (name, go None a, k)
  | Jump _ | Stop _ | Int _ | Str _ | Message _ -> e
  | Call (f, es, pos) -> (
      let one e (param, _) = match e with Var v when group w param <> None -> words_of w v | _ -> [ atom w e ] in
      let call = Call (f, List.concat (List.map2 one es (Hashtbl.find w.t.functions f).params), pos) in
      let gives = Hashtbl.find w.t.results f in
      match target with
      | None when (Hashtbl.find w.t.functions f).results = [ Ref ] && in_words gives ->
          let vs = List.map (named w) (kinds_of gives) in
          tell_many w gives vs;
          Many (vs, call, put_together w gives (List.map (fun v -> Var v) vs))
      | _ -> call)
  | _ -> (
      match Option.bind target (fun n -> made_here w n e) with
      | Some give -> give (fun words -> Words words)
      | None -> (
          match e with
          | Var _ | Plain _ -> atom w e
          | Tag (Var v, _) when group w v <> None -> List.hd (words_of w v)
          | Part (Var v, i, layout) when group w v <> None -> List.hd (part w v i layout)
          | Case (Var v, layout) when group w v <> None ->
              let words = List.concat (taken w v layout.case) in
              if words = [] then Plain layout.case else Object (true, Int (Int64.of_int layout.case) :: words, (find (node_of w.t v)).made_as)
          | Case (v, _) -> atom w v
          (* These never get back, and a group that is made only by them has no words. *)
          | StopNumbers _ | Runtime ("stop", _, _) | _ ->
              let es, rebuild = operands e in
              match rebuild (List.map (atom w) es) with
              | Op (IEqual, [ Int a; Int b ]) -> Int (if a = b then 1L else 0L)
              | Op (INotEqual, [ Int a; Int b ]) -> Int (if a = b then 0L else 1L)
              | e -> e))

(* Gives for each function also the groups that it has to do with, and `folds`. *)
let analyze fresh kinds by_address functions =
  let t = { kinds; fresh; nodes = Table.create 1024; results = Hashtbl.create 256; functions = Hashtbl.create 256; by_address; all = []; here = []; folds = false; makers = [] } in
  List.iter
    (fun (f : func) ->
      let n = node () in
      Hashtbl.replace t.functions f.name f;
      Hashtbl.replace t.results f.name n;
      t.all <- n :: t.all)
    functions;
  let one (f : func) =
    let gives = Hashtbl.find t.results f.name in
    t.here <- [ gives ];
    t.folds <- false;
    let result = if f.results = [ Ref ] then Some gives else None in
    let by_address = Hashtbl.mem t.by_address f.name || f.name = entry in
    if by_address then Option.iter make_whole result;
    List.iter
      (fun (v, kind) ->
        if kind = Ref then (
          let n = node_of t v in
          t.here <- n :: t.here;
          if by_address then make_whole n))
      f.params;
    flow t ~func:f ~by_address ~result f.body;
    (f, t.here, t.folds)
  in
  let functions = List.map one functions in
  let rec renewed n =
    let n = find n in
    if not (n.renewed || n.whole) then (
      n.renewed <- true;
      List.iter (fun (_, words) -> Array.iter (function Reference n -> renewed n | Number -> ()) words) n.parts)
  in
  Hashtbl.iter (fun _ n -> renewed n) t.results;
  let got (f : func) n = List.exists (fun (v, _) -> match Table.find_opt t.nodes v with Some own -> find own == find n | None -> false) f.params in
  List.iter (fun (n, f) -> if (not (find n).whole) && (not (find n).renewed) && got f n then renewed n) t.makers;
  (t, functions)

(* `given`: parameters with a mark, which their words get too. *)
let program ?(marks = false) ?shapes fresh kinds by_address ~given functions =
  let t, functions = analyze fresh kinds by_address functions in
  decide t.all;
  let w = { t; values = Table.create 64; names = Table.create 64; decided = 0; marks; shapes } in
  let one ((f : func), groups, folds) =
    (* Most functions have to do with nothing that is in words. *)
    if not (folds || List.exists in_words groups) then f
    else (
      (* A loop that was made a function of its own has the variables of the function around it, as parameters: they are other words here. *)
      Table.reset w.names;
      Table.reset w.values;
      let param (v, kind) =
        match group w v with
        | None -> [ (v, kind) ]
        | Some n ->
            let own = List.map (fun kind -> (named w kind, kind)) (kinds_of n) in
            Table.replace w.values v (List.map (fun (v, _) -> Var v) own);
            if Table.mem given v then List.iter (fun (v, _) -> Table.replace given v ()) own;
            tell_words w v;
            own
      in
      let gives = Hashtbl.find t.results f.name in
      let result = if f.results = [ Ref ] && in_words gives then Some (find gives) else None in
      let params = List.map param f.params in
      Option.iter
        (fun (told : shapes) ->
          let one (first, found) (v, _) own = (first + List.length own, match group w v with Some n -> found @ shaped n first | None -> found) in
          Hashtbl.replace told.of_params f.name (snd (List.fold_left2 one (0, []) f.params params));
          Option.iter (fun n -> Hashtbl.replace told.of_results f.name (shaped n 0)) result)
        shapes;
      let params = List.concat params in
      { f with params; results = (match result with Some n -> kinds_of n | None -> f.results); body = rewrite w ~result result f.body })
  in
  List.map one functions
