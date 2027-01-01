(* Tuples, records and cases that travel as their words, in registers, and are not made. Core to Core, between `Cases` and the counting.

   Values that flow into each other within a function form a group: the results of a function on all its ways out, or a variable and what it comes from. A group is in words if each
   value in it is made right there and nobody needs one whole. So nothing is put together again from its words, except in two places: where a function is called by its address, since
   there every value is one word, and where somebody needs a result whole that the function makes anew each time.

   What a call hands over or gives back is one group on both sides only if both are in words (`settle`). So one caller that needs a value whole, or has it only as an object, mostly
   costs the others nothing:
   - A parameter in words, and an object: the caller takes it apart for the call (`opened`). Not a tuple or a record, and not if the function reads the parameter and makes an object
     of that size, for which it can use the memory (`not_worth_it`): then it takes objects, and whoever has only the words makes one for the call.
   - A result in words, and somebody who needs it whole: then the function makes it, for all its callers. Only if it makes a new one each time anyway (`anew`) does it give the words,
     and whoever needs it whole puts it together: that one object would be made in any case.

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
let most_copies = 4 (* of a call, for the cases of what it gets *)
let few = 3 (* that cost no more than one, even if they are only handed on *)

(* As List.assoc_opt, which compares in general, through a call of C for each item. *)
let rec by_key (key : int) = function [] -> None | (own, found) :: rest -> if own = key then Some found else by_key key rest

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
  mutable needs : needed; (* these become whole if this one does *)
  mutable cases : int; (* how many its type has. 0: nobody asked which one it is *)
  mutable made : bool; (* is there a place that makes one? *)
  mutable decided : bool; (* `decide` made it whole, not only because something else is *)
  mutable walked : int; (* the last walk that came here, negative while it is still inside *)
  mutable gave_up : node list; (* the parts that `decide` made whole for this one, which had too many words or a part that nobody makes or reads *)
  mutable given_up : bool; (* it is such a part *)
  mutable for_nothing : bool; (* all that there is of it comes out of objects that are there anyway *)
  mutable plain : bool; (* some of it are cases without fields, which cost no object *)
  mutable from_outside : bool; (* somebody takes an object apart for it, so it may also be a case that is not among `parts` *)
}

and word = Number | Reference of node

(* No list: with 8,000 callers of one function that was copied each time when another one joined its group. *)
and needed = Nobody | One of node | Both of needed * needed

let product = -1

(* All that there are, for `settled`. *)
let created = ref []
let node () =
  let n = { up = None; whole = false; asked = false; renewed = false; parts = []; made_as = nowhere; kinds = None; counted = 0; listed = false; needs = Nobody; cases = 0; from_outside = false; made = false; decided = false; gave_up = []; given_up = false; for_nothing = false; plain = false; walked = 0 } in
  created := n :: !created;
  n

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
    List.iter (fun (_, words) -> Array.iter (function Reference n -> make_whole n | Number -> ()) words) n.parts;
    let needs = n.needs in
    n.needs <- Nobody;
    let rec all = function Nobody -> () | One n -> make_whole n | Both (a, b) -> all a; all b in
    all needs)

(* From here on `b` becomes whole if `a` does. *)
let needs a b =
  let a = find a in
  if a.whole then make_whole b else a.needs <- Both (One b, a.needs)

(* Of a whole one nobody asks anything more, so it stays alone. *)
let rec unify a b =
  let a = find a and b = find b in
  if a != b then
    if a.whole || b.whole then (make_whole a; make_whole b)
    else (
      b.up <- Some a;
      if b.asked then a.asked <- true;
      if b.renewed then a.renewed <- true;
      a.cases <- max a.cases b.cases;
      if b.plain then a.plain <- true;
      (match b.needs with Nobody -> () | more -> a.needs <- Both (more, a.needs));
      if a.made_as == nowhere then a.made_as <- b.made_as;
      List.iter (fun (key, words) -> merge a key words) b.parts)

(* The words of this case of `n`: those that are known, or these. *)
and merge n key words =
  let n = find n in
  match by_key key n.parts with
  | None ->
      if (key = product) <> List.for_all (fun (key, _) -> key = product) n.parts && n.parts <> [] then make_whole n;
      let n = find n in
      n.parts <- (key, words) :: n.parts;
      if n.whole then Array.iter (function Reference one -> make_whole one | Number -> ()) words
  | Some known ->
      let word_whole = function Reference one -> make_whole one | Number -> () in
      if Array.length known <> Array.length words then (make_whole n; Array.iter word_whole words)
      else Array.iter2 (fun a b -> match (a, b) with Reference a, Reference b -> unify a b | Number, Number -> () | _ -> make_whole n; word_whole b) known words

type maker = { target : node; by : func; its_size : int; (* in words *) reads : node list (* those parameters of which this function reads a part *) }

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
  mutable makers : maker list; (* where an object is made *)
  mutable handed : (node * node) list; (* what each call hands over, and the parameter *)
  read : unit Table.t; (* variables of which a part is read *)
  bound : exp Table.t; (* what the variables that are references stand for: those of one function *)
  mutable put_together : node list; (* what others give to a function that is called by its address, in the last place *)
  mutable returned : exp list; (* what this function gives back in the middle *)
  mutable given_back : (node * node * string) list; (* the result of a function, and what it becomes for this caller *)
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
  match by_key key (find n).parts with
  | Some words when fits words -> words
  | _ -> (
      let own = words_of_layout layout in
      merge n key own;
      (* Values of two types can be in one group: toArray gets streams with states of different types. It is whole then, and knows the words of only one of them. *)
      match by_key key (find n).parts with Some words when fits words -> words | _ -> own)

(* ---- 1. what flows where ---- *)

(* So many words are too many even if each part is an object. Known from the first look at one, since each function looks at all parts of its own parameter otherwise. *)
let is_too_large layout = layout.size - (if layout.always then 0 else 1) > most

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
        let own = if is_reference t v then (Table.replace t.bound v a; Some (node_of t v)) else None in
        go ~last:false own a;
        go ~last target b
    | If (a, b, c) ->
        (match a with Int _ -> t.folds <- true | _ -> ());
        go ~last:false None a; go ~last target b; go ~last target c
    | Block (_, a, b) -> go ~last target a; go ~last target b
    | Return a -> t.returned <- a :: t.returned; go ~last:true result a
    | Once (_, a, _) -> target_whole (); Option.iter make_whole result; go ~last:false result a
    | Object (case, words, mark) -> (
        match target with
        | None -> List.iter (whole_operand t) words
        | Some target ->
            let key, words = match words with Int n :: words when case -> (Int64.to_int n, words) | words -> (product, words) in
            let one = function Var v when is_reference t v -> Reference (node_of t v) | _ -> Number in
            let is_too_large = List.compare_length_with words most > 0 in
            t.makers <- { target; by = func; its_size = (List.length words + if key = product then 0 else 1); reads = [] } :: t.makers;
            if (find target).made_as == nowhere then (find target).made_as <- mark;
            if is_too_large then (make_whole target; List.iter (whole_operand t) words) else merge target key (Array.of_list (List.map one words)))
    | Plain n -> Option.iter (fun target -> (find target).plain <- true; merge target n [||]) target
    | Case (Var v, layout) -> (
        t.folds <- true;
        match target with
        | Some target when is_too_large layout -> make_whole target; make_whole (node_of t v)
        | Some target ->
            let from = node_of t v in
            let words = the_words from (key_of layout) layout in
            merge target (key_of layout) words;
            (* The words of what is whole already stay whole. *)
            if (find from).whole then Array.iter (function Reference n -> make_whole n | Number -> ()) words
        | None -> ())
    | Tag (Var v, cases) when is_reference t v ->
        let n = find (node_of t v) in
        n.asked <- true;
        n.cases <- max n.cases cases
    | Part (Var v, i, layout) ->
        let n = node_of t v in
        (find n).asked <- true;
        Table.replace t.read v ();
        if is_too_large layout then (make_whole n; Option.iter make_whole target)
        else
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
            match e with Var v -> t.handed <- (node_of t v, its) :: t.handed | _ -> ())
        in
        List.iter2 give es (Hashtbl.find t.functions f).params;
        let gives = Hashtbl.find t.results f in
        t.here <- gives :: t.here;
        (* A function that is called by its address puts together what it gets in the last place. *)
        if last && by_address then t.put_together <- gives :: t.put_together
        else Option.iter (fun target -> t.given_back <- (gives, target, f) :: t.given_back) target
    | Op ((IEqual | INotEqual), [ Int _; Int _ ]) -> t.folds <- true
    | _ ->
        List.iter (whole_operand t) (Cases.parts e);
        target_whole ()
  in
  go ~last:true result e

(* ---- 2. which groups are in words ---- *)

let is_product n = match (find n).parts with [ (key, _) ] -> key = product | _ -> false
let in_words n = not (find n).whole

(* The cases that nobody makes or reads here, but an object that is taken apart for this group can be one. Who asks which one it is gets the number. *)
let others n = if n.from_outside && not (is_product n) then List.filter (fun key -> by_key key n.parts = None) (List.init n.cases Fun.id) else []

(* What each function gives back. `anew`: those that make a new value on every way that gives one, by themselves or by such a function. So it costs no more objects if they give its
   words, and whoever needs it whole makes it. One that gives back what it got may have been handed an object that somebody made long ago.
   `carried`: what stands in such a new value without being new itself, as `o` in Ok(o). `through`: the functions whose results are, or stand in, that of this one. *)
type results = {
  anew : (string, unit) Hashtbl.t;
  carried : (string, node) Hashtbl.t;
  through : (string, string) Hashtbl.t;
  (* While the functions are looked at: *)
  callers : (string, string) Hashtbl.t; (* who gives back what this function gives *)
  refused : string Stack.t;
  mutable inside : (string * string * node) list; (* what stands in a new value and comes from a function *)
}

(* What `f` gives, right after `flow`. *)
let results_of t r (f : func) =
  let seen = Table.create 8 and seen_inside = Table.create 8 in
  let once seen v work = if not (Table.mem seen v) then (Table.replace seen v (); work ()) in
  (* A loop that was made a function of its own has variables of the function around it as parameters. *)
  let bound v = if by_key v f.params <> None then None else Table.find_opt t.bound v in
  let carry n = Hashtbl.add r.carried f.name n in
  (* `other`: this is not new. `call`: this function gives it. *)
  let rec value ~other ~call e =
    let go = value ~other ~call in
    match e with
    | Object (_, words, _) -> List.iter part words
    | Plain _ | Jump _ | Stop _ | StopNumbers _ | Runtime ("stop", _, _) | Return _ -> ()
    | Let (_, _, b) | Many (_, _, b) | Sure (_, b) -> go b
    | If (_, b, c) | Block (_, b, c) -> go b; go c
    | Case (a, _) -> go a
    | Call (g, _, _) -> Hashtbl.add r.through f.name g; call g
    | _ -> other e
  and whole e =
    let other = function
      | Var v when bound v <> None -> once seen v (fun () -> whole (Option.get (bound v)))
      | _ -> Stack.push f.name r.refused
    in
    value ~other ~call:(fun g -> Hashtbl.add r.callers g f.name) e
  and part = function
    | Var v when is_reference t v ->
        once seen_inside v (fun () ->
            let n = node_of t v in
            match bound v with
            | Some a -> value a ~call:(fun g -> r.inside <- (f.name, g, n) :: r.inside) ~other:(function Var _ as e -> part e | _ -> carry n)
            | None -> carry n)
    | _ -> ()
  in
  if f.results = [ Ref ] then (
    Hashtbl.replace r.anew f.name ();
    whole f.body;
    List.iter whole t.returned)

let all_results r =
  while not (Stack.is_empty r.refused) do
    let name = Stack.pop r.refused in
    if Hashtbl.mem r.anew name then (
      Hashtbl.remove r.anew name;
      List.iter (fun caller -> Stack.push caller r.refused) (Hashtbl.find_all r.callers name))
  done;
  List.iter (fun (f, g, n) -> if not (Hashtbl.mem r.anew g) then Hashtbl.add r.carried f n) r.inside

(* Those of the new results in which nothing else travels in words either, now that this is decided. *)
let all_new r =
  let found = Hashtbl.copy r.anew and users = Hashtbl.create 64 in
  Hashtbl.iter (fun f g -> Hashtbl.add users g f) r.through;
  let rec refuse f =
    if Hashtbl.mem found f then (
      Hashtbl.remove found f;
      List.iter refuse (Hashtbl.find_all users f))
  in
  Hashtbl.iter (fun f n -> if in_words n then refuse f) r.carried;
  found

(* A record can hold the same part twice, and that one too: so a walk goes through each only once. *)
let walks = ref 0
let new_walk () = incr walks; !walks

(* Can somebody take an object apart for this one? Only a case, and only if it is known how many there are: a record in words saves an object as well, but there are more words
   to hand on, and it is often there already. One that holds itself becomes whole anyway. `so_far`: it may yet become one group with one that somebody asks which case it is. *)
let can_be_opened ~so_far n =
  let walk = new_walk () in
  let rec go ~inside n =
    let n = find n in
    n.walked = walk
    || n.walked <> -walk
       && (n.cases > 0 || if is_product n then inside else so_far)
       && (
         n.walked <- -walk;
         let fits = List.for_all (fun (_, words) -> Array.for_all (function Reference part when in_words part -> go ~inside:true part | _ -> true) words) n.parts in
         n.walked <- walk;
         fits)
  in
  go ~inside:false n

(* Somebody takes an object apart for these, and for what stands in them. *)
let note_outside t =
  let rec outside n =
    let n = find n in
    if in_words n && not n.from_outside then (
      n.from_outside <- true;
      List.iter (fun (_, words) -> Array.iter (function Reference part -> outside part | Number -> ()) words) n.parts)
  in
  List.iter (fun (own, param) -> if not (in_words own) then outside param) t.handed

(* The parameters in words for which that does not pay:
   - Somebody takes an object apart for it, but the function would take it apart too, and makes an object of the same size, for which it could use the memory.
   - All get their values from objects that are there anyway, so none is saved. *)
let not_worth_it t results =
  let sizes n = List.filter_map (fun (key, words) -> if key = product then Some (Array.length words) else if words = [||] then None else Some (Array.length words + 1)) n.parts in
  let is_robbed size own = let n = find own in n.from_outside && in_words n && List.exists (Int.equal size) (sizes n) in
  let robbed = List.concat_map (fun m -> if in_words m.target then [] else List.filter (is_robbed m.its_size) m.reads) t.makers in
  List.iter (fun m -> (find m.target).made <- true) t.makers;
  let is_for_nothing (own, param) = if in_words param && (not (in_words own)) && not (find param).made then (let group = find param in group.for_nothing <- not group.plain; Some param) else None in
  (* What a function carries in a new value would be made again with each one, if its caller makes the object. *)
  let carried = ref [] and seen = Hashtbl.create 16 in
  let rec made_by_the_caller f =
    if not (Hashtbl.mem seen f) then (
      Hashtbl.replace seen f ();
      List.iter (fun n -> if in_words n then carried := n :: !carried) (Hashtbl.find_all results.carried f);
      List.iter made_by_the_caller (Hashtbl.find_all results.through f))
  in
  List.iter (fun (gives, target, f) -> if in_words gives && not (in_words target) then made_by_the_caller f) t.given_back;
  (* A function that is called by its address puts together what another one gives it. That cannot be a case of which nobody knows the words. *)
  let walk = new_walk () in
  let rec unknown n =
    let own = find n in
    if in_words own && own.walked <> walk then (
      own.walked <- walk;
      if others own <> [] then carried := n :: !carried
      else List.iter (fun (_, words) -> Array.iter (function Reference part -> unknown part | Number -> ()) words) own.parts)
  in
  List.iter unknown t.put_together;
  List.concat [ !carried; robbed; List.filter_map is_for_nothing t.handed ]

(* What calls hand over and give back. If both sides are in words, they are one group. Otherwise:
   - A parameter in words can get an object: the caller takes it apart, unless the function has a use for its memory. The other way round the caller would have to make one for
     each call.
   - A result in words can become an object, if the function makes a new one each time. The other way round it would be taken apart and perhaps put together again. *)
let settle t results =
  let is_new = Hashtbl.mem results.anew in
  List.iter (fun (gives, target, f) -> needs gives target; if not (is_new f) then needs target gives) t.given_back;
  List.iter (fun (own, param) -> needs param own) t.handed;
  (* Nobody can take the object apart for it. *)
  let is_stuck ~so_far (own, param) = (not (in_words own)) && in_words param && not (can_be_opened ~so_far param) in
  (* All of this before two groups become one. Otherwise it would hang on the order of the calls: whoever is one group with a part of such a parameter becomes whole with it.
     If a parameter can be opened, it stays so: what becomes whole does not stand in its way. *)
  let rec make_stuck_whole handed =
    if List.fold_left (fun changed one -> is_stuck ~so_far:true one && (make_whole (snd one); true) || changed) false handed then make_stuck_whole handed
  in
  make_stuck_whole (List.filter (fun (_, param) -> in_words param && not (can_be_opened ~so_far:true param)) t.handed);
  (* Once for each is enough: then both are one group, or one of them is whole, and that stays so. *)
  let one_group a b = if in_words a && in_words b && find a != find b then unify a b in
  List.iter (fun (gives, target, _) -> one_group gives target) t.given_back;
  List.iter (fun (own, param) -> one_group own param) t.handed;
  match List.filter (is_stuck ~so_far:false) t.handed with
  | [] -> note_outside t; []
  | stuck -> List.map snd stuck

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
      let is_there i = others n = [] && List.for_all (fun kinds -> List.nth_opt kinds i = Some Ref) references in
      (Raw :: List.init (largest numbers) (fun _ -> Raw)) @ List.init (largest references) (fun i -> if is_there i then Ref else Maybe)

let size n = try List.length (kinds_of n) with Large -> most + 1

let note_renewed t =
  let rec renewed n =
    let n = find n in
    if not (n.renewed || n.whole) then (
      n.renewed <- true;
      List.iter (fun (_, words) -> Array.iter (function Reference n -> renewed n | Number -> ()) words) n.parts)
  in
  Hashtbl.iter (fun _ n -> renewed n) t.results;
  let got (f : func) n = List.exists (fun (v, _) -> match Table.find_opt t.nodes v with Some own -> find own == find n | None -> false) f.params in
  List.iter (fun { target = n; by; _ } -> if (not (find n).whole) && (not (find n).renewed) && got by n then renewed n) t.makers

let decide nodes =
  let changed = ref true and nodes = ref nodes in
  let whole ?of_ n =
    let n = find n in
    if in_words n then (
      if of_ = None then n.decided <- true else n.given_up <- true;
      make_whole n;
      changed := true);
    (* Several can hold the same one and give it up in the same step. If only the first of them knew, `settled` would need a round for each. *)
    match of_ with Some holder when n.given_up -> holder.gave_up <- n :: holder.gave_up | _ -> ()
  in
  let each f = List.iter (fun n -> if in_words n then f n) !nodes in
  (* What nobody takes apart is not made for nothing: its words would only be put aside. *)
  each (fun n -> if (find n).parts = [] || (not (find n).asked) || not !on then whole n);
  (* A part that is neither made nor read anywhere has no variable, so it is not among `nodes`: Err((n, text)) of a function that gives only Ok, with a caller that asks for n. *)
  each (fun n -> List.iter (fun (_, words) -> Array.iter (function Reference part when (find part).parts = [] -> whole ~of_:(find n) part | _ -> ()) words) (find n).parts);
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
      List.iter (fun (_, words) -> Array.iter (function Reference part when in_words part && not (List.memq (find part) !seen) -> one n (in_case || not (is_product part)) (find part) | _ -> ()) words) parts
    and one holder in_case part =
      seen := part :: !seen;
      if List.exists (fun (_, words) -> Array.exists (function Reference part -> in_words part | Number -> false) words) part.parts then go in_case part
      else match !best with Some (_, largest) when (in_case, size part) < largest -> () | _ -> if size part > 1 then best := Some ((part, find holder), (in_case, size part))
    in
    go false n;
    Option.map fst !best
  in
  while !changed do
    changed := false;
    (* `nodes` stand in the order of a hash table, which is another one after each edit. So all that a step changes is found before it changes anything. *)
    let those test = List.filter (fun n -> in_words n && test n) !nodes in
    let has_inner test n = List.exists (fun (_, words) -> Array.exists (function Reference n -> in_words n && test n | Number -> false) words) (find n).parts in
    let one n = match largest_part n with Some (part, holder) -> (part, Some holder) | None -> (n, None) in
    let give_up room test = List.iter (fun (n, of_) -> whole ?of_ n) (List.map one (those (fun n -> size n > room && test n))) in
    give_up few (fun n -> not (find n).renewed);
    (* The innermost first: with an object in it, the one around it may fit. *)
    if not !changed then give_up most (fun n -> not (has_inner (fun part -> size part > most) n))
  done

(* Of a group as it was before that. *)
type was = { up : node option; asked : bool; renewed : bool; plain : bool; parts : (int * word array) list; made_as : mark; cases : int }

(* Where a call hands over or gives back a value, `settle` makes one group of both sides if both are in words. If `decide` finds that one side becomes an object, for example as a
   part of a record with too many words, the other one need not. So all is put back to where nothing was one group yet, but now with what was found. *)
let rounds = ref 0 (* of the last program: for the tests *)
let most_rounds = ref 40

let settled t results =
  let is_new = Hashtbl.mem results.anew in
  rounds := 0;
  (* Only what may still be in words. *)
  let before = ref [] in
  let leave_out () =
    before := List.filter (fun (n, _) -> in_words n) !before;
    t.all <- List.filter in_words t.all;
    t.handed <- List.filter (fun (own, param) -> in_words own || in_words param) t.handed;
    t.makers <- List.filter (fun m -> in_words m.target || List.exists in_words m.reads) t.makers;
    t.given_back <- List.filter (fun (gives, target, _) -> in_words gives || in_words target) t.given_back
  in
  let put_back () =
    let one ((n : node), (was : was)) =
      n.up <- was.up; n.whole <- false; n.asked <- was.asked; n.renewed <- was.renewed; n.parts <- was.parts; n.made_as <- was.made_as; n.kinds <- None; n.counted <- 0;
      n.listed <- false; n.needs <- Nobody; n.cases <- was.cases; n.from_outside <- false; n.made <- false; n.decided <- false; n.gave_up <- []; n.given_up <- false; n.for_nothing <- false; n.plain <- was.plain
    in
    List.iter one !before;
    incr time
  in
  (* These are whole from the beginning. So is what nobody asks for, or nobody makes: with more that is whole fewer values become one group, so that stays as it is. That holds
     for all in a group that is `for_nothing`: else a value that goes through 800 functions would need 800 rounds, one for each. *)
  let again found go =
    let is_settled (group : node) = group.parts = [] || (not group.asked) || group.for_nothing in
    let found = List.filter_map (fun (n, _) -> if is_settled (find n) then Some n else None) !before |> List.rev_append found in
    put_back ();
    let found = List.filter in_words found in
    assert (found <> []);
    List.iter make_whole found;
    leave_out ();
    go ()
  in
  (* Each round makes more values whole, so there is an end, but a round for each value would be the square of the program. The largest programs here need 10. After so many, both
     sides of each call are one group, whether that is good or not: then nothing is left that another round could find. *)
  let at_last () =
    List.iter (fun (gives, target, _) -> unify gives target) t.given_back;
    List.iter (fun (own, param) -> unify own param) t.handed;
    note_renewed t;
    decide t.all
  in
  let rec go () =
    incr rounds;
    if !rounds > !most_rounds then at_last () else
    match match settle t results with [] -> not_worth_it t results | stuck -> stuck with
    | _ :: _ as found -> again found go
    | [] -> (
        note_renewed t;
        let boundaries = List.filter in_words (List.rev_append (List.filter_map (fun (gives, _, f) -> if is_new f then Some gives else None) t.given_back) (List.map snd t.handed)) in
        decide t.all;
        let is_hurt n = not (in_words n || (find n).decided) in
        match not_worth_it t results with
        | [] when not (List.exists is_hurt boundaries) -> ()
        | late ->
            let one found (n, (was : was)) =
              if was.up <> None then found
              else
                let group = find n in
                if group.decided then n :: found
                else
                  let is_given_up part = List.memq (find part) group.gave_up in
                  let part found = function Reference part when is_given_up part -> part :: found | _ -> found in
                  List.fold_left (fun found (_, words) -> Array.fold_left part found words) found was.parts
            in
            again (List.fold_left one late !before) go)
  in
  let kept (n : node) = { up = n.up; asked = n.asked; renewed = n.renewed; plain = n.plain; parts = n.parts; made_as = n.made_as; cases = n.cases } in
  before := List.filter_map (fun n -> if in_words n then Some (n, kept n) else None) !created;
  leave_out ();
  go ()

(* ---- 3. words in place of objects ---- *)

type words = {
  t : t;
  values : (exp list) Table.t; (* the words of a variable that is in words *)
  names : exp Table.t; (* other variables that are such a word *)
  mutable decided : int; (* tests whose answer is known *)
  marks : bool; (* what goes away leaves a mark *)
  shapes : shapes option; (* to be filled in *)
  types : Opened_as.t option; (* for the shapes *)
  anew : (string, unit) Hashtbl.t; (* functions whose result is new, with all that stands in it *)
  (* All the others only if somebody wants the shapes. *)
  are_new : bool Table.t; (* what is known of the variables of this function *)
  stand_for : exp Table.t; (* and what they stand for *)
  told : (node * bool * shaped list) list Table.t; (* what `shaped` has found, by the group in Opened_as: most values of a program have one of a few types *)
  mutable params : (int * kind) list;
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
  let words = List.map leaves (Array.to_list (Option.value (by_key key n.parts) ~default:[||])) in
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
    match by_key i given with
    | Some e -> e
    | None when key <> product && i = 0 -> Int (Int64.of_int key)
    | None -> Int 0L
  in
  k (List.mapi word all)

(* All shapes of a value of this group: the values of its numbers of cases, and its words that are objects, each with its group in Opened_as (`its` is that of the value). `is_new`: it was made here, so it is a case that somebody here knows. A case in a case has its number only where the outer one is there;
   its place is another number, or 0, in the others. *)
let rec shapes_in ~is_new ~its n =
  let n = find n in
  let one (key, words) =
    let types = Opened_as.words its key in
    let with_word (i, shapes) (word, places) =
      let its = Option.bind types (fun all -> all.(i)) in
      ( i + 1,
      match (word, places) with
      | Number, _ -> shapes
      | Reference part, _ when in_words part ->
          let at = Array.of_list places in
          let moved (numbers, objects) = (List.map (fun (i, value) -> (at.(i), value)) numbers, List.map (fun (i, its) -> (at.(i), its)) objects) in
          let own = List.map moved (shapes_in ~is_new ~its part) in
          List.concat_map (fun (numbers, objects) -> List.map (fun (more, others) -> (numbers @ more, objects @ others)) own) shapes
      | Reference _, _ -> List.map (fun (numbers, objects) -> (numbers, objects @ List.map (fun i -> (i, its)) places)) shapes )
    in
    let start = if key = product then ([], []) else ([ (0, Int64.of_int key) ], []) in
    snd (List.fold_left with_word (0, [ start ]) (List.combine (Array.to_list words) (fst (arranged n key))))
  in
  List.concat_map one n.parts @ List.map (fun key -> ([ (0, Int64.of_int key) ], [])) (if is_new then [] else others n)

(* The cases among the words of this value, which stand from `first` on. The parts of a tuple stand one behind the other, so each is a value of its own. *)
let rec shaped ~is_new ~its n first =
  let n = find n in
  match n.parts with
  | [ (key, words) ] when key = product ->
      let types = Opened_as.words its key in
      let one (i, first, found) = function
        | Reference part when in_words part ->
            let its = Option.bind types (fun all -> all.(i)) in
            (i + 1, first + List.length (kinds_of part), List.rev_append (shaped ~is_new ~its part first) found)
        | _ -> (i + 1, first + 1, found)
      in
      let _, _, found = Array.fold_left one (0, first, []) words in
      List.rev found
  | _ ->
      let all = Array.of_list (kinds_of n) in
      let shape (numbers, objects) =
        let objects = List.sort (fun (i, _) (j, _) -> Int.compare i j) objects in
        let opened = List.filter_map (fun (i, its) -> Option.map (fun all -> (i, all)) (Option.bind its Opened_as.layouts)) objects in
        { numbers; there = List.filter_map (fun (i, _) -> if all.(i) = Maybe then Some i else None) objects; opened }
      in
      [ { first; last = first + Array.length all - 1; shapes = List.map shape (shapes_in ~is_new ~its n) } ]

(* Is this value new, with all that stands in it in words? *)
let rec is_new w e =
  match e with
  | Object (_, words, _) -> List.for_all (function Var v when is_reference w.t v && group w v <> None -> is_new w (Var v) | _ -> true) words
  | Plain _ | Jump _ | Stop _ | StopNumbers _ | Runtime ("stop", _, _) | Return _ -> true
  | Let (v, a, b) -> Table.replace w.stand_for v a; is_new w b
  | Many (_, _, b) | Sure (_, b) -> is_new w b
  | If (_, b, c) | Block (_, b, c) -> is_new w b && is_new w c
  | Case (a, _) -> is_new w a
  | Call (g, _, _) -> Hashtbl.mem w.anew g
  | Var v -> (
      match Table.find_opt w.are_new v with
      | Some known -> known
      | None ->
          let found = by_key v w.params = None && match Table.find_opt w.stand_for v with Some a -> is_new w a | None -> false in
          Table.replace w.are_new v found;
          found)
  | _ -> false

(* For a value whose words begin at `first`. *)
let shaped_once w ~is_new ~its n first =
  let n = find n and key = match its with Some its -> Opened_as.group its | None -> -1 in
  let known = Option.value (Table.find_opt w.told key) ~default:[] in
  let all =
    match List.find_opt (fun (other, was_new, _) -> other == n && was_new = is_new) known with
    | Some (_, _, all) -> all
    | None -> let all = shaped ~is_new ~its n 0 in Table.replace w.told key ((n, is_new, all) :: known); all
  in
  if first = 0 then all else List.map (fun one -> { one with first = one.first + first; last = one.last + first }) all

let type_of w v = Option.bind w.types (fun all -> Opened_as.of_variable all v)
let type_given w f = Option.bind w.types (fun all -> Opened_as.of_result all f)
let tell_many w ~is_new ~its n vs = Option.iter (fun shapes -> match shaped_once w ~is_new ~its n 0 with [] -> () | all -> Hashtbl.replace shapes.of_many (List.hd vs) all) w.shapes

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

(* The object of these words: for one who knows only a function's address, or who needs a result whole that comes in words. *)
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

(* The words of the group `n`, out of the object `x` of its type, for the call that `k` makes. It stands behind the test of each case, `copies` times at most: there the words are
   lent by the object. If they came out of the `If` as a value, that would have to hold them, and drop them behind the call. *)
let rec opened w ~copies ~its n x k =
  let n = find n in
  let of_case key words k =
    let layout = { size = Array.length words + (if key = product then 0 else 1); always = key = product; case = (if key = product then 0 else key); refs = [||] } in
    let is_there = function Reference _ -> true | Number -> false in
    let layout = { layout with refs = Array.append (if key = product then [||] else [| false |]) (Array.map is_there words) } in
    let from = if key = product then 0 else 1 in
    let rec go i found =
      if i = Array.length words then k (List.rev found)
      else
        let v = named w (if is_there words.(i) then Ref else Raw) in
        let rest = match words.(i) with Reference part when in_words part -> opened w ~copies ~its:(Option.bind (Opened_as.words its key) (fun all -> all.(i))) part (Var v) (fun own -> go (i + 1) (own :: found)) | _ -> go (i + 1) ([ Var v ] :: found) in
        Let (v, Part (x, i + from, layout), rest)
    in
    go 0 []
  in
  match n.parts with
  | [ (key, words) ] when key = product -> of_case key words (fun leaves -> k (List.concat leaves))
  | _ -> (
      let case = named w Raw and all = kinds_of n in
      let nothing = List.mapi (fun i _ -> if i = 0 then Var case else Int 0L) all in
      Let
        ( case,
          Tag (x, n.cases),
          match List.filter (fun (_, words) -> words <> [||]) (List.sort (fun (a, _) (b, _) -> Int.compare a b) n.parts) with
          | [] -> k nothing
          | with_words ->
              let chosen k =
                let one (key, words) = of_case key words (fun leaves -> filled n key leaves k) in
                let rec cases = function
                  | [] -> k nothing
                  | [ last ] when List.length with_words = n.cases -> one last
                  | ((key, _) as first) :: rest -> If (Op (IEqual, [ Var case; Int (Int64.of_int key) ]), one first, cases rest)
                in
                cases with_words
              in
              let ways = min n.cases (List.length with_words + 1) in
              if !copies * ways <= most_copies then (copies := !copies * ways; chosen k)
              else
                let vs = List.map (named w) all in
                tell_many w ~is_new:false ~its n vs;
                Many (vs, chosen (fun words -> Words words), k (List.map (fun v -> Var v) vs))))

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
      if w.shapes <> None && is_reference w.t v then Table.replace w.stand_for v a;
      match group w v with
      | Some n -> (
          match made_here w n a with
          | Some give -> give (fun words -> Table.replace w.values v words; tell_words w v; go target b)
          | None ->
              let vs = List.map (named w) (kinds_of n) in
              Table.replace w.values v (List.map (fun v -> Var v) vs);
              tell_words w v;
              tell_many w ~is_new:(w.shapes <> None && is_new w a) ~its:(type_of w v) n vs;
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
      let gives = Hashtbl.find w.t.results f in
      let copies = ref 1 in
      let rec hand_over done_ es params k =
        match (es, params) with
        | e :: es, (param, _) :: params -> (
            match (e, group w param) with
            | Var v, Some _ when group w v <> None -> hand_over (words_of w v :: done_) es params k
            | Var _, Some n -> opened w ~copies ~its:(type_of w param) n (atom w e) (fun words -> hand_over (words :: done_) es params k)
            | _ -> hand_over ([ atom w e ] :: done_) es params k)
        | _ -> k (Call (f, List.concat (List.rev done_), pos))
      in
      hand_over [] es (Hashtbl.find w.t.functions f).params @@ fun call ->
      match target with
      | None when (Hashtbl.find w.t.functions f).results = [ Ref ] && in_words gives ->
          let vs = List.map (named w) (kinds_of gives) in
          tell_many w ~is_new:(Hashtbl.mem w.anew f) ~its:(type_given w f) gives vs;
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
  let t = { kinds; fresh; nodes = Table.create 1024; results = Hashtbl.create 256; functions = Hashtbl.create 256; by_address; all = []; here = []; folds = false; makers = []; handed = []; given_back = []; read = Table.create 64; bound = Table.create 16; returned = []; put_together = [] } in
  List.iter
    (fun (f : func) ->
      let n = node () in
      Hashtbl.replace t.functions f.name f;
      Hashtbl.replace t.results f.name n;
      t.all <- n :: t.all)
    functions;
  let results = { anew = Hashtbl.create 64; carried = Hashtbl.create 64; through = Hashtbl.create 64; callers = Hashtbl.create 64; refused = Stack.create (); inside = [] } in
  let one (f : func) =
    let gives = Hashtbl.find t.results f.name in
    let before = t.makers in
    t.returned <- [];
    Table.reset t.bound;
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
    results_of t results f;
    let reads = List.filter_map (fun (v, _) -> if Table.mem t.read v then Table.find_opt t.nodes v else None) f.params in
    let rec with_reads all = if all == before then before else match all with m :: rest -> { m with reads } :: with_reads rest | [] -> [] in
    if reads <> [] then t.makers <- with_reads t.makers;
    (f, t.here, t.folds)
  in
  let functions = List.map one functions in
  all_results results;
  (t, functions, results)

(* `given`: parameters with a mark, which their words get too. *)
let program ?(marks = false) ?shapes fresh kinds by_address ~given functions =
  created := [];
  let types = Option.map (fun _ -> Opened_as.read kinds functions) shapes in
  let t, functions, results = analyze fresh kinds by_address functions in
  settled t results;
  created := [];
  let w = { t; values = Table.create 64; names = Table.create 64; decided = 0; marks; shapes; types; anew = all_new results; are_new = Table.create 64; stand_for = Table.create 64; told = Table.create 64; params = [] } in
  let one ((f : func), groups, folds) =
    (* Most functions have to do with nothing that is in words. *)
    if not (folds || List.exists in_words groups) then f
    else (
      (* A loop that was made a function of its own has the variables of the function around it, as parameters: they are other words here. *)
      Table.reset w.names;
      Table.reset w.values;
      Table.reset w.are_new;
      Table.reset w.stand_for;
      w.params <- f.params;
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
          let one (first, found) (v, _) own = (first + List.length own, match group w v with Some n -> found @ shaped_once w ~is_new:false ~its:(type_of w v) n first | None -> found) in
          Hashtbl.replace told.of_params f.name (snd (List.fold_left2 one (0, []) f.params params));
          Option.iter (fun n -> Hashtbl.replace told.of_results f.name (shaped_once w ~is_new:(Hashtbl.mem w.anew f.name) ~its:(type_given w f.name) n 0)) result)
        shapes;
      let params = List.concat params in
      { f with params; results = (match result with Some n -> kinds_of n | None -> f.results); body = rewrite w ~result result f.body })
  in
  List.map one functions
