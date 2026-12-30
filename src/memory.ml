(* Who holds which object, and when it is freed. Core to Core, for one function after the other.

   Every object has a count. A variable *owns* its object if one of the counted holders is this variable. Then it has to hand
   the object on exactly once: to a function that takes it over, into another object, as the result, or to `Drop`. A variable
   that does not own its object is *borrowed*: somebody else keeps it alive for long enough.

   1. `norm`: every operation gets a name, so that its operands are variables or numbers. Then `Cases` brings the arms of a match to where the
      case is made. `share`: a part that is read twice has one name.
   2. `annotate`: what each piece uses, what it hands on, and the sizes of the objects that it makes.
   3. `infer`: which parameters does a function take over? Those that it hands on. It borrows the others.
   4. `go`: puts Dup, Drop, Open, Reuse and Release into the code.

   An array is written in place only if it has one holder. So a record must not hold an array while a function writes to it, if nobody reads
   the array there again: `match put(state.store) …  Ok(store) → ⟨..state, store⟩`. Then the record is taken apart before the call, and
   its other parts wait as variables of their own. This happens where a part is read (`bind`) or, if the part has had its name for longer or the
   record is needed whole on another way, right in front of what the part is handed to (`apart`). *)

open Core
module S = Set.Make (Int)
module M = Map.Make (Int)

type tables = {
  kinds : kind Table.t; (* of all variables *)
  results : (string, kind list) Hashtbl.t;
  by_address : (string, unit) Hashtbl.t; (* functions that are called by their address *)
  modes : (string, bool array) Hashtbl.t; (* which parameters a function takes over *)
  writes : (string, bool array) Hashtbl.t; (* and in which it may write to an array *)
  parents : (int option) Table.t; (* a part of what? None: it stands in the program itself, as a text *)
  origins : (int * layout) Table.t; (* which word of its parent, if that is no array *)
  layouts : layout Table.t; (* of the objects behind a variable, one or more *)
  early : unit Table.t; (* numbers that were read in front of a call: see `early` *)
  mutable gone : int; (* arms that `share` found to be never reached *)
  unsure : unit Table.t; (* words of a case that may be of another one, but not behind their `Sure` *)
  fresh : unit -> int;
}

let is_reference t v = is_object (Table.find t.kinds v)

(* A use is a variable and what of it: all, the number of its case, or one part. *)
let room = 1 lsl 30
let code v what = (v * room) + what
let whole = 0
let tag = room - 1
let part i = i + 1

(* Stands in the program itself, so it is always there. *)
let is_static = function Str _ | Message _ | Plain _ | Closure (_, [], _) -> true | _ -> false

(* ---- 1. names for everything ---- *)

(* Which operands an operation takes over. *)
let takes t e =
  let es, _ = operands e in
  match e with
  | Call (f, _) -> Array.to_list (Hashtbl.find t.modes f)
  | Runtime (f, _, _) ->
      let modes, _ = runtime f in
      List.mapi (fun i _ -> match List.nth_opt modes i with Some mode -> mode | None -> false) es
  | Closure _ | Apply _ | Object _ | Words _ | Array _ -> List.map (fun _ -> true) es
  | _ -> List.map (fun _ -> false) es

(* Which arguments may be an array that is written to, or hold one. An unknown function may do so with all. *)
let writes_to t e =
  match e with
  | Call (f, _) -> Array.to_list (Hashtbl.find t.writes f)
  | Runtime (f, es, _) -> ( match runtime f with true :: _, _ -> List.mapi (fun i _ -> i = 0) es | _ -> List.map (fun _ -> false) es)
  | Apply (_, es, _) -> false :: List.map (fun _ -> true) es
  | _ -> List.map (fun _ -> false) (fst (operands e))

let rec norm t names e =
  match e with
  | Var v -> ( match M.find_opt v names with Some other -> Var other | None -> e)
  | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ -> e
  | If (a, b, c) -> If (norm t names a, norm t names b, norm t names c)
  | Block (l, a, b) -> Block (l, norm t names a, norm t names b)
  | Return a -> Return (norm t names a)
  | Once (name, a, k) -> Once (name, norm t names a, k)
  | Let (v, a, b) ->
      let rec unfold = function
        | Let (w, x, y) -> Let (w, x, unfold y)
        | Var w -> norm t (M.add v w names) b
        | value -> Let (v, value, norm t names b)
      in
      unfold (norm t names a)
  | _ ->
      let es, rebuild = operands e in
      let rec go es k =
        match es with
        | [] -> k []
        | e :: rest -> (
            match norm t names e with
            | (Var _ | Int _) as atom -> go rest (fun es -> k (atom :: es))
            | value ->
                let rec unfold = function
                  | Let (w, x, y) -> Let (w, x, unfold y)
                  | (Var _ | Int _) as atom -> go rest (fun es -> k (atom :: es))
                  | value ->
                      let v = t.fresh () in
                      Let (v, value, go rest (fun es -> k (Var v :: es)))
                in
                unfold value)
      in
      go es (fun es ->
          match rebuild es with
          | (Part _ | Item _) as value ->
              let v = t.fresh () in
              Let (v, value, Var v)
          | value -> value)

(* What nobody needs whole is not made: `match (a, b)`, `(c, d) ← (b, a)`. If an object is only asked for its words, whoever asks gets the word itself.
   One that is needed whole on some way is made: with its words under other names besides, an array in it would have two holders.
   The tests of its case are decided here, and what is never reached goes away: an arm for another case asks for words that are not there, or that
   are something else. *)
let rec not_made t e =
  let made = Table.create 8 and needed = Table.create 32 in
  let rec look e =
    match e with
    | Var v -> Table.replace needed v ()
    | Part (Var _, _, _) | Tag (Var _) -> ()
    | Let (v, (Object (_, words, _) as a), b) -> Table.replace made v words; look a; look b
    | _ -> List.iter look (Cases.parts e)
  in
  look e;
  Table.iter (fun v () -> Table.remove made v) needed;
  if Table.length made = 0 then e
  else
    let names = Table.create 8 and decided = ref 0 in
    let atom = function Var v as e -> Option.value (Table.find_opt names v) ~default:e | e -> e in
    let word v i = atom (List.nth (Table.find made v) i) in
    let rec go e =
      match e with
      | Let (v, _, b) when Table.mem made v -> go b
      | Let (w, Part (Var v, i, _), b) when Table.mem made v -> Table.replace names w (word v i); go b
      | Let (w, a, b) -> ( match go a with Int _ as a -> Table.replace names w a; go b | a -> Let (w, a, go b))
      | If (a, b, c) -> (
          match go a with
          | Int n -> incr decided; go (if n = 0L then c else b)
          | a -> let b = go b in If (a, b, go c))
      | Block (l, a, b) ->
          let before = !decided in
          let a = go a in
          if !decided > before && not (Cases.jumps_to l a) then a else Block (l, a, go b)
      | Return a -> Return (go a)
      | Once (name, a, k) -> Once (name, go a, k)
      | Tag (Var v) when Table.mem made v -> word v 0
      | Var _ -> atom e
      | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ -> e
      | _ -> let es, rebuild = operands e in (
          match rebuild (List.map atom es) with
          | Op (IEqual, [ Int a; Int b ]) -> Int (if a = b then 1L else 0L)
          | Op (INotEqual, [ Int a; Int b ]) -> Int (if a = b then 0L else 1L)
          | e -> e)
    in
    let e = go e in
    (* One in the other: the inner one may be needed no more. *)
    not_made t (if !decided > 0 then norm t M.empty e else e)

(* What is so if this test holds: which number or case (`code v tag`) is which one. *)
let rec facts test =
  match test with
  | Op (IEqual, [ Var v; Int n ]) -> [ (code v whole, n) ]
  | Let (v, Tag (Var x), Op (IEqual, [ Var w; Int n ])) when v = w -> [ (code x tag, n) ]
  | If (a, b, Int 0L) -> facts a @ facts b
  | _ -> []

(* `known`: the parts that have a name at this place. `is`: the cases that are known here. An arm for another case goes away: what is a number in the
   one may be an object in the other, and they would get the same name. *)
let rec share t is known names e =
  let atom = function Var v -> Var (match M.find_opt v names with Some other -> other | None -> v) | e -> e in
  match e with
  | Let (v, (Part (x, i, layout) as part), b) -> (
      let x = atom x in
      match x with
      | Var own -> (
          match M.find_opt own known with
          | Some parts when List.mem_assoc i parts -> share t is known (M.add v (List.assoc i parts) names) b
          | _ when not (is_ref layout i || Table.mem t.early v) -> Let (v, Part (x, i, layout), share t is known names b)
          | parts -> Let (v, Part (x, i, layout), share t is (M.add own ((i, v) :: Option.value parts ~default:[]) known) names b))
      | _ -> Let (v, share t is known names part, share t is known names b))
  | Let (v, a, b) -> Let (v, share t is known names a, share t is known names b)
  | Many (vs, a, b) -> Many (vs, share t is known names a, share t is known names b)
  | Sure (vs, a) -> Sure (vs, share t is known names a)
  | If (a, b, c) -> (
      let a = share t is known names a in
      let found = facts a in
      let other (what, n) = match M.find_opt what is with Some m -> m <> n | None -> false in
      let same (what, n) = M.find_opt what is = Some n in
      match a with
      | Int n -> t.gone <- t.gone + 1; share t is known names (if n = 0L then c else b)
      | _ when List.exists other found ->
          t.gone <- t.gone + 1;
          let c = share t is known names c in
          (* `f(n) ∧ k = 2` where k is known to be 1: f may stop, or have an effect. *)
          if Cases.calm a && not (Cases.exists (function Jump _ -> true | _ -> false) a) then c else Let (t.fresh (), a, c)
      | (Op _ | Let _) when found <> [] && List.for_all same found -> t.gone <- t.gone + 1; share t is known names b
      | _ -> If (a, share t (List.fold_left (fun is (what, n) -> M.add what n is) is found) known names b, share t is known names c))
  | Block (l, a, b) ->
      let before = t.gone in
      let a = share t is known names a in
      if t.gone > before && not (Cases.jumps_to l a) then a else Block (l, a, share t is known names b)
  | Return a -> Return (share t is known names a)
  | Once (name, a, k) -> Once (name, share t is known names a, k)
  | Var _ -> atom e
  | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ -> e
  | _ ->
      let es, rebuild = operands e in
      rebuild (List.map atom es)

(* A record in a record that is taken apart in a branch and again behind it is read once, in front of both: `apart` has to see that it is the
   same one. Gives also what the piece reads that way: the variable and the word, and the layout. *)
let in_front t e =
  let moved = ref false in
  let without v reads = M.filter (fun c _ -> c / room <> v) reads in
  let both = M.union (fun _ layout _ -> Some layout) in
  (* What two pieces read that run one after the other. *)
  let before a b e =
    if M.is_empty a || M.is_empty b then e
    else
      M.fold
        (fun c layout e ->
          if M.mem c b then (
            moved := true;
            Let (t.fresh (), Part (Var (c / room), (c mod room) - 1, layout), e))
          else e)
        a e
  in
  (* `inner`: the variables that are taken apart in turn. *)
  let rec go e =
    match e with
    | Let (v, Part (Var x, i, layout), b) ->
        let b, reads, inner = go b in
        let reads = without v reads in
        let reads = if layout.always && is_ref layout i && S.mem v inner then M.add (code x (part i)) layout reads else reads in
        (Let (v, Part (Var x, i, layout), b), reads, S.add x inner)
    | Let (v, a, b) ->
        let a, in_a, inner_a = go a in
        let b, in_b, inner_b = go b in
        let in_b = without v in_b in
        (before in_a in_b (Let (v, a, b)), both in_a in_b, S.union inner_a inner_b)
    | Sure (vs, a) ->
        let a, reads, inner = go a in
        (Sure (vs, a), List.fold_left (fun reads v -> without v reads) reads vs, inner)
    | Many (vs, a, b) ->
        let a, in_a, inner_a = go a in
        let b, in_b, inner_b = go b in
        let in_b = List.fold_left (fun reads v -> without v reads) in_b vs in
        (before in_a in_b (Many (vs, a, b)), both in_a in_b, S.union inner_a inner_b)
    | If (a, b, c) ->
        let a, in_a, inner_a = go a in
        let b, in_b, inner_b = go b in
        let c, in_c, inner_c = go c in
        let behind = both in_b in_c in
        (before in_a behind (If (a, b, c)), both in_a behind, S.union inner_a (S.union inner_b inner_c))
    | Block (l, a, b) ->
        let a, in_a, inner_a = go a in
        let b, in_b, inner_b = go b in
        (before in_a in_b (Block (l, a, b)), both in_a in_b, S.union inner_a inner_b)
    | Return a ->
        let a, reads, inner = go a in
        (Return a, reads, inner)
    | Once (name, a, k) ->
        let a, reads, inner = go a in
        (Once (name, a, k), reads, inner)
    | _ -> (e, M.empty, S.empty)
  in
  let e, _, _ = go e in
  (e, !moved)

(* A number in a record that a function gets, read behind the call: `vars ← write(s.vars, i)  if vars.used > s.vars.used then …`. Then the record
   would have two holders during the call, only for this number, and the array in it would be copied. So the number is read in front of the call, if
   nothing else of the record is needed behind it. To read a word of a record cannot fail and has no effect. *)
let early t e =
  let moved = ref false in
  let both = M.union (fun _ a b -> Some (a @ b)) in
  let rec only_numbers y e =
    match e with
    | Var v -> v <> y
    | Part (Var _, i, layout) when layout.always && not (is_ref layout i) -> true
    | _ -> List.for_all (only_numbers y) (Cases.parts e)
  in
  (* Gives also which numbers of which records the piece reads. *)
  let rec go e =
    match e with
    | Let (v, (Part (Var y, i, layout) as part), b) when layout.always && not (is_ref layout i) ->
        let b, reads = go b in
        (Let (v, part, b), both (M.singleton y [ (i, layout) ]) reads)
    | Let (_, a, b) | Many (_, a, b) ->
        let whole a b = match e with Let (v, _, _) -> Let (v, a, b) | Many (vs, _, _) -> Many (vs, a, b) | _ -> assert false in
        let a, in_a = go a in
        let b, in_b = go b in
        let given = match a with Call (_, es) | Apply (_, es, _) -> List.sort_uniq compare es | _ -> [] in
        let in_front e = function
          | Var y when M.mem y in_b && only_numbers y b ->
              let read e (i, layout) =
                let own = t.fresh () in
                Table.replace t.early own ();
                moved := true;
                Let (own, Part (Var y, i, layout), e)
              in
              List.fold_left read e (List.sort_uniq compare (M.find y in_b))
          | _ -> e
        in
        (List.fold_left in_front (whole a b) given, both in_a in_b)
    | If (a, b, c) ->
        let a, in_a = go a in
        let b, in_b = go b in
        let c, in_c = go c in
        (If (a, b, c), both in_a (both in_b in_c))
    | Block (l, a, b) ->
        let a, in_a = go a in
        let b, in_b = go b in
        (Block (l, a, b), both in_a in_b)
    | Sure (vs, a) ->
        let a, reads = go a in
        (Sure (vs, a), List.fold_left (fun reads v -> M.remove v reads) reads vs)
    | Return a ->
        let a, reads = go a in
        (Return a, reads)
    | _ -> (e, M.empty)
  in
  let e, _ = go e in
  if !moved then share t M.empty M.empty M.empty e else e

(* Notes the kind of every variable, and which functions are called by their address; Flat has done it for the words of `Many`. None: this piece never
   gives a value. *)
let rec find_kinds t e =
  match e with
  | Var v -> Table.find_opt t.kinds v
  | Str _ | Message _ | Plain _ | Object _ | Array _ | Join _ -> Some Ref
  | Closure (name, _, _) -> Hashtbl.replace t.by_address name (); Some Ref
  | Let (v, a, b) ->
      Table.replace t.kinds v (Option.value (find_kinds t a) ~default:Raw);
      find_kinds t b
  | Sure (_, a) -> find_kinds t a
  | Many (_, a, b) ->
      ignore (find_kinds t a);
      find_kinds t b
  | If (a, b, c) -> (
      ignore (find_kinds t a);
      let b = find_kinds t b and c = find_kinds t c in
      match b with None -> c | Some _ -> b)
  | Block (_, a, b) -> (
      let a = find_kinds t a and b = find_kinds t b in
      match a with None -> b | Some _ -> a)
  | Call (f, _) -> Some (List.hd (Hashtbl.find t.results f))
  | Runtime ("stop", _, _) -> None
  | Runtime (f, _, _) -> Some (snd (runtime f))
  | Apply (_, _, k) | Item (_, _, k) -> Some k
  | Part (_, i, layout) -> Some (if is_ref layout i then Ref else Raw)
  | Return a | Once (_, a, _) ->
      ignore (find_kinds t a);
      None
  | Jump _ | Stop _ | StopNumbers _ -> None
  | _ -> Some Raw

(* ---- 2. what each piece uses ---- *)

type node = {
  d : desc;
  uses : S.t; (* codes, of references only *)
  taken : S.t; (* codes of what is handed on *)
  written : S.t; (* those of them that may be written to *)
  behind : S.t M.t; (* what is used behind the labels that it jumps to, outside of it. Must not be taken apart on the way there *)
  makes : S.t; (* sizes of the objects that are made here *)
}

and desc =
  | Leaf of exp (* a variable, a number, or something static *)
  | Act of exp (* an operation on variables and numbers *)
  | NLet of int * node * node
  | NMany of int list * node * node
  | NSure of int list * node
  | NIf of node * node * node
  | NBlock of int * node * node
  | NJump of int
  | NReturn of node
  | NOnce of string * node * kind
  | NStop of exp

let codes_of v set =
  let _, _, above = S.split (code v 0 - 1) set in
  let mine, _, _ = S.split (code (v + 1) 0) above in
  mine

let without v set =
  if S.is_empty set then set
  else
  let below, _, _ = S.split (code v 0) set and _, _, above = S.split (code v tag) set in
  S.union below above

let rec annotate t labels e =
  let node ?(written = S.empty) ?(behind = M.empty) d uses taken makes = { d; uses; taken; written; behind; makes } in
  let both a b = if M.is_empty a then b else if M.is_empty b then a else M.union (fun _ uses _ -> Some uses) a b in
  let none = S.empty in
  match e with
  | Var v when is_reference t v ->
      let own = S.singleton (code v whole) in
      node (Leaf e) own own none
  | Var _ | Int _ -> node (Leaf e) none none none
  | _ when is_static e -> node (Leaf e) none none none
  | Let (v, a, b) ->
      let first = annotate t labels a in
      let parent =
        match a with
        | Part (Var x, _, _) | Item (Var x, _, _) -> Some (Some x)
        | _ when is_static a -> Some None
        | _ -> None
      in
      Option.iter (Table.replace t.parents v) parent;
      (match a with Part (_, i, layout) -> Table.replace t.origins v (i, layout) | _ -> ());
      let rest = annotate t labels b in
      let through set =
        match a with Part (Var x, i, _) when (not (S.is_empty set)) && is_reference t v && not (S.is_empty (codes_of v set)) -> S.singleton (code x (part i)) | _ -> none
      in
      node (NLet (v, first, rest))
        ~written:(S.union (through rest.written) (S.union first.written (without v rest.written)))
        ~behind:(both first.behind rest.behind)
        (S.union first.uses (without v rest.uses))
        (S.union (through rest.taken) (S.union first.taken (without v rest.taken)))
        (S.union first.makes rest.makes)
  | Sure (vs, a) ->
      List.iter (fun v -> Table.replace t.unsure v ()) vs;
      let a = annotate t labels a in
      { a with d = NSure (vs, a) }
  | Many (vs, a, b) ->
      let a = annotate t labels a in
      let b = annotate t labels b in
      let rest set = if S.is_empty set then set else List.fold_left (fun set v -> without v set) set vs in
      node (NMany (vs, a, b)) ~written:(S.union a.written (rest b.written)) ~behind:(both a.behind b.behind) (S.union a.uses (rest b.uses)) (S.union a.taken (rest b.taken)) (S.union a.makes b.makes)
  | If (a, b, c) ->
      let a = annotate t labels a and b = annotate t labels b and c = annotate t labels c in
      let all f = S.union (f a) (S.union (f b) (f c)) in
      node (NIf (a, b, c)) ~written:(all (fun n -> n.written)) ~behind:(both a.behind (both b.behind c.behind)) (all (fun n -> n.uses)) (all (fun n -> n.taken)) (all (fun n -> n.makes))
  | Block (l, a, b) ->
      let b = annotate t labels b in
      let a = annotate t (M.add l b.uses labels) a in
      node (NBlock (l, a, b)) ~written:(S.union a.written b.written) ~behind:(both (M.remove l a.behind) b.behind) (S.union a.uses b.uses) (S.union a.taken b.taken) (S.union a.makes b.makes)
  | Jump l ->
      let uses = M.find l labels in
      node (NJump l) ~behind:(M.singleton l uses) uses none none
  | Return a ->
      let a = annotate t labels a in
      { a with d = NReturn a }
  | Once (name, a, k) ->
      let a = annotate t labels a in
      { a with d = NOnce (name, a, k) }
  | Stop _ | StopNumbers _ -> node (NStop e) none none none
  | _ ->
      let es = Cases.parts e in
      let what = match e with Part (_, i, _) -> part i | Tag _ -> tag | _ -> whole in
      (match e with Part (Var x, _, layout) when not (List.mem layout (Table.find_all t.layouts x)) -> Table.add t.layouts x layout | _ -> ());
      let add (uses, taken) operand takes =
        match operand with
        | Var v when is_reference t v ->
            let c = code v what in
            (S.add c uses, if takes then S.add c taken else taken)
        | _ -> (uses, taken)
      in
      let uses, taken = List.fold_left2 add (none, none) es (takes t e) in
      let writes = writes_to t e in
      let written = if List.mem true writes then snd (List.fold_left2 add (none, none) es writes) else none in
      node (Act e) ~written uses taken (match e with Object (_, es, _) -> S.singleton (List.length es) | _ -> none)

(* ---- 3. which parameters does a function take over? ---- *)

(* Gives for each function what `annotate` says of it with all of this known. *)
let infer t functions =
  (* Functions that are called by address do not know who calls them: they take over everything. *)
  let by_address = Hashtbl.create 16 in
  let callers = Hashtbl.create 64 in
  let caller = ref "" in
  let rec find = function
    | Call (f, es) ->
        if not (List.mem !caller (Hashtbl.find_all callers f)) then Hashtbl.add callers f !caller;
        List.iter find es
    | Closure (f, es, _) ->
        Hashtbl.replace by_address f ();
        List.iter find es
    | Let (_, a, b) | Many (_, a, b) | Block (_, a, b) -> find a; find b
    | If (a, b, c) -> find a; find b; find c
    | Return a | Once (_, a, _) | Sure (_, a) -> find a
    | Var _ | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ -> ()
    | e -> List.iter find (Cases.parts e)
  in
  List.iter (fun f -> caller := f.name; find f.body) functions;
  List.iter
    (fun f ->
      let all = Hashtbl.mem by_address f.name in
      Hashtbl.replace t.writes f.name (Array.of_list (List.map (fun _ -> false) f.params));
      Hashtbl.replace t.modes f.name (Array.of_list (List.map (fun (_, kind) -> all && is_object kind) f.params)))
    functions;
  (* The functions to look at again: what they call, or they themselves, take over more than was known. *)
  let again = Hashtbl.create 64 in
  let changed f = List.iter (fun f -> Hashtbl.replace again f ()) (f :: Hashtbl.find_all callers f) in
  let take f i =
    let modes = Hashtbl.find t.modes f in
    if not modes.(i) then (
      modes.(i) <- true;
      changed f)
  in
  let found = Hashtbl.create 64 in
  let look f =
    let body = annotate t M.empty f.body in
    Hashtbl.replace found f.name body;
    let modes = Hashtbl.find t.modes f.name and writes = Hashtbl.find t.writes f.name in
    List.iteri
      (fun i (v, kind) ->
        if is_object kind && (not writes.(i)) && not (S.is_empty (codes_of v body.written)) then (
          writes.(i) <- true;
          changed f.name))
      f.params;
    List.iteri
      (fun i (v, kind) ->
        if is_object kind && not modes.(i) then
          let mine = codes_of v body.taken in
          (* A part that is handed on is worth it only if the object can be used again, or if somebody writes to the part: whoever
             calls would hold it all the time. *)
          let reused = List.exists (fun layout -> S.mem layout.size body.makes) (Table.find_all t.layouts v) in
          if S.mem (code v whole) mine || ((not (S.is_empty mine)) && (reused || writes.(i))) then take f.name i)
      f.params;
    (* A call in the last place has to stay there, so nothing may be left to drop behind it. *)
    let rec stays v =
      match Table.find_opt t.parents v with
      | Some None -> true
      | Some (Some parent) -> stays parent
      | None -> (
          match List.find_index (fun (p, _) -> p = v) f.params with Some i -> not (Hashtbl.find t.modes f.name).(i) | None -> false)
    in
    let rec last node =
      match node.d with
      | NLet (_, _, b) | NMany (_, _, b) | NSure (_, b) | NReturn b -> last b
      | NIf (_, a, b) | NBlock (_, a, b) -> last a; last b
      | Act (Call (g, es)) ->
          let modes = Hashtbl.find t.modes g in
          List.iteri
            (fun i e -> match e with Var v when is_reference t v && (not modes.(i)) && not (stays v) -> take g i | _ -> ())
            es
      | _ -> ()
    in
    if not (Hashtbl.mem by_address f.name) then last body
  in
  List.iter (fun f -> Hashtbl.replace again f.name ()) functions;
  (* Most functions stand in front of those that they call, and these have to be known first. What is found is the same in any order: nothing that a
     function takes over is ever taken back. *)
  let functions = List.rev functions in
  while Hashtbl.length again > 0 do
    List.iter
      (fun f ->
        if Hashtbl.mem again f.name then (
          Hashtbl.remove again f.name;
          look f))
      functions
  done;
  found

(* ---- 4. the counting ---- *)

type env = {
  own : S.t; (* variables *)
  sure : S.t; (* of the unsure ones *)
  names : int M.t; (* another name for a variable *)
  opened : int M.t M.t; (* objects that were taken apart: the variable of each word *)
  memory : (int * int) list; (* free memory for an object: variable, size *)
  expects : S.t M.t; (* what the place behind a label owns *)
  aside : (int * int) list; (* memory that waits for something behind this piece; a Return never gets there *)
}

let rec name env v = match M.find_opt v env.names with Some other -> name env other | None -> v

(* Whoever has to stay alive as long as this variable is used. *)
let rec owner t env v =
  let v = name env v in
  if S.mem v env.own then Some v
  else match Table.find_opt t.parents v with Some (Some parent) when not (M.mem (name env parent) env.opened) -> owner t env parent | _ -> None

let live t env uses =
  S.fold
    (fun c found ->
      let v = name env (c / room) and what = c mod room in
      let v = match M.find_opt v env.opened with Some parts -> M.find_opt (what - 1) parts | None -> Some v in
      match Option.bind v (owner t env) with Some v -> S.add v found | None -> found)
    uses S.empty

(* The part of `x` through which this variable is reached: itself, or what it is a part of. *)
let rec child_of t env x v =
  let v = name env v in
  if v = x || S.mem v env.own then None
  else
    match Table.find_opt t.parents v with
    | Some (Some parent) when name env parent = x -> Some v
    | Some (Some parent) when not (M.mem (name env parent) env.opened) -> child_of t env x parent
    | _ -> None

(* What a use means now, if the object was taken apart or has another name. *)
let translate env set =
  S.of_list
    (List.filter_map
       (fun c ->
         let v = name env (c / room) and what = c mod room in
         match M.find_opt v env.opened with
         | Some parts -> Option.map (fun own -> code (name env own) whole) (M.find_opt (what - 1) parts)
         | None -> Some (code v what))
       (S.elements set))

let drops set e = S.fold (fun v e -> Drop (v, e)) set e
let dups list e = List.fold_right (fun v e -> Dup (v, e)) list e
let releases memory e = List.fold_right (fun (v, _) e -> Release (v, e)) memory e

(* `after`: what is still needed behind this piece. Everything else that is owned here is handed on or dropped on every way
   through it. A reference that it gives is owned. *)
let rec go t env after node =
  match node.d with
  | NStop e ->
      (* The program ends, so nothing needs to be dropped. *)
      let es, rebuild = match e with Stop _ -> ([], fun _ -> e) | _ -> operands e in
      rebuild (List.map (rename env) es)
  | _ ->
      let needed = S.union (live t env node.uses) after in
      let dead = S.diff env.own needed in
      let memory, unused = List.partition (fun (_, size) -> S.mem size node.makes) env.memory in
      let env = { env with own = S.diff env.own dead; memory } in
      drops dead (releases unused (match apart t env after node with Some (x, i, layout) -> open_ t env after node x i layout go | None -> piece t env after node))

(* Can `x` be taken apart in front of this piece? Only if it is needed as a whole nowhere behind, and by nobody who does not know of it.
   Then: the words that are needed, and the variables that are parts of it already. *)
and words_of t env after node x =
  if S.mem x after || (not (S.mem x env.own)) || (Table.mem t.unsure x && not (S.mem x env.sure)) then None
  else
    let mine = codes_of x (translate env node.uses) in
    let whole_parts = S.for_all (fun c -> c mod room <> whole && c mod room <> tag) mine in
    if not (whole_parts && not (M.exists (fun _ uses -> S.mem x (live t env uses)) node.behind)) then None
    else
      let add c (seen, found) =
        match child_of t env x (match M.find_opt (name env (c / room)) env.opened with
            | Some parts -> Option.value (M.find_opt ((c mod room) - 1) parts) ~default:x
            | None -> c / room)
        with
        | Some child when not (S.mem child seen) -> (S.add child seen, child :: found)
        | _ -> (seen, found)
      in
      Some (List.map (fun c -> (c mod room) - 1) (S.elements mine), snd (S.fold add node.uses (S.empty, [])))

(* Takes `x` apart in front of this piece, if one can; word i is one of those that are needed. *)
and open_ t env after node x i layout next =
  match words_of t env after node x with
  | None -> assert false
  | Some (words, children) ->
      let of_child child = fst (Table.find t.origins child) in
      let parts =
        List.map
          (fun j ->
            let own = t.fresh () in
            Table.replace t.kinds own (if is_ref layout j then Ref else Raw);
            (j, own))
          (List.sort_uniq Int.compare ((i :: words) @ List.map of_child children))
      in
      let own_of = M.of_list parts in
      (* The new variable is the old one under another name. *)
      List.iter (fun child -> List.iter (Table.add t.layouts (M.find (of_child child) own_of)) (Table.find_all t.layouts child)) children;
      let memory = if S.mem layout.size node.makes then Some (t.fresh ()) else None in
      Option.iter (fun m -> Table.replace t.kinds m Raw) memory;
      let owned = List.filter_map (fun (j, own) -> if is_ref layout j then Some own else None) parts in
      let env =
        {
          env with
          own = S.union (S.remove x env.own) (S.of_list owned);
          names = List.fold_left (fun names child -> M.add child (M.find (of_child child) own_of) names) env.names children;
          opened = M.add x own_of env.opened;
          memory = (match memory with Some m -> (m, layout.size) :: env.memory | None -> env.memory);
        }
      in
      Open (x, layout, parts, memory, next t env after node)

(* A record that would hold a part while somebody else gets it, although only other parts are needed behind that. *)
and apart t env after node =
  let first, rest =
    match node.d with
    | NLet (_, { d = Act (Part _ | Item _); _ }, _) -> (S.empty, S.empty)
    | NLet (_, a, b) | NMany (_, a, b) -> (a.taken, b.uses)
    | NIf (a, b, c) -> (a.taken, if S.is_empty a.taken then S.empty else S.union b.uses c.uses)
    | NBlock (_, a, b) -> (a.taken, b.uses)
    | _ -> (S.empty, S.empty)
  in
  let rec climb v =
    (* From a variable to the owned object that it is a part of. *)
    let v = name env v in
    if S.mem v env.own then None
    else
      match Table.find_opt t.parents v with
      | Some (Some parent) -> (
          let parent = name env parent in
          if S.mem parent env.own then Option.map (fun (i, layout) -> (parent, i, layout)) (Table.find_opt t.origins v)
          else if M.mem parent env.opened then None
          else climb parent)
      | _ -> None
  in
  let candidate c =
    let v = name env (c / room) and what = c mod room in
    match M.find_opt v env.opened with
    | Some _ -> None
    | None when what = whole -> climb v
    | None when S.mem v env.own -> (
        match Table.find_all t.layouts v with [ layout ] when layout.always -> Some (v, what - 1, layout) | _ -> None)
    | None -> climb v
  in
  if S.is_empty first then None
  else
    let later = lazy (live t env rest) in
    S.fold
      (fun c found ->
        match found with
        | Some _ -> found
        | None -> (
            match candidate c with
            | Some (x, _, _) as good when (not (S.mem x after)) && S.mem x (Lazy.force later) && words_of t env after node x <> None -> good
            | _ -> None))
      first None

and rename env = function Var v -> Var (name env v) | e -> e

and piece t env after node =
  match node.d with
  | NStop _ -> assert false
  | Leaf (Var v) when is_reference t v ->
      let v = name env v in
      if S.mem v env.own && not (S.mem v after) then Var v else Dup (v, drops (S.diff env.own after) (Var v))
  | Leaf (Var v) -> Var (name env v)
  | Leaf (Int _ as e) -> e
  | Leaf e ->
      let v = t.fresh () in
      Table.replace t.kinds v Ref;
      Let (v, e, Dup (v, Var v))
  | Act e -> action t env after e
  | NLet (v, first, rest) -> bind t env after v first rest
  | NSure (vs, a) -> go t { env with sure = List.fold_left (fun sure v -> S.add v sure) env.sure vs } after a
  | NMany (vs, first, rest) ->
      let value, rest = behind_value t env after vs first rest in
      Many (vs, value, rest)
  | NIf (test, a, b) ->
      let later = S.union (live t env a.uses) (S.union (live t env b.uses) after) in
      let test = go t { env with memory = []; aside = env.memory @ env.aside } later test in
      let env = { env with own = S.inter env.own later } in
      If (test, go t env after a, go t env after b)
  | NBlock (l, a, b) ->
      let expected = S.inter env.own (S.union (live t env b.uses) after) in
      let first = go t { env with expects = M.add l expected env.expects } after a in
      Block (l, first, go t { env with own = expected; memory = [] } after b)
  | NJump l ->
      assert (S.equal env.own (M.find l env.expects));
      Jump l
  | NReturn a -> Return (releases env.aside (go t { env with aside = [] } S.empty a))
  | NOnce (name, a, k) -> Once (name, go t env S.empty a, k)

and action t env after e =
  let es, rebuild = operands e in
  let es = List.map (rename env) es in
  let modes = takes t e in
  let looked_at =
    List.fold_left2
      (fun found e takes ->
        match e with
        | Var v when is_reference t v && not takes -> ( match owner t env v with Some v -> S.add v found | None -> found)
        | _ -> found)
      S.empty es modes
  in
  (* The last use hands the object on, every other one needs another holder. *)
  let moved, more =
    List.fold_left2
      (fun (moved, more) e takes ->
        match e with
        | Var v when is_reference t v && takes ->
            if S.mem v env.own && (not (S.mem v after)) && (not (S.mem v looked_at)) && not (S.mem v moved) then (S.add v moved, more)
            else (moved, v :: more)
        | _ -> (moved, more))
      (S.empty, []) es modes
  in
  let left = S.diff (S.diff env.own moved) after in
  let behind = S.inter left looked_at in
  let e, unused =
    match (e, env.memory) with
    | Object (_, _, mark), (memory, _) :: rest -> (Reuse (memory, es, mark), rest)
    | _, rest -> (rebuild es, rest)
  in
  let e =
    if S.is_empty behind then e
    else
      let named kind =
        let v = t.fresh () in
        Table.replace t.kinds v kind;
        v
      in
      match e with
      | Call (f, _) when List.compare_length_with (Hashtbl.find t.results f) 1 <> 0 ->
          let vs = List.map named (Hashtbl.find t.results f) in
          Many (vs, e, drops behind (Words (List.map (fun v -> Var v) vs)))
      | _ ->
          let v = named (Option.value (find_kinds t e) ~default:Raw) in
          Let (v, e, drops behind (Var v))
  in
  dups (List.rev more) (drops (S.diff left behind) (releases unused e))

and bind t env after v first rest =
  match first.d with
  | Leaf e -> Let (v, rename env e, go t env after rest)
  | Act (Part (Var x, i, layout)) -> (
      let x = name env x in
      match M.find_opt x env.opened with
      | Some parts -> go t { env with names = M.add v (M.find i parts) env.names } after rest
      | None ->
          let rest_taken = translate env rest.taken in
          let taken = (not (S.is_empty (codes_of v rest_taken))) || not (S.is_empty (codes_of x rest_taken)) in
          if (taken || S.mem layout.size rest.makes) && words_of t env after rest x <> None then
            open_ t env after rest x i layout (fun t env after rest ->
                go t { env with names = M.add v (M.find i (M.find x env.opened)) env.names } after rest)
          else Let (v, Part (Var x, i, layout), go t env after rest))
  | Act (Item (xs, i, Ref)) -> Let (v, Item (rename env xs, rename env i, Ref), go t env after rest)
  | _ ->
      let value, rest = behind_value t env after [ v ] first rest in
      Let (v, value, rest)

and behind_value t env after vs first rest =
  let later = S.union (live t env rest.uses) after in
  let mine, others = List.partition (fun (_, size) -> S.mem size first.makes) env.memory in
  let value = go t { env with memory = mine; aside = others @ env.aside } later first in
  let own = List.fold_left (fun own v -> if is_reference t v then S.add v own else own) (S.inter env.own later) vs in
  (value, go t { env with own; memory = others } after rest)

let program functions fresh =
  let t =
    {
      kinds = Table.create 1024;
      results = Hashtbl.create 64;
      by_address = Hashtbl.create 16;
      modes = Hashtbl.create 64;
      writes = Hashtbl.create 64;
      parents = Table.create 1024;
      origins = Table.create 1024;
      layouts = Table.create 64;
      early = Table.create 16;
      gone = 0;
      unsure = Table.create 64;
      fresh;
    }
  in
  let functions = Cases.program fresh (norm t M.empty) (List.map (fun f -> { f with body = not_made t (norm t M.empty f.body) }) functions) in
  let known functions =
    List.iter (fun f -> Hashtbl.replace t.results f.name f.results) functions;
    List.iter (fun f -> List.iter (fun (v, kind) -> Table.replace t.kinds v kind) f.params; ignore (find_kinds t f.body)) functions
  in
  known functions;
  let functions = Flat.program fresh t.kinds t.by_address functions in
  List.iter (fun f -> Hashtbl.replace t.results f.name f.results) functions;
  let functions =
    List.map
      (fun f ->
        List.iter (fun (v, kind) -> Table.replace t.kinds v kind) f.params;
        (* Once more for each level of records in records. *)
        let rec shared e = match in_front t e with e, true -> shared (share t M.empty M.empty M.empty e) | e, false -> e in
        (* `share` first: `early` has to see that it is the same record. *)
        let f = { f with body = shared (early t (share t M.empty M.empty M.empty f.body)) } in
        ignore (find_kinds t f.body);
        f)
      functions
  in
  let annotated = infer t functions in
  let one f =
    let body = Hashtbl.find annotated f.name in
    Hashtbl.remove annotated f.name;
    let modes = Hashtbl.find t.modes f.name in
    let own = S.of_list (List.filteri (fun i _ -> modes.(i)) (List.map fst f.params)) in
    let env = { own; sure = S.empty; names = M.empty; opened = M.empty; memory = []; expects = M.empty; aside = [] } in
    { f with body = go t env S.empty body }
  in
  let functions = List.map one functions in
  (functions, t.kinds)
