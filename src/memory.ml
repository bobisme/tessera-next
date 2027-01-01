(* Who holds which object, and when it is freed. Core to Core, for one function after the other.

   Every object has a count. A variable *owns* its object if one of the counted holders is this variable. Then it has to hand
   the object on exactly once: to a function that takes it over, into another object, as the result, or to `Drop`. A variable
   that does not own its object is *borrowed*: somebody else keeps it alive for long enough.

   1. `norm`: every operation gets a name, so that its operands are variables or numbers. Then `Cases` brings the arms of a match to where the
      case is made. `share`: a part that is read twice has one name.
   2. `annotate`: what each piece uses, what it hands on, and the sizes of the objects that it makes.
   3. `infer`: which parameters does a function take over? Those that it hands on, and those that `Known` says. It borrows the others.
   4. `go`: puts Dup, Drop, Open, Reuse and Release into the code.

   An array is written in place only if it has one holder. So a record must not hold an array while a function writes to it, if nobody reads
   the array there again: `match put(state.store) …  Ok(store) → ⟨..state, store⟩`. Then the record is taken apart before the call, and
   its other parts wait as variables of their own. This happens where a part is read (`bind`) or, if the part has had its name for longer or the
   record is needed whole on another way, right in front of what the part is handed to (`apart`). *)

open Core
module S = Set.Make (Int)
module M = Map.Make (Int)

(* `amount`: the words of all that is in it, texts not counted. `repeated`: those that stand somewhere else too. *)
type counted = { constant : fixed; amount : int; repeated : int }

type tables = {
  kinds : kind Table.t; (* of all variables *)
  results : (string, kind list) Hashtbl.t;
  by_address : (string, unit) Hashtbl.t; (* functions that are called by their address *)
  modes : (string, bool array) Hashtbl.t; (* which parameters a function takes over *)
  given : unit Table.t; (* parameters that are taken over although they are only read: see known.ml *)
  writes : (string, bool array) Hashtbl.t; (* and in which it may write to an array *)
  parents : (int option) Table.t; (* a part of what? None: it stands in the program itself, as a text *)
  origins : (int * layout) Table.t; (* which word of its parent, if that is no array *)
  layouts : layout Table.t; (* of the objects behind a variable, one or more *)
  early : unit Table.t; (* numbers that were read in front of a call: see `early` *)
  mutable gone : int; (* arms that `share` found to be never reached *)
  unsure : unit Table.t; (* words of a case that may be of another one, but not behind their `Sure` *)
  never : unit Table.t; (* variables whose value never comes: the program stops there *)
  fixed : counted Table.t; (* what is made of constants only, also if it is made anew because of `anew` *)
  mutable times : int Table.t Lazy.t; (* how often each variable stands in the function that is looked at *)
  anew : unit Table.t; (* what goes into something that is written to *)
  marks : bool; (* what `Flat`, `share` and `reached` take out leaves a mark: Gone *)
  asked : unit Table.t; (* variables that a mark names. Only `annotate` notes them, and it comes to a mark before it comes to what stands in front of it *)
  fresh : unit -> int;
}

let mark t because lost e = if t.marks then Gone ({ because; lost }, e) else e

let is_reference t v = is_object (Table.find t.kinds v)

(* A use is a variable and what of it: all, the number of its case, or one part. *)
let room = 1 lsl 30
let code v what = (v * room) + what
let whole = 0
let tag = room - 1
let part i = i + 1

(* Stands in the program itself, so it is always there. *)
let is_static = function Str _ | Message _ | Plain _ | Closure (_, [], _) | Fixed _ -> true | _ -> false

(* Whoever writes a program doubles a value in each line with `a1 ← Two(a0, a0)`, and has 2^30 of them after thirty. So what stands in more than one place may have so many
   words together, and a text that is put together so many bytes. *)
let most_repeated = 1000

(* Made of constants only? With more than 23 words the marks of an object stand in front of its count: rare, so not here. *)
let fixed_of t e =
  let one = function
    | Int n -> Some { constant = Number n; amount = 1; repeated = 0 }
    | Var v -> (
        match Table.find_opt t.fixed v with
        | Some ({ constant = Fields _ | Items _; amount; _ } as x) when Table.find_opt (Lazy.force t.times) v <> Some 1 -> Some { x with repeated = amount }
        | found -> found)
    | _ -> None
  in
  let plain constant = Some { constant; amount = 1; repeated = 0 } in
  let all es make =
    let found = List.filter_map one es in
    let sum of_one = List.fold_left (fun n x -> n + of_one x) 0 found in
    let repeated = sum (fun x -> x.repeated) in
    if List.compare_lengths found es = 0 && repeated <= most_repeated then Some { constant = make (List.map (fun x -> x.constant) found); amount = 1 + sum (fun x -> x.amount); repeated } else None
  in
  match e with
  | Str s -> plain (Text s)
  | Plain n -> plain (Bare n)
  | Closure (f, [], _) -> plain (Function f)
  | Object (_, es, _) when List.compare_length_with es 23 <= 0 -> all es (fun all -> Fields all)
  | Array (es, flag, _) -> all es (fun all -> Items (all, flag))
  | Join (es, _) ->
      let texts = List.filter_map (fun e -> match one e with Some { constant = Text s; _ } -> Some s | _ -> None) es in
      if List.compare_lengths texts es = 0 && List.fold_left (fun n s -> n + String.length s) 0 texts <= most_repeated then plain (Text (String.concat "" texts)) else None
  | Runtime ("I64_text", [ Int n ], _) -> plain (Text (Int64.to_string n))
  | _ -> None

(* ---- 1. names for everything ---- *)

(* Which operands an operation takes over. *)
let takes t e =
  let es, _ = operands e in
  match e with
  | Call (f, _, _) -> Array.to_list (Hashtbl.find t.modes f)
  | Runtime (f, _, _) ->
      let modes, _ = runtime f in
      List.mapi (fun i _ -> match List.nth_opt modes i with Some mode -> mode | None -> false) es
  | Closure _ | Apply _ | Object _ | Words _ | Array _ -> List.map (fun _ -> true) es
  | _ -> List.map (fun _ -> false) es

(* Which arguments may be an array that is written to, or hold one. An unknown function may do so with all. *)
let writes_to t e =
  match e with
  | Call (f, _, _) -> Array.to_list (Hashtbl.find t.writes f)
  | Runtime (f, es, _) -> ( match runtime f with true :: _, _ -> List.mapi (fun i _ -> i = 0) es | _ -> List.map (fun _ -> false) es)
  | Apply (_, es, _, _) -> false :: List.map (fun _ -> true) es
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
    | Part (Var _, _, _) | Tag (Var _, _) -> ()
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
      (* A word of another case: never reached. *)
      | Let (_, Part (Var v, _, layout), _) when Table.mem made v && Cases.is_of_another_case (List.hd (Table.find made v)) layout -> incr decided; Stop no_test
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
      | Tag (Var v, _) when Table.mem made v -> word v 0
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
  | Let (v, Tag (Var x, _), Op (IEqual, [ Var w; Int n ])) when v = w -> [ (code x tag, n) ]
  | If (a, b, Int 0L) -> facts a @ facts b
  | _ -> []

(* A code as a piece that has this value: a variable, or the number of its case. 0: how many cases there are, only the test says. *)
let asked what = if what mod room = tag then Tag (Var (what / room), 0) else Var (what / room)

(* `known`: the parts that have a name at this place. `is`: the cases that are known here. An arm for another case goes away: what is a number in the
   one may be an object in the other, and they would get the same name. *)
let rec share t is known names e =
  let atom = function Var v -> Var (match M.find_opt v names with Some other -> other | None -> v) | e -> e in
  match e with
  | Let (v, (Part (x, i, layout) as part), b) -> (
      let x = atom x in
      match x with
      | Var own -> (
          let case = if layout.always then None else M.find_opt (code own tag) is in
          (* Whoever has read a word of a case knows from there on that it is this one. *)
          let is = if layout.always then is else M.add (code own tag) (Int64.of_int layout.case) is in
          let parts = Option.value (M.find_opt own known) ~default:M.empty in
          match () with
          (* Never reached: `Flat` leaves such a read where the number of an alternative says which one it is, and not the case. Whoever takes `own` apart would
             look for this word among those of the case that is there. *)
          | _ when case <> None && case <> Some (Int64.of_int layout.case) ->
              t.gone <- t.gone + 1;
              mark t (Is_not { value = Tag (x, 0); asked = Int64.of_int layout.case; found = Option.get case }) [ e ] (Stop no_test)
          | _ when M.mem i parts -> share t is known (M.add v (M.find i parts) names) b
          | _ when not (is_ref layout i || Table.mem t.early v) -> Let (v, Part (x, i, layout), share t is known names b)
          | _ -> Let (v, Part (x, i, layout), share t is (M.add own (M.add i v parts) known) names b))
      | _ -> Let (v, share t is known names part, share t is known names b))
  | Let (v, a, b) ->
      before_marks (share t is known names a) @@ fun a ->
      (* An arm went away, and what is left is a variable, maybe behind reads that nobody needs any more and that `annotate` leaves out. As in `norm`: `v` would be one
         more holder that nobody counts. *)
      let rec unfold is = function
        | Var w -> Some (share t is known (M.add v w names) b)
        (* `b` stands behind this now, so it knows which case it is: else an arm for another one stays, and its words count as sure too (bn-2jjf). *)
        | Sure (s, a) ->
            let is = match s.tested with Some (w, n) -> M.add (code (Option.value (M.find_opt w names) ~default:w) whole) n is | None -> is in
            Option.map (fun e -> Sure (s, e)) (unfold is a)
        | Gone (g, a) -> Option.map (fun e -> Gone (g, e)) (unfold is a)
        | Let (w, (Part (Var own, _, layout) as x), y) when not layout.always -> Option.map (fun e -> Let (w, x, e)) (unfold (M.add (code own tag) (Int64.of_int layout.case) is) y)
        | Let (w, x, y) -> Option.map (fun e -> Let (w, x, e)) (unfold is y)
        | _ -> None
      in
      (match unfold is a with Some e -> e | None -> Let (v, a, share t is known names b))
  | Many (vs, a, b) -> before_marks (share t is known names a) (fun a -> Many (vs, a, share t is known names b))
  | Gone (g, a) ->
      let value = function Tag (a, n) -> Tag (atom a, n) | a -> atom a in
      let because = match g.because with Is_not w -> Is_not { w with value = value w.value } | Is w -> Is { w with value = value w.value } | other -> other in
      Gone ({ g with because }, share t is known names a)
  (* As a test for this case does. A word of a value that travels as its words is an array in one case and a tuple in another one. So an arm that is never reached has to
     go away as a whole: a read that is left there would get the name of what the word is here, and `in_front` and `apart` would bring it in front of the arm (bn-3oaw). *)
  | Sure (s, a) -> (
      match s.tested with
      | None -> Sure (s, share t is known names a)
      | Some (v, n) -> (
          let what = code (Option.value (M.find_opt v names) ~default:v) whole in
          match M.find_opt what is with
          | Some other when other <> n -> t.gone <- t.gone + 1; mark t (Is_not { value = asked what; asked = n; found = other }) [ e ] (Stop no_test)
          | _ -> Sure (s, share t (M.add what n is) known names a)))
  | If (a, b, c) -> (
      before_marks (share t is known names a) @@ fun a ->
      let found = facts a in
      let other (what, n) = match M.find_opt what is with Some m -> m <> n | None -> false in
      let same (what, n) = M.find_opt what is = Some n in
      match a with
      | Int n -> t.gone <- t.gone + 1; let why = Is { value = a; found = n } in let stays, lost = arms why b c in mark t why [ lost ] (share t is known names stays)
      | _ when List.exists other found ->
          t.gone <- t.gone + 1;
          let what, n = List.find other found in
          let why = Is_not { value = asked what; asked = n; found = M.find what is } in
          let stays, lost = arms why b c in
          (* `f(n) ∧ k = 2` where k is known to be 1: f may stop, or have an effect. *)
          if Cases.calm a && not (Cases.exists (function Jump _ -> true | _ -> false) a) then mark t why [ a; lost ] (share t is known names stays)
          else mark t why [ lost ] (Let (t.fresh (), a, share t is known names stays))
      | (Op _ | Let _) when found <> [] && List.for_all same found ->
          t.gone <- t.gone + 1;
          (* Such a test asks for one thing only: see `facts`. *)
          let what, n = List.hd found in
          let why = Is { value = asked what; found = n } in
          let stays, lost = arms why b c in
          mark t why [ lost ] (share t is known names stays)
      | _ -> If (a, share t (List.fold_left (fun is (what, n) -> M.add what n is) is found) known names b, share t is known names c))
  | Block (l, a, b) ->
      let before = t.gone in
      let a = share t is known names a in
      if t.gone > before && not (Cases.jumps_to l a) then mark t (No_jump l) [ b ] a else Block (l, a, share t is known names b)
  | Return a -> before_marks (share t is known names a) (fun a -> Return a)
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
  let without v reads =
    match M.find_first_opt (fun c -> c >= code v 0) reads with
    | Some (c, _) when c <= code v tag -> M.filter (fun c _ -> c / room <> v) reads
    | _ -> reads
  in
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
    | Gone (g, a) ->
        let a, reads, inner = go a in
        (Gone (g, a), reads, inner)
    | Sure (s, a) ->
        let a, reads, inner = go a in
        (Sure (s, a), List.fold_left (fun reads v -> without v reads) reads s.words, inner)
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
        let given = match a with Call (_, es, _) | Apply (_, es, _, _) -> List.sort_uniq compare es | _ -> [] in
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
    | Gone (g, a) ->
        let a, reads = go a in
        (Gone (g, a), reads)
    | Sure (s, a) ->
        let a, reads = go a in
        (Sure (s, a), List.fold_left (fun reads v -> M.remove v reads) reads s.words)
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
  | Var v -> if Table.mem t.never v then None else Table.find_opt t.kinds v
  | Str _ | Message _ | Plain _ | Fixed _ | Object _ | Array _ | Join _ -> Some Ref
  | Closure (name, _, _) -> Hashtbl.replace t.by_address name (); Some Ref
  | Let (v, a, b) ->
      let a = find_kinds t a in
      if a = None then Table.replace t.never v ();
      (* Only the words of a value may be 0. One that is taken out of a case is there, though the ways that lead here may name a word that has another case beside it. *)
      Table.replace t.kinds v (match a with Some Maybe -> Ref | Some kind -> kind | None -> Raw);
      find_kinds t b
  | Sure (_, a) | Gone (_, a) -> find_kinds t a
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
  | Call (f, _, _) -> Some (List.hd (Hashtbl.find t.results f))
  | Runtime ("stop", _, _) -> None
  | Runtime (f, _, _) -> Some (snd (runtime f))
  | Apply (_, _, k, _) | Item (_, _, k) -> Some k
  | Part (_, i, layout) -> Some (if is_ref layout i then Ref else Raw)
  | Return a | Once (_, a, _) ->
      ignore (find_kinds t a);
      None
  | Jump _ | Stop _ | StopNumbers _ -> None
  | _ -> Some Raw

(* What stands behind something that never gives a value goes away: match T.D(s, k) with B(p, 1) | B(p, 2) → p has no p of any kind, and whoever uses it would ask for
   its words. Gives also whether this piece can give a value. *)
let rec reached t e =
  match e with
  | Let (v, a, b) -> (
      match reached t a with
      | a, false -> (mark t Never_gives [ b ] a, false)
      | a, true -> let b, gives = reached t b in (Let (v, a, b), gives))
  | Many (vs, a, b) -> (
      match reached t a with
      | a, false -> (mark t Never_gives [ b ] a, false)
      | a, true -> let b, gives = reached t b in (Many (vs, a, b), gives))
  | Sure (vs, a) -> let a, gives = reached t a in (Sure (vs, a), gives)
  | Gone (g, a) -> let a, gives = reached t a in (Gone (g, a), gives)
  | If (a, b, c) -> (
      match reached t a with
      | a, false -> (mark t Never_gives [ b; c ] a, false)
      | a, true -> let b, one = reached t b in let c, two = reached t c in (If (a, b, c), one || two))
  | Block (l, a, b) -> let a, one = reached t a in let b, two = reached t b in (Block (l, a, b), one || two)
  | Return a -> (Return (fst (reached t a)), false)
  | Once (name, a, k) -> (Once (name, fst (reached t a), k), false)
  | Runtime ("stop", _, _) | Jump _ | Stop _ | StopNumbers _ -> (e, false)
  | _ -> (e, true)

(* ---- 2. what each piece uses ---- *)

type node = {
  d : desc;
  uses : S.t; (* codes, of references only *)
  taken : S.t; (* codes of what is handed on *)
  on_the_way : S.t; (* those of them that are handed on before a jump out of this piece: an arm that ends the function is not among them *)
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
  | NGone of gone * node
  | NIf of node * node * node
  | NBlock of int * node * node
  | NJump of int
  | NReturn of node
  | NOnce of string * node * kind
  | NStop of exp

(* One by one: nearly always there is none or one. *)
let first_of v set =
  let from = code v 0 in
  match S.find_first_opt (fun c -> c >= from) set with Some c when c <= from + tag -> c | _ -> -1

let rec without v set =
  let c = first_of v set in
  if c < 0 then set else without v (S.remove c set)

let rec codes_of v set =
  let c = first_of v set in
  if c < 0 then S.empty else S.add c (codes_of v (S.remove c set))

let node ?(written = S.empty) ?(behind = M.empty) ?(on_the_way = S.empty) d uses taken makes = { d; uses; taken; on_the_way; written; behind; makes }

(* As `before_marks`: a read that nobody needs goes away here, and then a mark behind it stands in front of the value. *)
let rec lifted first k = match first.d with NGone (g, inner) -> let all = lifted inner k in { all with d = NGone (g, all) } | _ -> k first

let rec annotate t labels e =
  let jumps n = not (M.is_empty n.behind) in
  let before_jump n set = if jumps n then set else S.empty in
  let both a b = if M.is_empty a then b else if M.is_empty b then a else M.union (fun _ uses _ -> Some uses) a b in
  let none = S.empty in
  match e with
  | Var v when is_reference t v ->
      let own = S.singleton (code v whole) in
      node (Leaf e) own own none
  | Var _ | Int _ -> node (Leaf e) none none none
  | _ when is_static e -> node (Leaf e) none none none
  | Let (v, a, b) ->
      let fixed = fixed_of t a in
      Option.iter (Table.replace t.fixed v) fixed;
      let rest = annotate t labels b in
      (* Nobody may write into what stands in the program: it would be copied for that each time. So then it is made here, as anything else. *)
      let is_written = Table.mem t.anew v || not (S.is_empty (codes_of v rest.written)) in
      (match a with
      | (Object (_, es, _) | Array (es, _, _)) when is_written -> List.iter (function Var w when Table.mem t.fixed w -> Table.replace t.anew w () | _ -> ()) es
      | _ -> ());
      let a = match fixed with Some x when not (is_static a || is_written) -> Fixed x.constant | _ -> a in
      let first = match a with Object _ | Array _ | Join _ | Runtime _ -> act t a | _ -> annotate t labels a in
      let parent =
        match a with
        | Part (Var x, _, _) | Item (Var x, _, _) -> Some (Some x)
        | _ when is_static a -> Some None
        | _ -> None
      in
      Option.iter (Table.replace t.parents v) parent;
      if parent = None then Table.remove t.parents v;
      (match a with Part (_, i, layout) -> Table.replace t.origins v (i, layout) | _ -> ());
      let is_read = match a with Part (Var _, _, _) -> true | _ -> false in
      (* Left over from a record that was not made. It must not count as a use: `⟨..s, n⟩` behind a test that uses up `s.a`, if `a` is replaced later. *)
      if is_read && is_reference t v && S.is_empty (codes_of v rest.uses) then (
        match a with
        (* Whoever checks the mark has to know what the name stood for, and that is asked by the same rules as if it was read (bn-1ytn). *)
        | Part (Var x, _, _) when t.marks && Table.mem t.asked v ->
            Table.replace t.asked x ();
            { rest with d = NGone ({ because = Left_out (v, a); lost = [] }, rest) }
        | _ -> rest)
      (* It went into something else that stands in the program. Of a Message `uses` says nothing. *)
      else if fixed <> None && S.is_empty (codes_of v rest.uses) then rest
      else
      let through set =
        match a with Part (Var x, i, _) when (not (S.is_empty set)) && is_reference t v && not (S.is_empty (codes_of v set)) -> S.singleton (code x (part i)) | _ -> none
      in
      lifted first @@ fun first ->
      node (NLet (v, first, rest))
        ~written:(S.union (through rest.written) (S.union first.written (without v rest.written)))
        ~behind:(both first.behind rest.behind)
        ~on_the_way:(S.union first.on_the_way (before_jump rest (S.union first.taken (S.union (through rest.on_the_way) (without v rest.on_the_way)))))
        (S.union first.uses (without v rest.uses))
        (S.union (through rest.taken) (S.union first.taken (without v rest.taken)))
        (S.union first.makes rest.makes)
  | Sure ({ words = vs; _ }, a) ->
      List.iter (fun v -> Table.replace t.unsure v ()) vs;
      let a = annotate t labels a in
      { a with d = NSure (vs, a) }
  | Gone (g, a) ->
      (match g.because with
      | Is_not { value = Var v | Tag (Var v, _); _ } | Is { value = Var v | Tag (Var v, _); _ } -> Table.replace t.asked v ()
      | _ -> ());
      let a = annotate t labels a in
      { a with d = NGone (g, a) }
  | Many (vs, a, b) ->
      let a = annotate t labels a in
      let b = annotate t labels b in
      let rest set = if S.is_empty set then set else List.fold_left (fun set v -> without v set) set vs in
      lifted a @@ fun a ->
      node (NMany (vs, a, b)) ~written:(S.union a.written (rest b.written)) ~behind:(both a.behind b.behind)
        ~on_the_way:(S.union a.on_the_way (before_jump b (S.union a.taken (rest b.on_the_way))))
        (S.union a.uses (rest b.uses)) (S.union a.taken (rest b.taken)) (S.union a.makes b.makes)
  | If (a, b, c) ->
      let a = annotate t labels a and b = annotate t labels b and c = annotate t labels c in
      let all f = S.union (f a) (S.union (f b) (f c)) in
      lifted a @@ fun a ->
      node (NIf (a, b, c)) ~written:(all (fun n -> n.written)) ~behind:(both a.behind (both b.behind c.behind))
        ~on_the_way:(S.union (if jumps b || jumps c then a.taken else a.on_the_way) (S.union b.on_the_way c.on_the_way))
        (all (fun n -> n.uses)) (all (fun n -> n.taken)) (all (fun n -> n.makes))
  | Block (l, a, b) ->
      let b = annotate t labels b in
      let a = annotate t (M.add l b.uses labels) a in
      node (NBlock (l, a, b)) ~written:(S.union a.written b.written) ~behind:(both (M.remove l a.behind) b.behind)
        ~on_the_way:(S.union (if jumps b || M.exists (fun other _ -> other <> l) a.behind then a.on_the_way else none) b.on_the_way)
        (S.union a.uses b.uses) (S.union a.taken b.taken) (S.union a.makes b.makes)
  | Jump l ->
      let uses = M.find l labels in
      node (NJump l) ~behind:(M.singleton l uses) uses none none
  | Return a ->
      let a = annotate t labels a in
      { a with d = NReturn a }
  | Once (name, a, k) -> (
      let a = annotate t labels a in
      match a.d with
      | Leaf x when is_static x -> a
      | NLet (v, { d = Leaf x; _ }, { d = Leaf (Var w); _ }) when v = w && is_static x -> node (Leaf x) none none none
      | _ -> { a with d = NOnce (name, a, k) })
  | Stop _ | StopNumbers _ -> node (NStop e) none none none
  | _ -> ( match fixed_of t e with Some x -> node (Leaf (Fixed x.constant)) none none none | None -> act t e)

(* An operation on variables and numbers. *)
and act t e =
    let none = S.empty in
    let es = Cases.parts e in
    let what = match e with Part (_, i, _) -> part i | Tag _ -> tag | _ -> whole in
    (* `compare` sees at once that it is the same one, `=` goes through all words. *)
    let is_known x layout = List.exists (fun other -> compare other layout = 0) (Table.find_all t.layouts x) in
    (match e with Part (Var x, _, layout) when not (is_known x layout) -> Table.add t.layouts x layout | _ -> ());
    let add (uses, taken) operand takes =
      match operand with
      | Var v when is_reference t v ->
          let c = code v what in
          (S.add c uses, if takes then S.add c taken else taken)
      | _ -> (uses, taken)
    in
    let uses, taken = List.fold_left2 add (none, none) es (takes t e) in
    let writes = writes_to t e in
    let written = if List.exists Fun.id writes then snd (List.fold_left2 add (none, none) es writes) else none in
    node (Act e) ~written uses taken (match e with Object (_, es, _) -> S.singleton (List.length es) | _ -> none)

(* ---- 3. which parameters does a function take over? ---- *)

(* Gives for each function what `annotate` says of it with all of this known. *)
let infer t functions =
  (* Functions that are called by address do not know who calls them: they take over everything. *)
  let by_address = Hashtbl.create 16 in
  let callers = Hashtbl.create 64 and calls = Hashtbl.create 64 in
  let caller = ref "" in
  let rec find = function
    | Call (f, es, _) ->
        if not (List.mem !caller (Hashtbl.find_all callers f)) then (
          Hashtbl.add callers f !caller;
          Hashtbl.add calls !caller f);
        List.iter find es
    | Closure (f, es, _) ->
        if not (is_for_the_runtime f) then Hashtbl.replace by_address f ();
        List.iter find es
    | Let (_, a, b) | Many (_, a, b) | Block (_, a, b) -> find a; find b
    | If (a, b, c) -> find a; find b; find c
    | Return a | Once (_, a, _) | Sure (_, a) | Gone (_, a) -> find a
    | Var _ | Int _ | Str _ | Message _ | Plain _ | Fixed _ | Jump _ | Stop _ -> ()
    | e -> List.iter find (Cases.parts e)
  in
  List.iter (fun f -> caller := f.name; find f.body) functions;
  List.iter
    (fun f ->
      let all = Hashtbl.mem by_address f.name in
      Hashtbl.replace t.writes f.name (Array.of_list (List.map (fun _ -> false) f.params));
      Hashtbl.replace t.modes f.name (Array.of_list (List.map (fun (v, kind) -> is_object kind && (all || Table.mem t.given v)) f.params)))
    functions;
  (* The functions to look at again: what they call, or they themselves, take over more than was known. *)
  let again = Hashtbl.create 64 in
  let changed f = List.iter (fun f -> Hashtbl.replace again f ()) (Hashtbl.find_all callers f) in
  let take f i =
    let modes = Hashtbl.find t.modes f in
    if not modes.(i) then (
      if is_for_the_runtime f then failwith (f ^ " keeps what it only may look at");
      modes.(i) <- true;
      changed f)
  in
  let found = Hashtbl.create 64 in
  let look f =
    t.times <- lazy (let times = Table.create 64 in Cases.tally times 1 f.body; times);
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
          (* The same if the new record comes back as its words: then none is made here, but the caller would hold the old one beside it, and copy what it
             writes to next. *)
          let words = List.length f.results in
          let reused = List.exists (fun layout -> S.mem layout.size body.makes || (layout.always && words > 1 && words >= layout.size)) (Table.find_all t.layouts v) in
          (* The runtime only lends what it gives to an order. What that hands on gets a holder of its own. *)
          if (not (is_for_the_runtime f.name)) && (S.mem (code v whole) mine || ((not (S.is_empty mine)) && (reused || writes.(i)))) then take f.name i)
      f.params;
    (* What was found of the parameters of this function counts below. It says nothing new about its own body, unless it calls itself. *)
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
      | NLet (_, _, b) | NMany (_, _, b) | NSure (_, b) | NGone (_, b) | NReturn b -> last b
      | NIf (_, a, b) | NBlock (_, a, b) -> last a; last b
      | Act (Call (g, es, _)) ->
          let modes = Hashtbl.find t.modes g in
          List.iteri
            (fun i e -> match e with Var v when is_reference t v && (not modes.(i)) && not (stays v) -> Hashtbl.replace again g (); take g i | _ -> ())
            es
      | _ -> ()
    in
    if not (Hashtbl.mem by_address f.name) then last body
  in
  List.iter (fun f -> Hashtbl.replace again f.name ()) functions;
  (* Behind those that they call, since these have to be known first: so most are looked at once. What is found is the same in any order: nothing that a function
     takes over is ever taken back. *)
  let by_name = Hashtbl.create 64 and ordered = ref [] in
  List.iter (fun (f : func) -> Hashtbl.replace by_name f.name f) functions;
  let rec visit name =
    match Hashtbl.find_opt by_name name with
    | None -> ()
    | Some f ->
        Hashtbl.remove by_name name;
        List.iter visit (Hashtbl.find_all calls name);
        ordered := f :: !ordered
  in
  List.iter (fun (f : func) -> visit f.name) functions;
  let functions = List.rev !ordered in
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
  used_as : S.t M.t; (* for each owned variable all that may stand for it or a part of it: code v whole for any use of v, or one word of an object that
                        was taken apart *)
  expects : S.t M.t; (* what the place behind a label owns *)
  aside : (int * int) list; (* memory that waits for something behind this piece; a Return never gets there *)
}

let rec name env v = match M.find_opt v env.names with Some other -> name env other | None -> v

(* A function can have thousands of bindings, and at each one most of what is used or owned stays as it was. So nothing here goes through all of it:
   `needed` asks for one variable, and `go` gets those of which it may not know whether they are still needed. *)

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

let known_as t env v =
  match if is_reference t v then owner t env v else None with
  | Some own -> { env with used_as = M.add own (S.add (code v whole) (Option.value (M.find_opt own env.used_as) ~default:S.empty)) env.used_as }
  | None -> env

let owns env vs = { env with own = S.union env.own vs; used_as = S.fold (fun v all -> M.add v (S.singleton (code v whole)) all) vs env.used_as }

let is_among uses c =
  if c mod room = whole then match S.find_first_opt (fun other -> other >= c) uses with Some other -> other <= c + tag | None -> false
  else S.mem c uses

(* Is `v` in `live t env uses`? The last name is the one that is most often still used. *)
let needed env uses v =
  match M.find_opt v env.used_as with Some all -> is_among uses (S.max_elt all) || S.exists (is_among uses) all | None -> false

(* `after`: what is used behind a piece, each with what was known there. *)
let is_after after v = List.exists (fun (env, uses) -> needed env uses v) after

let drops set e = S.fold (fun v e -> Drop (v, e)) set e
let dups list e = List.fold_right (fun v e -> Dup (v, e)) list e
let releases memory e = List.fold_right (fun (v, _) e -> Release (v, e)) memory e

(* `after`: what is still needed behind this piece. Everything else that is owned here is handed on or dropped on every way
   through it. A reference that it gives is owned. `ask`: all that is owned and may be needed neither here nor behind. *)
let rec go t env after ~ask node =
  match node.d with
  (* First of all: what comes behind it decides, as without it. *)
  | NGone (g, a) ->
      let value = function Var v -> Var (name env v) | Tag (Var v, n) -> Tag (Var (name env v), n) | e -> e in
      let because = match g.because with Is_not w -> Is_not { w with value = value w.value } | Is w -> Is { w with value = value w.value } | Left_out (v, Part (x, i, layout)) -> Left_out (v, Part (value x, i, layout)) | other -> other in
      Gone ({ g with because }, go t env after ~ask a)
  | NStop e ->
      (* The program ends, so nothing needs to be dropped. *)
      let es, rebuild = match e with Stop _ -> ([], fun _ -> e) | _ -> operands e in
      rebuild (List.map (rename env) es)
  | _ ->
      let dead = S.filter (fun v -> S.mem v env.own && not (needed env node.uses v || is_after after v)) ask in
      let memory, unused = List.partition (fun (_, size) -> S.mem size node.makes) env.memory in
      let env = { env with own = S.fold S.remove dead env.own; memory } in
      let next =
        match apart t env after node with
        | Some (x, i, layout) -> open_ t env after node x i layout go
        | None -> (
            match with_its_part t env after node with
            | None -> piece t env after node
            | Some (x, own, node) -> Let (own, Dup (x, Var x), go t (owns env (S.singleton own)) after ~ask:S.empty node))
      in
      drops dead (releases unused next)

(* `v` is a name for the word `own` of an object that was taken apart. What is known of the layout of `v` holds for both. *)
and same_object t v own =
  let known = Table.find_all t.layouts own in
  List.iter (fun layout -> if not (List.exists (fun other -> compare other layout = 0) known) then Table.add t.layouts own layout) (Table.find_all t.layouts v)

(* Can `x` be taken apart in front of this piece? Only if it is needed as a whole nowhere behind, and by nobody who does not know of it.
   Then: the words that are needed, and the variables that are parts of it already. *)
and words_of t env after node x =
  let is_jumped_to () = M.exists (fun _ uses -> needed env uses x) node.behind in
  if (not (S.mem x env.own)) || is_after after x || (Table.mem t.unsure x && not (S.mem x env.sure)) || is_jumped_to () then None
  else
    (* Those that stand for `x` itself, and the parts of it that have a name. *)
    let itself, others = S.partition (fun c -> c mod room <> whole || name env (c / room) = x) (M.find x env.used_as) in
    let add_uses c all =
      if c mod room = whole then S.fold (fun c all -> S.add (c mod room) all) (codes_of (c / room) node.uses) all
      else if S.mem c node.uses then S.add whole all
      else all
    in
    let mine = S.fold add_uses itself S.empty in
    if S.mem whole mine || S.mem tag mine then None
    else
      let children = List.filter_map (fun c -> if is_among node.uses c then child_of t env x (c / room) else None) (S.elements others) in
      Some (List.map (fun what -> what - 1) (S.elements mine), List.sort_uniq Int.compare children)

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
      List.iter (fun child -> same_object t child (M.find (of_child child) own_of)) children;
      let memory = if S.mem layout.size node.makes then Some (t.fresh ()) else None in
      Option.iter (fun m -> Table.replace t.kinds m Raw) memory;
      let owned = List.filter_map (fun (j, own) -> if is_ref layout j then Some own else None) parts in
      let used_as = M.find x env.used_as and owned = S.of_list owned in
      let env = owns { env with own = S.remove x env.own; used_as = M.remove x env.used_as } owned in
      let env =
        {
          env with
          names = List.fold_left (fun names child -> M.add child (M.find (of_child child) own_of) names) env.names children;
          opened = M.add x own_of env.opened;
          memory = (match memory with Some m -> (m, layout.size) :: env.memory | None -> env.memory);
        }
      in
      (* Whoever stood for `x` stands for its words now, and whoever stood for a part of it for that part. *)
      let env =
        S.fold
          (fun c env ->
            let v = c / room in
            if c mod room <> whole then env
            else if name env v <> x then known_as t env v
            else
              let word env (j, own) =
                if is_ref layout j then { env with used_as = M.add own (S.add (code v (part j)) (M.find own env.used_as)) env.used_as } else env
              in
              List.fold_left word env parts)
          used_as env
      in
      (* Each of these words is used in this piece: `annotate` leaves out a read that nobody uses. *)
      Open (x, layout, parts, memory, next t env after ~ask:S.empty node)

(* A record that would hold a part while somebody else gets it, although only other parts are needed behind that. *)
and apart t env after node =
  let first, rest =
    match node.d with
    | NLet (_, { d = Act (Part _ | Item _); _ }, _) -> (S.empty, [])
    | NLet (_, a, b) | NMany (_, a, b) -> (a.taken, [ b.uses ])
    (* Not what an arm hands on that ends there: nobody comes from it to the arms behind it. *)
    | NBlock (_, a, b) -> (a.on_the_way, [ b.uses ])
    | NIf (a, b, c) -> (a.taken, [ b.uses; c.uses ])
    | _ -> (S.empty, [])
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
  (* Many words of one object can be candidates; the answer is the same for all of them. *)
  let rec first_good refused words =
    match words () with
    | Seq.Nil -> None
    | Seq.Cons (c, words) -> (
        match candidate c with
        | Some (x, _, _) as good when not (S.mem x refused) ->
            if (not (is_after after x)) && List.exists (fun uses -> needed env uses x) rest && words_of t env after node x <> None then good
            else first_good (S.add x refused) words
        | _ -> first_good refused words)
  in
  if S.is_empty first then None else first_good S.empty (S.to_seq first)

(* A call that takes over an object and besides it a part that it writes to: `update(s.items, i, x ↦ x + total(s))` if the lambda is known. It lets go of `s` before it
   writes, but if somebody needs the rest of `s` behind that, we would still hold it. So the call gets a holder of its own, and then `apart` can take ours apart in front of
   it. Gives the object, that holder, and the same piece with it. *)
and with_its_part t env after node =
  let one a b again =
    match a.d with
    | Act ((Call _ | Apply _) as e) -> (
        let es, rebuild = operands e in
        let modes = takes t e and writes = writes_to t e in
        let as_whole x = function Var v -> name env v = x | _ -> false in
        let is_good x =
          S.mem x env.own
          && List.exists2 (fun e writes -> match e with Var v when writes && is_reference t v -> child_of t env x v <> None | _ -> false) es writes
          && List.for_all2 (fun e takes -> takes || not (as_whole x e)) es modes
          && needed env b.uses x
          && (not (is_after after x))
          && words_of t env after b x <> None
        in
        match List.find_map (function Var v when is_reference t v && is_good (name env v) -> Some (name env v) | _ -> None) es with
        | None -> None
        | Some x ->
            let own = t.fresh () in
            Table.replace t.kinds own Ref;
            tell (fun told -> List.iter (Table.add told.names own) (List.rev (Table.find_all told.names x)));
            let names = List.filter_map (function Var v as e when as_whole x e -> Some v | _ -> None) es in
            let changed set = if List.exists (fun v -> S.mem (code v whole) set) names then S.add (code own whole) (List.fold_left (fun set v -> S.remove (code v whole) set) set names) else set in
            let a = { a with d = Act (rebuild (List.map (fun e -> if as_whole x e then Var own else e) es)); uses = changed a.uses; taken = changed a.taken; written = changed a.written } in
            Some (x, own, { node with d = again a; uses = changed node.uses; taken = changed node.taken; on_the_way = changed node.on_the_way; written = changed node.written }))
    | _ -> None
  in
  match node.d with NLet (v, a, b) -> one a b (fun a -> NLet (v, a, b)) | NMany (vs, a, b) -> one a b (fun a -> NMany (vs, a, b)) | _ -> None

and rename env = function Var v -> Var (name env v) | e -> e

and piece t env after node =
  match node.d with
  | NStop _ | NGone _ -> assert false
  | Leaf (Var v) when is_reference t v ->
      let v = name env v in
      if S.mem v env.own && not (is_after after v) then Var v else Dup (v, drops (left t env after node.uses) (Var v))
  | Leaf (Var v) -> Var (name env v)
  | Leaf (Int _ as e) -> e
  | Leaf e ->
      let v = t.fresh () in
      Table.replace t.kinds v Ref;
      Let (v, e, Dup (v, Var v))
  | Act e -> action t env after node.uses e
  | NLet (v, first, rest) -> bind t env after v first rest
  | NSure (vs, a) -> go t { env with sure = List.fold_left (fun sure v -> S.add v sure) env.sure vs } after ~ask:S.empty a
  | NMany (vs, first, rest) ->
      let value, rest = behind_value t env after vs first rest in
      Many (vs, value, rest)
  | NIf (test, a, b) ->
      let later = (env, a.uses) :: (env, b.uses) :: after in
      let own = S.fold S.remove (left t env later test.uses) env.own in
      let test = go t { env with memory = []; aside = env.memory @ env.aside } later ~ask:S.empty test in
      let env = { env with own } in
      If (test, go t env after ~ask:own a, go t env after ~ask:own b)
  | NBlock (l, a, b) ->
      let expected = S.filter (fun v -> needed env b.uses v || is_after after v) env.own in
      let first = go t { env with expects = M.add l expected env.expects } after ~ask:env.own a in
      Block (l, first, go t { env with own = expected; memory = [] } after ~ask:S.empty b)
  | NJump l ->
      assert (S.equal env.own (M.find l env.expects));
      Jump l
  | NReturn a -> Return (releases env.aside (go t { env with aside = [] } [] ~ask:env.own a))
  | NOnce (name, a, k) -> Once (name, go t env [] ~ask:env.own a, k)

(* What was needed for these uses, and is not needed behind them. *)
and left t env after uses = S.filter (fun v -> S.mem v env.own && not (is_after after v)) (live t env uses)

and action t env after uses e =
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
            if S.mem v env.own && (not (is_after after v)) && (not (S.mem v looked_at)) && not (S.mem v moved) then (S.add v moved, more)
            else (moved, v :: more)
        | _ -> (moved, more))
      (S.empty, []) es modes
  in
  let left = S.diff (left t env after uses) moved in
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
      | Call (f, _, _) when List.compare_length_with (Hashtbl.find t.results f) 1 <> 0 ->
          let vs = List.map named (Hashtbl.find t.results f) in
          Many (vs, e, drops behind (Words (List.map (fun v -> Var v) vs)))
      | _ ->
          let v = named (Option.value (find_kinds t e) ~default:Raw) in
          Let (v, e, drops behind (Var v))
  in
  dups (List.rev more) (drops (S.diff left behind) (releases unused e))

and bind t env after v first rest =
  let ask = live t env first.uses in
  match first.d with
  (* `norm` and `share` put `w` in the place of `v`. A second name would be a holder that nobody counts, and the object would go away too early (bn-2k8m). *)
  | Leaf (Var w) when is_reference t w -> failwith (Printf.sprintf "v%d is only another name for v%d" v w)
  | Leaf e -> Let (v, rename env e, go t env after ~ask rest)
  | Act (Part (Var x, i, layout)) -> (
      let x = name env x in
      match M.find_opt x env.opened with
      | Some parts ->
          let own = M.find i parts in
          (* A read behind the place where the object was taken apart. Without this nobody could take the word itself apart. *)
          same_object t v own;
          go t (known_as t { env with names = M.add v own env.names } v) after ~ask rest
      | None ->
          let env = known_as t env v in
          let stands_for_x c = c mod room <> whole || name env (c / room) = x in
          let taken () = is_among rest.taken (code v whole) || S.exists (fun c -> stands_for_x c && is_among rest.taken c) (M.find x env.used_as) in
          if S.mem x env.own && (S.mem layout.size rest.makes || taken ()) && words_of t env after rest x <> None then
            open_ t env after rest x i layout (fun t env after ~ask rest ->
                let own = M.find i (M.find x env.opened) in
                same_object t v own;
                go t (known_as t { env with names = M.add v own env.names } v) after ~ask rest)
          else Let (v, Part (Var x, i, layout), go t env after ~ask rest))
  | Act (Item (xs, i, Ref)) -> Let (v, Item (rename env xs, rename env i, Ref), go t (known_as t env v) after ~ask rest)
  | _ ->
      let value, rest = behind_value t env after [ v ] first rest in
      Let (v, value, rest)

and behind_value t env after vs first rest =
  let later = (env, rest.uses) :: after in
  let mine, others = List.partition (fun (_, size) -> S.mem size first.makes) env.memory in
  let own = S.fold S.remove (left t env later first.uses) env.own in
  let value = go t { env with memory = mine; aside = others @ env.aside } later ~ask:S.empty first in
  let vs = S.of_list (List.filter (is_reference t) vs) in
  (value, go t (owns { env with own; memory = others } vs) after ~ask:vs rest)

(* `before`: gets the functions as they are in front of `Flat`. From there on whatever is taken out leaves a mark, which whoever asks has to take out again (Core.without_marks).
   Gives also which parameters each function takes over. `keep`: functions that stay even if nobody calls them. *)
let placed ?keep ?before ?shapes functions fresh =
  let t =
    {
      kinds = Table.create 1024;
      results = Hashtbl.create 64;
      by_address = Hashtbl.create 16;
      modes = Hashtbl.create 64;
      given = Table.create 64;
      writes = Hashtbl.create 64;
      parents = Table.create 1024;
      origins = Table.create 1024;
      layouts = Table.create 64;
      early = Table.create 16;
      fixed = Table.create 64;
      times = lazy (Table.create 1);
      anew = Table.create 8;
      gone = 0;
      unsure = Table.create 64;
      never = Table.create 8;
      marks = before <> None;
      asked = Table.create 16;
      fresh;
    }
  in
  (* A loop that `Lower` made a function of its own may have a variable of the function around it as a parameter. There it comes. *)
  let note_kinds f = List.iter (fun (v, kind) -> Table.remove t.never v; Table.replace t.kinds v kind) f.params; ignore (find_kinds t f.body) in
  let note_results functions = List.iter (fun f -> Hashtbl.replace t.results f.name f.results) functions in
  let functions = List.map (fun f -> { f with body = not_made t (norm t M.empty f.body) }) functions in
  note_results functions;
  let functions = Known.program ?keep ~fresh ~kinds:t.kinds ~never:t.never ~note_kinds ~give_results:(Hashtbl.replace t.results) ~not_made:(not_made t) ~take:(fun v -> Table.replace t.given v ()) functions in
  (* Some of them are not called by their address any more. *)
  Hashtbl.reset t.by_address;
  let functions = Cases.program ?keep fresh (norm t M.empty) functions in
  let functions = List.map (fun f -> { f with body = fst (reached { t with marks = false } f.body) }) (Late.program ?keep fresh (norm t M.empty) functions) in
  note_results functions;
  List.iter note_kinds functions;
  Option.iter (fun before -> before functions) before;
  let functions = Flat.program ~marks:t.marks ?shapes fresh t.kinds t.by_address ~given:t.given functions in
  List.iter (fun f -> Hashtbl.replace t.results f.name f.results) functions;
  let functions =
    List.map
      (fun f ->
        List.iter (fun (v, kind) -> Table.remove t.never v; Table.replace t.kinds v kind) f.params;
        (* Once more for each level of records in records. *)
        let rec shared e = match in_front t e with e, true -> shared (share t M.empty M.empty M.empty e) | e, false -> e in
        (* `share` first: `early` has to see that it is the same record. *)
        let f = { f with body = fst (reached t (shared (early t (share t M.empty M.empty M.empty f.body)))) } in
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
    let env = { own = S.empty; sure = S.empty; names = M.empty; opened = M.empty; memory = []; used_as = M.empty; expects = M.empty; aside = [] } in
    { f with body = go t (owns env own) [] ~ask:own body }
  in
  let functions = List.map one functions in
  (functions, t.kinds, t.modes)

let program functions fresh =
  let functions, kinds, _ = placed functions fresh in
  (functions, kinds)

(* A program before the counting of references. `last`: its largest variable. The rest of the way to the machine code sees nothing else. This stands here and not in
   lower.ml: what test/results.ml keeps for such a program hangs on this file, and not on that one. *)
type lowered = { code : func list; last : int }

let counted { code; last } =
  let last = ref last in
  program code (fun () -> incr last; !last)
