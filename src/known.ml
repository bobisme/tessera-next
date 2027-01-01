(* A function that is called with a function gets a copy in which that one is known. Core to Core, in front of `Cases`.

   `Stream.fold(rows, 0, (sum, row) ↦ sum + row.size)` calls its step through a value: nobody knows there which one it is, so all that it gets and gives is an object, and
   what the lambda uses from outside stands in one too. In a copy of `fold` for this lambda the step is called like any other function, and what it takes along
   is a parameter of the copy. Then `Cases`, `Flat` and the counting see through it.

   Known is what is made in the same function: a lambda, a function by its name, and a record or a tuple with one of these in it. Known in a copy is what was known
   where it is called, so it goes on from function to function. A `tree` is what is known of an argument. Its leaves are values that only the run knows: they become
   the parameters of the copy. Functions that are known alike with other leaves share one copy.

   A copy is made only
   - if the function calls what it gets, or hands it to one that does (`reaches`);
   - if that does not come back to the same place inside of a new function (`grows`), as in f(x) ← f(y ↦ x(y) + 1): there would be a copy for each round. In
     programs/query one such function, with three lambdas around each other in any order, took all the room, and the streams got no copies;
   - if it is no larger than `most_of_function`, and all copies together are no larger than half of the program (`room`). Ours need 8 to 37 %.

   And what a function does not even look at, its copy does not get: `f` in a check in front of `update(xs, i, f)` that i is a place in xs.

   And nothing is made more often than before. What a copy needs whole, since it puts it into something else or hands it to somebody unknown, it would have to put together
   from its leaves each time, where the original only handed it on. Such a copy is given up, and so is one that hands it to such a copy (`whole`): the calls stay as they
   were. That shows only once all copies are there, so until then each call has a name of its own (`sites`).

   Nothing changes its order, and each copy counts its holders for itself. But what is handed to an unknown function is given away, and with a function that is called for
   the last time goes what it holds. `update(s.items, i, x ↦ x + total(s))` writes in place because of that: the lambda is called, `s` is gone, and then nobody else holds the
   items. In the copy `s` is a parameter that is only read. `infer` in memory.ml would borrow it, so whoever calls would hold it until the end, and each such update
   would copy the array. So the copy takes over what the original gave away (`given`). *)

open Core
module M = Map.Make (Int)

(* Off for tests that compare: TESSERA_KNOWN=0. *)
let on = ref (Sys.getenv_opt "TESSERA_KNOWN" <> Some "0")

(* How many copies the last program got, also those that nobody needed in the end. For test/parts/code_size.ml. *)
let tried = ref 0

let most_of_function = 1000 (* pieces of a function that is copied *)
let most_in_place = 30 (* pieces of one that stands in the place of its call instead *)
let most_known = 40 (* functions and records in all arguments of a call *)
let small_program = 1500 (* pieces. In one of this size copies may take as much as all the rest: a single loop over a table does *)
let most_leaves = 24 (* and what they take along: parameters *)

(* Of a variable: a function and what it takes along, or a record with a function in it. *)
type value = Function of string * exp list | Record of exp list

(* The variables are those of the values in the function that calls. *)
type tree = Leaf of exp | Of_function of int * string * tree list | Of_record of int * tree list | Ignored of tree (* the function never looks at it *)

type copy = {
  name : string;
  of_ : func;
  leaves : (int * kind) list; (* the parameters *)
  together : (int * exp) list; (* the arguments of the original, put together from them again; the last one first *)
  mutable raw : exp;
  mutable body : exp; (* without what nobody needs *)
  mutable whole : bool; (* it needs one of those as an object *)
  mutable users : copy list; (* that hand such a one to it *)
}

type t = {
  cases : Cases.t;
  kinds : kind Table.t;
  valueless : unit Table.t; (* of variables whose value never comes, since the program stops there: nobody knows of which kind they are *)
  note_kinds : func -> unit;
  noted : (string, unit) Hashtbl.t; (* functions whose variables have their kind *)
  give_results : string -> kind list -> unit;
  known : value Table.t;
  put_together : unit Table.t; (* variables of `together` that take memory *)
  parents : int Table.t; (* a part of what? *)
  given : unit Table.t; (* variables that the original gave to an unknown function *)
  handed_out : unit Table.t; (* the known ones: with all that is in them *)
  facts : (string, facts) Hashtbl.t;
  reached : (string * int * int, unit) Hashtbl.t;
  never : (string * int * int, unit) Hashtbl.t;
  growing : (string * int, bool) Hashtbl.t;
  makers : (string, bool) Hashtbl.t;
  copies : (string, copy) Hashtbl.t; (* by the function and what is known *)
  sites : (string, copy * exp) Hashtbl.t; (* the calls of copies, by the name that they have for now, and what stood there *)
  looks : (string, Cases.look) Hashtbl.t;
  mutable all : copy list; (* the last one first *)
  waiting : (unit -> unit) Queue.t;
  mutable room : int;
  mutable changed : bool; (* the function that is looked at *)
}

(* What a function does with its parameters: those that it calls, and to whom it hands which one. A parameter is a number and -1, or 0 and what the function itself has taken along. *)
and facts = {
  called : (int * int) list;
  handed : ((int * int) * (string * int * int)) list;
  wrapped : ((int * int) * (string * int * int)) list; (* those that it hands on inside of a function or a record that it makes *)
  ignored : bool list (* for each parameter: nobody reads it *)
}

let func t f = Hashtbl.find t.cases.functions f

(* ---- what is known of a value ---- *)

exception Too_much

let rec tree t left e =
  match e with
  | Var v -> (
      let all es = decr left; if !left < 0 then raise Too_much else List.map (tree t left) es in
      match Table.find_opt t.known v with
      | Some (Function (g, es)) -> Of_function (v, g, all es)
      | Some (Record es) -> Of_record (v, all es)
      | None -> Leaf e)
  | _ -> Leaf e

let rec leaves = function Leaf e -> [ e ] | Ignored _ -> [] | Of_function (_, _, all) | Of_record (_, all) -> List.concat_map leaves all

(* The same text for the same functions at the same places, and only for these: a name can have any sign in it, so its length stands in front. *)
let rec key = function
  | Leaf _ -> "_"
  | Ignored _ -> "-"
  | Of_function (_, g, all) -> Printf.sprintf "%d:%s(%s)" (String.length g) g (String.concat "" (List.map key all))
  | Of_record (_, all) -> "{" ^ String.concat "" (List.map key all) ^ "}"

let rec root t v = match Table.find_opt t.parents v with Some parent -> root t parent | None -> v

(* Each known one only once: with functions that take along two others each, there are as many ways as leaves of a tree. *)
let rec give_away t = function
  | Var v -> (
      match Table.find_opt t.known v with
      | Some (Function (_, es) | Record es) -> if not (Table.mem t.handed_out v) then (Table.replace t.handed_out v (); List.iter (give_away t) es)
      | None -> Table.replace t.given (root t v) ())
  | _ -> ()

let is_known t = function Var v -> Table.mem t.known v | _ -> false
let atom env e = match e with Var v -> Option.value (M.find_opt v env) ~default:e | _ -> e

(* ---- is it worth a copy? ---- *)

(* Does it only make a function, or put a record together that has one in it, as Stream.map does? Then it stands in the place of its call, so that the function is known there. *)
let rec is_maker t f =
  match Hashtbl.find_opt t.makers f with
  | Some found -> found
  | None ->
      Hashtbl.replace t.makers f false;
      let functions = Table.create 8 in
      let is_function = function Var v -> Table.mem functions v | _ -> false in
      let rec go e =
        match e with
        | Let (v, Closure _, b) -> Table.replace functions v (); go b
        | Let (v, Object (false, es, _), b) -> if List.exists is_function es then Table.replace functions v (); go b
        | Let (_, _, b) -> go b
        | Object (false, es, _) -> List.exists is_function es
        | Closure (g, _, _) -> not (is_for_the_runtime g)
        | Var _ -> is_function e
        | Call (g, _, _) -> is_maker t g
        | _ -> false
      in
      let found = go (func t f).body && Cases.is_small t.cases f in
      Hashtbl.replace t.makers f found;
      found

let facts_of t f =
  match Hashtbl.find_opt t.facts f with
  | Some facts -> facts
  | None ->
      let { params; body; _ } = func t f in
      let from = Table.create 16 and inside = Table.create 16 and called = ref [] and handed = ref [] and wrapped = ref [] and read = Table.create 16 in
      List.iteri (fun i (v, kind) -> if is_object kind then Table.add from v (i, -1)) params;
      let of_ = function Var v -> Table.find_all from v | _ -> [] in
      let also w one = if not (List.mem one (Table.find_all from w)) then Table.add from w one in
      let within = function Var v -> Table.find_all inside v | _ -> [] in
      let to_function g part es =
        let each k e =
          List.iter (fun one -> handed := (one, part g k) :: !handed) (of_ e);
          List.iter (fun one -> wrapped := (one, part g k) :: !wrapped) (within e)
        in
        List.iteri each es
      in
      (* As in f(⟨..s, state: rest⟩): a record around what was in a record before is no deeper than that one. *)
      let taken_out = Table.create 16 in
      let is_taken_out = function Var v -> Table.mem taken_out v | _ -> false in
      let put_into ?(record = false) w es =
        List.iter (Table.add inside w) (List.sort_uniq compare (List.concat_map (fun e -> (if record && is_taken_out e then [] else of_ e) @ within e) es))
      in
      let rec go e =
        (match e with
        | Let (w, Part (x, k, _), _) ->
            (match x with Var x when List.mem_assoc x params -> Table.replace taken_out w () | _ -> ());
            List.iter (Table.add inside w) (within x);
            List.iter (fun (i, part) -> also w (i, part); if i = 0 && part = -1 then also w (0, k - 1)) (of_ x)
        | Let (w, Object (false, es, _), _) -> put_into ~record:true w es; List.iter (fun e -> List.iter (also w) (of_ e)) es
        | Let (w, Closure (_, es, _), _) -> put_into w es
        | Let (w, Call (g, es, _), _) when is_maker t g -> put_into w es
        | Closure (g, es, _) -> to_function g (fun g k -> (g, 0, k)) es
        | Call (g, es, _) -> to_function g (fun g k -> (g, k, -1)) es
        | Apply (x, es, _, _) -> List.iter (fun e -> called := of_ e @ !called) (x :: es)
        | Var v -> Table.replace read v ()
        | _ -> ());
        List.iter go (Cases.parts e)
      in
      go body;
      let facts = { called = List.sort_uniq compare !called; handed = List.sort_uniq compare !handed; wrapped = List.sort_uniq compare !wrapped; ignored = List.map (fun (v, _) -> not (Table.mem read v)) params } in
      Hashtbl.replace t.facts f facts;
      facts

(* Is this one of `f` called there, or by somebody who gets it from there? *)
let reached t one =
  let seen = Hashtbl.create 8 in
  let rec go ((f, i, part) as one) =
    Hashtbl.mem t.reached one
    || (not (Hashtbl.mem t.never one || Hashtbl.mem seen one))
       && (Hashtbl.replace seen one ();
           let facts = facts_of t f in
           let found = List.mem (i, part) facts.called || List.exists (fun (mine, next) -> mine = (i, part) && go next) facts.handed in
           if found then Hashtbl.replace t.reached one ();
           found)
  in
  let found = go one in
  (* Only if nothing was found all of them were looked at to the end. *)
  if not found then Hashtbl.iter (fun one () -> Hashtbl.replace t.never one ()) seen;
  found

let reaches t f i = reached t (f, i, -1)

(* Does what this function gets there come back to the same place inside of something new, so that there is more around it in each round? *)
let grows t f i =
  match Hashtbl.find_opt t.growing (f, i) with
  | Some known -> known
  | None ->
      let seen = Hashtbl.create 8 in
      let rec go ((f', i', part) as one) grown =
        (grown && f' = f && i' = i && part = -1)
        || (not (Hashtbl.mem seen (one, grown)))
           && (Hashtbl.replace seen (one, grown) ();
               let facts = facts_of t f' in
               let next grown (mine, next) = mine = (i', part) && reached t next && go next grown in
               List.exists (next grown) facts.handed || List.exists (next true) facts.wrapped)
      in
      let found = go (f, i, -1) false in
      Hashtbl.replace t.growing (f, i) found;
      found

(* ---- the code ---- *)

type env = {
  put : exp M.t; (* variables and numbers in the place of variables *)
  labels : int M.t;
  renames : bool; (* this code stands somewhere else too, so its variables get names of their own *)
  depth : int; (* of functions in the place of their calls *)
  by : Place.pos; (* as in Cases *)
  inside : copy option;
}

(* For Explain: it is called what that one is called. *)
let told_like v own =
  tell (fun told ->
      let rec all = function [] -> () | x :: rest -> all rest; Table.add told.names own x in
      all (Table.find_all told.names v);
      List.iter (Table.add told.parts own) (List.rev (Table.find_all told.parts v));
      List.iter (Table.add told.read_at own) (List.rev (Table.find_all told.read_at v)))

let told_part own of_ k = tell (fun told -> Table.replace told.words own (of_, k))

let fresh t kind =
  let v = t.cases.fresh () in
  Table.replace t.kinds v kind;
  v

let kind_of t = function Var v -> Table.find t.kinds v | _ -> Raw

(* A loop that `Lower` made a function of its own has variables of the function around it as parameters. What is known of them there is not known here: also somebody else calls it. *)
let forget t v = Table.remove t.known v; Table.remove t.parents v; Table.remove t.handed_out v

let note t (f : func) =
  if not (Hashtbl.mem t.noted f.name) then (
    Hashtbl.replace t.noted f.name ();
    t.note_kinds f)

let rec go t env e =
  match e with
  | Var _ -> atom env.put e
  | Int _ | Str _ | Message _ | Plain _ | Stop _ -> e
  | Let (v, a, b) -> bind t env v (go t env a) b
  | If (a, b, c) ->
      let a = go t env a in
      let b = go t env b in
      If (a, b, go t env c)
  | Block (l, a, b) when env.renames ->
      let own = t.cases.fresh () in
      let a = go t { env with labels = M.add l own env.labels } a in
      Block (own, a, go t env b)
  | Block (l, a, b) ->
      let a = go t env a in
      Block (l, a, go t env b)
  | Jump l -> Jump (Option.value (M.find_opt l env.labels) ~default:l)
  | Return a -> Return (go t env a)
  | Once (name, a, kind) -> Once (name, go t env a, kind)
  | _ -> (
      let es, rebuild = operands e in
      match Cases.written_at env.by (rebuild (List.map (atom env.put) es)) with
      | Call (f, es, pos) as e -> call t env e f es pos
      | Apply (Var v, es, _, pos) as e -> (
          match Table.find_opt t.known v with
          | Some (Function (g, _)) -> t.changed <- true; List.iter (give_away t) (Var v :: es); call t env (Call (g, Var v :: es, pos)) g (Var v :: es) pos
          | _ -> e)
      (* Only a function in a record gets another name for this. An array in it would have two holders while the record is there. If nobody needs the record, `not_made` does the rest. *)
      | Part (Var v, i, _) as e -> (
          match Table.find_opt t.known v with
          | Some (Record es) when is_known t (List.nth es i) || Table.mem t.put_together v -> t.changed <- true; List.nth es i
          | Some (Function (_, es)) when i > 0 -> t.changed <- true; List.nth es (i - 1)
          | _ -> e)
      | e -> e)

and bind t env v a b =
  match a with
  | Let (w, x, y) -> Let (w, x, bind t env v y b)
  (* What stands behind it is never reached, and would get copies by a kind that is not true. No test needs this line: a parameter has the kind that the original gives it. *)
  | _ when Table.mem t.valueless v -> t.changed <- true; a
  | Var _ | Int _ -> go t { env with put = M.add v a env.put } b
  | _ ->
      let own, env =
        if not env.renames then (v, env)
        else
          let own = fresh t (Table.find t.kinds v) in
          told_like v own;
          (own, { env with put = M.add v (Var own) env.put })
      in
      forget t own;
      (match a with
      | Closure (g, es, _) when not (is_for_the_runtime g) -> Table.replace t.known own (Function (g, es))
      | Object (false, es, _) when List.exists (is_known t) es -> Table.replace t.known own (Record es)
      | Part (Var x, _, _) -> Table.replace t.parents own x
      | _ -> ());
      Let (own, a, go t env b)

(* `as_it_was`: this call. *)
and call t env as_it_was f es pos =
  let is_maker = is_maker t f in
  if not (is_maker || List.exists (is_known t) es) then as_it_was
  else
    let old = func t f in
    let left = ref most_known in
    let tree_of i e =
      if not (is_known t e) then Leaf e
      else if List.nth (facts_of t f).ignored i then Ignored (tree t left e)
      else match tree t left e with Of_function (_, g, _) as found when i = 0 && g = f -> found | found -> if reaches t f i && not (grows t f i) then found else Leaf e
    in
    let trees = match List.mapi tree_of es with trees -> trees | exception Too_much -> List.map (fun e -> Leaf e) es in
    let is_useful = List.exists (function Leaf _ -> false | _ -> true) trees in
    let { Cases.size; _ } = Hashtbl.find t.looks f in
    if size > most_of_function || not (is_maker || is_useful) then as_it_was
    else if env.depth < 8 && size <= t.room && Cases.is_small t.cases f && (is_maker || size <= most_in_place) then (
      t.room <- t.room - size;
      t.changed <- true;
      note t old;
      let put = List.fold_left2 (fun put (v, _) e -> M.add v e put) M.empty old.params es in
      let by = if in_library env.by then pos else env.by in
      go t { env with put; labels = M.empty; renames = true; depth = env.depth + 1; by } old.body)
    else if not is_useful then as_it_was
    else
      let given = List.concat_map leaves trees in
      let name = f ^ "\n" ^ String.concat "" (List.map key trees) in
      match Hashtbl.find_opt t.copies name with
      | None when List.length given > most_leaves || size > t.room -> as_it_was
      | found ->
          t.changed <- true;
          let copy = match found with Some copy -> copy | None -> let copy = copy_of t old trees in Hashtbl.replace t.copies name copy; t.room <- t.room - size; copy in
          Option.iter (fun user -> if List.exists (has_put_together t) trees && not (List.memq user copy.users) then copy.users <- user :: copy.users) env.inside;
          let site = copy_name f (t.cases.fresh ()) in
          t.give_results site old.results;
          Hashtbl.replace t.sites site (copy, as_it_was);
          Call (site, given, pos)

and has_put_together t = function Leaf _ -> false | Ignored one -> has_put_together t one | Of_function (v, _, all) | Of_record (v, all) -> Table.mem t.put_together v || List.exists (has_put_together t) all

and copy_of t old trees =
  note t old;
  let leaves = ref [] and together = ref [] in
  (* `kind`: what the original says of this parameter. The place that a stop names travels as a number, though it is a text. *)
  let rec again ?kind named = function
    | Leaf e ->
        let kind = match kind with Some kind -> kind | None -> kind_of t e in
        let v = fresh t kind in
        named v;
        leaves := (v, kind) :: !leaves;
        Var v
    | Ignored _ -> let v = fresh t Ref in together := (v, Str "") :: !together; Var v
    | Of_function (_, g, all) -> make named (fun es -> Closure (g, es, nowhere)) (fun es -> Function (g, es)) all
    | Of_record (_, all) -> make named (fun es -> Object (false, es, nowhere)) (fun es -> Record es) all
  and make named code value all =
    let v = fresh t Ref in
    named v;
    let es = List.mapi (fun k one -> again (fun own -> told_part own v k) one) all in
    together := (v, code es) :: !together;
    Table.replace t.known v (value es);
    (* A function that takes nothing along stands in the program, and so does a record of such functions alone. *)
    let is_free = function Var w -> Table.mem t.known w && not (Table.mem t.put_together w) | _ -> false in
    if not (match code es with Closure _ -> es = [] | _ -> List.for_all is_free es) then Table.replace t.put_together v ();
    Var v
  in
  let given = List.map2 (fun (v, kind) one -> again ~kind (told_like v) one) old.params trees in
  let name = copy_name old.name (t.cases.fresh ()) in
  let copy = { name; of_ = old; leaves = List.rev !leaves; together = !together; raw = old.body; body = old.body; whole = false; users = [] } in
  t.give_results name old.results;
  t.all <- copy :: t.all;
  let put = List.fold_left2 (fun put (v, _) e -> M.add v e put) M.empty old.params given in
  Queue.add (fun () -> copy.raw <- go t { put; labels = M.empty; renames = true; depth = 0; by = nowhere.pos; inside = Some copy } old.body) t.waiting;
  copy

let put_in_front together e = List.fold_left (fun e (v, a) -> Let (v, a, e)) e together

(* The calls of copies by their right names, or as they were. Is there one of these? *)
let settled t e =
  let any = ref false in
  let rec go e =
    match e with
    | Call (site, given, pos) -> (
        match Hashtbl.find_opt t.sites site with
        | Some ({ whole = true; _ }, as_it_was) -> any := true; as_it_was
        | Some (copy, _) -> Call (copy.name, given, pos)
        | None -> e)
    | Let (v, a, b) -> let a = go a in Let (v, a, go b)
    | If (a, b, c) -> let a = go a in let b = go b in If (a, b, go c)
    | Block (l, a, b) -> let a = go a in Block (l, a, go b)
    | Return a -> Return (go a)
    | Once (name, a, kind) -> Once (name, go a, kind)
    | e -> e
  in
  let e = go e in
  (e, !any)

(* What nobody needs any more: functions that are called without their value now, and what only they have taken along. *)
let without_unused e =
  let used = Table.create 64 in
  let rec go e =
    match e with
    | Var v -> Table.replace used v (); e
    | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ -> e
    | Let (v, a, b) -> (
        let b = go b in
        match a with (Closure _ | Object _ | Plain _ | Part _ | Str _ | Message _) when not (Table.mem used v) -> b | _ -> let a = go a in Let (v, a, b))
    | If (a, b, c) ->
        let b = go b in
        let c = go c in
        If (go a, b, c)
    | Block (l, a, b) ->
        let b = go b in
        Block (l, go a, b)
    | Return a -> Return (go a)
    | Once (name, a, kind) -> Once (name, go a, kind)
    | e -> List.iter (fun e -> ignore (go e)) (Cases.parts e); e
  in
  go e

(* Which parameters of these functions are given away, there or by somebody who gets them from there? `Cases` may put a function in the place of its call, so all of them say so
   by themselves. `calls`: whom a function calls. *)
let taken_over t ~take ~calls functions =
  let place = Table.create 64 in
  List.iter (fun (f : func) -> List.iteri (fun i (v, kind) -> if is_object kind then Table.add place v (f, i)) f.params) functions;
  let callers =
    lazy
      (let callers = Hashtbl.create 256 in
       List.iter (fun f -> List.iter (fun g -> Hashtbl.add callers g f) (calls f)) functions;
       callers)
  in
  (* Which parameters does this one hand on, and to whom? *)
  let handed = Hashtbl.create 64 and looked_at = Hashtbl.create 64 in
  let look_at (f : func) =
    if not (Hashtbl.mem looked_at f.name) then (
      Hashtbl.replace looked_at f.name ();
      List.iter (fun (v, _) -> Table.remove t.parents v) f.params;
      let rec go e =
        (match e with
        | Let (v, Part (Var x, _, _), _) -> Table.replace t.parents v x
        | Call (g, es, _) -> List.iteri (fun i e -> match e with Var v -> let v = root t v in if Table.mem place v then Hashtbl.add handed (g, i) v | _ -> ()) es
        | _ -> ());
        List.iter go (Cases.parts e)
      in
      go f.body)
  in
  let seen = Table.create 64 in
  let rec give v =
    match Table.find_all place v with
    | _ :: _ as all when not (Table.mem seen v) ->
        Table.replace seen v ();
        take v;
        List.iter
          (fun ((f : func), i) ->
            List.iter look_at (Hashtbl.find_all (Lazy.force callers) f.name);
            List.iter give (Hashtbl.find_all handed (f.name, i)))
          all
    | _ -> ()
  in
  Table.iter (fun v () -> give v) t.given

(* `not_made`: from Memory, it takes away objects that nobody needs whole. The first function is where the program starts, `keep` as in Cases. `take`: this parameter is taken over,
   also if it is only read. *)
let program ?keep ~fresh ~kinds ~never ~note_kinds ~give_results ~not_made ~take functions =
  let looks = Hashtbl.create 256 in
  let look (f : func) = Hashtbl.replace looks f.name (Cases.look f) in
  let seen (f : func) = Hashtbl.find looks f.name in
  if !on then List.iter look functions;
  if not (!on && List.exists (fun f -> (seen f).makes_functions) functions) then functions
  else
    let t =
      {
        cases = Cases.tables fresh Fun.id functions; kinds; valueless = never; handed_out = Table.create 64; note_kinds; noted = Hashtbl.create 256; give_results; known = Table.create 1024; put_together = Table.create 64;
        parents = Table.create 1024; given = Table.create 64;
        facts = Hashtbl.create 256; reached = Hashtbl.create 64; never = Hashtbl.create 64; growing = Hashtbl.create 64; makers = Hashtbl.create 256; copies = Hashtbl.create 64; sites = Hashtbl.create 64; looks; all = [];
        waiting = Queue.create (); room = 0; changed = false;
      }
    in
    t.room <- (let all = List.fold_left (fun n f -> n + (seen f).size) 0 functions in max (all / 2) (min all small_program));
    let clean e = without_unused (not_made (without_unused e)) in
    let one (f : func) =
      if not ((seen f).makes_functions || List.exists (is_maker t) (seen f).calls) then f
      else (
        t.changed <- false;
        note t f;
        List.iter (fun (v, _) -> forget t v) f.params;
        let body = go t { put = M.empty; labels = M.empty; renames = false; depth = 0; by = nowhere.pos; inside = None } f.body in
        if t.changed then { f with body } else f)
    in
    let changed = List.map one functions in
    (* Each copy may ask for others. *)
    while not (Queue.is_empty t.waiting) do (Queue.pop t.waiting) () done;
    let finish copy =
      copy.body <- clean (put_in_front copy.together copy.raw);
      let rec needs = function Let (v, a, b) -> (Table.mem t.put_together v && match a with Closure _ | Object _ -> true | _ -> false) || needs b | _ -> false in
      copy.whole <- needs copy.body
    in
    tried := List.length t.all;
    List.iter finish t.all;
    let rec spread copy = List.iter (fun user -> if not user.whole then (user.whole <- true; spread user)) copy.users in
    List.iter (fun copy -> if copy.whole then spread copy) t.all;
    let made copy =
      if copy.whole then None
      else
        let body = match settled t copy.body with body, false -> body | _, true -> clean (put_in_front copy.together (fst (settled t copy.raw))) in
        Some { name = copy.name; params = copy.leaves; results = copy.of_.results; body }
    in
    if List.for_all2 ( == ) functions changed then functions
    else
      let copies = List.filter_map made (List.rev t.all) in
      let changed = List.map2 (fun old (f : func) -> if old == f then f else (let f = { f with body = clean (fst (settled t f.body)) } in look f; f)) functions changed in
      List.iter look copies;
      let calls f = (seen f).calls in
      let functions = Cases.needed ?keep ~calls (changed @ copies) in
      taken_over t ~take ~calls functions;
      functions
