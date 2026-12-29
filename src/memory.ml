(* Who holds which object, and when it is freed. Core to Core, for one function after the other.

   Every object has a count. A variable *owns* its object if one of the counted holders is this variable. Then it has to hand
   the object on exactly once: to a function that takes it over, into another object, as the result, or to `Drop`. A variable
   that does not own its object is *borrowed*: somebody else keeps it alive for long enough.

   1. `norm`: every operation gets a name, so that its operands are variables or numbers.
   2. `annotate`: what each piece uses, what it hands on, and the sizes of the objects that it makes.
   3. `infer`: which parameters does a function take over? Those that it hands on. It borrows the others.
   4. `go`: puts Dup, Drop, Open, Reuse and Release into the code. *)

open Core
module S = Set.Make (Int)
module M = Map.Make (Int)

type tables = {
  kinds : (int, kind) Hashtbl.t; (* of all variables *)
  results : (string, kind) Hashtbl.t;
  modes : (string, bool array) Hashtbl.t; (* which parameters a function takes over *)
  parents : (int, int option) Hashtbl.t; (* a part of what? None: it stands in the program itself, as a text *)
  sizes : (int, int) Hashtbl.t; (* of the objects behind a variable, one or more *)
  fresh : unit -> int;
}

let is_reference t v = Hashtbl.find t.kinds v = Ref

(* Stands in the program itself, so it is always there. *)
let is_static = function Str _ | Message _ | Plain _ | Closure (_, []) -> true | _ -> false

(* ---- 1. names for everything ---- *)

(* The operands of an operation, and how to put others in their place. *)
let operands e =
  let one f = function [ a ] -> f a | _ -> assert false in
  let two f = function [ a; b ] -> f a b | _ -> assert false in
  match e with
  | Call (f, es) -> (es, fun es -> Call (f, es))
  | Runtime (f, es) -> (es, fun es -> Runtime (f, es))
  | Closure (f, es) -> (es, fun es -> Closure (f, es))
  | Apply (f, es, k) -> (f :: es, function f :: es -> Apply (f, es, k) | [] -> assert false)
  | Object es -> (es, fun es -> Object es)
  | Array (es, k) -> (es, fun es -> Array (es, k))
  | Join es -> (es, fun es -> Join es)
  | Tag a -> ([ a ], one (fun a -> Tag a))
  | Length a -> ([ a ], one (fun a -> Length a))
  | Part (a, i, layout) -> ([ a ], one (fun a -> Part (a, i, layout)))
  | Finite (a, place) -> ([ a ], one (fun a -> Finite (a, place)))
  | Item (a, b, k) -> ([ a; b ], two (fun a b -> Item (a, b, k)))
  | Byte (a, b) -> ([ a; b ], two (fun a b -> Byte (a, b)))
  | Op (op, es) -> (es, fun es -> Op (op, es))
  | Checked (op, a, b, place) -> ([ a; b ], two (fun a b -> Checked (op, a, b, place)))
  | StopNumbers (place, a, sign, b, why) -> ([ a; b ], two (fun a b -> StopNumbers (place, a, sign, b, why)))
  | _ -> assert false

(* Which operands an operation takes over. *)
let takes t e =
  let es, _ = operands e in
  match e with
  | Call (f, _) -> Array.to_list (Hashtbl.find t.modes f)
  | Runtime (f, _) ->
      let modes, _ = runtime f in
      List.mapi (fun i _ -> match List.nth_opt modes i with Some mode -> mode | None -> false) es
  | Closure _ | Apply _ | Object _ | Array _ -> List.map (fun _ -> true) es
  | _ -> List.map (fun _ -> false) es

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

(* Notes the kind of every variable. None: this piece never gives a value. *)
let rec find_kinds t e =
  match e with
  | Var v -> Hashtbl.find_opt t.kinds v
  | Str _ | Message _ | Plain _ | Closure _ | Object _ | Array _ | Join _ -> Some Ref
  | Let (v, a, b) ->
      Hashtbl.replace t.kinds v (Option.value (find_kinds t a) ~default:Raw);
      find_kinds t b
  | If (a, b, c) -> (
      ignore (find_kinds t a);
      let b = find_kinds t b and c = find_kinds t c in
      match b with None -> c | Some _ -> b)
  | Block (_, a, b) -> (
      let a = find_kinds t a and b = find_kinds t b in
      match a with None -> b | Some _ -> a)
  | Call (f, _) -> Some (Hashtbl.find t.results f)
  | Runtime ("stop", _) -> None
  | Runtime (f, _) -> Some (snd (runtime f))
  | Apply (_, _, k) | Item (_, _, k) -> Some k
  | Part (_, i, layout) -> Some (if is_ref layout i then Ref else Raw)
  | Return a | Once (_, a, _) ->
      ignore (find_kinds t a);
      None
  | Jump _ | Stop _ | StopNumbers _ -> None
  | _ -> Some Raw

(* ---- 2. what each piece uses ---- *)

(* A use is a variable and what of it: all, the number of its case, or one part. *)
let code v what = (v * 128) + what
let whole = 0
let tag = 127
let part i = i + 1

type node = {
  d : desc;
  uses : S.t; (* codes, of references only *)
  taken : S.t; (* codes of what is handed on *)
  makes : S.t; (* sizes of the objects that are made here *)
}

and desc =
  | Leaf of exp (* a variable, a number, or something static *)
  | Act of exp (* an operation on variables and numbers *)
  | NLet of int * node * node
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
  let below, _, _ = S.split (code v 0) set and _, _, above = S.split (code v 127) set in
  S.union below above

let rec annotate t labels e =
  let node d uses taken makes = { d; uses; taken; makes } in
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
      Option.iter (Hashtbl.replace t.parents v) parent;
      let rest = annotate t labels b in
      let mine = codes_of v rest.taken in
      let through =
        match a with Part (Var x, i, _) when is_reference t v && not (S.is_empty mine) -> S.singleton (code x (part i)) | _ -> none
      in
      node (NLet (v, first, rest))
        (S.union first.uses (without v rest.uses))
        (S.union through (S.union first.taken (without v rest.taken)))
        (S.union first.makes rest.makes)
  | If (a, b, c) ->
      let a = annotate t labels a and b = annotate t labels b and c = annotate t labels c in
      let all f = S.union (f a) (S.union (f b) (f c)) in
      node (NIf (a, b, c)) (all (fun n -> n.uses)) (all (fun n -> n.taken)) (all (fun n -> n.makes))
  | Block (l, a, b) ->
      let b = annotate t labels b in
      (* Whoever jumps there has to leave everything whole that is used there. *)
      let needed = S.union b.uses (S.map (fun c -> code (c / 128) whole) b.uses) in
      let a = annotate t (M.add l needed labels) a in
      node (NBlock (l, a, b)) (S.union a.uses b.uses) (S.union a.taken b.taken) (S.union a.makes b.makes)
  | Jump l -> node (NJump l) (M.find l labels) none none
  | Return a ->
      let a = annotate t labels a in
      { a with d = NReturn a }
  | Once (name, a, k) ->
      let a = annotate t labels a in
      { a with d = NOnce (name, a, k) }
  | Stop _ | StopNumbers _ -> node (NStop e) none none none
  | _ ->
      let es, _ = operands e in
      let what = match e with Part (_, i, _) -> part i | Tag _ -> tag | _ -> whole in
      (match e with Part (Var x, _, layout) when not (List.mem layout.size (Hashtbl.find_all t.sizes x)) -> Hashtbl.add t.sizes x layout.size | _ -> ());
      let add (uses, taken) operand takes =
        match operand with
        | Var v when is_reference t v ->
            let c = code v what in
            (S.add c uses, if takes then S.add c taken else taken)
        | _ -> (uses, taken)
      in
      let uses, taken = List.fold_left2 add (none, none) es (takes t e) in
      node (Act e) uses taken (match e with Object es -> S.singleton (List.length es) | _ -> none)

(* ---- 3. which parameters does a function take over? ---- *)

let infer t functions =
  (* Functions that are called by address do not know who calls them: they take over everything. *)
  let by_address = Hashtbl.create 16 in
  let rec find = function
    | Closure (f, es) ->
        Hashtbl.replace by_address f ();
        List.iter find es
    | Let (_, a, b) | Block (_, a, b) -> find a; find b
    | If (a, b, c) -> find a; find b; find c
    | Return a | Once (_, a, _) -> find a
    | Var _ | Int _ | Str _ | Message _ | Plain _ | Jump _ | Stop _ -> ()
    | e -> List.iter find (fst (operands e))
  in
  List.iter (fun f -> find f.body) functions;
  List.iter
    (fun f ->
      let all = Hashtbl.mem by_address f.name in
      Hashtbl.replace t.modes f.name (Array.of_list (List.map (fun (_, kind) -> all && kind = Ref) f.params)))
    functions;
  let changed = ref true in
  let take f i =
    let modes = Hashtbl.find t.modes f in
    if not modes.(i) then (
      modes.(i) <- true;
      changed := true)
  in
  let look f =
    let body = annotate t M.empty f.body in
    let modes = Hashtbl.find t.modes f.name in
    List.iteri
      (fun i (v, kind) ->
        if kind = Ref && not modes.(i) then
          let mine = codes_of v body.taken in
          (* A part that is handed on is worth it only if the object can be used again. *)
          let again = List.exists (fun size -> S.mem size body.makes) (Hashtbl.find_all t.sizes v) in
          if S.mem (code v whole) mine || ((not (S.is_empty mine)) && again) then take f.name i)
      f.params;
    (* A call in the last place has to stay there, so nothing may be left to drop behind it. *)
    let rec stays v =
      match Hashtbl.find_opt t.parents v with
      | Some None -> true
      | Some (Some parent) -> stays parent
      | None -> (
          match List.find_index (fun (p, _) -> p = v) f.params with Some i -> not (Hashtbl.find t.modes f.name).(i) | None -> false)
    in
    let rec last node =
      match node.d with
      | NLet (_, _, b) | NReturn b -> last b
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
  while !changed do
    changed := false;
    List.iter look functions
  done

(* ---- 4. the counting ---- *)

type env = {
  own : S.t; (* variables *)
  names : int M.t; (* another name for a variable *)
  opened : (int * int) list M.t; (* objects that were taken apart: word, variable *)
  memory : (int * int) list; (* free memory for an object: variable, size *)
  expects : S.t M.t; (* what the place behind a label owns *)
  aside : (int * int) list; (* memory that waits for something behind this piece; a Return never gets there *)
}

let rec name env v = match M.find_opt v env.names with Some other -> name env other | None -> v

(* Whoever has to stay alive as long as this variable is used. *)
let rec owner t env v =
  let v = name env v in
  if S.mem v env.own then Some v
  else match Hashtbl.find_opt t.parents v with Some (Some parent) when not (M.mem (name env parent) env.opened) -> owner t env parent | _ -> None

let live t env uses =
  S.fold
    (fun c found ->
      let v = name env (c / 128) and what = c mod 128 in
      let v = match M.find_opt v env.opened with Some parts -> List.assoc_opt (what - 1) parts | None -> Some v in
      match Option.bind v (owner t env) with Some v -> S.add v found | None -> found)
    uses S.empty

(* What a use means now, if the object was taken apart or has another name. *)
let translate env set =
  S.of_list
    (List.filter_map
       (fun c ->
         let v = name env (c / 128) and what = c mod 128 in
         match M.find_opt v env.opened with
         | Some parts -> Option.map (fun own -> code (name env own) whole) (List.assoc_opt (what - 1) parts)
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
      drops dead (releases unused (piece t env after node))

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
      Hashtbl.replace t.kinds v Ref;
      Let (v, e, Dup (v, Var v))
  | Act e -> action t env after e
  | NLet (v, first, rest) -> bind t env after v first rest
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
    | Object _, (memory, _) :: rest -> (Reuse (memory, es), rest)
    | _, rest -> (rebuild es, rest)
  in
  let e =
    if S.is_empty behind then e
    else
      let v = t.fresh () in
      Hashtbl.replace t.kinds v (Option.value (find_kinds t e) ~default:Raw);
      Let (v, e, drops behind (Var v))
  in
  dups (List.rev more) (drops (S.diff left behind) (releases unused e))

and bind t env after v first rest =
  match first.d with
  | Leaf e -> Let (v, rename env e, go t env after rest)
  | Act (Part (Var x, i, layout)) -> (
      let x = name env x in
      match M.find_opt x env.opened with
      | Some parts -> go t { env with names = M.add v (List.assoc i parts) env.names } after rest
      | None ->
          let uses = translate env rest.uses and rest_taken = translate env rest.taken in
          let mine = codes_of x uses in
          let only_parts = S.for_all (fun c -> c mod 128 <> whole && c mod 128 <> tag) mine in
          let others_look =
            S.exists (fun c -> c / 128 <> v && name env (c / 128) <> x && owner t env (c / 128) = Some x) uses
          in
          let taken = (not (S.is_empty (codes_of v rest_taken))) || not (S.is_empty (codes_of x rest_taken)) in
          let again = S.mem layout.size rest.makes in
          if S.mem x env.own && (not (S.mem x after)) && only_parts && (not others_look) && (taken || again) then (
            let words = List.sort_uniq compare (i :: List.map (fun c -> (c mod 128) - 1) (S.elements mine)) in
            let parts =
              List.map
                (fun j ->
                  let own = if j = i then v else t.fresh () in
                  Hashtbl.replace t.kinds own (if is_ref layout j then Ref else Raw);
                  Hashtbl.remove t.parents own;
                  (j, own))
                words
            in
            let memory = if again then Some (t.fresh ()) else None in
            Option.iter (fun m -> Hashtbl.replace t.kinds m Raw) memory;
            let owned = List.filter_map (fun (j, own) -> if is_ref layout j then Some own else None) parts in
            let env =
              {
                env with
                own = S.union (S.remove x env.own) (S.of_list owned);
                opened = M.add x parts env.opened;
                memory = (match memory with Some m -> (m, layout.size) :: env.memory | None -> env.memory);
              }
            in
            Open (x, layout, parts, memory, go t env after rest))
          else Let (v, Part (Var x, i, layout), go t env after rest))
  | Act (Item (xs, i, Ref)) -> Let (v, Item (rename env xs, rename env i, Ref), go t env after rest)
  | _ ->
      let later = S.union (live t env rest.uses) after in
      let mine, others = List.partition (fun (_, size) -> S.mem size first.makes) env.memory in
      let value = go t { env with memory = mine; aside = others @ env.aside } later first in
      let own = S.inter env.own later in
      let own = if is_reference t v then S.add v own else own in
      Let (v, value, go t { env with own; memory = others } after rest)

let program functions fresh =
  let t =
    {
      kinds = Hashtbl.create 1024;
      results = Hashtbl.create 64;
      modes = Hashtbl.create 64;
      parents = Hashtbl.create 1024;
      sizes = Hashtbl.create 64;
      fresh;
    }
  in
  List.iter (fun f -> Hashtbl.replace t.results f.name f.result) functions;
  let functions =
    List.map
      (fun f ->
        List.iter (fun (v, kind) -> Hashtbl.replace t.kinds v kind) f.params;
        let f = { f with body = norm t M.empty f.body } in
        ignore (find_kinds t f.body);
        f)
      functions
  in
  infer t functions;
  let one f =
    let body = annotate t M.empty f.body in
    let modes = Hashtbl.find t.modes f.name in
    let own = S.of_list (List.filteri (fun i _ -> modes.(i)) (List.map fst f.params)) in
    let env = { own; names = M.empty; opened = M.empty; memory = []; expects = M.empty; aside = [] } in
    { f with body = go t env S.empty body }
  in
  let functions = List.map one functions in
  (functions, t.kinds)
