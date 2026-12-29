(* The types of expressions. One function does the work, `expr env want e`: `want` is the type that is wanted at this place, or an
   unknown one. Going from left to right, the type of the first argument is known when the name of a function is looked up. Names
   and calls, operators and records have files of their own. *)

open Types
open Syntax
open Scope
open Type_names
open Fit
open Patterns
open Calls
open Records
open Operators
module T = Typed

(* What an It is among the locals. No program can write it. *)
let item_name = "[]"
let each_form = "items[].price and .price"

(* Was there a ? or a guard since somebody set this to false? Not one in a function further in. *)
let tried = ref false

(* Names that were bound again, the last one first: the name, what the old and the new value are called, and the place. *)
let bound_again : (string * string * string * pos) list ref = ref []

let rec names_in (p : pattern) =
  match p.p with
  | PName name -> [ (name, p.ppos) ]
  | PCase (_, parts) | PTuple parts -> List.concat_map names_in parts
  | PRecord fields -> List.concat_map (fun (_, p) -> names_in p) fields
  | PArray (before, rest, after) -> List.concat_map names_in (before @ Option.to_list rest @ after)
  | POr parts -> names_in (List.hd parts)
  | PAny | PInt _ | PRune _ | PText _ | PBool _ | PRange _ -> []

(* Those since `before`. *)
let bound_since before =
  let rec go = function all when all == before -> [] | one :: rest -> one :: go rest | [] -> [] in
  go !bound_again

(* `inner`: bound again in a block above `body`. Behind that block the name has its old value, and whoever uses it there has most
   likely forgotten that. `body`: the expressions behind the block. *)
let check_behind inner body =
  let one (name, old, _, (pos : pos)) =
    match List.concat_map (T.places_of old) body with
    | at :: _ -> error at "%s has its old value here; the new one from line %d is only known in that block. Hand it on, or give it another name" name pos.line
    | [] -> ()
  in
  List.iter one inner

(* The names that a pattern for this value may bind again: user in `match user` and `user is Some(user)`. *)
let asked_again (value : expr) = match value.e with Name name -> [ name ] | _ -> []

(* Where one of several kinds of errors is wanted, each of them will do. *)
let rec expr env want (e : expr) : T.expr =
  let passes = match e.e with If _ | Match _ | Let _ | Line _ | Guard _ -> true | _ -> false in
  let is_result = match look want with Con ("Result", [ _; bad ]) -> kinds_in env bad <> [] | _ -> false in
  if passes then plain_expr env want e
  else if kinds_in env want <> [] then
    let value = plain_expr env (fresh ()) e in
    into_kinds env e.pos want value
  else if is_result && not (is_outcome env e) then (
    match look want with
    | Con (_, [ good; bad ]) ->
        let value = plain_expr env (result good (fresh ())) e in
        fst (result_into_kinds env e.pos good bad value)
    | _ -> assert false)
  else plain_expr env want e

(* .price where a value is needed, as in .price > 18. *)
and alone (e : expr) why =
  match e.e with
  | Reads { e = Part ({ e = It; _ }, n); _ } -> error e.pos "a number begins with a digit, as in 0.%d; .%d alone is a function%s" n n why
  | _ -> error e.pos "%s alone is a function%s; put the whole into one function, as in x ↦ x%s …" (in_words e) why (in_words e)

and plain_expr env want (e : expr) : T.expr =
  let rec is_new (e : expr) = match e.e with Each _ | Reads _ -> true | Call (f, _) | Try f -> is_new f | _ -> false in
  if is_new e then Not_in_tessera.form each_form;
  (match e.e with
  | Arithmetic (_, a, b) | In (a, b) | And (a, b) | Or (a, b) -> List.iter need_whole [ a; b ]
  | Not a | Negative a -> need_whole a
  | Compare (a, rest) -> List.iter need_whole (a :: List.map snd rest)
  | _ -> ());
  let make ty d = make e ty d and is ty d = is e want ty d in
  match e.e with
  | Int n -> (
      match look want with
      | Con ("F64", _) -> make f64 (T.Float (Int64.to_float n))
      | Var name when not (List.mem ("Num", name) env.given) ->
          error e.pos "%Ld is an I64; it can only be of the type %s with 'where Num %s' in the signature" n name name
      | Var name when n <> 0L && n <> 1L -> error e.pos "where Num %s gives only the numbers 0 and 1, not %Ld; add ones up, or take it as an argument" name n
      | Var _ as ty -> make ty (T.Int n) (* for an F64 it is a 1.0 *)
      | _ -> is i64 (T.Int n))
  | Float x -> is f64 (T.Float x)
  | Text t -> is string (T.Text t)
  | Rune r -> is rune (T.Rune r)
  | Bool b -> is bool (T.Bool b)
  | Unit -> is unit T.Unit
  | Format pieces ->
      let piece = function Letters t -> { T.e = T.Text t; ty = string; pos = e.pos } | Value value -> text env value in
      is string (T.Join (List.map piece pieces))
  | Name name -> value env want e name
  | Member (typ, name) -> member_value env want e.pos typ name
  | Call ({ e = Each (list, read); _ }, arguments) -> call_of_each env e list read arguments
  | Call (({ e = Reads _; _ } as f), _) -> error f.pos "there is nothing in front of %s; a function is called as name(value) or value → name" (in_words f)
  | Call (f, arguments) -> call env want e f arguments
  | Field ({ e = Name m; _ }, name) when is_module env m -> (
      match module_constant env e.pos m name with
      | Some (value : T.expr) ->
          expect e.pos want value.ty;
          { value with pos = e.pos }
      | None -> as_value env want e.pos (module_function env e.pos m name))
  | Field ({ e = Name m; pos }, _) when is_nothing env m ->
      error pos "there is no value %s; if it is a file of your own, write 'use self.%s' at the top" m m
  | Field (value, name) -> field env want e value name
  | Part (value, i) -> (
      let value = expr env (fresh ()) value in
      match look value.ty with
      | Tuple parts when i < List.length parts -> is (List.nth parts i) (T.Part (value, i))
      | _ ->
          need_inside value;
          error e.pos "%s has no part %d" (show value.ty) i)
  | Index (source, index) -> (
      let value = expr env (fresh ()) source in
      match look value.ty with
      | Con ("Array", [ item ]) ->
          let index = expr env i64 index in
          is item (T.Index (value, index))
      | Con ("Dict", _) -> library_call env want e.pos "Dict.get" [ `Done value; `Open index ]
      | _ ->
          need_inside value;
          let rec of_each (e : expr) = match e.e with It -> true | Field (e, _) | Part (e, _) | Index (e, _) -> of_each e | _ -> false in
          let whole = if of_each source then "; behind [] it is about each item, so for one of all of them write (items[].name)[0]" else "" in
          error e.pos "[ ] takes an item of an Array or a Dict, not of %s%s" (show value.ty) whole)
  | Each (list, read) -> each env want e list read
  | Reads read -> (
      let words = in_words e in
      match look want with
      | Fun ([ item ], result) when not (is_unknown item) -> reads env e item result read
      | Unknown _ when (match read.e with Part ({ e = It; _ }, _) -> true | _ -> false) ->
          error e.pos "the type that %s reads from is not known here; if it is a number, write 0%s" words words
      | Fun ([ _ ], _) | Unknown _ -> error e.pos "the type that %s reads from is not known here; write a function that names it, as in (x: Item) ↦ x%s" words words
      | Fun (params, _) -> error e.pos "%s is a function of one value, and here one of %d values is wanted" words (List.length params)
      | ty -> alone e (Printf.sprintf ", and here stands a value of type %s" (show ty)))
  | It ->
      let own, ty = List.assoc item_name env.locals in
      is ty (T.Local own)
  | Array items ->
      let item = fresh () in
      expect e.pos want (array item);
      let first = ref None in
      let one = function
        | One x ->
            let value = after env !first item x in
            if !first = None then first := Some value;
            T.One value
        | Spread ({ e = Reads _; _ } as xs) -> error xs.pos "two dots put all items of an array in here, as in [.%s]" (in_words xs)
        | Spread xs -> T.Spread (expr env (array item) xs)
      in
      if not (is_unknown item) then first := None;
      make (array item) (T.Array (List.map one items))
  | Tuple parts ->
      let types = List.map (fun _ -> fresh ()) parts in
      expect e.pos want (Tuple types);
      make (Tuple types) (T.Product (List.map2 (expr env) types parts))
  | Record (base, fields) -> record env want e base fields
  | Lambda (params, body) ->
      let types = List.map (fun (p : param) -> match p.ptype with Some t -> resolve_in env t | None -> fresh ()) params in
      let result = fresh () in
      expect e.pos want (Fun (types, result));
      let params = List.map2 (fun ty (p : param) -> (sure env ty p.name, ty)) types params in
      let names = List.concat_map (fun ((_, names), _) -> names) params in
      let before = !tried in
      let body = in_function (Some result) (fun () -> expr { (bind env names) with returns = Some result; rounds = false; outside = env.locals; around = "function" } result body) in
      tried := before;
      make (Fun (types, result)) (T.Lambda (List.map (fun ((p, _), ty) -> (p, ty)) params, T.body_of body))
  | If (test, yes, no) ->
      let test, names = asked env test in
      let open_ = is_unknown want in
      let yes = expr (bind env names) want yes in
      let no = after env (if open_ then Some yes else None) want no in
      make want (T.If (test, yes, no))
  | Match (value, arms) ->
      let free = asked_again value in
      let value = expr env (fresh ()) value in
      let arm (a : arm) =
        let pattern, names = pattern env ~free value.ty a.pattern in
        if a.guard <> None then few_combinations a.pattern.ppos pattern;
        let env = bind env names in
        let guard, names = match a.guard with Some guard -> (fun (test, names) -> (Some test, names)) (asked env guard) | None -> (None, []) in
        { T.pattern; guard; body = expr (bind env names) want a.body; at = a.pattern.ppos }
      in
      let places = List.map (fun (a : arm) -> a.pattern.ppos) arms in
      let arms = List.map arm arms in
      later env (fun () ->
          cover env e.pos value.ty
            (List.filter_map (fun (a : T.arm) -> if a.guard = None then Some a.pattern else None) arms);
          cover_impossible env value.ty (List.combine places arms));
      make want (T.Match (value, arms))
  | Let (b, body) ->
      let before = !bound_again in
      let target, value, names, again = binding env b in
      let inner = bound_since before in
      let body = expr (bind env names) want body in
      check_behind inner [ body ];
      bound_again := again @ !bound_again;
      make want (T.Let (target, value, body))
  | Line (line, body) ->
      let before = !bound_again in
      let line = expr env (fresh ()) line in
      (match look line.ty with
      | Con ("Result", _) -> error line.pos "nobody uses this value; write ? behind it to hand on its error"
      | _ -> if not (unify line.ty unit) then error line.pos "nobody uses this value; only the last line of a block gives one");
      let inner = bound_since before in
      let body = expr env want body in
      check_behind inner [ body ];
      make want (T.Let ({ T.p = T.PAny; pty = unit }, line, body))
  | For (target, list, body, guarded) -> for_each env e target list body guarded
  | Guard (test, other, rest) ->
      let returns = match env.returns with Some returns -> returns | None -> error e.pos "a guard ends the function around it, and there is none here; write if … then … else …" in
      tried := true;
      let test, names = asked env test in
      (* What is bound again behind the else is not forgotten: nobody goes on from there. *)
      let before = !bound_again in
      let other = given_back env returns other in
      bound_again := before;
      let rest = expr (bind env names) want rest in
      make want (T.If (test, rest, leave env want other))
  | Arithmetic (op, a, b) -> arithmetic env want e op a b
  | Negative value -> negative env want e value
  | Square value -> square env want e value
  | Product (a, b) -> product env want e a b
  | Compare (first, rest) -> compare_chain env want e first rest
  | In (item, all) -> contains env want e item all
  | And _ | Is _ -> is bool (fst (asked env e)).T.e
  | Or (a, b) ->
      let a = expr env bool a in
      let b = expr env bool b in
      is bool (T.If (a, { b with T.e = T.Bool true }, b))
  | Not a -> is bool (T.If (expr env bool a, make bool (T.Bool false), make bool (T.Bool true)))
  | Try ({ e = Each (list, read); _ } as whole) when read.e <> It ->
      let words = in_words list and behind = in_words { e with e = Reads read } in
      (match attempt env (fun () -> each env (fresh ()) whole list read) with
      | Error (pos, why) -> error pos "%s" why
      | Ok all -> (
          match Records.innermost all.ty with
          | Con ("Result", _), 1 | Unknown _, _ -> error e.pos "this ? could be about each item or about all of them; for each item write tryMap(%s, %s)?" words behind
          | Con ("Result", _), _ -> error e.pos "this ? could be about each item or about all of them; for each item of each row write tryMap(rows, row ↦ tryMap(row, …))?"
          | Con ("Option", _), 1 -> error e.pos "? stands behind a Result, and this is an %s; to leave out each None write filterMap(%s, %s)" (show all.ty) words behind
          | _ -> error e.pos "? stands behind a Result, and this is an %s" (show all.ty)))
  | Try ({ e = Reads _; _ } as f) -> error e.pos "behind %s alone stands no ?; write x ↦ x%s?" (in_words f) (in_words f)
  | Try _ when (match env.returns with Some returns -> (match look returns with Con ("Option", _) -> true | _ -> false) | None -> false) ->
      error e.pos "? in a function that returns an Option is not built yet; write match"
  | Try value -> (
      tried := true;
      let bad = fresh () in
      let value = expr env (result want bad) value in
      match env.returns with
      | None -> error e.pos "? hands an error to the caller, and there is none here; write match"
      | Some returns when (match look returns with Con ("Result", [ _; all ]) -> kinds_in env all <> [] | _ -> false) ->
          let all = match look returns with Con (_, [ _; all ]) -> all | _ -> assert false in
          let value, changed = result_into_kinds ~hand_on:(fun failed -> if env.rounds then leave env want { failed with ty = returns_of env } else make want (T.Try failed)) env e.pos want all value in
          if changed then value else hand_on env e.pos want bad value
      | Some returns ->
          if not (unify returns (result (fresh ()) bad)) then
            (match look returns with
            | Con ("Result", [ _; wanted ]) when show wanted = show bad -> mismatch e.pos wanted bad
            | _ -> error e.pos "? hands on an error of type %s, but this function returns %s" (show bad) (show (Option.value !returns_now ~default:returns)));
          hand_on env e.pos want bad value)
  | Primitive -> error e.pos "a lone ? is the whole body of a function"

(* items[].price is map(items, .price), whatever is read from each item: see notes/each.md. *)
and each env want (e : expr) list read =
  let words = in_words list and behind = in_words { e with e = Reads read } in
  (match (read.e, list.e) with
  | It, Call (({ e = Name _; _ } as f), [ one ]) ->
      error e.pos "behind [] stands what to read from each item, as in items[].name; to call %s for each item write map(%s, %s)" (in_words f) (in_words one) (in_words f)
  | _ -> ());
  let value = expr env (fresh ()) list in
  (match look value.ty with
  | Con ("Array", _) when read.e = It -> error e.pos "behind [] stands what to read from each item, as in %s[].name; for the array itself leave out the []" words
  | Con ("Array", _) -> ()
  | Con (("Option" | "Result"), inner :: _) -> (
      match look inner with Con ("Array", _) -> need_inside value | _ -> error e.pos "[] goes through an Array, not through %s; write map(%s, %s)" (show value.ty) words behind)
  | Con ("Dict", _) -> error e.pos "[] goes through an Array, not through a Dict; write values(%s)[]%s" words behind
  | Con ("Set", _) -> error e.pos "[] goes through an Array, not through a Set; write items(%s)[]%s" words behind
  | Unknown _ -> error e.pos "the type of the value in front of [] is not known here; give it one"
  | ty -> error e.pos "[] goes through an Array, and this is one %s; leave out the [], as in %s%s" (show ty) words behind);
  let all = library_call env (fresh ()) e.pos "Array.map" [ `Done value; `Open { e with e = Reads read } ] in
  expect e.pos want all.ty;
  all

(* .price is x ↦ x.price. *)
and reads env (e : expr) item result read =
  let own = rename "item" in
  let before = !tried in
  let body =
    Fun.protect ~finally:(fun () -> tried := before) (fun () ->
        tried := false;
        let body = expr { (bind env [ (item_name, (own, item)) ]) with rounds = false } result read in
        if !tried then error e.pos "a ? or a guard in an index behind [] would end only the work for one item; give the index a name on a line above";
        body)
  in
  make e (Fun ([ item ], result)) (T.Lambda ([ ({ T.p = T.PName own; pty = item }, item) ], body))

and need_whole (e : expr) = match e.e with Reads _ -> Not_in_tessera.form each_form; ignore (alone e "") | _ -> ()

(* items[].trim(), items[].f(1), or sqrt[](xs), which Bob may want some day: so it has no other meaning. *)
and call_of_each env (e : expr) list read arguments =
  let words = in_words list and given = String.concat ", " (List.map in_words arguments) in
  let rec only_brackets (read : expr) = match read.e with It -> true | Each (_, read) -> only_brackets read | _ -> false in
  match (read.e, arguments) with
  | It, [ one ] -> error e.pos "there is no f[](…); for each item write map(%s, %s)" (in_words one) words
  | Each (_, { e = It; _ }), [ one ] when only_brackets read -> error e.pos "there is no f[][](…); for each item of each row write map(%s, row ↦ map(row, %s))" (in_words one) words
  | _ when only_brackets read -> error e.pos "there is no f[](…); a function is called for each item as in map(xs, sqrt)"
  | Field (from, name), _ ->
      let value = expr env (fresh ()) list in
      let is_field = match look value.ty with Con ("Array", [ item ]) -> Result.is_ok (attempt env (fun () -> reads env e item (fresh ()) read)) | _ -> false in
      if is_field then error e.pos "a call behind [] could be about each item or about all of them; for each item write map(%s, x ↦ x%s(%s))" words (in_words read) given
      else error e.pos "there is no x.%s(); for each item write map(%s, x ↦ %s(%s))" name words name (String.concat ", " (("x" ^ in_words from) :: if given = "" then [] else [ given ]))
  | _ -> error e.pos "a call behind [] could be about each item or about all of them; for each item write map(%s, x ↦ x%s(%s))" words (in_words read) given

(* A condition, and the names that it binds if it is true. *)
and asked env (e : expr) : T.expr * (string * (string * ty)) list =
  match e.e with
  | Is (value, wanted) ->
      let free = asked_again value in
      let value = expr env (fresh ()) value in
      let wanted, names = pattern env ~free value.ty wanted in
      (make e bool (T.Is (value, wanted)), names)
  | And (a, b) ->
      let a, before = asked env a in
      let b, names = asked (bind env before) b in
      (make e bool (T.If (a, b, { b with T.e = T.Bool false })), names @ before)
  | _ -> (expr env bool e, [])

(* What stands behind the else of a guard: the result of the function around it. *)
and given_back env returns (e : expr) =
  let fails want = Result.is_error (attempt env (fun () -> expr env want e)) in
  let skips = env.rounds && match e.e with Unit -> fails returns | Name "continue" -> fails (fresh ()) | _ -> false in
  if skips then error e.pos "a guard in a for ends the function around it, not only this round; to go on with the next item write if … then … else ()";
  match look returns with
  | Con ("Result", [ _; bad ]) when not (is_outcome env e) -> (
      match attempt env (fun () -> expr env returns e) with
      | Ok value -> value
      | Error (pos, message) -> (
          match attempt env (fun () -> expr env bad e) with
          | Ok _ -> error e.pos "behind the else of a guard stands the whole result of the function, so write Err(…)"
          | Error _ -> error pos "%s" message))
  | _ -> expr env returns e

and returns_of env = Option.get env.returns

(* Ends the function around it with this value, where a `want` is wanted. The lines of a `for` are a function of their own. With a guard in them it
   gives an Err with the result of the function around the `for`, whatever that is, and an Ok if it goes on with the next round. *)
and leave env want (value : T.expr) : T.expr =
  let value = if env.rounds then { value with e = T.Case (1, [ value ]); ty = result unit value.ty } else value in
  { T.e = T.Return value; ty = want; pos = value.pos }

(* value? *)
and hand_on env pos want bad (value : T.expr) : T.expr =
  if env.rounds then
    let failed own = leave env want { T.e = T.Case (1, [ own ]); ty = returns_of env; pos } in
    either pos value (want, Fun.id) (bad, failed)
  else { T.e = T.Try value; ty = want; pos }

(* A match on a Result: the type of what is in each case, and what becomes of it. *)
and either pos (value : T.expr) (good, ok) (bad, failed) : T.expr =
  let arm tag ty body =
    let own = rename "value" in
    { T.pattern = { T.p = T.PCase (tag, [ { T.p = T.PName own; pty = ty } ]); pty = value.ty }; guard = None; body = body { T.e = T.Local own; ty; pos }; at = pos }
  in
  { T.e = T.Match (value, [ arm 0 good ok; arm 1 bad failed ]); ty = good; pos }

(* The lines of a for are a function that the library calls for each item. If there is a ? in them, that function returns the error,
   and the ? around the whole hands it on. `guarded`: see `leave`. *)
and for_each env (e : expr) target list body guarded =
  let list = expr env (fresh ()) list in
  let item =
    match look list.ty with
    | Con ("Array", [ item ]) -> item
    | _ ->
        need_inside list;
        error list.pos "for goes through an Array, not through %s" (show list.ty)
  in
  let target, names = sure env item target in
  let own_result, bad =
    match Option.map look env.returns with
    | Some returns when guarded -> (false, returns)
    | Some (Con ("Result", [ _; bad ])) -> (true, bad)
    | Some (Unknown _) -> (true, fresh ())
    | _ -> (false, unit)
  in
  let outcome = result unit bad in
  let before = !tried in
  tried := false;
  let body = expr { (bind env names) with returns = (if own_result then Some outcome else env.returns); rounds = guarded; outside = env.locals; around = "for" } unit body in
  let tries = !tried in
  tried := before || tries;
  let make ty d = make e ty d in
  let call id types result body =
    let act = make (Fun ([ item ], result)) (T.Lambda ([ (target, item) ], body)) in
    make result (T.Call (make (Fun ([ list.ty; act.ty ], result)) (T.Global (id, types)), [ list; act ]))
  in
  if not tries then call "Array.each" [ item ] unit body
  else (
    if not guarded then Option.iter (fun returns -> ignore (unify returns (result (fresh ()) bad))) env.returns;
    let good = make outcome (T.Case (0, [ make unit T.Unit ])) in
    let all = call "Array.tryEach" [ item; bad ] outcome (make outcome (T.Let ({ T.p = T.PAny; pty = unit }, body, good))) in
    if guarded then either e.pos all (unit, Fun.id) (bad, leave env unit) else hand_on env e.pos unit bad all)

and binding env (b : binding) =
  let ty = match b.annotation with Some typ -> resolve_in env typ | None -> fresh () in
  let value =
    match (b.target.p, b.annotation, b.value.e) with
    | PName name, Some _, Lambda (params, _) when List.for_all (fun (q : param) -> q.ptype <> None) params ->
        let own = rename name in
        let value = expr (bind env [ (name, (own, ty)) ]) ty b.value in
        { value with e = T.Itself (own, value) }
    | PName name, _, Lambda _ ->
        let outer = !without_types in
        without_types := name :: outer;
        Fun.protect ~finally:(fun () -> without_types := outer) (fun () -> expr env ty b.value)
    | _ -> expr env ty b.value
  in
  (match b.target.p with PTuple _ | PRecord _ | PArray _ -> need_inside value | _ -> ());
  let again = List.filter (fun (name, _) -> List.mem_assoc name env.locals) (names_in b.target) in
  let old name = fst (List.assoc name env.locals) in
  let allowed (name, pos) =
    if List.exists (fun (_, (own, _)) -> own = old name) env.outside then
      error pos "%s comes from outside of this %s, and a new value would be forgotten after each %s; to add up use fold or sum, or take another name" name
        env.around (if env.around = "for" then "round" else "call")
    else if T.places_of (old name) value = [] then
      error pos "%s already has a value here. It can get a new one that is made from the old one, but this one is not; take another name" name
  in
  List.iter allowed again;
  let instead = match b.target.p with PName _ -> Some "leave it out, or write _ ← …" | _ -> None in
  let target, names = sure env ~free:(List.map fst again) ?instead ty b.target in
  (target, value, names, List.map (fun (name, pos) -> (name, old name, fst (List.assoc name names), pos)) again)

(* The text of a value, as in f"{value}". Every type has one; only a Secret will be refused here. *)
and text env value =
  let value = expr env (fresh ()) value in
  { T.e = T.Show value; ty = string; pos = value.pos }
