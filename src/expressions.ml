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

(* Was there a ? since somebody set this to false? Not one in a function further in. *)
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

(* `again`: bound again in the block that goes on with `body`. *)
let check_used again body =
  let one (name, _, own, pos) =
    if List.for_all (fun e -> T.places_of own e = []) body then
      error pos "nobody uses this new value of %s, and behind this block it is forgotten. Hand it on, or write _ for it" name
  in
  List.iter one again

(* Where one of several kinds of errors is wanted, each of them will do. *)
let rec expr env want (e : expr) : T.expr =
  let passes = match e.e with If _ | Match _ | Let _ | Line _ -> true | _ -> false in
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

and plain_expr env want (e : expr) : T.expr =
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
  | Member (typ, name) -> as_value env want e.pos (member env e.pos typ name)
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
  | Index (value, index) -> (
      let value = expr env (fresh ()) value in
      match look value.ty with
      | Con ("Array", [ item ]) ->
          let index = expr env i64 index in
          is item (T.Index (value, index))
      | Con ("Dict", _) -> library_call env want e.pos "Dict.get" [ `Done value; `Open index ]
      | _ ->
          need_inside value;
          error e.pos "[ ] takes an item of an Array or a Dict, not of %s" (show value.ty))
  | Array items ->
      let item = fresh () in
      expect e.pos want (array item);
      let first = ref None in
      let one = function
        | One x ->
            let value = after env !first item x in
            if !first = None then first := Some value;
            T.One value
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
      let body = in_function (Some result) (fun () -> expr { (bind env names) with returns = Some result; outside = env.locals; around = "function" } result body) in
      tried := before;
      make (Fun (types, result)) (T.Lambda (List.map (fun ((p, _), ty) -> (p, ty)) params, body))
  | If (test, yes, no) ->
      let test, names = asked env test in
      let open_ = is_unknown want in
      let yes = expr (bind env names) want yes in
      let no = after env (if open_ then Some yes else None) want no in
      make want (T.If (test, yes, no))
  | Match (value, arms) ->
      let free = match value.e with Name name -> [ name ] | _ -> [] in
      let value = expr env (fresh ()) value in
      let arm (a : arm) =
        let pattern, names = pattern env ~free value.ty a.pattern in
        let env = bind env names in
        let guard, names = match a.guard with Some guard -> (fun (test, names) -> (Some test, names)) (asked env guard) | None -> (None, []) in
        { T.pattern; guard; body = expr (bind env names) want a.body }
      in
      let arms = List.map arm arms in
      later env (fun () ->
          cover env e.pos value.ty
            (List.filter_map (fun (a : T.arm) -> if a.guard = None then Some a.pattern else None) arms));
      make want (T.Match (value, arms))
  | Let (b, body) ->
      let before = !bound_again in
      let target, value, names, again = binding env b in
      let inner = bound_since before in
      let body = expr (bind env names) want body in
      check_behind inner [ body ];
      check_used again [ body ];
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
  | For (target, list, body) -> for_each env e target list body
  | Arithmetic (op, a, b) -> arithmetic env want e op a b
  | Negative value -> negative env want e value
  | Compare (first, rest) -> compare_chain env want e first rest
  | In (item, all) -> contains env want e item all
  | And _ | Is _ -> is bool (fst (asked env e)).T.e
  | Or (a, b) ->
      let a = expr env bool a in
      let b = expr env bool b in
      is bool (T.If (a, { b with T.e = T.Bool true }, b))
  | Not a -> is bool (T.If (expr env bool a, make bool (T.Bool false), make bool (T.Bool true)))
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
          let value, changed = result_into_kinds ~hand_on:() env e.pos want all value in
          if changed then value else make want (T.Try value)
      | Some returns ->
          if not (unify returns (result (fresh ()) bad)) then
            (match look returns with
            | Con ("Result", [ _; wanted ]) when show wanted = show bad -> mismatch e.pos wanted bad
            | _ -> error e.pos "? hands on an error of type %s, but this function returns %s" (show bad) (show (Option.value !returns_now ~default:returns)));
          make want (T.Try value))
  | Primitive -> error e.pos "a lone ? is the whole body of a function"

(* A condition, and the names that it binds if it is true. *)
and asked env (e : expr) : T.expr * (string * (string * ty)) list =
  match e.e with
  | Is (value, wanted) ->
      let value = expr env (fresh ()) value in
      let wanted, names = pattern env value.ty wanted in
      (make e bool (T.Is (value, wanted)), names)
  | And (a, b) ->
      let a, before = asked env a in
      let b, names = asked (bind env before) b in
      (make e bool (T.If (a, b, { b with T.e = T.Bool false })), names @ before)
  | _ -> (expr env bool e, [])

(* The lines of a for are a function that the library calls for each item. If there is a ? in them, that function returns the error,
   and the ? around the whole hands it on. *)
and for_each env (e : expr) target list body =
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
    | Some (Con ("Result", [ _; bad ])) -> (true, bad)
    | Some (Unknown _) -> (true, fresh ())
    | _ -> (false, unit)
  in
  let outcome = result unit bad in
  let before = !tried in
  tried := false;
  let body = expr { (bind env names) with returns = (if own_result then Some outcome else env.returns); outside = env.locals; around = "for" } unit body in
  let tries = !tried in
  tried := before || tries;
  let make ty d = make e ty d in
  let call id types result body =
    let act = make (Fun ([ item ], result)) (T.Lambda ([ (target, item) ], body)) in
    make result (T.Call (make (Fun ([ list.ty; act.ty ], result)) (T.Global (id, types)), [ list; act ]))
  in
  if not tries then call "Array.each" [ item ] unit body
  else (
    Option.iter (fun returns -> ignore (unify returns (result (fresh ()) bad))) env.returns;
    let good = make outcome (T.Case (0, [ make unit T.Unit ])) in
    make unit (T.Try (call "Array.tryEach" [ item; bad ] outcome (make outcome (T.Let ({ T.p = T.PAny; pty = unit }, body, good))))))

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
  let target, names = sure env ~free:(List.map fst again) ty b.target in
  (target, value, names, List.map (fun (name, pos) -> (name, old name, fst (List.assoc name names), pos)) again)

(* The text of a value, as in f"{value}". Every type has one; only a Secret will be refused here. *)
and text env value =
  let value = expr env (fresh ()) value in
  { T.e = T.Show value; ty = string; pos = value.pos }
