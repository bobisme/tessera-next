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
(* What the value of a gap is among the locals. *)
let gap_name = "_ of a call"

(* Was there a ? or a guard since somebody set this to false? Not one in a function further in. *)
let tried = ref false

(* Names that were bound again, the last one first: the name, what the old and the new value are called, and the place. *)
let bound_again : (string * string * string * pos) list ref = ref []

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
  let passes = match e.e with If _ | Match _ | Let _ | Line _ | Holds _ | Guard _ -> true | _ -> false in
  let is_result = match look want with Con ("Result", [ _; bad ]) -> kinds_in env bad <> [] | _ -> false in
  if passes then plain_expr env want e
  else if kinds_in env want <> [] then
    let value = plain_expr env (fresh ()) e in
    into_kinds env e.pos want value
  else if is_result && not (is_outcome e) then (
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
  (match e.e with
  | Arithmetic (_, a, b) | Range (a, b, _) | In (a, b) | And (a, b) | Or (a, b) -> List.iter need_whole [ a; b ]
  | Not a | Negative a -> need_whole a
  | Compare (a, rest) -> List.iter need_whole (a :: List.map snd rest)
  | Near (a, b, tolerance) -> List.iter need_whole [ a; b; tolerance ]
  | _ -> ());
  let within =
    match e.e with
    | Compare (a, rest) -> a :: List.map snd rest
    | Near (a, b, tolerance) -> [ a; b; tolerance ]
    | In (a, b) | And (a, b) | Or (a, b) -> [ a; b ]
    | Tuple parts -> parts
    | Array items -> List.map (function One a | Spread a -> a) items
    | _ -> []
  in
  List.iter (fun a -> if is_gap a then ignore (value env (fresh ()) a "_")) within;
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
  | Call (f, arguments) when has_gap e -> with_gap env want e f arguments
  | Call (f, arguments) -> call env want e f arguments
  | Field ({ e = Name m; _ }, name) when is_module env m -> (
      match module_constant env e.pos m name with
      | Some (value : T.expr) ->
          expect e.pos want value.ty;
          { value with pos = e.pos }
      | None -> as_value env want e.pos (module_function env e.pos m name))
  | Field ({ e = Field ({ e = Name m; pos }, part); _ }, name) when m <> "_" && m <> "math" && is_nothing env m && not (is_module env m) ->
      let whole = String.concat "." [ m; part; name ] in
      ask_words pos whole ~instead:("there is no " ^ whole) (Printf.sprintf "there is no value %s; for a file of your own write self.%s.%s" m m part)
  | Field ({ e = Name m; pos }, name) when m <> "_" && is_nothing env m ->
      if m = "math" then (
        error pos "there is no module math; functions such as sin, exp and ln need no module: sin(x). π is F64.pi");
      ask_words pos (m ^ "." ^ name) ~instead:(Printf.sprintf "there is no %s.%s" m name) (Printf.sprintf "there is no value %s; for a file of your own write self.%s.%s" m m name)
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
      let own, ty = Names.find item_name env.locals in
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
  | Named (name, base, fields) -> named env want e name base fields
  | Inside _ -> failwith "a path stands only in a record"
  | Lambda (params, body) ->
      let types = List.map (fun (p : param) -> match p.ptype with Some t -> resolve_in env t | None -> fresh ()) params in
      let result = fresh () in
      expect e.pos want (Fun (types, result));
      let written = params in
      let params = List.map2 (fun ty (p : param) -> (sure env ty p.name, ty)) types params in
      once (List.concat_map (fun (p : param) -> names_in p.name) written);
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
      let first = ref None and open_ = is_unknown want in
      let arm (a : arm) =
        let pattern, names = pattern env ~free value.ty a.pattern in
        if a.guard <> None then few_combinations a.pattern.ppos pattern;
        let env = bind env names in
        let guard, names = match a.guard with Some guard -> (fun (test, names) -> (Some test, names)) (asked env guard) | None -> (None, []) in
        let env = bind env names in
        let body = try expr env want a.body with Mistake _ as mistake -> Option.iter (fun first -> need_other_case env first a.body) !first; raise mistake in
        if open_ && !first = None then first := Some body;
        { T.pattern; guard; body; at = a.pattern.ppos }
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
  | Holds (test, words, rest) ->
      let test = expr env bool test in
      let rest = expr env want rest in
      make want (T.If (test, rest, broken env want e.pos ("this does not hold: " ^ words) (shown_in env test)))
  | Held (value, test, words) ->
      let value = expr env want value in
      let test = expr env (Fun ([ value.ty ], bool)) test in
      let own = made "value" in
      let it = { value with T.e = T.Local own } in
      let asked = { T.e = T.Call (test, [ it ]); ty = bool; pos = e.pos } in
      make value.ty (T.Let ({ T.p = T.PName own; pty = value.ty }, value, make value.ty (T.If (asked, it, broken env value.ty e.pos ("this does not hold: " ^ words) [ ("the value", it) ]))))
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
  | Range (low, high, closed) ->
      let number (e : expr) = match e.e with Int n -> Some n | _ -> None in
      (match (number low, number high) with
      | Some a, Some b when b < a ->
          error e.pos "this range is empty; to count down, write reverse(%Ld..=%Ld)" (if closed then b else Int64.succ b) a
      | _ -> ());
      apply env want e.pos (Hashtbl.find env.world.library.functions (if closed then Ranges.through else Ranges.below)) [ `Open low; `Open high ]
  | Negative value -> negative env want e value
  | Square value -> square env want e value
  | Product (a, b) -> product env want e a b
  | Compare (first, rest) -> compare_chain env want e first rest
  | Near (a, b, tolerance) -> near env want e a b tolerance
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
          | Con ("Option", _), 1 -> error e.pos "? stands behind a Result or an Option, and this is an %s; to leave out each None write filterMap(%s, %s)" (show all.ty) words behind
          | _ -> error e.pos "? stands behind a Result or an Option, and this is an %s" (show all.ty)))
  | Try ({ e = Reads _; _ } as f) -> error e.pos "behind %s alone stands no ?; write x ↦ x%s?" (in_words f) (in_words f)
  | Try value when has_gap value -> error e.pos "in front of this ? stands a function that still waits for the value in its gap; for the first error of many write tryMap(xs, f(_, …))?"
  | Try value when gives_option env ->
      tried := true;
      or_none env e.pos want (in_front_of_try env e.pos want (Con ("Option", [ want ])) value)
  (* In a lambda whose result nobody knows yet, the value says whether it gives an Option. Only where nothing is lost for it: a type that is wanted could be one it needs. *)
  | Try written when is_unknown want && (match env.returns with Some returns -> is_unknown returns | None -> false) -> (
      tried := true;
      let bad = fresh () in
      let value = expr env (fresh ()) written in
      match look value.ty with
      | Con ("Option", _) when is_unknown (returns_of env) ->
          ignore (unify (returns_of env) (Con ("Option", [ fresh () ])));
          expect value.pos (Con ("Option", [ want ])) value.ty;
          or_none env e.pos want value
      | ty ->
          if inside ty = None && not (is_unknown ty) then no_try e.pos want ty;
          expect value.pos (result want bad) ty;
          if not (unify (returns_of env) (result (fresh ()) bad)) then other_error env e.pos written bad;
          hand_on env e.pos want bad value)
  | Try written -> (
      tried := true;
      let bad = fresh () in
      let value = in_front_of_try env e.pos want (result want bad) written in
      match env.returns with
      | None -> error e.pos "? hands an error to the caller, and there is none here; %s" (without_try written)
      | Some returns when (match look returns with Con ("Result", [ _; all ]) -> kinds_in env all <> [] | _ -> false) ->
          let all = match look returns with Con (_, [ _; all ]) -> all | _ -> assert false in
          let value, changed = try result_into_kinds ~hand_on:(fun failed -> if env.rounds then leave env want { failed with ty = returns_of env } else make want (T.Try failed)) env e.pos want all value with Mistake (at, _) when at = e.pos -> other_error env at written bad in
          if changed then value else hand_on env e.pos want bad value
      | Some returns ->
          if not (unify returns (result (fresh ()) bad)) then
            (match look returns with
            | Con ("Result", [ _; wanted ]) when show wanted = show bad -> mismatch e.pos wanted bad
            | _ -> other_error env e.pos written bad);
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
  let own = made "item" in
  let before = !tried in
  let body =
    Fun.protect ~finally:(fun () -> tried := before) (fun () ->
        tried := false;
        let body = expr { (bind env [ (item_name, (own, item)) ]) with rounds = false } result read in
        if !tried then error e.pos "a ? or a guard in an index behind [] would end only the work for one item; give the index a name on a line above";
        body)
  in
  make e (Fun ([ item ], result)) (T.Lambda ([ ({ T.p = T.PName own; pty = item }, item) ], body))

(* join(_, sep) is x ↦ join(x, sep), but whatever has to be worked out for it is so once, before there is a function: a ? in there belongs to the
   function around it. *)
and with_gap env want (e : expr) f arguments =
  (match (f.e, List.filter is_gap arguments) with
  | _, _ :: second :: _ -> error second.pos "a call has one gap; for more of them write a function, as in (x, y) ↦ …"
  | Name name, _ when is_upper_name name ->
      error e.pos "only a call of a function has a gap; write x ↦ %s(…), or 'value is %s(…)' to ask for this case" name name
  | _, _ when List.length arguments = 1 -> error e.pos "a function that waits for its only argument is the function itself; leave out the (_)"
  | _ -> ());
  let item, result =
    match look want with
    | Fun ([ item ], result) -> (item, result)
    | Unknown _ -> (fresh (), fresh ())
    | Fun (params, _) -> error e.pos "a call with a gap is a function of one value, and here one of %d values is wanted" (List.length params)
    | ty -> error e.pos "a call with a gap is a function that waits for a value, and here stands a value of type %s" (show ty)
  in
  (match (f.e, arguments) with
  | Name name, first :: _ when is_gap first && is_unknown item && (not (is_function_local env name)) && own_function env name = None -> (
      (* max(_, 1) is no Array.max, which takes one argument. *)
      let takes_all kind = match library_function env (kind ^ "." ^ name) with Some f -> List.length f.ptypes = List.length arguments | None -> true in
      match List.filter takes_all (types_with env name) with
      | [] -> ()
      | types ->
          error f.pos "the first argument of %s says which one is meant, and here it is the gap; write its full name, as in %s.%s(_, …)" name
            (List.hd types) name)
  | _ -> ());
  let own = made "gap" in
  let called = { e with e = Call (f, List.map (fun a -> if is_gap a then { a with e = Name gap_name } else a) arguments) } in
  let value = expr (bind env [ (gap_name, (own, item)) ]) result called in
  let before = ref [] in
  let once (a : T.expr) =
    match a.e with
    | Local _ | Global _ | Constant _ | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Lambda _ | Itself _ | Case (_, []) -> a
    | _ ->
        let given = rename "given" in
        before := (given, a) :: !before;
        { a with e = T.Local given }
  in
  (* The call may stand in what makes one of several kinds of errors of its result. *)
  let rec inside (v : T.expr) =
    match v.e with
    | T.Call (f, given) when List.exists (fun (a : T.expr) -> T.places_of own a <> []) given ->
        let f = once f in
        { v with e = T.Call (f, List.map (fun (a : T.expr) -> if T.places_of own a = [] then once a else a) given) }
    | Match (a, arms) -> { v with e = Match (inside a, arms) }
    (* uniformI64(_, 1..=n), where Calls gives the key a name. Nobody makes an array of the range, so only its ends are worked out before. *)
    | Let (p, a, ({ e = Call (f, given); _ } as call)) when T.places_of own a <> [] ->
        let once a = if Ranges.ends a = None then once a else T.with_parts once a in
        { v with e = T.Let (p, a, { call with e = T.Call (f, List.map once given) }) }
    | Case (tag, [ a ]) -> { v with e = Case (tag, [ inside a ]) }
    | ToFloat a -> { v with e = ToFloat (inside a) }
    | _ -> failwith "no call for a gap"
  in
  let body = inside value in
  let ty = Fun ([ item ], result) in
  expect e.pos want ty;
  let waiting = make e ty (T.Lambda ([ ({ T.p = T.PName own; pty = item }, item) ], body)) in
  List.fold_left (fun rest (given, (a : T.expr)) -> { rest with T.e = T.Let ({ T.p = T.PName given; pty = a.ty }, a, rest) }) waiting !before

and need_whole (e : expr) = match e.e with Reads _ -> ignore (alone e "") | _ -> ()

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

(* Stops, and says what does not hold and with which values, as `requires` does. *)
and broken env want pos why shown =
  let text e = { T.e; ty = string; pos } in
  let library id arguments ty = { T.e = T.Call ({ T.e = T.Global (id, []); ty = Fun (List.map (fun (a : T.expr) -> a.ty) arguments, ty); pos }, arguments); ty; pos } in
  let one i (name, (value : T.expr)) =
    demand_text env pos value.ty;
    let words = if look value.ty = string then library "String.quoted" [ value ] string else text (T.Show value) in
    let size, what =
      match look value.ty with
      | Con ("Array", [ item ]) -> ({ T.e = T.Call ({ T.e = T.Global ("Array.length", [ item ]); ty = Fun ([ value.ty ], i64); pos }, [ value ]); ty = i64; pos }, "items")
      | Con ("String", _) -> (library "String.length" [ value ] i64, "characters")
      | _ -> ({ T.e = T.Int 0L; ty = i64; pos }, "")
    in
    [ text (T.Text ((if i = 0 then ", but " else ", ") ^ name ^ " = ")); library "String.shortened" [ words; size; text (T.Text what) ] string ]
  in
  let why = text (T.Join (text (T.Text why) :: List.concat (List.mapi one shown))) in
  { T.e = T.Call ({ T.e = T.Global (".stop", [ want ]); ty = Fun ([ string ], want); pos }, [ why ]); ty = want; pos }

(* What stands behind the else of a guard: the result of the function around it. *)
and given_back env returns (e : expr) =
  let fails want = Result.is_error (attempt env (fun () -> expr env want e)) in
  let skips = env.rounds && match e.e with Unit -> fails returns | Name "continue" -> fails (fresh ()) | _ -> false in
  if skips then error e.pos "a guard in a for ends the function around it, not only this round; to go on with the next item write if … then … else ()";
  match look returns with
  | Con ("Result", [ _; bad ]) when not (is_outcome e) -> (
      match attempt env (fun () -> expr env returns e) with
      | Ok value -> value
      | Error (pos, message) -> (
          match attempt env (fun () -> expr env bad e) with
          | Ok _ -> error e.pos "behind the else of a guard stands the whole result of the function, so write Err(…)"
          | Error _ -> error pos "%s" message))
  | _ -> expr env returns e

and returns_of env = Option.get env.returns

(* The value in a Some, or the function ends with None. *)
and or_none env pos want (value : T.expr) : T.expr =
  let make d = { T.e = d; ty = want; pos } and own = made "value" in
  let arm p body = { T.pattern = { T.p; pty = value.ty }; guard = None; body; at = pos } in
  let some = arm (T.PCase (1, [ { T.p = T.PName own; pty = want } ])) (make (T.Local own)) in
  make (T.Match (value, [ some; arm (T.PCase (0, [])) (leave env want { T.e = T.Case (0, []); ty = returns_of env; pos }) ]))

(* What stands in front of a ?. If it does not fit there, the message is about the ?. *)
and in_front_of_try env pos want whole (e : expr) =
  try expr env whole e
  with Mistake (at, _) as mistake when not !asks ->
    asks := true;
    let alone = Fun.protect ~finally:(fun () -> asks := false) (fun () -> attempt env (fun () -> (expr env (fresh ()) e).ty)) in
    (* The mistake can stand at an arm of it, and is one of the whole value. *)
    let need_whole ty = if at <> e.pos then mismatch e.pos whole ty in
    (match alone with
    | Ok ty when is_unknown ty -> ()
    | Ok ty when inside ty = None -> no_try pos want ty
    | Ok ty when (not (is_unknown want)) && show ~exact:true ty = show ~exact:true want ->
        error pos "? takes the value out, and here the whole %s is wanted; leave out the ?" (show ty)
    | Ok ty when is_result ty = is_result whole -> ()
    | Ok ty when is_result ty || gives_option env -> need_whole ty
    | Ok ty -> (
        match (!returns_now, env.returns) with
        | Some returns, Some _ -> (
            match look returns with
            | Con ("Result", _) | Unknown _ -> need_whole ty
            | returns -> error pos "? hands on None, but this function returns %s; %s%s" (show returns) (without_try e) (or_return (Con ("Option", [ returns ])) "Some"))
        | _ -> error pos "? hands None to the caller, and there is none here; %s" (without_try e))
    | Error _ -> ());
    raise mistake

and gives_option env = match Option.map look env.returns with Some (Con ("Option", _)) -> true | _ -> false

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
    let own = made "value" in
    { T.pattern = { T.p = T.PCase (tag, [ { T.p = T.PName own; pty = ty } ]); pty = value.ty }; guard = None; body = body { T.e = T.Local own; ty; pos }; at = pos }
  in
  { T.e = T.Match (value, [ arm 0 good ok; arm 1 bad failed ]); ty = good; pos }

(* The lines of a for are a function that the library calls for each item. If there is a ? in them, that function returns the error,
   and the ? around the whole hands it on. `guarded`: see `leave`. *)
and item_of_for (list : T.expr) =
  match look list.ty with
  | Con ("Array", [ item ]) -> item
  | _ ->
      need_inside list;
      error list.pos "for goes through an Array, not through %s" (show list.ty)

and for_each env (e : expr) target list body guarded =
  (* The None of a ? leaves as the value of a guard does. *)
  let guarded = guarded || gives_option env in
  let list = expr env (fresh ()) list in
  let item = item_of_for list in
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
  let ty, limits = match b.annotation with Some typ -> direct_in env typ | None -> (fresh (), unlimited) in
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
  let again = List.filter (fun (name, _) -> Names.mem name env.locals) (names_in b.target) in
  let old name = fst (Names.find name env.locals) in
  let allowed (name, pos) =
    if Option.map fst (Names.find_opt name env.outside) = Some (old name) then
      error pos "%s comes from outside of this %s, and a new value would be forgotten after each %s; to add up use fold or sum, or take another name" name
        env.around (if env.around = "for" then "round" else "call")
    else if T.places_of (old name) value = [] then
      error pos "%s already has a value here. It can get a new one that is made from the old one, but this one is not; take another name" name
  in
  List.iter allowed again;
  let instead = match b.target.p with PName _ -> Some "leave it out, or write _ ← …" | _ -> None in
  let target, names = sure env ~free:(List.map fst again) ?instead ty b.target in
  let is_alone (name, pos) =
    let ty = snd (List.assoc name names) in
    later env (fun () -> match look ty with Fun (first :: _, _) -> clash env pos name first ~instead:(own_name name) | _ -> ())
  in
  List.iter is_alone (names_in b.target);
  let value = Sizes.at_binding env ~name:(match names_in b.target with [] -> "this" | [ (name, _) ] -> name | all -> "(" ^ String.concat ", " (List.map fst all) ^ ")") ty limits value in
  (target, value, names, List.map (fun (name, pos) -> (name, old name, fst (List.assoc name names), pos)) again)

(* The text of a value, as in f"{value}". Every type has one; only a Secret will be refused here. *)
and text env value =
  let value = expr env (fresh ()) value in
  demand_text env value.pos value.ty;
  { T.e = T.Show value; ty = string; pos = value.pos }
