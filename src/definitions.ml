(* One definition: the signature of a function and its body, constants, tests and properties. Types stand in
   declarations.ml. *)

open Types
open Syntax
open Scope
open Type_names
open Fit
open Patterns
open Calls
open Expressions
module T = Typed

let function_id world ~library name =
  match split_name name with
  | "", _ when library -> "." ^ name
  | "", _ -> own_id world name
  | _ when library -> name
  | owner, own -> below_id (Hashtbl.find world.program.types owner) own

let signature world ~library name params result where ~asks =
  let resolve = resolve world ~library in
  let ptypes, psizes = List.split (List.map (fun (p : param) -> direct world ~library (Option.get p.ptype)) params) in
  let result, rsize = direct world ~library result in
  let sizes = if List.for_all (( = ) unlimited) (rsize :: psizes) then None else Some (psizes, rsize) in
  let tparams = distinct (List.concat_map variables (ptypes @ [ result ])) in
  let where =
    List.map
      (fun (group, (typ : typ)) ->
        if not (List.mem group [ "Eq"; "Ord"; "Key"; "Num"; "toJson" ] || (library && List.mem group [ "Sum"; "OrdKey"; "toCsv" ])) then error typ.tpos "there is no group %s" group;
        match resolve typ with
        | Var var when List.mem var tparams -> (group, var)
        | _ -> error typ.tpos "expected a type parameter of this function")
      where
  in
  { id = function_id world ~library name; tparams; ptypes; result; where; sizes; asks }

let start world ~library = { world; in_library = library; locals = Names.empty; written = Names.empty; outside = Names.empty; around = ""; owner = ""; tparams = []; given = []; returns = None; rounds = false; later = ref []; expr }

(* The lines of a for in a test as an expression: true if all hold. If one does not, `.failed` says so, with the values of the names that these for bind. *)
let rec all_hold ~around lines pos =
  let make e ty pos = { T.e; ty; pos } in
  let call id types arguments result pos =
    make (T.Call (make (T.Global (id, types)) (Fun (List.map (fun (a : T.expr) -> a.ty) arguments, result)) pos, arguments)) result pos in
  let text words = make (T.Text words) string in
  match lines with
  | [] -> make (T.Bool true) bool pos
  | T.Bind (pattern, value) :: rest -> make (T.Let (pattern, value, all_hold ~around rest pos)) bool value.pos
  | T.Assert (test, _) :: rest when T.has_said test -> make (T.If (test, all_hold ~around rest pos, make (T.Bool false) bool pos)) bool pos
  | T.Assert (test, pos) :: rest ->
      let said (e : T.expr) = call ".shown" [ e.ty ] [ e ] string pos in
      let failed parts =
        let of_round (name, own, ty) = [ text (Printf.sprintf "\n  with %s = " name) pos; said (make (T.Local own) ty pos) ] in
        call ".failed" [] [ make (T.Join (parts @ List.concat_map of_round around)) string pos ] bool pos in
      let check test parts = make (T.If (test, all_hold ~around rest pos, failed parts)) bool pos in
      (* Each value is worked out once, since that can change the disk. *)
      let once given test signs =
        let bind (own, (e : T.expr)) inner = make (T.Let ({ T.p = T.PName own; pty = e.ty }, e, inner)) bool pos in
        let shown sign (own, (e : T.expr)) = [ text sign pos; said { e with e = T.Local own } ] in
        List.fold_right bind given (check test (List.concat (List.map2 shown signs given))) in
      (match (test.e, T.tolerated test) with
      | T.Compare (Eq, a, b), _ ->
          let given = [ (made "left", a); (made "right", b) ] in
          let local (own, (e : T.expr)) = { e with e = T.Local own } in
          once given { test with e = T.Compare (Eq, local (List.hd given), local (List.nth given 1)) } [ ": "; " = " ]
      | _, Some (given, test) -> once given test [ ": "; " = "; " ± " ]
      | _ -> check test [])

let statements env body =
  let rec go env ~around = function
    | [] -> []
    | line :: rest ->
        let before = !bound_again in
        let env, line =
          match line with
          | Assert (test, pos) -> (env, T.Assert (expr env bool test, pos))
          | Bind b ->
              let target, value, names, _ = binding env b in
              (bind env names, T.Bind (target, value))
          | Rounds (target, list, lines, pos) -> (env, T.Assert (rounds env ~around target list lines pos, pos))
        in
        let inner = bound_since before in
        let rest = go env ~around rest in
        let behind = List.map (function T.Assert (e, _) | T.Bind (_, e) -> e) rest in
        check_behind inner behind;
        line :: rest
  (* all(list, target ↦ …), and .said around it. *)
  and rounds env ~around target list lines pos =
    let list = expr env (fresh ()) list in
    let item = Expressions.item_of_for list in
    let target, names = sure env item target in
    let around = around @ List.map (fun (name, (own, ty)) -> (name, own, ty)) names in
    let lines = go { (bind env names) with outside = env.locals; around = "for" } ~around lines in
    let make ty e = { T.e; ty; pos } in
    let holds = make (Fun ([ item ], bool)) (T.Lambda ([ (target, item) ], all_hold ~around lines pos)) in
    let call id types arguments = make bool (T.Call (make (Fun (List.map (fun (a : T.expr) -> a.ty) arguments, bool)) (T.Global (id, types)), arguments)) in
    call ".said" [] [ call "Array.all" [ item ] [ list; holds ] ]
  in
  let found = go env ~around:[] body in
  finish env;
  Unused.check (List.filter_map (function T.Bind (p, _) -> Some p | T.Assert _ -> None) found) (List.map (function T.Assert (e, _) | T.Bind (_, e) -> e) found);
  found

(* ---- what a function promises ---- *)

(* `said`: take requires *)
let condition env said (c : condition) =
  let test = in_function None (fun () -> expr { env with returns = None } bool c.test) in
  { T.test; words = said ^ " " ^ c.words; shown = shown_in env test; advice = None; limit = None }

(* Array.zipAdvice in the library says something behind the message if a call breaks what Array.zip requires. It gets the same arguments. *)
let advice env name pos =
  match name with
  | "Array.zip" ->
      let make e = { e; pos } in
      let call = Call (make (Member ({ t = TName ("Array", []); tpos = pos }, "zipAdvice")), [ make (Name "xs"); make (Name "ys") ]) in
      Some (in_function None (fun () -> expr env string (make call)))
  | "Array.sameLength" -> Some (in_function None (fun () -> expr env string { e = Text "; to join two arrays write [..xs, ..ys]"; pos }))
  | _ -> None

(* The pattern that takes the part `named` out of a result of type `ty`, which is written as `typ`; `leaf` makes that of the part. *)
let rec around env (typ : typ) named ty leaf =
  if typ == named then Some (leaf ty)
  else
    let make p = Some { T.p; pty = ty } in
    match (typ.t, look ty) with
    | TTuple parts, Tuple types ->
        let found = List.map2 (fun part ty -> around env part named ty leaf) parts types in
        let other ty = { T.p = T.PAny; pty = ty } in
        if List.for_all Option.is_none found then None
        else make (T.PProduct (List.map2 (fun ty part -> Option.value part ~default:(other ty)) types found))
    | TName (name, parts), Con (head, types) when name = head && List.mem name [ "Option"; "Result" ] ->
        let one (i, inside) =
          let case = if name = "Option" then "Some" else if i = 0 then "Ok" else "Err" in
          make (T.PCase ((Option.get (case_in env.world.table name case)).tag, [ inside ]))
        in
        Option.bind (List.find_mapi (fun i (part, ty) -> Option.map (fun inside -> (i, inside)) (around env part named ty leaf)) (List.combine parts types)) one
    | _ -> None

(* The names in the type of a result: for each its pattern, and what `bind` needs. *)
let names_of_result env typ ty names =
  once (List.map (fun (name, pos, _) -> (name, pos)) names);
  let one (name, pos, named) =
    let bound = ref [] in
    let leaf ty =
      let found, names = pattern env ~sure:true ty { p = PName name; ppos = pos } in
      bound := names;
      found
    in
    match around env typ named ty leaf with
    | Some found -> (name, (found, List.hd !bound))
    | None -> error pos "a name stands for the whole result, for a part of a tuple, or for what is in an Option or a Result, not here"
  in
  List.map one names

let with_names env names = bind env (List.map (fun (_, (_, name)) -> name) names)

let ensured env said names (c : condition) =
  let found = condition env said c in
  let used = List.filter (fun (name, _) -> List.mem_assoc name (mentioned env found.test)) names in
  List.iter
    (fun (a, (first, _)) ->
      List.iter (fun (b, (other, _)) -> if not (Impossible.together first other) then error c.test.pos "%s and %s are never there together, so this would never be checked" a b) used)
    used;
  (List.map (fun (_, (pattern, _)) -> pattern) used, found)

(* A condition about every result, or a line for each case. The lines are looked at from top to bottom, as in a match. *)
let promised env said names result (one : ensured) =
  let env = with_names env names in
  match one with
  | Always c ->
      let fits, holds = ensured env said names c in
      [ { T.fits; unless = []; holds; line = None } ]
  | Cases lines ->
      let line (n, above) ((wanted : pattern), (c : condition)) =
        let own, bound = pattern env ~sure:true result wanted in
        few_combinations wanted.ppos own;
        if not (is_reached env result above own) then
          error wanted.ppos "the lines above take every result that this one fits, so it would never be checked; put several conditions for one case together with ∧";
        let named, holds = ensured (bind env bound) said names c in
        List.iter (fun p -> if not (Impossible.together p own) then error c.test.pos "a name of the result in this condition is never there in this case, so this would never be checked") named;
        Unused.check [ own ] [ holds.test ];
        ((n + 1, own :: above), { T.fits = own :: named; unless = List.filter (Impossible.together own) (List.rev above); holds; line = Some n })
      in
      snd (List.fold_left_map line (0, []) lines)

(* The condition, and the Err that the function returns if it is false. *)
let validated env name result ((c : condition), (bad : expr)) =
  let test = (condition env "" c).test in
  let error_as want = in_function None (fun () -> expr { env with returns = None } want bad) in
  let type_of_error () = match attempt env (fun () -> error_as (fresh ())) with Ok value when not (is_unknown value.ty) -> Some value.ty | _ -> None in
  match look result with
  | Con ("Result", [ good; wanted ]) -> (
      match attempt env (fun () -> error_as wanted) with
      | Ok value -> (test, { T.e = T.Case (1, [ value ]); ty = result; pos = bad.pos })
      | Error (pos, message) -> (
          match (type_of_error (), look wanted) with
          | Some ty, (Con _ as wanted) when show ~exact:true ty <> show ~exact:true wanted ->
              let kinds = match kinds_in env wanted with [] -> [ wanted ] | all -> all in
              error bad.pos "this error is of type %s, but %s returns errors of type %s; add it to the result: Result %s (%s)" (show ty) name (show wanted)
                (show_part ~exact:false good)
                (String.concat " | " (List.map (fun kind -> show kind) (kinds @ [ ty ])))
          | _ -> error pos "%s" message))
  | _ ->
      let kind = match type_of_error () with Some ty -> show_part ~exact:false ty | None -> "…" in
      error c.test.pos "validates returns an Err, so the result of %s has to be a Result, as in Result %s %s; write requires if only a mistake in the program can break this" name
        (show_part ~exact:false result) kind

(* ---- one's own JSON ---- *)

(* The text of an own toJson, or a stop that names its line if that is no JSON. Here and not where the text goes into another one, so that
   a direct call and a test of the function find it too. *)
let valid_json ty pos (body : T.expr) =
  let open Derived in
  let mistake = option string and json = local "json" string in
  let why = make string (T.Join [ text (Printf.sprintf "toJson for %s gave a text that is no JSON: " (show ty)); local "why" string ]) in
  bind "json" body
    (choose (call "Json.mistake" [] [ json ] mistake)
       [ (case 0 [] mistake, json); (case 1 [ name "why" string ] mistake, { (call ".stop" [ string ] [ why ] string) with pos }) ]
       string)

(* The toJson of the library gives JSON, so nobody has to look again. For a type that contains itself, each level would look at all below it. *)
let rec is_surely_json (e : T.expr) =
  match e.e with
  | Call ({ e = Global (".toJson", _); _ }, _) -> true
  | Let (_, _, body) -> is_surely_json body
  | If (_, a, b) -> is_surely_json a && is_surely_json b
  | Match (_, arms) -> List.for_all (fun (arm : T.arm) -> is_surely_json arm.body) arms
  | _ -> false

(* Mark.fromJson inside of the fromJson for Mark *)
let rec not_itself own (e : T.expr) =
  match e.e with
  | Global (("Json.fromJson" | "Json.fromJsonStrict"), [ ty ]) when show ~exact:true ty = show ~exact:true own ->
      error e.pos "this is the function itself, so it would never end; read a type that looks like the JSON, and turn that into %s" (show own)
  | _ -> List.iter (not_itself own) (T.children e)

let uses_of world ~library definitions =
  let one = function
    | Function { name; uses; _ } -> Some (function_id world ~library name, uses)
    | RecordType { name; rules = _ :: _; _ } when not library -> Some (rule_id (Hashtbl.find world.program.types name), [])
    | _ -> None
  in
  List.filter_map one definitions

(* The rule of a type, type Score ← ⟨points: I64, most: I64⟩ with `requires` below it, as a function that takes the fields and gives the record: all that looks at what functions
   require looks at this, too. A function below the type calls it in place of the plain record (Records.record). Score.make asks the same, also lengths and limits, and
   gives an Err where the other one stops. *)
let define_rule env functions key (rules : condition list) pos =
  let table = env.world.table in
  let d = Hashtbl.find table key in
  match d.shape with
  | Types.Record fields when d.ruled || d.makes ->
      let own = told key and ty = Con (key, List.map (fun name -> Var name) d.params) in
      let make ty e = { T.e; ty; pos } in
      (* Anew for each of the two: no two functions have the same locals. *)
      let parts () =
        let locals = List.map (fun (field, ty) -> (field, (rename field, ty))) fields in
        let local i = fst (snd (List.nth locals i)) in
        let value i = make (snd (List.nth fields i)) (T.Local (local i)) in
        let lengths = match d.length with Some (n, i) when fst (List.nth fields i) <> n -> [ (n, (rename n, Rules.measure table (value i))) ] | _ -> [] in
        let sizes = { Sizes.nothing with lengths } in
        let env = Sizes.bind_lengths (bind { env with tparams = d.params } locals) sizes in
        (* requires s.points ≤ s.most *)
        let dotted word = match String.index_opt word '.' with Some i when i > 0 -> [ String.sub word i (String.length word - i) ] | _ -> [] in
        let checked (c : condition) =
          try condition env (own ^ " requires") c
          with Mistake (at, why) as mistake -> (
            let is_said (field, _) = String.starts_with ~prefix:"there is no value " why && List.mem ("." ^ field) (List.concat_map dotted (String.split_on_char ' ' c.words)) in
            match List.find_opt is_said fields with
            | Some (field, _) -> error at "a rule calls the fields by their names: %s, without a value and a dot in front" field
            | None -> raise mistake)
        in
        let requires = List.map (fun (c : condition) -> (c.words, Sizes.in_condition sizes (checked c))) rules in
        finish env;
        (* Such a value would not keep the rule yet, and all that is proven of a Score says that it does. *)
        let is_own (e : T.expr) = match (e.e, look e.ty) with T.Product _, Con (other, _) -> other = key | _ -> false in
        let look_for (_, (c : T.condition)) =
          match List.find_opt is_own (Places.all_of c.test) with
          | Some e -> error e.pos "the rule of %s cannot make a %s, since that asks the rule again; give the function the fields" own own
          | None -> ()
        in
        List.iter look_for requires;
        let params = List.map (fun (_, (own, ty)) -> ({ T.p = T.PName own; pty = ty }, ty)) locals in
        (params, local, Rules.of_type ~own:local table ty 0, requires, make ty (T.Product (List.mapi (fun i _ -> value i) fields)))
      in
      let add id params result requires body =
        let f = { T.id; types = d.params; params; result; uses = []; requires; validates = []; ensures = []; body = Some (T.Here body); at = pos } in
        Unused.check [] (T.conditions f);
        Hashtbl.replace functions id f
      in
      (if d.ruled then
         let params, _, limits, requires, made = parts () in
         add (rule_id key) params ty (List.map (fun (rule : Rules.rule) -> rule.holds) limits @ List.map snd requires) made);
      if d.makes then (
        let params, local, limits, requires, made = parts () in
        let result = result ty Rules.broken in
        let ask (words, test) rest =
          let why = make Rules.broken (T.Product [ make string (T.Text words) ]) in
          make result (T.If (test, rest, make result (T.Case (1, [ why ]))))
        in
        let limit (rule : Rules.rule) =
          let said = String.length own + String.length " wants " in
          (String.sub rule.holds.words said (String.length rule.holds.words - said) ^ Rules.range_in_words (Option.get rule.holds.limit), Rules.asked ~own:local rule)
        in
        let asked = List.map limit limits @ List.map (fun (words, (c : T.condition)) -> (words, c.test)) requires in
        add (maker_id key) params result [] (List.fold_right ask asked (make result (T.Case (0, [ made ])))))
  | _ -> ()

(* f"{m}" ← f"{m} €": that is this text again, without end. *)
let rec not_the_same_text params (e : T.expr) =
  match (e.e, params) with
  | Show { e = Local own; _ }, [ ({ T.p = T.PName name; _ }, _) ] when own = name ->
      error e.pos "this is the look in a text that is being made here, so it would never end; take the value apart"
  | _ -> List.iter (not_the_same_text params) (T.children e)

(* A name without a type in front that would take a value of a type with a function of this name below it. Whichever of the two a call took,
   a new one of the other kind would silently change it. The same for those of the library, with `other` as the advice: Calls.clash. *)
let one_meaning env name pos ~instead ~other =
  if has_owner env name || in_library_too env name then
    let first =
      match own_function env name with
      | Some f -> List.nth_opt f.ptypes 0
      | None -> ( match constant env name with Some { T.ty; _ } -> (match look ty with Fun (first :: _, _) -> Some first | _ -> None) | None -> None)
    in
    let could_be = match Option.map look first with Some (Con (key, _)) when is_there env name key -> [ key ] | Some (Var _) -> types_with_own env name | _ -> [] in
    match List.filter (takes_first env name) could_be with
    | key :: _ -> error pos "%s takes a value of type %s, and so does %s.%s below that type, so %s(…) could mean either; %s" name (type_name env key) (type_name env key) name name instead
    | [] -> Option.iter (fun first -> clash env pos name first ~instead:other) first

(* Does somebody who draws values of this type need those of an opaque type of another file? What a type is declared with is looked at once, with its
   parameters as they stand there, since what they stand for is looked at where it is written. So this ends for type T a ← E | N(a, T (a, a)) too. *)
let opaque_in env ty =
  let seen = Hashtbl.create 8 in
  let rec go ty =
    match look ty with
    | Con (key, _) when is_foreign env.world key -> Some key
    | Con (key, parts) ->
        let inside =
          if Hashtbl.mem seen key || Hashtbl.mem env.world.library.types key then []
          else match (Hashtbl.find env.world.table key).shape with Types.Record fields -> List.map snd fields | Cases cases -> List.concat_map snd cases | Basic -> []
        in
        Hashtbl.replace seen key ();
        List.find_map go (parts @ inside)
    | Tuple parts -> List.find_map go parts
    | _ -> None
  in
  go ty

let refuse_opaque env pos key =
  let makes id (f, pub) found =
    if pub && String.starts_with ~prefix:(below_id key "") id && (Lazy.force f).ptypes <> [] && not (Scope.is_json (snd (split_name id))) then
      let f = Lazy.force f in
      match look f.result with
      | Con (other, parts) when (other = key || List.exists (fun ty -> match look ty with Con (part, _) -> part = key | _ -> false) parts) && not (is_about key f) -> (id, f) :: found
      | _ -> found
    else found
  in
  let own = type_name env key in
  let advice =
    match List.sort compare (Hashtbl.fold (fun id f found -> List.map (fun (id, (f : signature)) -> (id, f.ptypes)) (makes id f []) @ found) env.world.below []) with
    | (id, params) :: _ ->
        let letters = List.mapi (fun i ty -> (String.make 1 (Char.chr (97 + (i mod 26))), show ty)) params in
        Printf.sprintf "draw what %s.%s takes, as in 'for %s', and call that" own (snd (split_name id)) (String.concat ", " (List.map (fun (a, ty) -> a ^ ": " ^ ty) letters))
    | [] -> "draw something else, and make the value from that"
  in
  error pos "%s, and a random one could be a value that its functions never make; %s" (opaque_words env.world key) advice

(* ---- shrinks n ---- *)

(* Two things are owed: at each call that the number is not below zero, and where a function calls itself that it is smaller than before. The first one stands
   among what the function requires. The second one is what `f.smaller than before` requires, which stands in front of each such call and gets what is handed on, and the
   number of now. So whatever looks at what a call owes looks at this too, and a call in the last place stays there. *)
let not_below_zero own (c : condition) (number : T.expr) shown =
  let zero = { number with T.e = T.Int 0L; ty = i64 } in
  { T.test = { number with e = T.Compare (Le, zero, number); ty = bool }; words = Printf.sprintf "%s shrinks %s, so 0 ≤ %s" own c.words c.words; shown; advice = None; limit = None }

(* `number`: this number, for parameters of its own, each time anew; `before`: that of the function around it. Gives the function f.smaller than before, and the body with it in front of
   each call of itself. The number of now is worked out once, in front of everything else: behind ys ← update(xs, i, f) nobody may need the old xs any more, or each round copies it. *)
let shrinking (s : signature) own (c : condition) ~params ~number ~before body =
  let pos = c.test.pos in
  let make ty e = { T.e; ty; pos } in
  let locals (p : T.pattern) = List.map fst (T.bound p) in
  let is_needed =
    let test = number () in
    List.map (fun (p, _) -> List.exists (fun own -> T.places_of own test <> []) (locals p)) params
  in
  let needed all = List.filteri (fun i _ -> List.nth is_needed i) all in
  let now = rename "before" in
  let last = make i64 (T.Local now) in
  let id = smaller_id s.id in
  let smaller =
    let test = { T.test = make bool (T.Compare (Lt, number (), last)); words = own ^ " shrinks " ^ c.words; shown = [ (c.words, number ()); (c.words ^ " before", last) ]; advice = None; limit = None } in
    { T.id; types = s.tparams; params = needed params @ [ ({ T.p = T.PName now; pty = i64 }, i64) ]; result = unit; uses = []; requires = [ test ]; validates = []; ensures = []; body = Some (T.Here (make unit T.Unit)); at = pos }
  in
  (* A lambda stays where it is, so that the loop of map(xs, x ↦ …) can take it in, unless the number needs it: nested ones would double each time. *)
  let is_plain is_needed (e : T.expr) =
    match e.e with T.Lambda _ -> not is_needed | T.Local _ | T.Int _ | T.Float _ | T.Text _ | T.Rune _ | T.Bool _ | T.Unit | T.Constant _ | T.Global _ -> true | _ -> false
  in
  (* `made`: a message shows what stands behind these, and not a name that the program does not have. *)
  let old = made "now" in
  let call (e : T.expr) (f : T.expr) types arguments =
    (* What is handed on is worked out once, in the order in which it stands there. *)
    let named = List.map2 (fun is_needed (a : T.expr) -> if is_plain is_needed a then (None, a) else let own = made "next" in (Some own, { a with e = T.Local own })) is_needed arguments in
    let at ty desc = { T.e = desc; ty; pos = e.pos } in
    let handed = needed (List.map snd named) @ [ at i64 (T.Local old) ] in
    let check = at unit (T.Call (at (Fun (List.map (fun (a : T.expr) -> a.ty) handed, unit)) (T.Global (id, types)), handed)) in
    let last = at e.ty (T.Let ({ T.p = T.PAny; pty = unit }, check, { e with e = T.Call (f, List.map snd named) })) in
    let bound own (value : T.expr) rest = at e.ty (T.Let ({ T.p = T.PName own; pty = value.ty }, value, rest)) in
    List.fold_right2 (fun (own, _) a rest -> match own with Some own -> bound own a rest | None -> rest) named arguments last
  in
  let rec go (e : T.expr) =
    match e.e with
    | T.Call (({ e = T.Global (other, types); _ } as f), arguments) when other = s.id -> call e f types (List.map go arguments)
    (* Handed on by its name: map(parts, size). *)
    | T.Global (other, types) when other = s.id -> (
        match look e.ty with
        | Fun (wanted, result) ->
            let names = List.map (fun ty -> (made "each", ty)) wanted in
            let values = List.map (fun (own, ty) -> { e with e = T.Local own; ty }) names in
            { e with e = T.Lambda (List.map (fun (own, ty) -> ({ T.p = T.PName own; pty = ty }, ty)) names, call { e with ty = result } e types values) }
        | _ -> e)
    | _ -> T.with_parts go e
  in
  let is_there = ref false in
  let body = go body in
  let rec look_for (e : T.expr) = if (match e.e with T.Local name -> name = old | _ -> false) then is_there := true else if not !is_there then List.iter look_for (T.children e) in
  look_for body;
  (smaller, if !is_there then { body with e = T.Let ({ T.p = T.PName old; pty = i64 }, before (), body) } else body)

(* Which other results this function could have: for the message about a ?. *)
let other_result id name (promises : promises) =
  match snd (split_name name) with
  | _ when promises.results <> [] -> Settled
  | _ when id = "main" -> Result_only
  | own when is_json own || own = own_look || not (own.[0] >= 'a' && own.[0] <= 'z') -> Settled
  | _ -> Any_result

(* ensures 0 ≤ answer, but no result has a name: the word means the result more often than something of the library or of nowhere. Not if a file of one's own has it, nor in a line for a case, where the pattern has the names. *)
let for_a_result ~names ~parameters ~result ~has_limits promise work =
  let says = "there is no value " in
  try work ()
  with Mistake (pos, message) when names = [] && (match promise with Always _ -> true | Cases _ -> false) && String.starts_with ~prefix:says message -> (
    let advice name =
      match (look result : ty) with
      | Tuple (_ :: _ as parts) -> Printf.sprintf "name its parts in the signature: → (%s)" (String.concat ", " (List.mapi (fun i part -> (if i = 0 then name else "…") ^ ": " ^ show part) parts))
      | _ -> Printf.sprintf "name that in the signature: → (%s: %s)" name (if has_limits then "…" else show result)
    in
    let rest = String.sub message (String.length says) (String.length message - String.length says) in
    match String.split_on_char ' ' rest with
    (* A slip in the name of a parameter would only get another name. *)
    | [ name ] when List.exists (Records.is_close name) parameters -> raise (Mistake (pos, message))
    | [ name ] -> error pos "%s%s; if it means the result, %s" says name (advice name)
    | [ name; "write"; full ] when String.starts_with ~prefix:"std." full ->
        let name = String.sub name 0 (String.length name - 1) in
        error pos "%s%s; if it means the result, %s" says name (advice name)
    | _ -> raise (Mistake (pos, message)))

let define world names functions ~library definition =
  let env = start world ~library in
  let another_name = "take another name for one of them" in
  (match definition with Function { name; pos; _ } when not library && not (String.contains name '.') -> one_meaning env name pos ~instead:another_name ~other:(own_name name) | _ -> ());
  match definition with
  | Function { name; params; result; uses; promises; body; pos; _ } ->
      let s = Hashtbl.find names.functions (if library then function_id world ~library name else name) in
      let owner = match split_name name with owner, _ when owner <> "" && not library -> Hashtbl.find names.types owner | _ -> "" in
      let env = { env with tparams = s.tparams; given = s.where; returns = Some s.result; owner } in
      let written = params in
      let params = List.map2 (fun ty (p : param) -> (sure env ty p.name, ty)) s.ptypes params in
      once (List.concat_map (fun (p : param) -> names_in p.name) written);
      let outside = env in
      let env = bind env (List.concat_map (fun ((_, names), _) -> names) params) in
      let own = name_in_promise s.id in
      let sizes =
        match s.sizes with
        | None -> Sizes.nothing
        | Some (psizes, rsize) ->
            let sat = (List.hd (List.concat_map all_sized (psizes @ [ rsize ]))).sat in
            if s.id = "main" then error sat "main is called from outside, not by the program, so nobody can prove a length or limit for it; compare in the body";
            if (not library) && Scope.counts_everywhere (snd (split_name name)) then error sat "this function is called where nobody sees its name, so its types have no lengths or limits";
            Sizes.of_signature env ~own (List.map2 (fun ((p, _), ty) limits -> (p, ty, limits)) params psizes) (s.result, rsize)
      in
      let env = Sizes.bind_lengths env sizes in
      if s.id = "main" then
        List.iter (fun (c : condition) -> error c.test.pos "main is called from outside, not by the program, so nobody owes this; write validates, or an if in the body") promises.requires;
      let said = match s.id with "Array.sameLength" -> "arithmetic item by item" | "Array.canMultiply" | "Array.isEven" -> "@" | _ -> own in
      let requires = List.map (condition env (said ^ " requires")) promises.requires in
      let number (c : condition) = expr { env with returns = None } i64 c.test in
      let requires =
        requires @ match promises.shrinks with Some c -> let test = in_function None (fun () -> number c) in [ not_below_zero own c test (shown_in env test) ] | None -> []
      in
      let requires = if library then List.map (fun c -> { c with T.advice = advice env name pos }) requires else sizes.requires @ List.map (Sizes.in_condition sizes) requires in
      let validates = List.map (fun one -> let test, bad = validated env own s.result one in (Sizes.within sizes test, Sizes.within sizes bad)) promises.validates in
      let names = names_of_result env result s.result promises.results in
      let for_a_result = for_a_result ~names:promises.results ~parameters:(List.concat_map (fun ((_, names), _) -> List.map fst names) params) ~result:s.result ~has_limits:(s.sizes <> None) in
      let ensures = List.concat_map (fun one -> for_a_result one (fun () -> promised env (own ^ " ensures") names s.result one)) promises.ensures in
      let ensures = sizes.ensures @ List.map (fun (one : T.promise) -> { one with holds = Sizes.in_condition sizes one.holds }) ensures in
      if body.e = Primitive && validates <> [] then error pos "what the runtime has cannot have validates";
      let body = if body.e = Primitive then None else Some (T.body_of (in_function ~other:(other_result s.id name promises) env.returns (fun () -> expr env s.result body))) in
      finish env;
      let body =
        match (promises.shrinks, body) with
        | Some c, Some body ->
            (* A second set of the parameters, for what is handed on. *)
            let others = List.map2 (fun ty (p : param) -> (sure outside ty p.name, ty)) s.ptypes written in
            let inner = bind outside (List.concat_map (fun ((_, names), _) -> names) others) in
            let other_sizes = match s.sizes with
              | None -> Sizes.nothing
              | Some (psizes, rsize) -> Sizes.of_signature inner ~own (List.map2 (fun ((p, _), ty) limits -> (p, ty, limits)) others psizes) (s.result, rsize)
            in
            let inner = Sizes.bind_lengths inner other_sizes in
            let number () = Sizes.within other_sizes (in_function None (fun () -> expr { inner with returns = None } i64 c.test)) in
            let before () = in_function None (fun () -> expr { env with returns = None } i64 c.test) in
            let smaller, body = shrinking s own c ~params:(List.map (fun ((p, _), ty) -> (p, ty)) others) ~number ~before body in
            finish env;
            Hashtbl.replace functions smaller.id smaller;
            Some body
        | _ -> body
      in
      let body = Option.map (Sizes.within sizes) body in
      let json = if library then "" else snd (split_name name) in
      let body = if json = "toJson" then Option.map (fun body -> if is_surely_json body then body else valid_json (List.hd s.ptypes) pos body) body else body in
      (match look s.result with Con (_, [ ty; _ ]) when json = "fromJson" -> Option.iter (not_itself ty) body | _ -> ());
      let params = List.map (fun ((p, _), ty) -> (p, ty)) params in
      if snd (split_name name) = own_look then Option.iter (not_the_same_text params) body;
      let f = { T.id = s.id; types = s.tparams; params; result = s.result; uses = Effects.effects_of uses; requires; validates; ensures; body = Option.map (fun body -> T.Here body) body; at = pos } in
      Unused.check [] (T.conditions f @ Option.to_list body);
      Once.check_promises ~found:Unused.found f.ensures;
      Hashtbl.replace functions s.id f;
      []
  | Constant { name; pub; pos; _ } ->
      Option.iter
        (fun (value : T.expr) ->
          if pub then need_open world pos name value.ty;
          one_meaning env name pos ~instead:another_name ~other:(own_name name);
          match value.e with T.Constant key -> Unused.check [] [ Hashtbl.find world.done_constants key ] | _ -> ())
        (constant env name);
      []
  | RowTest { name; rows; pos } ->
      let owner, own = split_name name in
      if owner = "" && (not (Hashtbl.mem world.program.functions name)) && types_with env name = [] then error pos "there is no function %s to test" name;
      List.map
        (fun (row : row) ->
          let result = fresh () in
          let at e = { e; pos = row.rpos } in
          let hint =
            match row.arguments with
            | [ { e = Tuple parts; _ } ] -> Some (List.length parts, "in a row they stand without brackets around them, as in 7, 2 ⇒ 3")
            | [ { e = Call ({ e = Name f | Member (_, f); _ }, parts); _ } ] when f = own -> Some (List.length parts, Printf.sprintf "test %s calls it already, so write only the arguments, as in 7, 2 ⇒ 3" name)
            | _ -> None
          in
          let actual =
            try expr env result (at (Call (at (if owner = "" then Name name else Member ({ t = TName (owner, []); tpos = row.rpos }, own)), row.arguments)))
            with Mistake (pos, why) as mistake -> (
              match hint with
              | Some (count, words) when why = Printf.sprintf "%s takes %d arguments, not 1" own count -> error pos "%s; %s" why words
              | _ -> raise mistake)
          in
          let expected = expr env result row.expected in
          demand env row.rpos "Eq" result "a test";
          finish env;
          Unused.check [] [ actual; expected ];
          let shown =
            match row.label with
            | Some label -> Printf.sprintf "%s %s%s" name (quoted label) (in_file world)
            | None -> Printf.sprintf "%s%s, line %d%s" name (in_file world) row.rpos.line (if row.input = "" then "" else ": " ^ Parser.shortened 80 row.input)
          in
          T.Row { name = shown; actual; expected })
        rows
  | BlockTest { name; body; _ } -> [ T.Block { name = quoted name ^ in_file world; body = statements env body } ]
  | Property { name; draws; body; _ } ->
      let draw (name, (typ : typ)) =
        let ty, limits = direct_in env typ in
        demand env typ.tpos "Eq" ty "a property";
        if not library then Option.iter (refuse_opaque env typ.tpos) (opaque_in env ty);
        ((name, rename name, ty), limits)
      in
      let draws, limits = List.split (List.map draw draws) in
      let env = bind env (List.map (fun (name, own, ty) -> (name, (own, ty))) draws) in
      let shown = quoted name ^ in_file world in
      if List.for_all says_nothing limits then [ T.Property { name = shown; draws; fitting = None; body = statements env body } ]
      else
        (* As a function with these parameters. *)
        let sizes = Sizes.of_signature env ~own:shown (List.map2 (fun (_, own, ty) limits -> ({ T.p = T.PName own; pty = ty }, ty, limits)) draws limits) (unit, unlimited) in
        let body = statements (Sizes.bind_lengths env sizes) body in
        let is_used (_, (own, _)) = List.exists (function T.Assert (e, _) | T.Bind (_, e) -> Sizes.mentions own e) body in
        let lengths = List.map (fun (_, (own, length)) -> T.Bind ({ T.p = T.PName own; pty = i64 }, length)) (List.filter is_used sizes.lengths) in
        [ T.Property { name = shown; draws; fitting = Some { bounds = Lazy.force sizes.bounds; conditions = sizes.requires }; body = lengths @ body } ]
  | CaseType { name; pos; _ } ->
      Words.define world.table functions (Hashtbl.find names.types name) pos;
      []
  | RecordType { name; rules; pos; _ } ->
      let key = Hashtbl.find names.types name in
      Records.define_defaults env functions key;
      define_rule env functions key rules pos;
      []
  | Alias _ | File _ | Package _ | Type_named _ | Offer _ -> []
