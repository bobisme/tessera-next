(* One definition: the signature of a function and its body, constants, tests and properties. Types and `use` stand in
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

let signature world ~library name params result where =
  let resolve = resolve world ~library in
  let ptypes, psizes = List.split (List.map (fun (p : param) -> direct world ~library (Option.get p.ptype)) params) in
  let result, rsize = direct world ~library result in
  let sizes = if List.for_all (( = ) unlimited) (rsize :: psizes) then None else Some (psizes, rsize) in
  let tparams = distinct (List.concat_map variables (ptypes @ [ result ])) in
  let where =
    List.map
      (fun (group, (typ : typ)) ->
        if not (List.mem group [ "Eq"; "Ord"; "Key"; "Num"; "toJson" ] || (library && group = "Sum")) then error typ.tpos "there is no group %s" group;
        match resolve typ with
        | Var var when List.mem var tparams -> (group, var)
        | _ -> error typ.tpos "expected a type parameter of this function")
      where
  in
  { id = function_id world ~library name; tparams; ptypes; result; where; sizes }

let start world ~library = { world; in_library = library; locals = Names.empty; written = Names.empty; outside = Names.empty; around = ""; tparams = []; given = []; returns = None; rounds = false; later = ref []; expr }

let statements env body =
  let rec go env = function
    | [] -> []
    | line :: rest ->
        let before = !bound_again in
        let env, line =
          match line with
          | Assert (test, pos) -> (env, T.Assert (expr env bool test, pos))
          | Bind b ->
              let target, value, names, _ = binding env b in
              (bind env names, T.Bind (target, value))
        in
        let inner = bound_since before in
        let rest = go env rest in
        let behind = List.map (function T.Assert (e, _) | T.Bind (_, e) -> e) rest in
        check_behind inner behind;
        line :: rest
  in
  let found = go env body in
  finish env;
  Unused.check (List.filter_map (function T.Bind (p, _) -> Some p | T.Assert _ -> None) found) (List.map (function T.Assert (e, _) | T.Bind (_, e) -> e) found);
  found

(* ---- what a function promises ---- *)

(* The names of values from outside that an expression mentions, each once: parameters, names of the result, constants. *)
let mentioned env test =
  let rec go found (e : T.expr) =
    let found =
      match e.e with
      | T.Local own -> (
          match Names.find_opt own env.written with
          | Some name when not (List.mem_assoc name found) -> (name, e) :: found
          | _ -> found)
      | T.Constant key when not (List.mem_assoc (plain key) found) -> (plain key, e) :: found
      | _ -> found
    in
    List.fold_left go found (T.children e)
  in
  List.rev (go [] test)

(* The same for a message. A name that stands only in length(xs) is shown as that. *)
let shown env test =
  let value_of (e : T.expr) = match e.e with T.Local own -> Some own | T.Constant key -> Some key | _ -> None in
  let rec uses own (e : T.expr) = (if value_of e = Some own then 1 else 0) + List.fold_left (fun n e -> n + uses own e) 0 (T.children e) in
  let rec lengths own (e : T.expr) =
    match e.e with
    | T.Call ({ e = T.Global (("Array.length" | "String.length" | "Dict.length" | "Set.length"), _); _ }, [ of_ ]) when value_of of_ = Some own -> [ e ]
    | _ -> List.concat_map (lengths own) (T.children e)
  in
  let length_only (name, (e : T.expr)) =
    let own = Option.get (value_of e) in
    match lengths own test with length :: _ as all when List.length all = uses own test -> ("length(" ^ name ^ ")", length) | _ -> (name, e)
  in
  let is_value (_, (e : T.expr)) = match look e.ty with Fun _ -> false | _ -> true in
  List.map length_only (List.filter is_value (mentioned env test))

(* `said`: take requires *)
let condition env said (c : condition) =
  let test = in_function None (fun () -> expr { env with returns = None } bool c.test) in
  { T.test; words = said ^ " " ^ c.words; shown = shown env test; advice = None; limit = None }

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
  List.filter_map (function Function { name; uses; _ } -> Some (function_id world ~library name, uses) | _ -> None) definitions

(* f"{m}" ← f"{m} €": that is this text again, without end. *)
let rec not_the_same_text params (e : T.expr) =
  match (e.e, params) with
  | Show { e = Local own; _ }, [ ({ T.p = T.PName name; _ }, _) ] when own = name ->
      error e.pos "this is the look in a text that is being made here, so it would never end; take the value apart"
  | _ -> List.iter (not_the_same_text params) (T.children e)

(* A name without a type in front that would take a value of a type with a function of this name below it. Whichever of the two a call took,
   a new one of the other kind would silently change it. *)
let one_meaning env name pos ~instead =
  if has_owner env name then
    let first =
      match (imported_function env name, own_function env name) with
      | Some f, _ | None, Some f -> List.nth_opt f.ptypes 0
      | None, None -> ( match constant env name with Some { T.ty; _ } -> (match look ty with Fun (first :: _, _) -> Some first | _ -> None) | None -> None)
    in
    let could_be = match Option.map look first with Some (Con (key, _)) when is_there env name key -> [ key ] | Some (Var _) -> types_with_own env name | _ -> [] in
    match List.filter (takes_first env name) could_be with
    | key :: _ -> error pos "%s takes a value of type %s, and so does %s.%s below that type, so %s(…) could mean either; %s" name (type_name env key) (type_name env key) name name instead
    | [] -> ()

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
  let makes id ((f : signature), pub) found =
    if pub && String.starts_with ~prefix:(below_id key "") id && f.ptypes <> [] && not (Scope.is_json (snd (split_name id))) then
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
  error pos "%s, and a random one could be a value that its functions never make; %s" (opaque_words key) advice

let define world names functions ~library definition =
  let env = start world ~library in
  let another_name = "take another name for one of them" in
  (match definition with Function { name; pos; _ } when not library && not (String.contains name '.') -> one_meaning env name pos ~instead:another_name | _ -> ());
  match definition with
  | Function { name; params; result; uses; promises; body; pos; _ } ->
      let s = Hashtbl.find names.functions (if library then function_id world ~library name else name) in
      let env = { env with tparams = s.tparams; given = s.where; returns = Some s.result } in
      let written = params in
      let params = List.map2 (fun ty (p : param) -> (sure env ty p.name, ty)) s.ptypes params in
      once (List.concat_map (fun (p : param) -> names_in p.name) written);
      let env = bind env (List.concat_map (fun ((_, names), _) -> names) params) in
      let own = short ~file:world.file s.id in
      let sizes =
        match s.sizes with
        | None -> Sizes.nothing
        | Some (psizes, rsize) ->
            let sat = (List.hd (List.concat_map all_sized (psizes @ [ rsize ]))).sat in
            if s.id = "main" then error sat "main is called from outside, not by the program, so nobody can prove a length or limit for it; compare in the body";
            if Scope.counts_everywhere (snd (split_name name)) then error sat "this function is called where nobody sees its name, so its types have no lengths or limits";
            Sizes.of_signature env ~own (List.map2 (fun ((p, _), ty) limits -> (p, ty, limits)) params psizes) (s.result, rsize)
      in
      let env = Sizes.bind_lengths env sizes in
      if s.id = "main" then
        List.iter (fun (c : condition) -> error c.test.pos "main is called from outside, not by the program, so nobody owes this; write validates, or an if in the body") promises.requires;
      let said = match s.id with "Array.sameLength" -> "arithmetic item by item" | "Array.canMultiply" | "Array.isEven" -> "@" | _ -> own in
      let requires = List.map (condition env (said ^ " requires")) promises.requires in
      let requires = if library then List.map (fun c -> { c with T.advice = advice env name pos }) requires else sizes.requires @ List.map (Sizes.in_condition sizes) requires in
      let validates = List.map (fun one -> let test, bad = validated env own s.result one in (Sizes.within sizes test, Sizes.within sizes bad)) promises.validates in
      let names = names_of_result env result s.result promises.results in
      let ensures = List.concat_map (promised env (own ^ " ensures") names s.result) promises.ensures in
      let ensures = sizes.ensures @ List.map (fun (one : T.promise) -> { one with holds = Sizes.in_condition sizes one.holds }) ensures in
      if body.e = Primitive && (validates <> [] || ensures <> []) then error pos "what the runtime has can only have requires";
      let body = if body.e = Primitive then None else Some (Sizes.within sizes (T.body_of (in_function env.returns (fun () -> expr env s.result body)))) in
      finish env;
      let json = if library then "" else snd (split_name name) in
      let body = if json = "toJson" then Option.map (fun body -> if is_surely_json body then body else valid_json (List.hd s.ptypes) pos body) body else body in
      (match look s.result with Con (_, [ ty; _ ]) when json = "fromJson" -> Option.iter (not_itself ty) body | _ -> ());
      let params = List.map (fun ((p, _), ty) -> (p, ty)) params in
      if snd (split_name name) = own_look then Option.iter (not_the_same_text params) body;
      let f = { T.id = s.id; types = s.tparams; params; result = s.result; uses = Effects.effects_of uses; requires; validates; ensures; body = Option.map (fun body -> T.Here body) body; at = pos } in
      Unused.check [] (T.conditions f @ Option.to_list body);
      Hashtbl.replace functions s.id f;
      []
  | Constant { name; pub; pos; _ } ->
      Option.iter
        (fun (value : T.expr) ->
          if pub then need_open world pos name value.ty;
          one_meaning env name pos ~instead:another_name;
          match value.e with T.Constant key -> Unused.check [] [ Hashtbl.find world.done_constants key ] | _ -> ())
        (constant env name);
      []
  | RowTest { name; rows; pos } ->
      let owner, own = split_name name in
      if owner = "" && (not (Hashtbl.mem world.program.functions name)) && imported_function env name = None && types_with env name = [] then error pos "there is no function %s to test" name;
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
  | RecordType { name; _ } ->
      Records.define_defaults env functions (Hashtbl.find names.types name);
      []
  | Use { path; names = Some all; _ } when not library ->
      let m = List.nth path (List.length path - 1) in
      (* A constant with a mistake: that is said for its own file. *)
      let one (name, pos) =
        if not (is_upper_name name) then
          match one_meaning env name pos ~instead:(Printf.sprintf "write 'use %s' and then %s.%s" (String.concat "." path) m name) with
          | () -> ()
          | exception Mistake (at, _) when at <> pos -> ()
      in
      List.iter one all;
      []
  | Alias _ | Use _ -> []
