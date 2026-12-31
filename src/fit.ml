(* Does a value fit the type that is wanted? If not, the message says how to repair it. Where one of several kinds of errors is
   wanted, the value becomes one. How the type of an expression is found stands in expressions.ml. *)

open Types
open Syntax
open Scope
module T = Typed

(* What the function or lambda returns that is being checked: a message offers ? only where it helps. *)
let returns_now : ty option ref = ref None

(* Could it return an Option or a Result of that? Only a definition that nobody has settled the type of: no lambda, no operator, no own toJson. *)
type other_result = Settled | Result_only (* main *) | Any_result

let other_result = ref Settled

(* I64 for an Option I64 or a Result I64 e. *)
let inside ty = match look ty with Con ("Option", [ good ]) | Con ("Result", [ good; _ ]) -> Some good | _ -> None

let is_result ty = match look ty with Con ("Result", _) -> true | _ -> false

(* How to get at the value in an Option or a Result, at this place. *)
let take_out ty =
  let returns = match !returns_now with Some returns -> look returns | None -> unit in
  let accepts bad = function
    | Con (all, []) when is_kinds all -> List.mem (show ~exact:true bad) (String.split_on_char '|' (String.sub all 1 (String.length all - 2)) |> List.map String.trim)
    | other -> show ~exact:true other = show ~exact:true bad
  in
  let last =
    match (look ty, returns) with
    | Con ("Result", [ _; bad ]), Con ("Result", [ _; other ]) when accepts bad (look other) -> " or match, or write ? behind it to return the error"
    | _, Con ("Result", _) -> ", match or okOr(…, error)?"
    | Con ("Option", _), Con ("Option", _) -> " or match, or write ? behind it to return the None"
    | _ -> " or match"
  in
  "take the value out with getOr(…, other)" ^ last


let mismatch pos want got =
  (* Two files may each have a type of this name without pub, and a sign such as × brings one into the other file. *)
  let exact ty = in_full (show ~exact:true ty) in
  if show want = show got && exact want <> exact got then
    error pos "expected %s, got %s; types of two files, with the same name" (exact want) (exact got);
  let hint =
    match (look want, look got) with
    | _ when show want = show got -> "; one of them is the type of this name in the library, the other one that of this program"
    | Con ("F64", _), Con ("I64", _) -> "; write F64.from(...)"
    | Con ("Array", [ good ]), Con ("Array", [ item ]) when look good = f64 && look item = i64 -> "; write map(…, F64.from)"
    | Con ("I64", _), Con ("F64", _) -> "; choose round, floor, ceiling or truncate"
    | Con ("Option", _), Con ("Result", _) -> "; write toOption(…)"
    | Con ("Result", _), Con ("Option", _) -> "; write okOr(…, error)"
    | Con ("Array", [ good ]), Con ("Array", [ item ]) when inside item <> None && inside good = None ->
        if is_result item then "; tryMap in place of map gives one Result for all of them" else "; filterMap in place of map leaves out each None"
    | Con (name, _), Con (other, _) when name = other -> ""
    | _ when inside got <> None -> "; " ^ take_out got
    | Con (("Option" | "Result") as name, good :: _), got when show good = show got || is_unknown good ->
        Printf.sprintf "; write %s(…)" (if name = "Option" then "Some" else "Ok")
    | _ -> ""
  in
  error pos "expected %s, got %s%s" (show want) (show got) hint

(* This value is an Option or a Result, but what is in it was needed. *)
let need_inside (value : T.expr) = Option.iter (fun good -> mismatch value.pos good value.ty) (inside value.ty)

let expect pos want got = if not (unify want got) then mismatch pos want got

(* A type of the program in this one that gets an order if somebody writes < in place of |. *)
let could_have_order env group ty =
  let table = env.world.table in
  (* Each type once, as in Types.belongs. *)
  let seen = ref [] and within = limit () in
  let rec go ty =
    match look ty with
    | Con ("Descending", parts) | Tuple parts -> List.find_map go parts
    | Con ("Array", items) when group = "OrdKey" -> List.find_map go items
    | Con (name, parts) as ty when not (Hashtbl.mem env.world.library.types name || is_kinds name || List.mem ty !seen) && within ty -> (
        seen := ty :: !seen;
        match shape table name parts with
        (* With a < below it, only what this asks of the parameters can be missing. *)
        | _ when own_operation table name "<" <> None ->
            List.find_map (fun (group, i) -> if group = "Ord" then go (List.nth parts i) else None) (Option.get (own_operation table name "<"))
        | Cases (_ :: _ :: _ as cases) when has_order table name -> List.find_map go (List.concat_map snd cases)
        | Cases (_ :: _ :: _) -> Some (type_word env.world name)
        | _ -> None)
    | _ -> None
  in
  go ty

(* What has to stand below this type, so that it belongs to a group. *)
let lines_missing env group ty =
  let key = match look ty with Con (key, _) -> key | _ -> "" in
  let has sign = own_operation env.world.table key sign <> None in
  let own = own_words env key in
  let one = function "0" | "1" as n -> n | sign -> Printf.sprintf "(a: %s) %s (b: %s)" own sign own in
  match List.filter (fun sign -> not (has sign)) (match group with "Num" -> [ "+"; "-"; "×"; "0"; "1" ] | "Sum" -> [ "+"; "0" ] | "Ord" | "OrdKey" when not (has_order env.world.table key) -> [ "<" ] | _ -> []) with
  | [] -> ""
  | missing -> Printf.sprintf "; it needs %s ← … below the type" (String.concat " ← …, " (List.map one missing))

let demand env pos group ty why =
  later env (fun () ->
      let library = env.world.library in
      if is_json group then
        let texts name = Hashtbl.mem library.functions (name ^ ".parse") && Hashtbl.mem library.functions (name ^ ".shown") in
        (* What the signature of an own toJson asks of the parts of this type. *)
        let own name ty =
          match look ty with
          | Con (key, parts) ->
              let asked (s : signature) = List.map (fun (group, var) -> (group, List.assoc var (List.combine s.tparams parts))) s.where in
              Option.map asked (function_below env.world key name)
          | _ -> None
        in
        match Json.refused env.world.table ~texts ~library:(Hashtbl.mem library.types) ~own env.given group ty with
        | Some reason -> error pos "%s does not work for %s: %s" why (show ty) reason
        | None -> ()
      else if group = "toCsv" || group = "fromCsv" then
        let texts name = Hashtbl.mem library.functions (name ^ ".parse") && Hashtbl.mem library.functions (name ^ ".shown") in
        let own ty =
          match look ty with
          | Con (key, _) ->
              let parse = Option.map (fun (f, is_open) -> let f = Lazy.force f in (f.ptypes, f.result, f.asks, is_open || fst (split_file key) = env.world.file)) (Hashtbl.find_opt env.world.below (below_id key "parse")) in
              { Csv.parse; look = Hashtbl.mem env.world.below (below_id key Syntax.own_look) }
          | _ -> { Csv.parse = None; look = false }
        in
        match Csv.refused env.world.table ~texts ~library:(Hashtbl.mem library.types) ~own ~writes:(group = "toCsv") env.given ty with
        | Some reason -> error pos "%s does not work for %s: %s" why (show ty) reason
        | None -> ()
      else
        match (belonging env.world.table env.given group ty, look ty) with
        (* -x of nothing known needs no number. *)
        | `Yes, Unknown _ when (group = "Num" || group = "Sum") && why <> "-" ->
            error pos "nothing says what numbers these are; give the value in here a name with its type on a line above, as in xs: Array I64 ← []"
        | `Yes, _ -> ()
        | `Too_many, _ -> error pos "%s does not work for %s: %s" why (show ty) (more_and_more env.world.table group ty)
        | `No, Var name -> error pos "%s needs 'where %s %s' in the signature" why (match group with "Sum" -> "Num" | "OrdKey" -> "Ord" | _ -> group) name
        | `No, _ ->
            let hint =
              match if group = "Ord" || group = "OrdKey" then could_have_order env group ty else None with
              | Some name -> Printf.sprintf "; for an order, write < in place of | between the cases of %s, the smallest first" name
              | None when of_program env ty -> lines_missing env group ty
              | None when group = "Num" && List.mem why [ "arithmetic"; "-" ] && Items.item_type ty <> None ->
                  Printf.sprintf " here, where the type was not known in time; write it, as in (xs: %s) ↦ …" (show ty)
              | None -> ""
            in
            error pos "%s does not work for %s%s" why (show ty) hint)

(* f"{x}": every type has a text, but one that leads to more and more types would need more and more functions for it. *)
let demand_text env pos ty =
  later env (fun () ->
      let table = env.world.table in
      let seen = Hashtbl.create 8 and within = limit () in
      let rec has_end ty =
        match look ty with
        | Con (name, _) when Hashtbl.mem env.world.below (below_id name Syntax.own_look) || is_foreign env.world name -> true
        | Con (name, parts) as ty ->
            Hashtbl.mem seen ty
            || (Hashtbl.replace seen ty ();
                within ty
                &&
                match shape table name parts with
                | Basic -> List.for_all has_end parts
                | Record fields -> List.for_all (fun (_, ty) -> has_end ty) fields
                | Cases cases -> List.for_all (fun (_, parts) -> List.for_all has_end parts) cases)
        | Tuple parts -> List.for_all has_end parts
        | Fun _ | Var _ | Unknown _ -> true
      in
      if not (has_end ty) then error pos "f\"{…}\" does not work for %s: %s" (show ty) (more_and_more table "text" ty))

let make (e : expr) ty d = { T.e = d; ty; pos = e.pos }

(* What `e` becomes, if its type is the wanted one. *)
let is (e : expr) want ty d =
  expect e.pos want ty;
  make e ty d

let in_function ?(other = Settled) returns work =
  let outer = !returns_now and outer_other = !other_result in
  returns_now := returns;
  other_result := other;
  Fun.protect ~finally:(fun () -> returns_now := outer; other_result := outer_other) work

(* Dot, a case without its type: the place says that. Also None, since another type can have a None too: only if nothing else says the type, it is that of Option. *)
let is_short env name = is_upper_name name && split_case name = None && not (Names.mem name env.locals)
let is_short_case env (e : expr) = match e.e with Name name | Call ({ e = Name name; _ }, _) -> is_short env name | _ -> false

(* Seconds(4), the only case of a type with this name. *)
let says_its_type env (e : expr) =
  match e.e with Name name | Call ({ e = Name name; _ }, _) -> (match attempt env (fun () -> short_case env e.pos name) with Ok (Some _) -> true | _ -> false) | _ -> false

(* Values that say little about their own type, so that the others go first. *)
let waits env (e : expr) want =
  match (e.e, look want) with
  | Record ((New | Defaults), _), want -> is_unknown want
  | (Lambda _ | Reads _), Fun (params, _) -> List.exists is_unknown params
  | (Lambda _ | Reads _), _ -> true
  | Call _, Fun (params, _) when has_gap e -> List.exists is_unknown params
  | Call _, _ when has_gap e -> true
  | Name name, Fun (_, result) when is_short env name -> is_unknown result
  | Name name, Fun (first :: _, _) -> is_unknown first && not (is_upper_name name)
  | _, want -> is_unknown want && is_short_case env e

(* A value whose type an earlier one says. If only the earlier one is an Option or a Result, that is the mistake. *)
let asks = ref false (* in the second look here, where one more for each of those inside would double at each step *)

(* The cases in this value that stand there without their type and say it themselves: None is that of Option, and Cents(1) one of Cents. *)
let rec settled_cases env (e : T.expr) =
  match (e.e, look e.ty) with
  (* An Option of something known: another item says that it is one. *)
  | T.Case (_, []), Con ("Option", [ good ]) when not (is_unknown good) -> []
  | T.Case (tag, parts), Con (key, _) -> (
      let within = List.concat_map (settled_cases env) parts in
      match Hashtbl.find_opt env.world.table key with
      | Some { shape = Cases all; _ } ->
          let name = fst (List.nth all tag) in
          if List.mem_assoc name always_short || (List.length all = 1 && name = plain key) then (e.pos, name, key, List.length parts) :: within else within
      | _ -> within)
  | T.Array items, _ -> List.concat_map (function T.One item -> settled_cases env item | Spread _ -> []) items
  | T.Product parts, _ -> List.concat_map (settled_cases env) parts
  | _ -> []

(* [None, Red] could also have to be [None, Some(Color.Red)], unless something beside it says the type. *)
let type_is_said = ref false

(* What holds the others then, if one of them is this case. *)
let holders = [ ("None", "Some"); ("Ok", "Err"); ("Err", "Ok") ]

(* Of [None, Red] the None is that of Option, though Color has a None as well, and Red needs that one. `e` does not fit behind `earlier`: is that why? *)
let need_other_case ?(is_said = !type_is_said) env (earlier : T.expr) (e : expr) =
  let rec cases (e : expr) =
    match e.e with
    | (Name name | Call ({ e = Name name; _ }, _)) when is_short env name -> [ name ]
    | Array items -> List.concat_map (function One item -> cases item | Spread _ -> []) items
    | Tuple parts -> List.concat_map cases parts
    | _ -> []
  in
  let rec keys ty = match look ty with Con (key, parts) -> key :: List.concat_map keys parts | Tuple parts -> List.concat_map keys parts | _ -> [] in
  match settled_cases env earlier with
  | [] -> ()
  | settled ->
      let outer = !asks in
      asks := true;
      let alone = Fun.protect ~finally:(fun () -> asks := outer) (fun () -> attempt env (fun () -> keys (expr env (fresh ()) e).ty)) in
      let of_names = List.concat_map (fun name -> let mine, library = types_with_case env name in List.map snd (mine @ library)) (cases e) in
      let wanted = List.sort_uniq compare (of_names @ Result.value alone ~default:[]) in
      let one (pos, name, key, held) =
        let mine, _ = types_with_case env name in
        let holds_as_many other = match case_in env.world.table other name with Some case -> List.length case.parts = held | None -> false in
        match List.filter (fun (_, other) -> List.mem other wanted && holds_as_many other) mine with
        | [] -> ()
        | _ when List.mem key wanted -> ()
        | others ->
            let types = String.concat " or " (List.map fst others) in
            let start = Printf.sprintf "%s without a type is the case of %s, and here one of %s" name (type_word env.world key) types in
            (match List.assoc_opt name holders with
            | Some holder when not is_said ->
                (* Red alone says no type in there, so an example has its full name. *)
                let example =
                  let full name = let mine, _ = types_with_case env name in ways env name (List.filteri (fun i _ -> i = 0) (List.filter (fun (_, other) -> List.exists (fun (_, one) -> one = other) others) mine)) in
                  match e.e with
                  | Name name when is_short env name -> full name
                  | Call ({ e = Name name; _ } as f, arguments) when is_short env name -> In_words.in_words { e with e = Call ({ f with e = Name (full name) }, arguments) }
                  | Name _ | Call _ | Field _ -> In_words.in_words e
                  | _ -> "…"
                in
                error pos "%s could be meant; write %s, or %s(…) around what is one of %s%s" start (ways env name others) holder types
                  (if example = "…" || example = "" then "" else Printf.sprintf ", as in %s(%s)" holder example)
            | _ -> error pos "%s is meant; write %s" start (ways env name others))
      in
      List.iter one settled

(* `e` was refused, and what stands beside it has the type ty. If it is good as one of `wanted`, this type is what was meant in it. *)
let need_said env ty wanted (e : expr) =
  let rec is_known ty = match look ty with Unknown _ -> false | Con (_, parts) | Tuple parts -> List.for_all is_known parts | Fun (params, result) -> List.for_all is_known (result :: params) | Var _ -> true in
  let under_asks work = asks := true; Fun.protect ~finally:(fun () -> asks := false) (fun () -> attempt env work) in
  if is_known ty && Result.is_ok (under_asks (fun () -> expr env wanted e)) then (
    let outer = !type_is_said in
    type_is_said := true;
    ignore (Fun.protect ~finally:(fun () -> type_is_said := outer) (fun () -> expr env (fresh ()) e)))

(* The same for two sides of which either can be the one that says too much. *)
let beside_each_other env (a : expr) (b : expr) work =
  try work ()
  with Mistake _ as mistake when not !asks ->
    let look_at (one : expr) other =
      asks := true;
      match Fun.protect ~finally:(fun () -> asks := false) (fun () -> attempt env (fun () -> expr env (fresh ()) one)) with
      | Ok value -> need_other_case ~is_said:true env value other; need_said env value.ty value.ty other
      | Error _ -> ()
    in
    look_at a b;
    look_at b a;
    raise mistake

let after env (earlier : T.expr option) want (e : expr) =
  match earlier with
  | Some earlier when inside earlier.ty = None && not !asks && settled_cases env earlier <> [] -> (
      match attempt env (fun () -> expr env want e) with
      | Ok value -> value
      | Error (pos, message) -> need_other_case env earlier e; error pos "%s" message)
  | Some earlier when inside earlier.ty <> None && not !asks -> (
      match attempt env (fun () -> expr env want e) with
      | Ok value -> value
      | Error (pos, message) ->
          need_other_case env earlier e;
          asks := true;
          let alone = Fun.protect ~finally:(fun () -> asks := false) (fun () -> attempt env (fun () -> expr env (fresh ()) e)) in
          (match alone with Ok value when inside value.ty = None -> need_inside earlier | _ -> ());
          error pos "%s" message)
  | _ -> expr env want e

(* ---- several kinds of errors ---- *)

(* The kinds of errors in this type, if it has several. *)
let kinds_in env ty =
  match look ty with
  | Con (name, []) when is_kinds name -> (
      match shape env.world.table name [] with Cases cases -> List.map (fun (_, parts) -> List.hd parts) cases | _ -> [])
  | _ -> []

let rec has_kinds env ty =
  kinds_in env ty <> [] || match look ty with Con (_, parts) | Tuple parts -> List.exists (has_kinds env) parts | _ -> false

(* The place of a type in a list of types without unknown parts. *)
let place_of ty all = List.find_index (fun other -> show ~exact:true other = show ~exact:true ty) all

(* Ok(...) or Err(...) of the library: what stands in it is looked at by itself. *)
let is_outcome (e : expr) =
  match e.e with
  | Call ({ e = Name ("Ok" | "Err"); _ }, _) -> true
  | _ -> false

(* This error as one of several kinds. *)
let into_kinds env pos want (value : T.expr) =
  let all = kinds_in env want in
  let case tag inner = { T.e = T.Case (tag, [ inner ]); ty = want; pos } in
  match kinds_in env value.ty with
  | _ when look value.ty = look want -> value
  | [] when is_unknown value.ty ->
      expect pos want value.ty;
      value
  | [] -> (
      match place_of value.ty all with
      | Some tag -> case tag value
      | None -> (
          (* Its own parameters may be open: None of an Option I64. *)
          let head ty = match look ty with Con (name, _) -> name | _ -> "" in
          match List.find_index (fun kind -> head kind <> "" && head kind = head value.ty && unify kind value.ty) all with
          | Some tag -> case tag value
          | None -> mismatch pos want value.ty))
  | some ->
      let arm i kind =
        let own = rename "error" in
        let tag = match place_of kind all with Some tag -> tag | None -> mismatch pos want value.ty in
        let pattern = { T.p = T.PCase (i, [ { T.p = T.PName own; pty = kind } ]); pty = value.ty } in
        { T.pattern; guard = None; body = case tag { T.e = T.Local own; ty = kind; pos }; at = pos }
      in
      { T.e = T.Match (value, List.mapi arm some); ty = want; pos }

(* The same for the error of a Result; and whether anything had to be done. `hand_on`: ends the function with a new error, and what
   was in an Ok is the value. *)
let result_into_kinds ?hand_on env pos good bad (value : T.expr) =
  let from = match look value.ty with Con ("Result", [ _; from ]) -> from | _ -> mismatch pos (result good bad) value.ty in
  if is_unknown from || look from = look bad then (
    expect pos (result good bad) value.ty;
    (value, false))
  else
    let () = expect pos (result good from) value.ty in
    let own = rename "value" and error = rename "error" in
    let local name ty = { T.e = T.Local name; ty; pos } in
    let arm tag name ty body = { T.pattern = { T.p = T.PCase (tag, [ { T.p = T.PName name; pty = ty } ]); pty = value.ty }; guard = None; body; at = pos } in
    let all = result good bad in
    let failed = { T.e = T.Case (1, [ into_kinds env pos bad (local error from) ]); ty = all; pos } in
    let ok = match hand_on with Some _ -> local own good | None -> { T.e = T.Case (0, [ local own good ]); ty = all; pos } in
    let failed = match hand_on with Some hand_on -> hand_on failed | None -> failed in
    ({ T.e = T.Match (value, [ arm 0 own good ok; arm 1 error from failed ]); ty = (if hand_on = None then all else good); pos }, true)

(* A Result that was looked at before anybody knew that several kinds of errors are wanted. *)
let settle env want (value : T.expr) =
  match (look want, look value.ty) with
  | Con ("Result", [ good; bad ]), Con ("Result", _) when kinds_in env bad <> [] -> fst (result_into_kinds env value.pos good bad value)
  | _ -> value

(* ---- a ? that has no place to go to ---- *)

let no_try pos want ty =
  let fits = is_unknown want || show ~exact:true want = show ~exact:true ty in
  error pos "? stands behind a Result or an Option, and this is %s%s" (show ty) (if fits then "; leave out the ?" else "")

let without_try e = let words = In_words.in_words e in Printf.sprintf "write getOr(%s, other) in place of %s?, or match" words words

(* The function could also hand it on, if that is for the function to say. *)
let or_return ty case =
  match (!other_result, ty) with
  | Settled, _ | Result_only, Con ("Option", _) -> ""
  | _ -> Printf.sprintf ", or let the function return %s, with %s(…) around its value" (show ty) case

(* ? with an error that the function does not return. *)
let other_error env pos written bad =
  let returns = look (Option.value !returns_now ~default:(Option.get env.returns)) in
  let repair =
    match returns with
    | _ when is_unknown bad -> without_try written
    | Con ("Result", [ good; other ]) when not (is_unknown other) ->
        let kinds ty = match kinds_in env ty with [] -> [ ty ] | some -> some in
        let missing = List.filter (fun kind -> place_of kind (kinds other) = None) (kinds bad) in
        let all = kinds other @ missing in
        let is_open ty = Type_names.variables ty <> [] in
        let all_words = String.concat " | " (List.map (fun ty -> show ty) all) in
        without_try written ^ if !other_result = Settled || List.exists is_open all then "" else Printf.sprintf ", or let the function return Result %s (%s)" (show_part ~exact:false good) all_words
    | Con (("Result" | "Option"), _) -> without_try written
    | _ -> without_try written ^ or_return (result returns bad) "Ok"
  in
  error pos "? hands on an error of type %s, but this function returns %s; %s" (show bad) (show returns) repair

(* The names of values from outside that an expression mentions, each once: parameters, names of the result, constants. *)
let mentioned env test =
  (* self.report.limit, as this file writes it. *)
  let word key = if fst (split_file key) = env.world.file then plain key else if String.contains key '/' then short ~file:env.world.file key else plain key in
  let rec go found (e : T.expr) =
    let found =
      match e.e with
      | T.Local own -> (
          match Names.find_opt own env.written with
          | Some name when not (List.mem_assoc name found) -> (name, e) :: found
          | _ -> found)
      | T.Constant key when not (List.mem_assoc (word key) found) -> (word key, e) :: found
      | _ -> found
    in
    List.fold_left go found (T.children e)
  in
  List.rev (go [] test)

(* The same for a message. A name that stands only in length(xs) is shown as that. *)
let shown_in env test =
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
  let is_value (_, (e : T.expr)) = match look e.ty with Fun _ -> false | ty -> not (Once.holds ty) in
  List.map length_only (List.filter is_value (mentioned env test))
