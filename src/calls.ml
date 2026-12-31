(* Names of values, and calls: which function is meant, its arguments, constants. What a name says without any types stands in
   scope.ml, the definitions of functions in definitions.ml. *)

open Types
open Syntax
open Scope
open Type_names
open Fit
module T = Typed

(* The local functions around this place that do not state their types. *)
let without_types : string list ref = ref []

(* ---- constants ---- *)

(* Is something of this type not known yet? *)
let rec is_open ty =
  match look ty with
  | Unknown _ -> true
  | Con (_, parts) | Tuple parts -> List.exists is_open parts
  | Fun (parts, result) -> List.exists is_open (result :: parts)
  | Var _ -> false

(* Its type is worked out when somebody asks for the first time, with the names of the file where it stands. *)
let constant_value ?(locals = fun () -> Names.empty) env name =
  (* The type of a record can come here without that anybody has asked for a name of its file. *)
  if is_default name then Option.iter (fun other -> ignore (Lazy.force other)) (Hashtbl.find_opt env.world.others (fst (split_file name)));
  match (Hashtbl.find_opt env.world.done_constants name, Hashtbl.find env.world.sources name) with
  | Some value, _ -> value
  | None, (annotation, source, pos, world) ->
      Asked.for_signature @@ fun () ->
      if List.mem name !(world.open_constants) then error pos "the %s %s needs its own value" (if is_default name then "default of" else "constant") (String.concat "" (String.split_on_char '=' (plain name)));
      world.open_constants := name :: !(world.open_constants);
      let env = { env with world; locals = locals (); written = Names.empty; tparams = []; given = []; returns = None; later = ref [] } in
      (* A default can have the type parameters of its field, which were looked at with the type. *)
      let env = match annotation with Some typ when is_default name -> { env with tparams = Type_names.variables (fst (Type_names.direct world ~library:env.in_library typ)) } | _ -> env in
      (* Whoever takes the default is asked whether it keeps a limit in the type of its field. *)
      let ty, limits = match annotation with Some typ when is_default name -> (fst (Type_names.direct world ~library:env.in_library typ), unlimited) | Some typ -> Type_names.direct_in env typ | None -> (fresh (), unlimited) in
      let around = !without_types in
      without_types := [];
      let value = Fun.protect ~finally:(fun () -> without_types := around) (fun () -> in_function None (fun () -> expr env ty source)) in
      finish env;
      (* Otherwise the first who uses it would decide: a body or a test that no other file sees, so Kept.header would not notice. *)
      if annotation = None && is_open value.ty then
        (let rec example ty =
           match look ty with
           | Unknown _ -> Con ("I64", [])
           | Con (name, parts) -> Con (name, List.map example parts)
           | Tuple parts -> Tuple (List.map example parts)
           | Fun (parts, result) -> Fun (List.map example parts, example result)
           | Var _ as other -> other
         in
         error pos "the value of %s does not say its whole type; write it, as in %s: %s ← …" (plain name) (plain name) (show (example value.ty)));
      world.open_constants := List.tl !(world.open_constants);
      let value = Sizes.at_binding env ~name:(plain name) ty limits value in
      Hashtbl.replace world.done_constants name value;
      let set = function Some value -> Hashtbl.replace world.done_constants name value | None -> Hashtbl.remove world.done_constants name in
      on_undo (swap_with (fun () -> Hashtbl.find_opt world.done_constants name) set None);
      value

(* The constant that has this name here. *)
let constant env name =
  if env.in_library then None
  else
    let use key = let value = constant_value env key in { value with T.e = T.Constant key } in
    Option.map use (Hashtbl.find_opt env.world.program.constants name)

(* ---- functions and constants of a module ---- *)

(* std.fs.exists or Array.push. *)
let not_there pos full = ask_words pos (in_std full) ~instead:("there is no " ^ in_std full) (Printf.sprintf "there is no %s, or it is not built yet" (in_std full))

let module_function env pos m name =
  match Hashtbl.find_opt env.world.files m with
  | Some (lazy other) ->
      need_pub other pos "value" name;
      Hashtbl.find other.program.functions name
  | None -> (
      let full = m ^ "." ^ name in
      need_full ~library:env.in_library pos full;
      match library_function env (of_std full) with
      | Some f -> f
      | None -> not_there pos full)

(* self.report.limit *)
let module_constant env pos m name =
  match Hashtbl.find_opt env.world.files m with
  | Some (lazy other) when Hashtbl.mem other.program.constants name ->
      need_pub other pos "value" name;
      constant { env with world = other } name
  | _ -> None

(* ---- the arguments of a function that is known ---- *)

let open_signature env pos (f : signature) =
  let vars = instantiate f.tparams in
  let needs (group, var) =
    let ty = List.assoc var vars in
    (* mean([]) = None: a function of the program may well do without adding. If it does add, whole numbers are as good as any. *)
    if (group = "Num" || group = "Sum") && not (Hashtbl.mem env.world.library.functions f.id) then later env (fun () -> if is_unknown ty then ignore (unify ty i64));
    demand env pos group ty (short ~file:env.world.file f.id)
  in
  List.iter needs f.where;
  let global = T.Global (f.id, List.map snd vars) in
  (global, List.map (substitute vars) f.ptypes, substitute vars f.result)

(* A function that is not called but handed on. *)
let as_value env want pos (f : signature) =
  if f.id = Impossible.id then error pos "impossible is called at the place that cannot be reached, as in _ ↦ impossible(\"there is no such line\")";
  if f.id = "io.printAll" && not env.in_library then error pos "std.io.printAll is called with its stream, as in std.io.printAll(lines)?";
  let global, params, result = open_signature env pos f in
  let ty = Fun (params, result) in
  expect pos want ty;
  { T.e = global; ty; pos }

(* The arguments from left to right, but those that need a hint about their type wait for the others. *)
let fill env pos name params arguments =
  if List.length params <> List.length arguments then
    (let given = List.length arguments in
     let first = match params with first :: _ -> first_word first | [] -> "" in
     ask_words pos ~first (Printf.sprintf "%s/%d" name given) (Printf.sprintf "%s takes %d arguments, not %d" name (List.length params) given));
  let found = Array.make (List.length params) None in
  (* An argument before that said what a type parameter stands for: the 3 of min(d["a"], 3) has the type of d["a"]. *)
  let was_open = List.map is_unknown params in
  let earlier want =
    let same i one = List.nth was_open i && List.nth params i == want && one <> None in
    Option.bind (List.find_index (fun x -> x) (List.mapi same (Array.to_list found))) (fun i -> found.(i))
  in
  let pass ~last =
    List.iteri
      (fun i (want, argument) ->
        if found.(i) = None then
          match argument with
          | `Done (value : T.expr) ->
              let value = settle env want value in
              expect value.pos want value.ty;
              found.(i) <- Some value
          (* Some(1.5) goes in its turn: behind if b then Some(2) else None it would have to be an Option I64. *)
          | `Open value -> if last || says_its_type env value || not (waits env value want) then found.(i) <- Some (after env (earlier want) want value))
      (List.combine params arguments)
  in
  pass ~last:false;
  pass ~last:true;
  Array.to_list (Array.map Option.get found)

(* The wanted type helps to find those of the arguments, but only if it says something. *)
let hint want result = match look want with Con _ | Tuple _ | Var _ -> unify want result | _ -> false

let apply_opened env want pos f (global, params, result) early arguments =
  let arguments = fill env pos (short ~file:env.world.file f.id) params arguments in
  if not early then expect pos want result;
  if f.id = Impossible.id then List.iter Impossible.check_reason arguments;
  match if f.id = "Array.sum" then Items.sum pos (List.hd arguments) else None with
  | Some value -> { value with T.pos }
  | None ->
      (* A range in the first place is never made as an array. *)
      let call global params arguments = { T.e = T.Call ({ T.e = global; ty = Fun (params, result); pos }, arguments); ty = result; pos } in
      (match arguments with
      | [ key; among ] when f.id = "random.uniformI64" && Ranges.ends among <> None ->
          (* The key is still worked out first. *)
          let own = made "key" in
          let swapped = call (T.Global ("random.among", [])) (List.rev params) [ among; { key with e = T.Local own } ] in
          { swapped with e = T.Let ({ T.p = T.PName own; pty = key.ty }, key, swapped) }
      | _ -> call global params arguments)

(* std.io.printAll(lines): its errors are those of the stream and IOError, which no signature can say as long as a type parameter cannot stand among several kinds. *)
let print_all env want pos f arguments =
  let global, params, result = open_signature env pos f in
  (* show ← s ↦ std.io.printAll(s): with IOError for its errors, the call of show further down would be refused, for a reason that nobody sees there. *)
  (match arguments with
  | [ `Open { e = Name name; pos } ] when (match Names.find_opt name env.locals with Some (_, ty) -> is_unknown ty | None -> false) ->
      error pos "the errors of %s are not known here; write its type, as in (%s: Stream String IOError) ↦ …" name name
  | _ -> ());
  let arguments = fill env pos (short ~file:env.world.file f.id) [ List.hd params ] arguments in
  let io_error = Con ("IOError", []) in
  let read = match List.map look params with [ _; _; Fun ([ read ], _) ] -> read | _ -> failwith "std.io.printAll" in
  (* Stream.from(names) fits all errors. *)
  if is_unknown read then ignore (unify read io_error);
  if is_open read then error pos "the errors of this stream are not known here as a whole, only %s; write its type in front, as in rows: Stream String IOError ← …" (show read);
  (match variables read with
  | name :: _ -> error pos "std.io.printAll adds IOError to the errors of its stream, and that is not built yet where these can be any type, as %s here; say in the signature which they are" name
  | [] -> ());
  let all =
    match match kinds_in env read with [] -> [ read ] | some -> some with
    | [ one ] when look one = io_error -> io_error
    | some when List.exists (fun one -> look one = io_error) some -> read
    | some -> Type_names.kinds env.world (List.map (fun one -> (pos, one)) (io_error :: some))
  in
  let into ty =
    let own = made "why" in
    let why = { T.e = T.Local own; ty; pos } in
    { T.e = T.Lambda ([ ({ T.p = T.PName own; pty = ty }, ty) ], if look all = look ty then why else into_kinds env pos all why); ty = Fun ([ ty ], all); pos }
  in
  let given = match look result with Con ("Result", [ _; given ]) -> given | _ -> failwith "std.io.printAll" in
  ignore (unify given all);
  expect pos want result;
  { T.e = T.Call ({ T.e = global; ty = Fun (params, result); pos }, arguments @ [ into io_error; into read ]); ty = result; pos }

let apply env want pos f arguments =
  if f.id = "io.printAll" && not env.in_library then print_all env want pos f arguments
  else
  let ((_, _, result) as opened) = open_signature env pos f in
  let early = hint want result in
  apply_opened env want pos f opened early arguments

let library_call env want pos full arguments =
  match library_function env full with
  | Some f -> apply env want pos f arguments
  | None -> not_there pos full

let no_pub world key name =
  match split_package (fst (split_file key)) with
  | package, file when package = fst (split_package world.file) -> Printf.sprintf "%s.%s has no pub in %s.tes, so other files cannot use it" (plain key) name file
  | package, file -> Printf.sprintf "%s.%s has no pub in %s.tes of the package %s, so other files cannot use it" (shown key) name file package

(* What other languages call the function that makes such a value. *)
let makers = [ "from"; "new"; "make"; "of"; "create" ]

(* Array.repeat, or State.parse of a type of one's own. *)
let member env pos typ name =
  let full = of_std typ ^ "." ^ name in
  let below =
    match if env.in_library then None else Option.map look (Type_names.type_named env.world pos typ) with
    | Some (Con (key, _)) -> (
        match Hashtbl.find_opt env.world.below (below_id key name) with
        | Some (_, false) when fst (split_file key) <> env.world.file -> error pos "%s" (no_pub env.world key name)
        | found -> Option.map (fun (f, _) -> Lazy.force f) found)
    | _ -> None
  in
  match if below <> None then below else Words.find env pos typ name with
  | Some f -> f
  | None when (not env.in_library) && Type_names.type_named env.world pos typ <> None ->
      let record = match Option.map look (Type_names.type_named env.world pos typ) with Some (Con (key, _)) when List.mem name makers -> record_words env key typ | _ -> None in
      error pos "there is no %s.%s%s" typ name (Option.fold ~none:"" ~some:(fun words -> ". " ^ words) record)
  | None -> (
      need_full ~library:env.in_library pos typ;
      match library_function env full with
      | Some f -> f
      | None ->
          let library = List.mem typ [ "Array"; "Dict"; "Set"; "Option"; "Result"; "I64"; "F64"; "String"; "Rune"; "Bool" ] in
          if library then not_there pos full;
          match elsewhere env.world "type" typ with
          | [] -> ask_words pos full (Printf.sprintf "there is no %s" (in_std full))
          | others ->
              let message = "there is no " ^ in_std full in
              let whole = message ^ instead (List.map (fun full -> full ^ "." ^ name) others) in
              if List.for_all (String.starts_with ~prefix:"std.") others then ask_words pos full ~instead:message whole else error pos "%s" whole)

(* Ticket.fromJson and (Array Ticket).fromJson. The type is one of the program or of the library. *)
let from_json env pos (typ : typ) name =
  if env.in_library || not (List.mem name [ "fromJson"; "fromJsonStrict" ]) then None
  else
    let named = match typ.t with TName (name, []) -> Type_names.type_named env.world pos name | _ -> None in
    let ty = match named with Some ty -> ty | None -> resolve env.world ~library:false typ in
    if variables ty <> [] then error typ.tpos "%s needs a type without parameters such as %s here" name (List.hd (variables ty));
    later env (fun () -> if is_open ty then error typ.tpos "the type %s is not known here as a whole; write it in brackets, as in (Pair I64).%s(text)" (show ty) name);
    demand env pos "fromJson" ty name;
    Some (T.Global ("Json." ^ name, [ ty ]), [ string ], result ty (Con ("JsonError", [])))

(* (Array Sale).fromCsv, (Array Sale).fromCsvStrict, Sale.fromCsvRows and Sale.fromCsvEach, unless the type has a function of its own with this name. *)
let from_csv env pos (typ : typ) name =
  if env.in_library || not (reads_tables name) then None
  else
    let named = match typ.t with TName (name, []) -> Type_names.type_named env.world pos name | _ -> None in
    let ty = match named with Some ty -> ty | None -> resolve env.world ~library:false typ in
    if (match look ty with Con (key, _) -> Hashtbl.mem env.world.below (below_id key name) | _ -> false) then None
    else (
      if variables ty <> [] then error typ.tpos "%s needs a type without parameters such as %s here" name (List.hd (variables ty));
      let row =
        match (look ty, name) with
        | Con ("Array", [ row ]), ("fromCsvRows" | "fromCsvEach") -> error pos "%s gives one row after the other, so it stands behind the type of a row: %s.%s(lines)" name (show_part ~exact:false row) name
        | _, ("fromCsvRows" | "fromCsvEach") -> ty
        | Con ("Array", [ row ]), _ -> row
        | _ -> error pos "%s gives all rows, so it stands behind the type of a list: (Array %s).%s(text)" name (show_part ~exact:false ty) name
      in
      later env (fun () -> if is_open ty then error typ.tpos "the type %s is not known here as a whole; write it in brackets, as in (Pair I64).%s(lines)" (show ty) name);
      demand env pos "fromCsv" row name;
      let f = Hashtbl.find env.world.library.functions ("csv." ^ name) in
      let vars = instantiate f.tparams in
      ignore (unify (List.assoc "a" vars) row);
      Some (f, (T.Global (f.id, List.map snd vars), List.map (substitute vars) f.ptypes, substitute vars f.result)))

let named_type pos (typ : typ) name =
  match typ.t with TName (typ, []) -> typ | _ -> error pos "only fromJson, fromJsonStrict, fromCsv and fromCsvStrict stand behind a type in brackets, not %s" name

(* type Day ← I64[1..=7] gives Day.from: I64 → Option Day, for a number that was worked out: if 1 ≤ n ≤ 7 then Some(n) else None. That is all it is, so the prover sees what is in it. *)
let from_number env pos (typ : typ) name =
  let has names second = Hashtbl.find_opt names.aliases second in
  match typ.t with
  | TName (second, []) when not (env.in_library || reads_tables name || List.mem name [ "fromJson"; "fromJsonStrict" ]) -> (
      let found = match of_file env.world second with Some (other, own) -> has other.program own | None -> ( match has env.world.program second with None when not (hides env second) -> has env.world.library (of_std second) | found -> found) in
      if found <> None then Not_in_tessera.form "Day.from";
      match found with
      | Some { counted = Some n; target = { t = TSized ({ t = TName ("I64", []); _ }, _, _); _ }; _ } when name = "from" -> error pos "%s.from cannot know what %s is. Write the comparison: if 0 ≤ i < length(xs) then Some(i) else None" second n
      | Some { counted = Some _; _ } -> error pos "there is no %s.%s" second name
      | None -> None
      | Some _ -> (
          match Type_names.direct env.world ~library:false { typ with tpos = pos } with
          | ty, { own = Some sized; inside = [] } when look ty = i64 ->
              if name <> "from" then error pos "there is no %s.%s; %s.from(n) makes an Option %s of a number" second name second second;
              let own = made "number" in
              let number = { T.e = T.Local own; ty = i64; pos } and option = Con ("Option", [ i64 ]) in
              let some = { T.e = T.Case (1, [ number ]); ty = option; pos } and none = { T.e = T.Case (0, []); ty = option; pos } in
              let no_names (n, _) = error pos "nothing says what %s is" n in
              let body = match Rules.test env.world.table ~value:no_names number sized with Some test -> { T.e = T.If (test, some, none); ty = option; pos } | None -> some in
              Some ({ T.p = T.PName own; pty = i64 }, body)
          | _ -> None))
  | _ -> None

(* Score.make(⟨points, most⟩): the record, which goes to Score.make field by field. Only a record written out can stand here, since every other Score keeps its rule already. *)
let is_maker env (f : signature) = match look f.result with Con ("Result", [ ty; _ ]) -> (match look ty with Con (key, _) -> f.id = maker_id key && (Hashtbl.find env.world.table key).makes | _ -> false) | _ -> false

let make_record env want pos typ (f : signature) arguments =
  Not_in_tessera.form "requires below a type";
  match arguments with
  | [ `Open ({ e = Record _ | Named _; _ } as record : expr) ] ->
      let vars = instantiate f.tparams in
      let result = substitute vars f.result in
      let ty = match look result with Con (_, ty :: _) -> ty | _ -> assert false in
      expect pos want result;
      let rec inside (e : T.expr) =
        match e.e with
        | T.Let (pattern, bound, body) -> let body = inside body in { e with e = T.Let (pattern, bound, body); ty = body.ty }
        | T.Product parts | T.Call (_, parts) ->
            let make = { T.e = T.Global (f.id, List.map snd vars); ty = Fun (List.map (fun (part : T.expr) -> part.ty) parts, result); pos } in
            { T.e = T.Call (make, parts); ty = result; pos }
        | _ -> assert false
      in
      inside (expr env ty record)
  | _ ->
      let fields = match look f.result with Con (_, ty :: _) -> (match look ty with Con (key, _) -> (match (Hashtbl.find env.world.table key).shape with Types.Record all -> String.concat ", " (List.map (fun (name, _) -> field_text name) all) | _ -> "") | _ -> "") | _ -> "" in
      error pos "%s.make takes the record written out: %s.make(⟨%s⟩)" typ typ fields

(* As a value: map(texts, Ticket.fromJson) *)
let member_value env want pos typ name =
  match from_number env pos typ name with
  | Some (own, body) ->
      let ty = Fun ([ i64 ], body.ty) in
      expect pos want ty;
      { T.e = T.Lambda ([ (own, i64) ], body); ty; pos }
  | None ->
  match (match from_csv env pos typ name with Some (_, opened) -> Some opened | None -> from_json env pos typ name) with
  | Some (global, params, result) ->
      let ty = Fun (params, result) in
      expect pos want ty;
      { T.e = global; ty; pos }
  | None -> (
      let f = member env pos (named_type pos typ name) name in
      match f.id with
      | _ when is_maker env f ->
          let own = named_type pos typ name in
          error pos "%s.make takes a record written out, so it stands in a lambda, as in x ↦ %s.make(⟨…⟩)" own own
      | "F64.pi" ->
          expect pos want f.result;
          { T.e = T.Call ({ T.e = T.Global (f.id, []); ty = Fun ([], f.result); pos }, []); ty = f.result; pos }
      | _ -> as_value env want pos f)

let member_call env want pos typ name arguments =
  match from_number env pos typ name with
  | Some (own, body) ->
      let title = match typ.t with TName (second, _) -> second ^ ".from" | _ -> "from" in
      let argument = List.hd (fill env pos title [ i64 ] arguments) in
      expect pos want body.ty;
      { T.e = T.Let (own, argument, body); ty = body.ty; pos }
  | None ->
  match from_csv env pos typ name with
  | Some (f, ((_, _, result) as opened)) -> let early = hint want result in apply_opened env want pos f opened early arguments
  | None ->
  match from_json env pos typ name with
  | Some ((_, _, result) as opened) ->
      let early = hint want result in
      apply_opened env want pos (Hashtbl.find env.world.library.functions ("Json." ^ name)) opened early arguments
  | None ->
      let f = member env pos (named_type pos typ name) name in
      if f.id = "F64.pi" then error pos "F64.pi is a number, not a function; write it without ()";
      if is_maker env f then make_record env want pos (named_type pos typ name) f arguments else
      apply env want pos f arguments

(* ---- which function is meant ---- *)

(* Could a value of this type have been one of the wanted type, if that had been known? 3 can be an F64, a record another one
   with the same fields, and an error one of several kinds. *)
let rec near want got =
  match (look want, look got) with
  | Con ("F64", _), Con ("I64", _) | (Var _ | Unknown _), _ | _, Unknown _ -> true
  | Con (a, xs), Con (b, ys) when a = b -> List.for_all2 near xs ys
  | Con (a, _), Con (b, _) -> not (List.mem_assoc a basic || List.mem_assoc b basic)
  | Tuple xs, Tuple ys -> List.length xs = List.length ys && List.for_all2 near xs ys
  | Fun _, Fun _ -> true
  | _ -> false

(* The result of a function without type parameters is the same whatever is wanted. *)
let takes_hint (value : T.expr) = match value.e with T.Call ({ e = T.Global (_, []); _ }, _) -> false | _ -> true

(* Nearly always these know their type by themselves. *)
let knows_itself (e : expr) =
  match e.e with
  | Call _ | Try _ | Name _ | Field _ | Part _ | Index _ | Each _ | Text _ | Format _ | Arithmetic _ | Range _ | Negative _ | Square _ | Product _ | Compare _ | Near _ | In _ -> true
  | _ -> false

let is_calculation (e : expr) = match e.e with Arithmetic _ | Negative _ | Square _ | Product _ -> true | _ -> false

(* The function of the library, or below a type, that a name means although `f`, one's own, has this name too. Only the outer type of the first argument
   decides: `clash` refuses an f that takes what they take. So a type that is not known yet can mean one's own, and if that was wrong, it does not fit. *)
let instead_of env name (f : signature) first =
  let is_own =
    match (look first, List.map look f.ptypes) with
    | Unknown _, _ | _, Var _ :: _ | Tuple _, Tuple _ :: _ | Fun _, Fun _ :: _ -> true
    | Con (key, _), Con (other, _) :: _ -> key = other
    | _ -> false
  in
  if is_own then None else of_library env name first

let choose env name first =
  match own_function env name with
  | Some f -> ( match instead_of env name f first with None -> Some f | other -> other)
  | None -> of_library env name first

(* A function of one's own, whose first parameter has this type, against those of the library: could name(value) mean either? Types of the program are free,
   also where the library's takes any type. A whole number written out can be an F64, so that one goes for both. *)
let clash env pos name first ~instead =
  let has_order env key = own_operation env.world.table key "<" <> None || (match Hashtbl.find_opt env.world.table key with Some d -> d.ordered | None -> false) in
  let of_any = library_function env ("." ^ name) in
  let below key = library_function env (key ^ "." ^ name) in
  let also words = Some (words, Printf.sprintf "and so does %s of the library" name) in
  let has words key = Some (words, Printf.sprintf "and the library has %s.%s" (type_word env.world key) name) in
  let with_article key = let word = type_word env.world key in (if String.contains "AEFIOaeio" word.[0] then "an " else "a ") ^ word in
  let one key =
    let words = with_article key in
    match below key with
    | Some g when is_about key g -> also words
    | Some _ -> has words key
    | None when key = "F64" && below "I64" <> None -> has words "I64"
    | None when of_any <> None && not (of_program env (Con (key, []))) -> also words
    (* max(a: Cents, b: Cents) beside Cents(a) < Cents(b), or iterate(a: Cents, …): the call had a meaning without it. *)
    | None -> (
        match of_any with
        | Some g when List.exists (fun (group, _) -> group = "Ord" || group = "OrdKey") g.where -> if has_order env key then Some (words, Printf.sprintf "and %s has an order, so %s of the library takes it too" (type_word env.world key) name) else None
        (* toJson stands below its type, and impossible takes a text. *)
        | Some { ptypes = first :: _; _ } when (match look first with Var _ -> not (is_json name) | _ -> false) -> also words
        | _ -> None)
  in
  let found =
    if env.in_library then None
    else
      match look first with
      | Con (key, _) -> one key
      | Tuple _ -> if of_any = None then None else also "a tuple"
      | Fun _ -> if of_any = None then None else also "a function"
      | Var _ -> (
          let any = "a value of any type" in
          match List.sort compare (library_types_with env name) with key :: _ -> has any key | [] -> if of_any = None then None else also any)
      | Unknown _ -> None
  in
  match found with
  | Some (takes, too) -> error pos "%s takes %s first, %s, so %s(…) could mean either; %s" name takes too name instead
  | None -> ()

let own_name name = Printf.sprintf "take another name, such as own%s" (String.capitalize_ascii name)

(* What the first argument says about its outer type without being looked at, if one's own function wants this `param`. *)
type shown = Nothing | Type of ty | Look

(* 1 + 2, but not n + 2: it can still become an F64. *)
let rec number (e : expr) =
  match e.e with
  | Int _ -> Some i64
  | Float _ -> Some f64
  | Negative a | Square a -> number a
  | Arithmetic (op, a, b) -> ( match (number a, number b) with Some a, Some b -> Some (if a = f64 || b = f64 || op = Div then f64 else i64) | _ -> None)
  | _ -> None

let is_alone (e : expr) = match e.e with Name _ -> true | _ -> false

let rec shown env param (e : expr) =
  let shown = shown env param in
  match e.e with
  | Record ((New | Defaults), _) when of_program env param -> Nothing
  | Named (name, _, _) -> ( match attempt env (fun () -> Type_names.in_front env.world ~library:env.in_library e.pos name) with Ok ty -> Type ty | Error _ -> Nothing)
  | Lambda _ | Reads _ -> Nothing
  | Call _ when has_gap e -> Nothing
  (* It has every type, so the other lines decide. *)
  | Call ({ e = Name "impossible"; _ }, _) -> Type (fresh ())
  | Name name | Call ({ e = Name name; _ }, _) when is_upper_name name -> (
      match attempt env (fun () -> find_case env e.pos name) with
      (* Some alone is a function. *)
      | Ok { parts = _ :: _; _ } when is_alone e -> Type (Fun ([], unit))
      | Ok case -> Type (Con (case.type_name, []))
      | Error _ -> Nothing)
  | Array _ -> Type (Con ("Array", []))
  | Tuple _ -> Type (Tuple [])
  | If (_, a, b) -> together (shown a) (shown b)
  | Match (_, arms) -> List.fold_left (fun found (arm : arm) -> together found (shown arm.body)) (Type (fresh ())) arms
  | Let (_, body) | Line (_, body) | Holds (_, _, body) | Guard (_, _, body) -> shown body
  (* A whole number written out can become an F64. *)
  | _ -> ( match number e with Some ty -> Type (if look param = f64 then f64 else ty) | None -> Look)

(* All lines have one type, so one that shows it is enough; only a whole number can still become an F64 beside another line. *)
and together a b =
  let shows = function Type ty -> not (is_unknown ty || look ty = i64) | _ -> false in
  match (a, b) with
  | _ when shows a -> a
  | _ when shows b -> b
  (* if c then r else ⟨y: 1⟩: the first line gives the second its type. *)
  | Look, _ -> Look
  | Nothing, _ | _, Nothing -> Nothing
  | _, Look -> Look
  | Type first, _ -> if is_unknown first then b else a

(* How often a hint was tried in here, if the look failed with a mistake at this place: the right sides of operators around the mistake were looked at twice
   each. What stands beside them is not counted, since the way to the mistake is what doubles. If no expression has this place, as if everything in here had
   failed. So the count hangs only on what stands there. `whole`: what has this place can have failed as a whole, after all looks in it. *)
let looks_in ?(whole = false) env (at : pos) (e : expr) =
  (* price × f(…): the right side, see Operators.line_or_items. What does not know its type by itself is looked at three times. *)
  let again b n = min most_hints (if knows_itself b then (2 * n) + 1 else (3 * n) + 2) in
  let has_line op b = (not (is_calculation b)) && has_owner env (operator op) && not (has_owner env (from_right (operator op))) in
  let rec all (e : expr) =
    match e.e with
    | Arithmetic (op, a, b) when has_line op b -> min most_hints (all a + again b (all b))
    | _ -> List.fold_left (fun sum one -> min most_hints (sum + all one)) 0 (inner e)
  in
  (* None: the mistake is not in here. *)
  let rec around (e : expr) =
    let among es = match List.find_map around es with None when e.pos = at -> Some (if whole then all e else 0) | found -> found in
    match e.e with
    | Arithmetic (op, a, b) when has_line op b -> ( match around b with Some n -> Some (again b n) | None -> among [ a ])
    | _ -> among (inner e)
  in
  match around e with Some n -> n | None -> all e

(* The cases without a type in front that stand anywhere in here. *)
let rec bare_cases (e : expr) =
  (match e.e with Name case when is_upper_name case && split_case case = None && not (List.mem_assoc case always_short) -> [ (case, e.pos) ] | _ -> []) @ List.concat_map bare_cases (inner e)

(* While an argument is looked at a second time, the calls in it are not asked again: the first look has done that, and else each level would double the time. *)
let is_asking = ref false

(* A call of a name that one's own function `f` and the library have. The first argument is looked at once: with the type that `f` wants if its outer type
   can be seen before, and else without. *)
let own_or_library env want (e : expr) name f first others =
  let others = List.map (fun a -> `Open a) others in
  let own first = apply env want e.pos f (first :: others) in
  let is_function name = not (is_upper_name name || Names.mem name env.locals || constant env name <> None) in
  (* max(Cents(1), …) with max(a: Money, …) of one's own: a type Cents ← Cents(I64) that is added would turn Money.Cents into its case, and the call into another one.
     So if such a case stands in there, and all of it fits the type that one's own wants as well, nobody can tell. *)
  let one_reading () =
    let two (case, pos) =
      match only_case ~making:false env pos case with
      | None | (exception Mistake _) -> None
      | Some own -> (
          (* Also a type that has no name here: one's own function can come from another file alone. *)
          let has key _ found = if key <> own.type_name && (not (is_kinds key || is_foreign env.world key)) && case_in env.world.table key case <> None then key :: found else found in
          let others = List.sort compare (Hashtbl.fold has env.world.table []) in
          let is_wanted key = match List.map look f.ptypes with Con (wanted, _) :: _ -> key = wanted | _ -> false in
          match if List.exists is_wanted others then List.filter is_wanted others else others with [] -> None | others -> Some (case, pos, own.type_name, others))
    in
    match if !is_asking || f.ptypes = [] then None else List.find_map two (bare_cases first) with
    | None -> ()
    | Some (case, pos, it, others) -> (
        let vars = instantiate f.tparams in
        is_asking := true;
        let found = Fun.protect ~finally:(fun () -> is_asking := false) (fun () -> attempt ~keep:(fun _ -> false) env (fun () -> expr env (substitute vars (List.hd f.ptypes)) first)) in
        match found with
        | Error _ -> ()
        | Ok _ ->
            let mine, library = types_with_case env case in
            let full key =
              let named = List.find_opt (fun (_, one) -> one = key) (mine @ library) in
              let file, own = split_file key in
              Printf.sprintf "%s.%s" (match named with Some (typ, _) -> typ | None when file = "" -> own | None -> Printf.sprintf "self.%s.%s" file own) case
            in
            error pos "%s could be %s, for the %s of your own, or %s; write one of them" case (String.concat " or " (List.map full others)) name (full it))
  in
  let by_type value ty = match instead_of env name f ty with Some g -> one_reading (); apply env want e.pos g (`Done (Lazy.force value) :: others) | None -> own (if Lazy.is_val value then `Done (Lazy.force value) else `Open first) in
  let value = lazy (expr env (fresh ()) first) in
  match (first.e, List.map look f.ptypes) with
  | _, Var _ :: _ -> own (`Open first)
  | Name name, Fun _ :: _ when is_function name -> own (`Open first)
  | _ -> ( match shown env (match f.ptypes with param :: _ -> param | [] -> fresh ()) first with Nothing -> own (`Open first) | Type ty -> by_type value ty | Look -> by_type value (Lazy.force value).ty)

let no_log pos =
  error pos "there is no log, since languages disagree about its base; write ln(x) for the base e, log2(x) or log10(x)"

(* there is no function push. What a program has elsewhere goes first, but append(xs, x) does not mean std.fs.append. *)
let nowhere env pos what name first =
  note_locals env pos;
  let others = elsewhere env.world "value" name and message = Printf.sprintf "there is no %s %s" what name in
  let whole = message ^ instead ~taken:(taken_by_local env.locals) others in
  (* A value that somebody forgot to make can be called rest: only map(xs, str) and null mean something else. *)
  let is_asking = what = "function" || (match look first with Unknown _ -> List.mem name [ "null"; "nil"; "undefined"; "none" ] | _ -> true) in
  if is_asking && List.for_all (String.starts_with ~prefix:"std.") others then ask_words pos ~instead:message ~first:(first_word first) name whole else error pos "%s" whole

let unknown_function env pos name first =
  (match look first with
  | Con (key, _) when Hashtbl.mem env.world.below (below_id key name) && not (is_there env name key) -> error pos "%s" (no_pub env.world key name)
  | _ -> ());
  match types_with env name with
  | [] when types_with_own env name <> [] ->
      let one key = type_name env key ^ "." ^ name in
      error pos "%s does not take a value of its type first, so it needs its full name: %s" name (String.concat " or " (List.map one (types_with_own env name)))
  | [] when List.mem name modules -> error pos "there is no function %s; std.%s is a module, and its name stands only in front of what is in it" name name
  | [] when name = "return" -> error pos "%s" Parser.no_return
  | [] when name = "log" -> no_log pos
  | _ when name = "make" && env.owner <> "" && (match Hashtbl.find_opt env.world.table env.owner with Some d -> d.makes | None -> false) -> error pos "there is no function make; its full name is %s.make" (plain env.owner)
  | [] when Hashtbl.mem Parser.ok_ifs pos -> error pos "there is no function okIf; on a line of its own write %s" (Hashtbl.find Parser.ok_ifs pos)
  | [] -> nowhere env pos "function" name first
  | types when is_unknown first -> error pos "%s is there for %s; the type of its first argument is not known here" name (String.concat ", " (List.map in_std types))
  | types ->
      ask_words pos ~first:(first_word first) ~is_there:true name (Printf.sprintf "there is no %s for %s, only for %s" name (show first) (String.concat ", " (List.map in_std types)))

(* ---- names and calls ---- *)

let need_types pos name =
  if List.mem name !without_types then
    error pos "to call itself, %s has to state its types, as in %s(n: I64) → I64 ← …" name name

let construct env want pos case arguments =
  let vars = instantiate case.type_params in
  let ty = Con (case.type_name, List.map snd vars) in
  expect pos want ty;
  { T.e = T.Case (case.tag, List.map2 (expr env) (List.map (substitute vars) case.parts) arguments); ty; pos }

let value env want e name =
  if name = "_" then error e.pos "_ leaves a gap only if it is a whole argument of a call, as in join(_, \", \"); here write a function, as in x ↦ x × 2";
  match Names.find_opt name env.locals with
  | Some ("", _) -> error e.pos "%s is a field of this type; a default is a fixed value and cannot use the other fields" name
  | Some (own, ty) ->
      expect e.pos want ty;
      { T.e = T.Local own; ty; pos = e.pos }
  | None when is_upper_name name ->
      (* map(sizes, Circle): the result of the function that is wanted. *)
      let result = match look want with Fun (_, result) -> result | _ -> want in
      let case = find_case env ~want:result e.pos name in
      if case.parts = [] then construct env want e.pos case []
      else if (match look want with Con (key, _) -> key = case.type_name | _ -> false) then error e.pos "%s holds something; write it behind that in brackets: %s(…)" name name
      else
        (* map(found, Some). No name of a program has a space. *)
        let params = List.mapi (fun i _ -> T.of_case ^ string_of_int i) case.parts in
        let at p = { p; ppos = e.pos } in
        let arguments = List.map (fun p -> { e = Name p; pos = e.pos }) params in
        let params = List.map (fun p -> { name = at (PName p); ptype = None }) params in
        expr env want { e with e = Lambda (params, { e with e = Call (e, arguments) }) }
  | None -> (
      match constant env name with
      | Some value ->
          expect e.pos want value.T.ty;
          { value with pos = e.pos }
      | None -> (
          need_types e.pos name;
          let first = match look want with Fun (first :: _, _) -> first | _ -> fresh () in
          match choose env name first with
          | Some f -> as_value env want e.pos f
          | None ->
              if name = "return" then error e.pos "%s" Parser.no_return
              else if name = "log" && not (has_owner env name) then no_log e.pos
              else if name = "pi" && not (has_owner env name) then (
                error e.pos "there is no value pi; write F64.pi")
              else if not (has_first env name || has_owner env name) then nowhere env e.pos "value" name first
              else unknown_function env e.pos name first))

(* A constant that is worked out right now: could it hold a function? Then a call of its name means it, and says that it needs its own value.
   Only words ← words("a b") still means the function of the library. *)
let could_hold_function env key =
  match Hashtbl.find env.world.sources key with
  | Some typ, _, _, world -> (match look (Type_names.resolve world ~library:env.in_library typ) with Fun _ -> true | _ -> false)
  | None, value, _, _ -> (match value.e with Lambda _ | Reads _ -> true | Call _ when has_gap value -> true | _ -> List.hd !(env.world.open_constants) <> key)

(* A constant that holds a function is called by its name, as map(xs, name) hands it on. *)
let is_function_constant env name =
  (not (env.in_library || Names.mem name env.locals))
  &&
  match Hashtbl.find_opt env.world.program.constants name with
  | Some key when List.mem key !(env.world.open_constants) -> could_hold_function env key
  | Some _ -> ( match constant env name with Some { ty; _ } -> (match look ty with Fun _ -> true | _ -> false) | None -> false)
  | _ -> false

let call env want e f arguments =
  match f.e with
  | Name name when is_upper_name name ->
      (* 3 → Circle has its value in front, so there the name is all. *)
      let behind () = if e.pos <> f.pos then "" else "(" ^ String.concat ", " (List.map (fun a -> match In_words.in_words a with "" -> "…" | words -> words) arguments) ^ ")" in
      let case = find_case env ~want ~behind f.pos name in
      if List.length case.parts <> List.length arguments then
        error e.pos "%s holds %d values, not %d" name (List.length case.parts) (List.length arguments);
      construct env want e.pos case arguments
  | Field ({ e = Name m; _ }, name) when is_module env m && module_constant env f.pos m name = None ->
      apply env want e.pos (module_function env f.pos m name) (List.map (fun a -> `Open a) arguments)
  | Name name when not (is_function_local env name || is_function_constant env name) -> (
      if not (Names.mem name env.locals) then need_types f.pos name;
      match (arguments, own_function env name) with
      | first :: others, Some f when in_library_too env name -> own_or_library env want e name f first others
      | _, Some f -> apply env want e.pos f (List.map (fun a -> `Open a) arguments)
      | [], None -> (
          match library_function env ("." ^ name) with
          | Some f -> apply env want e.pos f []
          | None -> unknown_function env f.pos name (fresh ()))
      | first :: others, None -> (
          let first = expr env (fresh ()) first in
          match of_library env name first.ty with
          | Some { id = "Array.size"; _ } when others = [] && (match look first.ty with Con (_, [ item ]) -> (match look item with Con ("Array", _) | Unknown _ | Var _ -> false | _ -> true) | _ -> false) ->
              error f.pos "size gives the rows and columns of a grid, and this is %s; write length(…) for the number of items" (show first.ty)
          | Some f -> apply env want e.pos f (`Done first :: List.map (fun a -> `Open a) others)
          | None ->
              (match inside first.ty with Some good when of_library env name good <> None -> need_inside first | _ -> ());
              unknown_function env f.pos name first.ty))
  | Member (typ, name) -> member_call env want e.pos typ name (List.map (fun a -> `Open a) arguments)
  | _ -> (
      let f = expr env (fresh ()) f in
      match look f.ty with
      | Fun (params, result) ->
          let arguments = fill env e.pos "this function" params (List.map (fun a -> `Open a) arguments) in
          expect e.pos want result;
          { T.e = T.Call (f, arguments); ty = result; pos = e.pos }
      | _ ->
          need_inside f;
          error e.pos "%s is no function" (show f.ty))
