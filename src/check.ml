(* Finds the names, works out the types and refuses what does not fit.

   One function does the work, `expr env want e`: `want` is the type that is wanted at this place, or an unknown one. Going
   from left to right, the type of the first argument is known when the name of a function is looked up. *)

open Types
open Syntax
module T = Typed

type signature = {
  id : string;
  tparams : string list;
  ptypes : ty list;
  result : ty;
  where : (string * string) list; (* group, parameter *)
}

type case = { type_name : string; type_params : string list; tag : int; parts : ty list }

(* Names of the library, or of one file of the program with those that it imports from other files. *)
type names = {
  functions : (string, signature) Hashtbl.t;
  cases : (string, case) Hashtbl.t;
  constants : (string, string) Hashtbl.t; (* as it is written, and its name among those of all files *)
  types : (string, string) Hashtbl.t; (* as it is written, and as it stands in the table *)
  aliases : (string, string list * typ * world) Hashtbl.t; (* and the file where it stands *)
  hidden : (string, unit) Hashtbl.t; (* "type Row": without pub. Programs do not see it in the library, nor other files in a file *)
}

(* What one file sees. All files of a program share the tables up to `closed`. *)
and world = {
  table : Types.table;
  library : names;
  sources : (string, typ option * expr * pos * world) Hashtbl.t; (* constants, checked when somebody asks *)
  done_constants : (string, T.expr) Hashtbl.t;
  open_constants : string list ref;
  closed : (string, unit) Hashtbl.t; (* types of the program without pub, as they stand in the table *)
  file : string; (* report for report.tes, "" for the file that the compiler was given and for the library *)
  program : names;
  files : (string, world) Hashtbl.t; (* those that this file uses as a module *)
  used : (string, unit) Hashtbl.t; (* modules of the library: fs *)
  imports : (string, string) Hashtbl.t; (* "type Exit" is cli.Exit, "function readText" is fs.readText; also "case ..." *)
  helpers : bool; (* for tests of the library itself: nothing is hidden *)
}

type env = {
  world : world;
  in_library : bool;
  locals : (string * (string * ty)) list;
  given : (string * string) list;
  returns : ty option; (* of the function or lambda around it, for ? *)
  later : (unit -> unit) list ref; (* what can only be checked when all types of the definition are known *)
}

let later env check = env.later := check :: !(env.later)

(* As in Types, also for what was put aside. *)
let attempt ?keep ?steps env work =
  Types.attempt ?keep ?steps (fun () ->
      let put_aside cell = on_undo (swap_with (fun () -> !cell) (fun old -> cell := old) !cell) in
      put_aside env.later;
      put_aside env.world.open_constants;
      work ())

let finish env =
  let checks = List.rev !(env.later) in
  env.later := [];
  List.iter (fun check -> check ()) checks

let local_count = ref 0

(* How often a first argument was looked at with a hint, in this definition. Such looks inside each other can double at each step.
   Not a Mistake, since no attempt may catch it: the library's function would be taken in place of one's own. *)
let hints = ref 0

exception Too_many_hints of pos

let rename name =
  incr local_count;
  Printf.sprintf "%s.%d" name !local_count

(* ---- types as they are written ---- *)

let basic = [ ("I64", 0); ("F64", 0); ("Bool", 0); ("Rune", 0); ("String", 0); ("Unit", 0); ("Array", 1) ]

let is_hidden world ~library what name = (not library) && (not world.helpers) && Hashtbl.mem world.library.hidden (what ^ " " ^ name)

(* ---- names of other files ---- *)

(* The name of a definition of this file among those of all files. *)
let own_id world name = if world.file = "" then name else world.file ^ "/" ^ name

let in_file world = if world.file = "" then "" else Printf.sprintf " in %s.tes" world.file

(* `what`: type, case or value. *)
let has names what name =
  match what with
  | "type" -> Hashtbl.mem names.types name || Hashtbl.mem names.aliases name
  | "case" -> Hashtbl.mem names.cases name
  | _ -> Hashtbl.mem names.functions name || Hashtbl.mem names.constants name

let is_pub names what name = has names what name && not (Hashtbl.mem names.hidden (what ^ " " ^ name))

let need_pub other pos what name =
  if not (has other.program what name) then error pos "there is no %s %s in %s.tes" what name other.file
  else if not (is_pub other.program what name) then error pos "%s has no pub in %s.tes, so other files cannot use it" name other.file

(* The file and the name in it, for report.Row after `use self.report`. *)
let of_file world name = match split_name name with m, own -> Option.map (fun other -> (other, own)) (Hashtbl.find_opt world.files m)

(* A name that is not here, but in a file whose module is. *)
let elsewhere world what name =
  List.sort compare (Hashtbl.fold (fun m other found -> if is_pub other.program what name then (m ^ "." ^ name) :: found else found) world.files [])

let instead = function [] -> "" | all -> "; write " ^ String.concat " or " all

(* The way this file writes a type, or a case of it. *)
let written world what key name =
  match split_file key with
  | "", _ -> name
  | file, _ ->
      let here = match what with "type" -> Hashtbl.find_opt world.program.types name | _ -> Option.map (fun case -> case.type_name) (Hashtbl.find_opt world.program.cases name) in
      if here = Some key then name else file ^ "." ^ name

(* Of a name with a module in front: may it stand here? *)
let need_use world ~library pos name =
  match split_name name with
  | "", _ -> ()
  | m, _ when library || Hashtbl.mem world.used m -> ()
  | m, _ when List.mem m modules -> error pos "write 'use std.%s' at the top to use %s" m name
  | m, _ -> error pos "there is no module %s; if it is a file of your own, write 'use self.%s' at the top" m m

let imported world ~library what name = if library then None else Hashtbl.find_opt world.imports (what ^ " " ^ name)

let rec resolve world ~library (typ : typ) =
  let resolve_at = resolve and resolve = resolve world ~library in
  match typ.t with
  | TTuple [] -> unit
  | TTuple parts -> Tuple (List.map resolve parts)
  | TKinds _ -> error typ.tpos "several kinds stand only in the errors of a Result, as in Result I64 (A | B)"
  | TFun (params, result) -> Fun (List.map resolve params, resolve result)
  | TName (name, []) when not (is_upper_name name) -> Var name
  | TName (name, parts) -> (
      let place, name =
        match of_file world name with
        | Some (other, name) ->
            need_pub other typ.tpos "type" name;
            (other, name)
        | None ->
            need_use world ~library typ.tpos name;
            (world, Option.value (imported world ~library "type" name) ~default:name)
      in
      let own = if library then world.library else place.program in
      let errors = name = "Result" && not (Hashtbl.mem own.types name && not library) && not (Hashtbl.mem own.aliases name) in
      let part i (p : typ) = match p.t with TKinds all when errors && i = 1 -> kinds world (List.map (fun p -> (p.tpos, resolve p)) all) | _ -> resolve p in
      let parts = List.mapi part parts in
      let check params =
        if List.length params <> List.length parts then
          error typ.tpos "%s takes %d types, not %d" name (List.length params) (List.length parts)
      in
      match Hashtbl.find_opt own.aliases name with
      | Some (params, target, place) ->
          check params;
          substitute (List.combine params parts) (resolve_at place ~library target)
      | None -> (
          let key =
            match Hashtbl.find_opt own.types name with
            | Some key -> Some key
            | None when is_hidden world ~library "type" name -> None
            | None -> if List.mem_assoc name basic || Hashtbl.mem world.library.types name then Some name else None
          in
          match key with
          | Some key ->
              check (Hashtbl.find world.table key).params;
              Con (key, parts)
          | None -> error typ.tpos "there is no type %s%s" name (instead (elsewhere world "type" name))))

(* The type for several kinds of errors. The order in which they are written does not matter. *)
and kinds world all =
  let head (pos, ty) =
    match look ty with
    | Con (name, _) -> name
    | Var _ -> error pos "a type parameter among several kinds of errors is not built yet"
    | _ -> error pos "each kind of error is a type with a name"
  in
  let rec twice = function
    | one :: rest -> (
        match List.find_opt (fun other -> head other = head one) rest with
        | Some (pos, ty) -> error pos "%s stands twice" (show ty)
        | None -> twice rest)
    | [] -> ()
  in
  twice all;
  let exact (_, ty) = show ~exact:true ty in
  (match List.find_opt (fun (_, ty) -> variables ty <> []) all with
  | Some (pos, _) -> error pos "a type parameter among several kinds of errors is not built yet"
  | None -> ());
  let cases = List.sort compare (List.map (fun one -> (exact one, [ snd one ])) all) in
  let name = "(" ^ String.concat " | " (List.map fst cases) ^ ")" in
  Hashtbl.replace world.table name { params = []; shape = Types.Cases cases };
  Con (name, [])

and variables ty =
  match look ty with
  | Var name -> [ name ]
  | Con (_, parts) | Tuple parts -> List.concat_map variables parts
  | Fun (params, result) -> List.concat_map variables params @ variables result
  | Unknown _ -> []

(* A type without pub in this one. *)
let rec closed_in world ty =
  match look ty with
  | Con (name, _) when Hashtbl.mem world.closed name -> Some (plain name)
  | Con (name, parts) -> (
      match if is_kinds name then shape world.table name [] else Basic with
      | Cases cases -> List.find_map (closed_in world) (List.concat_map snd cases)
      | _ -> List.find_map (closed_in world) parts)
  | Tuple parts -> List.find_map (closed_in world) parts
  | Fun (params, result) -> List.find_map (closed_in world) (params @ [ result ])
  | Var _ | Unknown _ -> None

(* Others get hold of what is pub, so they have to be able to know its type. *)
let must_be_open pos name = function
  | Some hidden -> error pos "%s is pub, but the type %s in it is not; write pub in front of that, too" name hidden
  | None -> ()

let need_open world pos name ty = must_be_open pos name (closed_in world ty)

(* The same for what a second name stands for. It is not resolved, since it could stand for itself. *)
let rec closed_behind world seen (typ : typ) =
  let all = List.find_map (closed_behind world seen) in
  match typ.t with
  | TTuple parts | TKinds parts -> all parts
  | TFun (params, result) -> all (params @ [ result ])
  | TName (name, parts) -> (
      let place, own = Option.value (of_file world name) ~default:(world, name) in
      match (Hashtbl.find_opt place.program.aliases own, Hashtbl.find_opt place.program.types own) with
      | Some (_, target, home), _ when not (List.mem (home.file, own) seen) -> (
          match closed_behind home ((home.file, own) :: seen) target with Some hidden -> Some hidden | None -> all parts)
      | None, Some key when Hashtbl.mem world.closed key -> Some (plain key)
      | _ -> all parts)

let distinct names = List.fold_left (fun seen name -> if List.mem name seen then seen else seen @ [ name ]) [] names

(* ---- small things ---- *)

(* What the function or lambda returns that is being checked: a message offers ? only where it helps. *)
let returns_now : ty option ref = ref None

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
    | _ -> " or match"
  in
  "take the value out with getOr(…, other)" ^ last

let is_unknown ty = match look ty with Unknown _ -> true | _ -> false

let mismatch pos want got =
  let exact ty = with_file (show ~exact:true ty) in
  if show want = show got && exact want <> exact got then
    error pos "expected %s, got %s; types of two files, with the same name" (exact want) (exact got);
  let hint =
    match (look want, look got) with
    | _ when show want = show got -> "; one of them is the type of this name in the library, the other one that of this program"
    | Con ("F64", _), Con ("I64", _) -> "; write F64.from(...)"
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

let demand env pos group ty why =
  later env (fun () ->
      if not (belongs env.world.table env.given group ty) then
        match look ty with
        | Var name -> error pos "%s needs 'where %s %s' in the signature" why group name
        | _ -> error pos "%s does not work for %s" why (show ty))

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

let rec find_case env pos name =
  match of_file env.world name with
  | Some (other, name) ->
      need_pub other pos "case" name;
      Hashtbl.find other.program.cases name
  | None -> own_case env pos name

and own_case env pos name =
  need_use env.world ~library:env.in_library pos name;
  let name = Option.value (imported env.world ~library:env.in_library "case" name) ~default:name in
  let hidden = is_hidden env.world ~library:env.in_library "case" name in
  match
    ( (if env.in_library then None else Hashtbl.find_opt env.world.program.cases name),
      if hidden then None else Hashtbl.find_opt env.world.library.cases name )
  with
  | Some case, _ | None, Some case -> case
  | None, None ->
      let ends full _ found = if split_name full |> fun (m, own) -> m <> "" && own = name && not (Hashtbl.mem env.world.library.hidden ("case " ^ full)) then full :: found else found in
      let others = List.sort compare (Hashtbl.fold ends env.world.library.cases []) in
      error pos "there is no case %s%s" name (instead (others @ elsewhere env.world "case" name))

let library_function env id =
  if is_hidden env.world ~library:env.in_library "function" id then None else Hashtbl.find_opt env.world.library.functions id

(* What this side may know of a type: programs do not see the fields of a record of the library. *)
let seen_shape env name parts =
  match shape env.world.table name parts with
  | Types.Record _ when (not env.in_library) && (not env.world.helpers) && Hashtbl.mem env.world.library.types name -> Basic
  | shape -> shape

let grows env name =
  (not env.in_library) && Hashtbl.mem env.world.library.types name && not (List.mem name [ "Option"; "Result" ])

let cover env = Cover.check ~grows:(grows env) ~name:(written env.world) env.world.table

(* sort for Array.sort, but fs.readText for that of a module, and report.total for that of another file *)
let short ~file id =
  match split_file id with
  | "", _ when Lexer.is_lower id.[0] -> id
  | "", _ -> ( match String.rindex_opt id '.' with Some i -> String.sub id (i + 1) (String.length id - i - 1) | None -> id)
  | own, name -> if own = file then name else own ^ "." ^ name

let in_function returns work =
  let outer = !returns_now in
  returns_now := returns;
  Fun.protect ~finally:(fun () -> returns_now := outer) work

let instantiate names = List.map (fun name -> (name, fresh ())) names

(* The place where a name was written matters for texts such as "did you mean". *)
let types_with env name =
  Hashtbl.fold
    (fun full _ found ->
      if library_function env full = None then found else
      match String.index_opt full '.' with
      | Some i when i > 0 && Lexer.is_upper full.[0] && String.sub full (i + 1) (String.length full - i - 1) = name -> String.sub full 0 i :: found
      | _ -> found)
    env.world.library.functions []
  |> List.sort compare

let is_literal (e : expr) = match e.e with Int _ | Float _ | Negative { e = Int _ | Float _; _ } -> true | _ -> false

(* Values that say little about their own type, so that the others go first. *)
let waits (e : expr) want =
  match (e.e, look want) with
  | Record (None, _), want -> is_unknown want
  | Lambda _, Fun (params, _) -> List.exists is_unknown params
  | Lambda _, _ -> true
  | Name name, Fun (first :: _, _) -> is_unknown first && not (is_upper_name name)
  | _ -> false

(* ---- patterns ---- *)

(* Gives the names that the pattern binds, too. `free`: a name that may come again, that of the matched value. *)
let rec pattern env ?(sure = false) ?free ty (p : pattern) : T.pattern * (string * (string * ty)) list =
  let make p' = { T.p = p'; pty = ty } in
  (* A pattern for one of several kinds of errors. *)
  let inside fits =
    match List.find_index fits (kinds_in env ty) with
    | Some tag ->
        let inner, names = pattern env ~sure ?free (List.nth (kinds_in env ty) tag) p in
        Some (make (T.PCase (tag, [ inner ])), names)
    | None -> None
  in
  let all types patterns =
    let found = List.map2 (fun ty p -> pattern env ~sure ?free ty p) types patterns in
    let names = List.concat_map snd found in
    let rec twice = function
      | (name, _) :: rest -> if List.mem_assoc name rest then error p.ppos "the name %s stands twice in this pattern" name else twice rest
      | [] -> ()
    in
    twice names;
    (List.map fst found, names)
  in
  let one_kind =
    if kinds_in env ty = [] then None
    else
      match p.p with
      | PCase (name, _) ->
          let case = find_case env p.ppos name in
          inside (fun kind -> match look kind with Con (name, _) -> name = case.type_name | _ -> false)
      | PText _ -> inside (fun kind -> look kind = string)
      | PInt _ | PRange _ -> inside (fun kind -> look kind = i64)
      | PRune _ -> inside (fun kind -> look kind = rune)
      | PBool _ -> inside (fun kind -> look kind = bool)
      | _ -> None
  in
  match p.p with
  | _ when one_kind <> None -> Option.get one_kind
  | PAny -> (make T.PAny, [])
  | PName name ->
      let taken what =
        if sure then error p.ppos "%s %s; take another name" name what
        else error p.ppos "%s %s. A name in a pattern is a new one; to compare, write 'if ... = %s' behind it" name what name
      in
      if free <> Some name then (
        if List.mem_assoc name env.locals then
          taken "already has a value here";
        if (not env.in_library) && Hashtbl.mem env.world.program.constants name then
          taken "is a constant");
      let own = rename name in
      (make (T.PName own), [ (name, (own, ty)) ])
  | PInt n ->
      expect p.ppos ty i64;
      (make (T.PInt n), [])
  | PRune r ->
      expect p.ppos ty rune;
      (make (T.PInt (Int64.of_int r)), [])
  | PRange (low, high) ->
      expect p.ppos ty i64;
      let low = Option.value low ~default:Int64.min_int and high = Option.value high ~default:Int64.max_int in
      if low > high then error p.ppos "this range is empty";
      (make (T.PRange (low, high)), [])
  | PText t ->
      expect p.ppos ty string;
      (make (T.PText t), [])
  | PBool b ->
      expect p.ppos ty bool;
      (make (T.PCase (Bool.to_int b, [])), [])
  | PCase (name, parts) ->
      let case = find_case env p.ppos name in
      let vars = instantiate case.type_params in
      expect p.ppos ty (Con (case.type_name, List.map snd vars));
      if List.length parts <> List.length case.parts then
        error p.ppos "%s holds %d values, not %d" name (List.length case.parts) (List.length parts);
      let parts, names = all (List.map (substitute vars) case.parts) parts in
      (make (T.PCase (case.tag, parts)), names)
  | PTuple parts ->
      let types = List.map (fun _ -> fresh ()) parts in
      expect p.ppos ty (Tuple types);
      let parts, names = all types parts in
      (make (T.PProduct parts), names)
  | PRecord fields -> (
      match look ty with
      | Con (name, parts) -> (
          match seen_shape env name parts with
          | Record wanted ->
              List.iter
                (fun (field, _) -> if not (List.mem_assoc field wanted) then error p.ppos "%s has no field %s" (plain name) field)
                fields;
              let inner =
                List.map
                  (fun (field, _) ->
                    match List.assoc_opt field fields with
                    | Some p -> p
                    | None -> error p.ppos "name the field %s too, or write %s: _" field field)
                  wanted
              in
              let parts, names = all (List.map snd wanted) inner in
              (make (T.PProduct parts), names)
          | _ -> error p.ppos "%s is no record" (show ty))
      | _ -> error p.ppos "the type of this record is not known here")
  | PArray (before, rest, after) ->
      let item = fresh () in
      expect p.ppos ty (array item);
      let types = List.map (fun _ -> item) in
      let rest = Option.to_list rest in
      let parts, names = all (types before @ List.map (fun _ -> ty) rest @ types after) (before @ rest @ after) in
      let n = List.length before and r = List.length rest in
      let between a b = List.filteri (fun i _ -> i >= a && i < b) parts in
      let rest = match between n (n + r) with [ one ] -> Some one | _ -> None in
      (make (T.PArray (between 0 n, rest, between (n + r) (List.length parts))), names)
  | POr parts ->
      let parts = List.map (fun part -> pattern env ~sure ?free ty part) parts in
      if List.exists (fun (_, names) -> names <> []) parts then error p.ppos "alternatives with | cannot bind names, write _";
      (make (T.POr (List.map fst parts)), [])

let bind env names = { env with locals = names @ env.locals }

(* A pattern that has to fit always: of a parameter or a binding. *)
let sure env ty (p : pattern) =
  let checked, names = pattern env ~sure:true ty p in
  (match checked.p with
  | T.PAny | T.PName _ -> ()
  | _ -> later env (fun () -> cover env p.ppos ty [ checked ]));
  (checked, names)

(* ---- expressions ---- *)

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

(* Ok(...) or Err(...) of the library: what stands in it is looked at by itself. *)
and is_outcome env (e : expr) =
  match e.e with
  | Call ({ e = Name (("Ok" | "Err") as name); pos }, _) -> (find_case env pos name).type_name = "Result"
  | _ -> false

(* This error as one of several kinds. *)
and into_kinds env pos want (value : T.expr) =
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
        { T.pattern; guard = None; body = case tag { T.e = T.Local own; ty = kind; pos } }
      in
      { T.e = T.Match (value, List.mapi arm some); ty = want; pos }

(* The same for the error of a Result; and whether anything had to be done. `hand_on`: what becomes of both cases. *)
and result_into_kinds ?hand_on env pos good bad (value : T.expr) =
  let from = match look value.ty with Con ("Result", [ _; from ]) -> from | _ -> mismatch pos (result good bad) value.ty in
  if is_unknown from || look from = look bad then (
    expect pos (result good bad) value.ty;
    (value, false))
  else
    let () = expect pos (result good from) value.ty in
    let own = rename "value" and error = rename "error" in
    let local name ty = { T.e = T.Local name; ty; pos } in
    let arm tag name ty body = { T.pattern = { T.p = T.PCase (tag, [ { T.p = T.PName name; pty = ty } ]); pty = value.ty }; guard = None; body } in
    let all = result good bad in
    let failed = { T.e = T.Case (1, [ into_kinds env pos bad (local error from) ]); ty = all; pos } in
    let ok = match hand_on with Some _ -> local own good | None -> { T.e = T.Case (0, [ local own good ]); ty = all; pos } in
    let failed = match hand_on with Some _ -> { T.e = T.Try failed; ty = good; pos } | None -> failed in
    ({ T.e = T.Match (value, [ arm 0 own good ok; arm 1 error from failed ]); ty = (if hand_on = None then all else good); pos }, true)

and plain_expr env want (e : expr) : T.expr =
  let make ty d = { T.e = d; ty; pos = e.pos } in
  let is ty d =
    expect e.pos want ty;
    make ty d
  in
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
  | Member (typ, name) -> (
      let full = typ ^ "." ^ name in
      match library_function env full with
      | Some f -> as_value env want e.pos f
      | None -> error e.pos "there is no %s" full)
  | Call (f, arguments) -> call env want e f arguments
  | Field ({ e = Name m; _ }, name) when is_module env m -> (
      match module_constant env e.pos m name with
      | Some (value : T.expr) ->
          expect e.pos want value.ty;
          { value with pos = e.pos }
      | None -> as_value env want e.pos (module_function env e.pos m name))
  | Field ({ e = Name m; pos }, _) when is_nothing env m ->
      error pos "there is no value %s; if it is a file of your own, write 'use self.%s' at the top" m m
  | Field (value, name) -> (
      let hides =
        match value.e with
        | Name m when Hashtbl.mem env.world.files m || Hashtbl.mem env.world.used m -> Printf.sprintf ". The value %s hides the module %s here; give it another name" m m
        | _ -> ""
      in
      let value = expr env (fresh ()) value in
      match look value.ty with
      | Con (type_name, parts) -> (
          match seen_shape env type_name parts with
          | Record fields -> (
              match List.find_index (fun (field, _) -> field = name) fields with
              | Some i -> is (snd (List.nth fields i)) (T.Part (value, i))
              | None ->
                  error e.pos "%s has no field %s, only %s%s" (plain type_name) name (String.concat ", " (List.map fst fields)) hides)
          | _ ->
              (match Option.map look (inside value.ty) with
              | Some (Con (record, parts) as good) when (match seen_shape env record parts with Record _ -> true | _ -> false) -> mismatch value.pos good value.ty
              | _ -> ());
              error e.pos "%s has no fields; a function is called as %s(value)%s" (show value.ty) name hides)
      | Unknown _ -> error e.pos "the type of the value in front of .%s is not known here; give it one%s" name hides
      | _ -> error e.pos "%s has no field %s%s" (show value.ty) name hides)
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
      let body = in_function (Some result) (fun () -> expr { (bind env names) with returns = Some result } result body) in
      make (Fun (types, result)) (T.Lambda (List.map (fun ((p, _), ty) -> (p, ty)) params, body))
  | If (test, yes, no) ->
      let test = expr env bool test in
      let open_ = is_unknown want in
      let yes = expr env want yes in
      let no = after env (if open_ then Some yes else None) want no in
      make want (T.If (test, yes, no))
  | Match (value, arms) ->
      let free = match value.e with Name name -> Some name | _ -> None in
      let value = expr env (fresh ()) value in
      let arm (a : arm) =
        let pattern, names = pattern env ?free value.ty a.pattern in
        let env = bind env names in
        { T.pattern; guard = Option.map (expr env bool) a.guard; body = expr env want a.body }
      in
      let arms = List.map arm arms in
      later env (fun () ->
          cover env e.pos value.ty
            (List.filter_map (fun (a : T.arm) -> if a.guard = None then Some a.pattern else None) arms));
      make want (T.Match (value, arms))
  | Let (b, body) ->
      let target, value, names = binding env b in
      let body = expr (bind env names) want body in
      make want (T.Let (target, value, body))
  | Line (line, body) ->
      let line = expr env (fresh ()) line in
      (match look line.ty with
      | Con ("Result", _) -> error line.pos "nobody uses this value; write ? behind it to hand on its error"
      | _ -> if not (unify line.ty unit) then error line.pos "nobody uses this value; only the last line of a block gives one");
      let body = expr env want body in
      make want (T.Let ({ T.p = T.PAny; pty = unit }, line, body))
  | Arithmetic (op, a, b) ->
      let (a : T.expr), (b : T.expr) = operands env (if op = Div then fresh () else want) a b in
      need_inside a;
      demand env e.pos "Num" a.ty
        (match look a.ty with Con ("String", _) -> "+ adds numbers; to join texts write f\"{a}{b}\". It" | _ -> "arithmetic");
      if op = Div then (
        (* Whole numbers are turned into F64 here, so it has to be known now what they are. *)
        let known = match look a.ty with Con (("I64" | "F64"), _) -> true | _ -> false in
        later env (fun () ->
            match look a.ty with
            | Var _ -> error e.pos "÷ for any type of number is not built yet"
            | Con ("I64", _) when not known -> error e.pos "the type of these numbers is not known here; give one of them a type"
            | _ -> ());
        let float (x : T.expr) = if look x.ty = i64 then { x with T.e = T.ToFloat x; ty = f64 } else x in
        is f64 (T.Arithmetic (Div, float a, float b)))
      else (
        if op = FloorDiv then expect e.pos i64 a.ty;
        is a.ty (T.Arithmetic (op, a, b)))
  | Negative value ->
      let value = expr env want value in
      need_inside value;
      demand env e.pos "Num" value.ty "-";
      make value.ty (T.Negative value)
  | Compare (first, rest) -> compare_chain env want e first rest
  | In (item, all) -> (
      let all = expr env (fresh ()) all in
      match look all.ty with
      | Con (name, _) when library_function env (name ^ ".contains") <> None ->
          (* The item comes first in the program, so it is worked out first. *)
          let ty = fresh () in
          let own = rename "item" in
          let local = { T.e = T.Local own; ty; pos = item.pos } in
          let found = library_call env want e.pos (name ^ ".contains") [ `Done all; `Done local ] in
          let item = expr env ty item in
          make bool (T.Let ({ T.p = T.PName own; pty = ty }, item, found))
      | _ ->
          need_inside all;
          error e.pos "∈ asks an Array, a Dict or a text, not %s" (show all.ty))
  | And (a, b) ->
      let a = expr env bool a in
      let b = expr env bool b in
      is bool (T.If (a, b, { b with T.e = T.Bool false }))
  | Or (a, b) ->
      let a = expr env bool a in
      let b = expr env bool b in
      is bool (T.If (a, { b with T.e = T.Bool true }, b))
  | Not a -> is bool (T.If (expr env bool a, make bool (T.Bool false), make bool (T.Bool true)))
  | Try _ when (match env.returns with Some returns -> (match look returns with Con ("Option", _) -> true | _ -> false) | None -> false) ->
      error e.pos "? in a function that returns an Option is not built yet; write match"
  | Try value -> (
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
            | _ -> error e.pos "? hands on an error of type %s, but this function returns %s" (show bad) (show returns));
          make want (T.Try value))
  | Primitive -> error e.pos "a lone ? is the whole body of a function"

and resolve_in env typ = resolve env.world ~library:env.in_library typ

and binding env (b : binding) =
  let ty = match b.annotation with Some typ -> resolve_in env typ | None -> fresh () in
  let value = expr env ty b.value in
  (match b.target.p with PTuple _ | PRecord _ | PArray _ -> need_inside value | _ -> ());
  let target, names = sure env ty b.target in
  (target, value, names)

(* A value whose type an earlier one says. If only the earlier one is an Option or a Result, that is the mistake. *)
and after env (earlier : T.expr option) want (e : expr) =
  match earlier with
  | Some earlier when inside earlier.ty <> None -> (
      match attempt env (fun () -> expr env want e) with
      | Ok value -> value
      | Error (pos, message) ->
          (match attempt env (fun () -> expr env (fresh ()) e) with Ok value when inside value.ty = None -> need_inside earlier | _ -> ());
          error pos "%s" message)
  | _ -> expr env want e

(* Two values of one type. A number written out takes the type of the other side. *)
and operands env want a b =
  let is_length (x : expr) = match x.e with Call ({ e = Name "length"; _ }, _) -> true | _ -> false in
  if is_literal a && is_literal b then
    let is_var = match look want with Var _ -> true | _ -> false in
    let ty = if is_var then want else if look want = f64 || List.exists (fun (x : expr) -> match x.e with Float _ -> true | _ -> false) [ a; b ] then f64 else i64 in
    let a = expr env ty a in
    (a, expr env ty b)
  else if is_literal a || waits a (fresh ()) then
    let b = expr env (fresh ()) b in
    (after env (Some b) b.ty a, b)
  else
    let left = expr env (fresh ()) a in
    if is_literal b || waits b (fresh ()) || has_kinds env left.ty then (left, after env (Some left) left.ty b)
    else
      let right = expr env (fresh ()) b in
      let float (x : T.expr) = { x with T.e = T.ToFloat x; ty = f64 } in
      match (look left.ty, look right.ty) with
      | Con ("F64", _), Con ("I64", _) when is_length b -> (left, float right)
      | Con ("I64", _), Con ("F64", _) when is_length a -> (float left, right)
      | Con ("F64", _), Con ("I64", _) | Con ("I64", _), Con ("F64", _) ->
          error b.pos "%s and %s do not mix; write F64.from(...) around the I64" (show left.ty) (show right.ty)
      | _, Con ("Result", [ good; bad ]) when kinds_in env bad <> [] -> (fst (result_into_kinds env a.pos good bad left), right)
      | _ when kinds_in env right.ty <> [] -> (into_kinds env a.pos right.ty left, right)
      | _ ->
          if inside right.ty = None && not (is_unknown right.ty) then need_inside left;
          expect b.pos left.ty right.ty;
          (left, right)

and compare_chain env want e first rest =
  expect e.pos want bool;
  let make d = { T.e = d; ty = bool; pos = e.pos } in
  let one op (a : T.expr) b =
    let sign = List.assoc op [ (Eq, "="); (Ne, "≠"); (Lt, "<"); (Le, "≤"); (Gt, ">"); (Ge, "≥") ] in
    if op <> Eq && op <> Ne then need_inside a;
    demand env e.pos (if op = Eq || op = Ne then "Eq" else "Ord") a.ty sign;
    make (T.Compare (op, a, b))
  in
  match rest with
  | [ (op, second) ] ->
      let a, b = operands env (fresh ()) first second in
      one op a b
  | [ (op1, second); (op2, third) ] ->
      (* The one in the middle is worked out once. *)
      let middle = expr env (fresh ()) second in
      let a = after env (Some middle) middle.ty first in
      let c = after env (Some middle) middle.ty third in
      let own = rename "middle" in
      let local = { middle with T.e = T.Local own } in
      let test = make (T.If (one op1 a local, one op2 local c, make (T.Bool false))) in
      make (T.Let ({ T.p = T.PName own; pty = middle.ty }, middle, test))
  | _ -> error e.pos "compare two or three values, such as 1 ≤ n ≤ 9"

(* The text of a value, as in f"{value}". Every type has one; only a Secret will be refused here. *)
and text env value =
  let value = expr env (fresh ()) value in
  { T.e = T.Show value; ty = string; pos = value.pos }

(* ---- names and calls ---- *)

(* The function of this file, or that `use self.report (total)` brought here. *)
and own_function env name = if env.in_library then None else Hashtbl.find_opt env.world.program.functions name

and in_library_too env name = library_function env ("." ^ name) <> None || types_with env name <> []

and of_library env name first =
  let of_type = match look first with Con (head, _) -> library_function env (head ^ "." ^ name) | _ -> None in
  if of_type = None then library_function env ("." ^ name) else of_type

(* Could a value of this type have been one of the wanted type, if that had been known? 3 can be an F64, a record another one
   with the same fields, and an error one of several kinds. *)
and near want got =
  match (look want, look got) with
  | Con ("F64", _), Con ("I64", _) | (Var _ | Unknown _), _ | _, Unknown _ -> true
  | Con (a, xs), Con (b, ys) when a = b -> List.for_all2 near xs ys
  | Con (a, _), Con (b, _) -> not (List.mem_assoc a basic || List.mem_assoc b basic)
  | Tuple xs, Tuple ys -> List.length xs = List.length ys && List.for_all2 near xs ys
  | Fun _, Fun _ -> true
  | _ -> false

(* The result of a function without type parameters is the same whatever is wanted. *)
and takes_hint (value : T.expr) = match value.e with T.Call ({ e = T.Global (_, []); _ }, _) -> false | _ -> true

(* Which function does a name mean, if its first argument has this type? One's own if it takes such an argument. *)
and choose env name first =
  let fits (f : signature) =
    match f.ptypes with
    | [] -> is_unknown first
    | param :: _ -> attempt env ~keep:(fun _ -> false) (fun () -> unify (substitute (instantiate f.tparams) param) first) = Ok true
  in
  match own_function env name with
  | Some f when fits f -> Some f
  | own -> ( match of_library env name first with Some f -> Some f | None -> own)

(* A call of a name that one's own function `f` and the library have. Whether `f` is meant is found out by checking the first
   argument as if there was no other: so nothing that comes into the library can change what a program does. *)
and own_or_library env want (e : expr) name f first others =
  let others = List.map (fun a -> `Open a) others in
  let param = match f.ptypes with param :: _ -> look param | [] -> fresh () in
  let own first = apply env want e.pos f (first :: others) in
  (* As `apply` does it, but only the first argument. *)
  let start check =
    attempt env (fun () ->
        let ((_, params, result) as opened) = open_signature env e.pos f in
        let early = hint want result in
        (opened, early, check (List.hd params)))
  in
  let hinted () =
    incr hints;
    if !hints > 5000 then raise (Too_many_hints first.pos);
    start (fun param -> expr env param first)
  in
  let go_on (opened, early, value) = apply_opened env want e.pos f opened early (`Done value :: others) in
  let otherwise (value : T.expr) =
    match of_library env name value.ty with
    | Some f -> apply env want e.pos f (`Done value :: others)
    | None -> own (`Done value)
  in
  let raise_again (pos, message) = error pos "%s" message in
  let is_function name = not (is_upper_name name || List.mem_assoc name env.locals || constant env name <> None) in
  match (first.e, param) with
  | _ when f.ptypes = [] -> otherwise (expr env (fresh ()) first)
  | _, (Var _ | Unknown _) | Lambda _, Fun _ -> own (`Open first)
  | Name name, Fun _ when is_function name -> own (`Open first)
  | (Call _ | Try _ | Name _ | Field _ | Part _ | Index _ | Text _ | Format _ | Arithmetic _ | Negative _ | Compare _ | In _), _ -> (
      (* Nearly always they know their type by themselves. So they are looked at without a hint first: with one and without one
         at each step of a long chain of calls would never end. What this look learned is forgotten before the one with a hint. *)
      let steps = ref [] in
      match attempt env ~keep:(fun _ -> false) ~steps (fun () -> expr env (fresh ()) first) with
      | Error mistake -> ( match hinted () with Ok found -> go_on found | Error _ -> raise_again mistake)
      | Ok value -> (
          again !steps;
          match start (fun param -> expect value.pos param value.ty; value) with
          | Ok found -> go_on found
          | Error _ when (takes_hint value || has_kinds env param) && near param value.ty -> (
              not_again !steps;
              match hinted () with
              | Ok found -> go_on found
              | Error _ ->
                  again !steps;
                  otherwise value)
          | Error _ -> otherwise value))
  | _ -> (
      match hinted () with
      | Ok found -> go_on found
      | Error ((at, _) as mistake) -> (
          match attempt env (fun () -> expr env (fresh ()) first) with
          | Ok value -> otherwise value
          (* What is wrong inside of the argument says more than that it does not fit as a whole. *)
          | Error other -> raise_again (if at = first.pos then other else mistake)))

and unknown_function env pos name first =
  match types_with env name with
  | [] when List.mem name modules && not (Hashtbl.mem env.world.used name) ->
      error pos "there is no function %s; for the module write 'use std.%s' at the top" name name
  | [] -> error pos "there is no function %s%s" name (instead (elsewhere env.world "value" name))
  | types when is_unknown first -> error pos "%s is there for %s; the type of its first argument is not known here" name (String.concat ", " types)
  | types -> error pos "there is no %s for %s, only for %s" name (show first) (String.concat ", " types)

and open_signature env pos (f : signature) =
  let vars = instantiate f.tparams in
  List.iter (fun (group, var) -> demand env pos group (List.assoc var vars) (short ~file:env.world.file f.id)) f.where;
  let global = T.Global (f.id, List.map snd vars) in
  (global, List.map (substitute vars) f.ptypes, substitute vars f.result)

(* A function that is not called but handed on. *)
and as_value env want pos f =
  let global, params, result = open_signature env pos f in
  let ty = Fun (params, result) in
  expect pos want ty;
  { T.e = global; ty; pos }

(* fs in fs.readText, if nothing else here has this name. *)
and is_module env m =
  (List.mem m modules || Hashtbl.mem env.world.files m)
  && (env.in_library || not (List.mem_assoc m env.locals || Hashtbl.mem env.world.program.functions m || Hashtbl.mem env.world.program.constants m))

(* Nothing has this name, as far as one can see without a type. *)
and is_nothing env name =
  (not env.in_library)
  && not (List.mem_assoc name env.locals || has env.world.program "value" name || imported_function env name <> None
          || library_function env ("." ^ name) <> None || types_with env name <> [])

and module_function env pos m name =
  match Hashtbl.find_opt env.world.files m with
  | Some other ->
      need_pub other pos "value" name;
      Hashtbl.find other.program.functions name
  | None -> (
      let full = m ^ "." ^ name in
      need_use env.world ~library:env.in_library pos full;
      match library_function env full with
      | Some f -> f
      | None -> error pos "there is no %s, or it is not built yet" full)

(* report.limit *)
and module_constant env pos m name =
  match Hashtbl.find_opt env.world.files m with
  | Some other when Hashtbl.mem other.program.constants name ->
      need_pub other pos "value" name;
      constant { env with world = other } name
  | _ -> None

(* The function that `use std.fs (readText)` brought here. *)
and imported_function env name =
  if List.mem_assoc name env.locals then None
  else Option.bind (imported env.world ~library:env.in_library "function" name) (library_function env)

and value env want e name =
  match List.assoc_opt name env.locals with
  | None when imported_function env name <> None -> as_value env want e.pos (Option.get (imported_function env name))
  | Some (own, ty) ->
      expect e.pos want ty;
      { T.e = T.Local own; ty; pos = e.pos }
  | None when is_upper_name name ->
      let case = find_case env e.pos name in
      if case.parts = [] then construct env want e.pos case []
      else
        (* map(found, Some) *)
        let params = List.mapi (fun i _ -> Printf.sprintf "part%d" i) case.parts in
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
          let first = match look want with Fun (first :: _, _) -> first | _ -> fresh () in
          match choose env name first with
          | Some f -> as_value env want e.pos f
          | None ->
              if types_with env name = [] then error e.pos "there is no value %s%s" name (instead (elsewhere env.world "value" name))
              else unknown_function env e.pos name first))

and construct env want pos case arguments =
  let vars = instantiate case.type_params in
  let ty = Con (case.type_name, List.map snd vars) in
  expect pos want ty;
  { T.e = T.Case (case.tag, List.map2 (expr env) (List.map (substitute vars) case.parts) arguments); ty; pos }

and call env want e f arguments =
  match f.e with
  | Name name when is_upper_name name ->
      let case = find_case env f.pos name in
      if List.length case.parts <> List.length arguments then
        error e.pos "%s holds %d values, not %d" name (List.length case.parts) (List.length arguments);
      construct env want e.pos case arguments
  | Field ({ e = Name m; _ }, name) when is_module env m && module_constant env f.pos m name = None ->
      apply env want e.pos (module_function env f.pos m name) (List.map (fun a -> `Open a) arguments)
  | Name name when (not (is_function_local env name)) && imported env.world ~library:env.in_library "function" name <> None ->
      let full = Option.get (imported env.world ~library:env.in_library "function" name) in
      apply env want e.pos (Option.get (library_function env full)) (List.map (fun a -> `Open a) arguments)
  | Name name when not (is_function_local env name) -> (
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
          | Some f -> apply env want e.pos f (`Done first :: List.map (fun a -> `Open a) others)
          | None ->
              (match inside first.ty with Some good when of_library env name good <> None -> need_inside first | _ -> ());
              unknown_function env f.pos name first.ty))
  | Member (typ, name) -> library_call env want e.pos (typ ^ "." ^ name) (List.map (fun a -> `Open a) arguments)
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

(* A value called `count` does not get in the way of the function `count(...)`. *)
and is_function_local env name =
  match List.assoc_opt name env.locals with
  | Some (_, ty) -> ( match look ty with Fun _ -> true | Unknown _ -> true | _ -> false)
  | None -> false

and library_call env want pos full arguments =
  match library_function env full with
  | Some f -> apply env want pos f arguments
  | None -> error pos "there is no %s" full

and apply env want pos f arguments =
  let ((_, _, result) as opened) = open_signature env pos f in
  let early = hint want result in
  apply_opened env want pos f opened early arguments

(* The wanted type helps to find those of the arguments, but only if it says something. *)
and hint want result = match look want with Con _ | Tuple _ | Var _ -> unify want result | _ -> false

and apply_opened env want pos f (global, params, result) early arguments =
  let arguments = fill env pos (short ~file:env.world.file f.id) params arguments in
  if not early then expect pos want result;
  { T.e = T.Call ({ T.e = global; ty = Fun (params, result); pos }, arguments); ty = result; pos }

(* The arguments from left to right, but those that need a hint about their type wait for the others. *)
and fill env pos name params arguments =
  if List.length params <> List.length arguments then
    error pos "%s takes %d arguments, not %d" name (List.length params) (List.length arguments);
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
              expect value.pos want value.ty;
              found.(i) <- Some value
          | `Open value -> if last || not (waits value want) then found.(i) <- Some (after env (earlier want) want value))
      (List.combine params arguments)
  in
  pass ~last:false;
  pass ~last:true;
  Array.to_list (Array.map Option.get found)

and record env want e base fields =
  let rec twice = function
    | (name, _) :: rest -> if List.mem_assoc name rest then error e.pos "the field %s stands twice" name else twice rest
    | [] -> ()
  in
  twice fields;
  let base = Option.map (fun base -> (base.pos, expr env want base)) base in
  let ty =
    match (base, look want) with
    | Some (_, base), _ -> base.ty
    | None, Con _ -> want
    | None, _ -> (
        (* No hint at all: the one record type with these fields. *)
        let mine = List.sort compare (List.map fst fields) in
        let fits name =
          let d : declared = Hashtbl.find env.world.table name in
          match if seen_shape env name (List.map (fun _ -> fresh ()) d.params) = Basic then Basic else d.shape with
          | Types.Record wanted when List.sort compare (List.map fst wanted) = mine -> Some (name, d)
          | _ -> None
        in
        match List.filter_map fits (seen_types env) with
        | [ (name, d) ] -> Con (name, List.map (fun _ -> fresh ()) d.params)
        | [] -> error e.pos "no record type has just these fields"
        | several ->
            error e.pos "%s have these fields; say which one is meant" (String.concat " and " (List.sort compare (List.map (fun (name, _) -> written env.world "type" name (plain name)) several))))
  in
  expect e.pos want ty;
  (match base with Some (_, base) -> need_inside base | None -> ());
  match look ty with
  | Con (name, parts) -> (
      match seen_shape env name parts with
      | Types.Record wanted ->
          List.iter (fun (field, (value : expr)) -> if not (List.mem_assoc field wanted) then error value.pos "%s has no field %s" (plain name) field) fields;
          (* Worked out in the order in which they are written, then put into the order of the type. *)
          let values = List.map (fun (field, value) -> (field, rename field, expr env (List.assoc field wanted) value)) fields in
          let copied = rename "old" in
          let part i (field, ty) =
            match List.find_opt (fun (other, _, _) -> other = field) values with
            | Some (_, own, value) -> { value with T.e = T.Local own }
            | None -> (
                match base with
                | Some (pos, base) -> { T.e = T.Part ({ base with T.e = T.Local copied }, i); ty; pos }
                | None -> error e.pos "the field %s of %s is missing" field (plain name))
          in
          let product = { T.e = T.Product (List.mapi part wanted); ty; pos = e.pos } in
          let bind own (value : T.expr) body = { body with T.e = T.Let ({ T.p = T.PName own; pty = value.ty }, value, body) } in
          let inner = List.fold_right (fun (_, own, value) body -> bind own value body) values product in
          (match base with Some (_, base) -> bind copied base inner | None -> inner)
      | _ -> error e.pos "%s is no record" (show ty))
  | _ -> error e.pos "expected %s, got a record" (show ty)

(* The types that a record without a hint can have: those that this file can name. *)
and seen_types env =
  let all table = Hashtbl.fold (fun _ key found -> key :: found) table [] in
  let pub other = Hashtbl.fold (fun name key found -> if is_pub other.program "type" name then key :: found else found) other.program.types [] in
  if env.in_library || env.world.helpers then List.of_seq (Hashtbl.to_seq_keys env.world.table)
  else List.sort_uniq compare (all env.world.program.types @ List.concat_map pub (List.of_seq (Hashtbl.to_seq_values env.world.files)))

(* ---- constants ---- *)

(* The constant that has this name here. *)
and constant env name =
  if env.in_library then None
  else
    let use key = let value = constant_value env key in { value with T.e = T.Constant key } in
    Option.map use (Hashtbl.find_opt env.world.program.constants name)

(* Its type is worked out when somebody asks for the first time, with the names of the file where it stands. *)
and constant_value env name =
    match (Hashtbl.find_opt env.world.done_constants name, Hashtbl.find env.world.sources name) with
    | Some value, _ -> value
    | None, (annotation, source, pos, world) ->
        if List.mem name !(world.open_constants) then error pos "the constant %s needs its own value" (plain name);
        world.open_constants := name :: !(world.open_constants);
        let env = { env with world; locals = []; given = []; returns = None; later = ref [] } in
        let ty = match annotation with Some typ -> resolve_in env typ | None -> fresh () in
        let value = in_function None (fun () -> expr env ty source) in
        finish env;
        world.open_constants := List.tl !(world.open_constants);
        Hashtbl.replace world.done_constants name value;
        let set = function Some value -> Hashtbl.replace world.done_constants name value | None -> Hashtbl.remove world.done_constants name in
        on_undo (swap_with (fun () -> Hashtbl.find_opt world.done_constants name) set None);
        value

(* ---- definitions ---- *)

let function_id world ~library name = if library && not (String.contains name '.') then "." ^ name else own_id world name

let new_names () =
  {
    functions = Hashtbl.create 64;
    cases = Hashtbl.create 16;
    constants = Hashtbl.create 16;
    types = Hashtbl.create 16;
    aliases = Hashtbl.create 8;
    hidden = Hashtbl.create 64;
  }

(* `others`: the files that this one can use, checked before it. Types first, then signatures, then bodies, so that the order of definitions does not matter. *)
let declare ?(others = Hashtbl.create 1) world names ~library definitions =
  let hide what pub name = if not pub then Hashtbl.replace names.hidden (what ^ " " ^ name) () in
  let seen = Hashtbl.create 16 in
  let once what name pos =
    if Hashtbl.mem seen (what, name) then error pos "%s is defined twice" name;
    Hashtbl.add seen (what, name) ()
  in
  let new_type name pos =
    once "type" name pos;
    if List.mem_assoc name basic then error pos "%s is built in" name
  in
  let add_type name params pub pos =
    new_type name pos;
    hide "type" pub name;
    let key = if world.file = "" && (not library) && Hashtbl.mem world.library.types name then name ^ "'" else own_id world name in
    if not (library || pub) then Hashtbl.replace world.closed key ();
    Hashtbl.replace names.types name key;
    Hashtbl.replace world.table key { params; shape = Basic }
  in
  let key name = Hashtbl.find names.types name in
  (* A name that comes with `use` is a name of this program too, so nothing else can be called the same. *)
  let use m wanted pos =
    let import what kind name full pos =
      once kind name pos;
      Hashtbl.replace world.imports (what ^ " " ^ name) full
    in
    let one (name, pos) =
      let full = m ^ "." ^ name in
      let what = if is_upper_name name then "type" else "function" in
      let there = if is_upper_name name then Hashtbl.mem world.library.types full else Hashtbl.mem world.library.functions full in
      if (not there) && Hashtbl.mem world.library.cases full then
        error pos "%s is a case; write 'use std.%s' and then %s" name m full;
      if (not there) || is_hidden world ~library what full then error pos "there is no %s, or it is not built yet" full;
      import what (if is_upper_name name then "type" else "value") name full pos;
      (* A type brings its cases along. *)
      if is_upper_name name then
        Hashtbl.iter (fun case (c : case) -> if c.type_name = full then import "case" "case" (snd (split_name case)) case pos) world.library.cases
    in
    match wanted with
    | Some all -> List.iter one all
    | None ->
        once "value" m pos;
        Hashtbl.replace world.used m ()
  in
  (* The same for a file of one's own. With pub, this file offers the name too. *)
  let use_file m wanted pub pos =
    let other = match Hashtbl.find_opt others m with Some other -> other | None -> error pos "there is no file %s.tes" m in
    let copy table own name = Option.iter (Hashtbl.replace own name) (Hashtbl.find_opt table name) in
    let import what name pos =
      once what name pos;
      hide what pub name
    in
    let one (name, pos) =
      if is_upper_name name then (
        if has other.program "case" name && not (has other.program "type" name) then
          error pos "%s is a case; write 'use self.%s' and then %s.%s" name m m name;
        need_pub other pos "type" name;
        import "type" name pos;
        copy other.program.aliases names.aliases name;
        copy other.program.types names.types name;
        let key = Hashtbl.find_opt names.types name in
        let mine case (c : case) found = if Some c.type_name = key then (case, c) :: found else found in
        List.iter
          (fun (case, c) ->
            import "case" case pos;
            Hashtbl.replace names.cases case c)
          (List.sort compare (Hashtbl.fold mine other.program.cases [])))
      else (
        need_pub other pos "value" name;
        import "value" name pos;
        copy other.program.functions names.functions name;
        copy other.program.constants names.constants name)
    in
    match wanted with
    | Some all -> List.iter one all
    | None ->
        once "value" m pos;
        Hashtbl.replace world.files m other
  in
  List.iter
    (function
      | RecordType { name; params; pub; pos; _ } | CaseType { name; params; pub; pos; _ } -> add_type name params pub pos
      | Alias { name; params; target; pub; pos } ->
          new_type name pos;
          hide "type" pub name;
          Hashtbl.replace names.aliases name (params, target, world)
      | Use { path = "self" :: _ :: _ :: _; pos; _ } -> error pos "files in other folders are not built yet"
      | Use { path = [ "self"; m ]; names = (Some _ as wanted); pub; pos } -> use_file m wanted pub pos
      | Use { pub = true; pos; _ } -> error pos "pub use offers names of a file of your own, as in 'pub use self.report (total)'"
      | Use { path = [ "self"; m ]; names = None; pos; _ } -> use_file m None false pos
      | Use { path = [ "self" ]; pos; _ } -> error pos "say which file, as in 'use self.report'"
      | Use { path = [ "std"; m ]; names; pos; _ } when List.mem m modules -> use m names pos
      | Use { path = [ "std" ]; pos; _ } -> error pos "say which module, as in 'use std.fs'"
      | Use { path = "std" :: rest; pos; _ } -> error pos "there is no module std.%s, or it is not built yet" (String.concat "." rest)
      | Use { path; pos; _ } -> error pos "'use %s' is not built yet, only modules of std and files of your own, such as self.report" (String.concat "." path)
      | _ -> ())
    definitions;
  let resolve = resolve world ~library in
  let is_open pub pos name ty = if pub && not library then need_open world pos name ty in
  let known params pos ty =
    List.iter (fun var -> if not (List.mem var params) then error pos "the type %s is not known here" var) (variables ty);
    ty
  in
  List.iter
    (function
      | RecordType { name; params; fields; pub; pos } ->
          let fields = List.map (fun (field, typ) -> once ("field of " ^ name) field pos; (field, known params pos (resolve typ))) fields in
          List.iter (fun (_, ty) -> is_open pub pos name ty) fields;
          (* The layout of an object describes 64 words; one is for the number of a case. *)
          if List.length fields > 63 then error pos "a record can have 63 fields; put some of them into a record of their own";
          Hashtbl.replace world.table (key name) { params; shape = Types.Record fields }
      | Alias { name; target; pub = true; pos; _ } -> must_be_open pos name (closed_behind world [] target)
      | CaseType { name; params; cases; pub; _ } ->
          let one tag (c : variants) =
            once "case" c.case c.cpos;
            hide "case" pub c.case;
            let parts = List.map (fun typ -> known params c.cpos (resolve typ)) c.parts in
            List.iter (is_open pub c.cpos c.case) parts;
            Hashtbl.replace names.cases c.case { type_name = key name; type_params = params; tag; parts };
            (c.case, parts)
          in
          Hashtbl.replace world.table (key name) { params; shape = Types.Cases (List.mapi one cases) }
      | Function { name; params; result; where; pub; pos; _ } ->
          once "value" name pos;
          let ptypes = List.map (fun (p : param) -> resolve (Option.get p.ptype)) params in
          let result = resolve result in
          let tparams = distinct (List.concat_map variables (ptypes @ [ result ])) in
          let where =
            List.map
              (fun (group, (typ : typ)) ->
                if not (List.mem group [ "Eq"; "Ord"; "Key"; "Num" ]) then error typ.tpos "there is no group %s" group;
                match resolve typ with
                | Var var when List.mem var tparams -> (group, var)
                | _ -> error typ.tpos "expected a type parameter of this function")
              where
          in
          is_open pub pos name (Fun (ptypes, result));
          let id = function_id world ~library name in
          if library then hide "function" pub id else hide "value" pub name;
          Hashtbl.replace names.functions (if library then id else name) { id; tparams; ptypes; result; where }
      | Constant { name; annotation; value; pub; pos } ->
          once "value" name pos;
          hide "value" pub name;
          Hashtbl.replace names.constants name (own_id world name);
          Hashtbl.replace world.sources (own_id world name) (annotation, value, pos, world)
      | _ -> ())
    definitions

let start world ~library = { world; in_library = library; locals = []; given = []; returns = None; later = ref [] }

let statements env body =
  let one (env, found) = function
    | Assert (test, pos) ->
        let test = expr env bool test in
        (env, T.Assert (test, pos) :: found)
    | Bind b ->
        let target, value, names = binding env b in
        (bind env names, T.Bind (target, value) :: found)
  in
  let _, found = List.fold_left one (env, []) body in
  finish env;
  List.rev found

(* ---- effects ---- *)

(* The names behind `uses`. *)
let effects_of uses =
  let rec twice = function
    | (name, _) :: rest -> (match List.assoc_opt name rest with Some pos -> error pos "%s stands twice" name | None -> twice rest)
    | [] -> ()
  in
  let one (name, pos) =
    if List.mem name built_effects then name
    else if name = "fs" || List.mem name effects then error pos "the effect %s is not built yet, only %s" name (String.concat ", " built_effects)
    else error pos "there is no effect %s; they are %s" name (String.concat ", " effects)
  in
  twice uses;
  List.map one uses

(* The functions that this expression mentions, called or not. *)
let rec mentions (e : T.expr) =
  let all = List.concat_map mentions in
  match e.e with
  | Global (id, _) -> [ (id, e.pos) ]
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Constant _ -> []
  | Join es | Case (_, es) | Product es -> all es
  | Show a | Part (a, _) | Lambda (_, a) | Negative a | ToFloat a | Try a -> mentions a
  | Array items -> List.concat_map (function T.One a | T.Spread a -> mentions a) items
  | Index (a, b) | Let (_, a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> all [ a; b ]
  | Call (f, es) -> all (f :: es)
  | If (a, b, c) -> all [ a; b; c ]
  | Match (a, arms) -> mentions a @ List.concat_map (fun (arm : T.arm) -> all (Option.to_list arm.guard @ [ arm.body ])) arms

(* Who mentions a function has its effects: whether it is called here, handed on, or kept in a record or a list for later. So no
   effect gets lost, and nobody has to follow where functions go. Whoever takes a function needs no word about it, since the
   effects count where the function comes from.

   `functions` holds the library too; `definitions` are the ids of those to look at, with what stands behind their `uses`. Gives
   the mistakes. *)
let check_effects (functions : (string, T.func) Hashtbl.t) definitions constants tests =
  let found = ref [] in
  let mistake pos format = Printf.ksprintf (fun message -> found := (pos, message) :: !found) format in
  let find id : T.func = Hashtbl.find functions id in
  (* The name of a function, for a message about this place. *)
  let short (pos : pos) id = short ~file:(if (find id).at.file = pos.file then fst (split_file id) else "") id in
  let list some = String.concat ", " (List.filter (fun one -> List.mem one some) effects) in
  let own =
    List.map
      (fun (id, uses) ->
        let f = find id in
        (id, (f, uses, match f.body with Some body -> mentions body | None -> [])))
      definitions
  in
  (* What each of these functions really does. The signature counts for what is not among them, and for what the runtime has. *)
  let real = Hashtbl.create 16 in
  let real_of id = match Hashtbl.find_opt real id with Some some -> some | None -> (find id).uses in
  List.iter (fun (id, ((f : T.func), _, _)) -> if f.body <> None then Hashtbl.replace real id []) own;
  let callers = Hashtbl.create 64 in
  List.iter (fun (id, (_, _, mentioned)) -> List.iter (fun (other, _) -> Hashtbl.add callers other id) mentioned) own;
  (* From where an effect comes to everybody who mentions it, once for each function. *)
  let rec spread one = function
    | [] -> ()
    | id :: rest when Hashtbl.mem real id && not (List.mem one (real_of id)) ->
        Hashtbl.replace real id (one :: real_of id);
        spread one (List.rev_append (Hashtbl.find_all callers id) rest)
    | _ :: rest -> spread one rest
  in
  let outside = Hashtbl.create 16 in
  Hashtbl.iter (fun other _ -> if not (Hashtbl.mem real other) then Hashtbl.replace outside other ()) callers;
  Hashtbl.iter (fun other () -> List.iter (fun one -> spread one (Hashtbl.find_all callers other)) (find other).uses) outside;
  List.iter
    (fun (id, ((f : T.func), uses, mentioned)) ->
      (* What the others really do, not what they say: so all signatures on the way get their message at once. *)
      let missing (id, _) = List.filter (fun one -> not (List.mem one f.uses)) (real_of id) in
      (* Rather another function than this one itself. *)
      let others, itself = List.partition (fun (other, _) -> other <> id) mentioned in
      (match List.find_opt (fun one -> missing one <> []) (others @ itself) with
      | Some ((other, pos) as one) ->
          let needed = List.concat_map (fun (id, _) -> real_of id) mentioned in
          mistake pos "%s uses %s, so %s does too; its signature needs 'uses %s'" (short pos other) (list (missing one)) (short pos id) (list needed)
      | None -> ());
      List.iter
        (fun (one, pos) -> if not (List.mem one (real_of id)) then mistake pos "%s does not use %s; take it out of the signature" (short pos id) one)
        uses)
    own;
  let nowhere why e =
    match List.find_opt (fun (id, _) -> (find id).uses <> []) (mentions e) with
    | Some (id, pos) -> mistake pos "%s uses %s, and %s" (short pos id) (list (find id).uses) why
    | None -> ()
  in
  List.iter (nowhere "a constant is only a value; write a function") constants;
  let in_test = nowhere "in a test this is not built yet" in
  let statement = function T.Assert (e, _) | T.Bind (_, e) -> in_test e in
  List.iter
    (function
      | T.Row { actual; expected; _ } -> List.iter in_test [ actual; expected ]
      | T.Block { body; _ } | T.Property { body; _ } -> List.iter statement body)
    tests;
  List.sort_uniq compare !found

let uses_of world ~library definitions =
  List.filter_map (function Function { name; uses; _ } -> Some (function_id world ~library name, uses) | _ -> None) definitions

let define world names functions ~library definition =
  let env = start world ~library in
  match definition with
  | Function { name; params; uses; body; pos; _ } ->
      let s = Hashtbl.find names.functions (if library then function_id world ~library name else name) in
      let env = { env with given = s.where; returns = Some s.result } in
      let params = List.map2 (fun ty (p : param) -> (sure env ty p.name, ty)) s.ptypes params in
      let env = bind env (List.concat_map (fun ((_, names), _) -> names) params) in
      let body = if body.e = Primitive then None else Some (in_function env.returns (fun () -> expr env s.result body)) in
      finish env;
      let params = List.map (fun ((p, _), ty) -> (p, ty)) params in
      Hashtbl.replace functions s.id { T.id = s.id; types = s.tparams; params; result = s.result; uses = effects_of uses; body; at = pos };
      []
  | Constant { name; pub; pos; _ } ->
      Option.iter (fun (value : T.expr) -> if pub then need_open world pos name value.ty) (constant env name);
      []
  | RowTest { name; rows; pos } ->
      if (not (Hashtbl.mem world.program.functions name)) && imported_function env name = None && types_with env name = [] then error pos "there is no function %s to test" name;
      List.map
        (fun (row : row) ->
          let result = fresh () in
          let at e = { e; pos = row.rpos } in
          let actual = expr env result (at (Call (at (Name name), row.arguments))) in
          let expected = expr env result row.expected in
          demand env row.rpos "Eq" result "a test";
          finish env;
          T.Row { name = Printf.sprintf "%s %s%s" name (quoted row.label) (in_file world); actual; expected })
        rows
  | BlockTest { name; body; _ } -> [ T.Block { name = quoted name ^ in_file world; body = statements env body } ]
  | Property { name; draws; body; _ } ->
      let draw (name, (typ : typ)) =
        let ty = resolve_in env typ in
        demand env typ.tpos "Eq" ty "a property";
        (name, rename name, ty)
      in
      let draws = List.map draw draws in
      let env = bind env (List.map (fun (name, own, ty) -> (name, (own, ty))) draws) in
      [ T.Property { name = quoted name ^ in_file world; draws; body = statements env body } ]
  | RecordType _ | CaseType _ | Alias _ | Use _ -> []

(* The library, checked: once, however many programs a process looks at. The tests look at hundreds. *)
let library =
  lazy
    (let world =
    {
      table = Hashtbl.create 32;
      library = new_names ();
      program = new_names ();
      sources = Hashtbl.create 16;
      done_constants = Hashtbl.create 16;
      open_constants = ref [];
      closed = Hashtbl.create 1;
      file = "";
      files = Hashtbl.create 1;
      used = Hashtbl.create 4;
      imports = Hashtbl.create 4;
      helpers = false;
    }
  in
  List.iter
    (fun (name, n) -> Hashtbl.replace world.table name { params = List.init n (fun _ -> "a"); shape = Basic })
    basic;
  let functions = Hashtbl.create 64 in
  let library = Parser.program ~library:true "library" Prelude_text.text in
  declare world world.library ~library:true library;
  List.iter (fun d -> hints := 0; ignore (define world world.library functions ~library:true d)) library;
  (match check_effects functions (uses_of world ~library:true library) [] [] with (pos, message) :: _ -> raise (Mistake (pos, message)) | [] -> ());
  (world, functions))

(* One file: report for report.tes, or "" for the one that the compiler was given. *)
type source = { name : string; definitions : definition list }

(* The files of a program, each behind those that it uses; `file` is the path of the last one, that the compiler was given. All
   mistakes, one for each definition. *)
let program ?(helpers = false) ~file sources =
  let checked, functions = Lazy.force library in
  (* Copies of all tables that a program adds to. Nobody changes `checked.library` any more. *)
  let functions = Hashtbl.copy functions in
  let shared =
    {
      table = Hashtbl.copy checked.table;
      library = checked.library;
      sources = Hashtbl.copy checked.sources;
      done_constants = Hashtbl.copy checked.done_constants;
      open_constants = ref [];
      closed = Hashtbl.create 16;
      file = "";
      program = new_names ();
      files = Hashtbl.create 4;
      used = Hashtbl.create 4;
      imports = Hashtbl.create 4;
      helpers;
    }
  in
  let mistakes = ref [] in
  let note (pos, message) = if not (List.mem (pos, message) !mistakes) then mistakes := (pos, message) :: !mistakes in
  let others = Hashtbl.create 16 in
  let failed = Hashtbl.create 4 in
  let one source =
    let world =
      { shared with file = source.name; program = new_names (); files = Hashtbl.create 4; used = Hashtbl.create 4; imports = Hashtbl.create 4 }
    in
    let on_failed = function Use { path = [ "self"; m ]; _ } -> Hashtbl.mem failed m | _ -> false in
    (* Nothing is known of what a file with a mistake in its names offers, so nothing is said about those that use it. *)
    let known = not (List.exists on_failed source.definitions) in
    match if known then declare ~others world world.program ~library:false source.definitions with
    | () when known ->
        Hashtbl.replace others source.name world;
        Some (world, source.definitions)
    | () ->
        Hashtbl.replace failed source.name ();
        None
    | exception Mistake (pos, message) ->
        Hashtbl.replace failed source.name ();
        note (pos, message);
        None
  in
  let all = List.filter_map one sources in
  let tests =
    List.concat_map
      (fun (world, definitions) ->
        List.concat_map
          (fun d ->
            let failed pos message =
              world.open_constants := [];
              note (pos, message);
              []
            in
            hints := 0;
            try define world world.program functions ~library:false d with
            | Mistake (pos, message) -> failed pos message
            | Too_many_hints pos ->
                trying := false;
                undo := [];
                failed pos "too many calls inside each other to find out which functions are meant; give this value a name and a type on a line of its own")
          definitions)
      all
  in
  if !mistakes = [] then (
    let uses = List.concat_map (fun (world, definitions) -> uses_of world ~library:false definitions) all in
    mistakes := List.rev (check_effects functions uses (List.of_seq (Hashtbl.to_seq_values shared.done_constants)) tests));
  if !mistakes <> [] then Error (List.rev !mistakes)
  else Ok { T.types = shared.table; functions; constants = shared.done_constants; tests; file }
