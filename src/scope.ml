(* What a place in a program can see: the names of the library, of its file and of the files that this one uses, and its locals.
   Looks names up and says when one is missing. Works out no types of expressions. *)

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

(* What one file sees. All files of a program share the tables up to `closed`, `below` and `below_names`. *)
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
  below : (string, signature * bool) Hashtbl.t; (* side/Mark.name: the functions below the types of all files so far, and whether others may call them *)
  below_names : (string, string list) Hashtbl.t; (* the same by their names: for `name` all types that have one *)
  has_owners : (string, bool * bool Lazy.t) Hashtbl.t; (* in_owners below, for the names that somebody has asked for in this file *)
  reaches : (string, unit) Hashtbl.t; (* this file and those that it uses, also through others: a value of their types can come here *)
  helpers : bool; (* for tests of the library itself: nothing is hidden *)
}

type env = {
  world : world;
  in_library : bool;
  locals : (string * (string * ty)) list;
  tparams : string list; (* of the function around it *)
  given : (string * string) list;
  outside : (string * (string * ty)) list; (* the names that were there when the present lambda or `for` began *)
  around : string; (* which of them it is, for messages *)
  returns : ty option; (* of the function or lambda around it, for ? and guard *)
  rounds : bool; (* in a `for` with a guard: see Expressions.leave *)
  later : (unit -> unit) list ref; (* what can only be checked when all types of the definition are known *)
  expr : env -> ty -> expr -> T.expr;
      (* Expressions.expr. Calls, records and operators have expressions in them. Since the function comes along here, they can be
         files of their own, in front of expressions.ml. *)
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
let most_hints = 5000

exception Too_many_hints of pos

let too_many_hints = "too many calls inside each other to find out which functions are meant; give this value a name and a type on a line of its own"

let rename name =
  incr local_count;
  Printf.sprintf "%s.%d" name !local_count

(* The type of an expression, and the expression with it. `want` is the type that is wanted at this place, or an unknown one. *)
let expr env want e = env.expr env want e

let instantiate names = List.map (fun name -> (name, fresh ())) names

let bind env names = { env with locals = names @ env.locals }

let distinct names = List.fold_left (fun seen name -> if List.mem name seen then seen else seen @ [ name ]) [] names

(* ---- names of other files ---- *)

let is_hidden world ~library what name = (not library) && (not world.helpers) && Hashtbl.mem world.library.hidden (what ^ " " ^ name)

(* The name of a definition of this file among those of all files. *)
let own_id world name = if world.file = "" then name else world.file ^ "/" ^ name

(* The functions that can say how a type looks as JSON. *)
let is_json name = name = "toJson" || name = "fromJson"

(* What stands below a type and counts in all files without pub, since nobody calls it by its name there. *)
let counts_everywhere name = is_json name || is_unnamed name

(* The sign as a program writes it. *)
let sign_text name =
  let name = if String.starts_with ~prefix:"…" name then String.sub name 3 (String.length name - 3) else name in
  if name = operator FloorDiv then "//" else if name = own_negative then "-" else name

(* Money.cents, or for what has no name of its own the way it is written. *)
let title id =
  let id = with_file id in
  let i = Option.value ~default:(-1) (String.rindex_opt id '.') in
  let own = String.sub id (i + 1) (String.length id - i - 1) in
  if i > 0 && own = own_look then Printf.sprintf "f\"{%s}\"" (String.sub id 0 i) else if i > 0 && is_unnamed own then String.sub id 0 (i + 1) ^ sign_text own else id

(* A type that this program or one of its files declares. *)
let of_program env ty =
  match look ty with
  | Con (key, _) when not (is_kinds key || Hashtbl.mem env.world.library.types key) -> ( match Hashtbl.find_opt env.world.table key with Some { shape = Record _ | Cases _; _ } -> true | _ -> false)
  | _ -> false

(* Vec a: this type as the lines below it write it. *)
let own_words env key = String.concat " " (plain key :: match Hashtbl.find_opt env.world.table key with Some d -> d.params | None -> [])

(* What stands below this type for a sign. *)
let own_operator env name ty = match look ty with Con (key, _) when not env.in_library -> Option.map fst (Hashtbl.find_opt env.world.below (below_id key name)) | _ -> None

let in_file world = if world.file = "" then "" else Printf.sprintf " in %s.tes" world.file

(* `what`: type, case or value. *)
let has names what name =
  match what with
  | "type" -> Hashtbl.mem names.types name || Hashtbl.mem names.aliases name
  | "case" -> Hashtbl.mem names.cases name
  | _ -> Hashtbl.mem names.functions name || Hashtbl.mem names.constants name

let is_pub names what name = has names what name && not (Hashtbl.mem names.hidden (what ^ " " ^ name))

let types_below world name = Option.value ~default:[] (Hashtbl.find_opt world.below_names name)

let need_pub other pos what name =
  if not (has other.program what name) then
    let is_below key = fst (split_file key) = other.file in
    let types = if what <> "value" then [] else List.sort compare (List.filter is_below (types_below other name)) in
    if types = [] then error pos "there is no %s %s in %s.tes" what name other.file
    else error pos "%s stands below a type in %s.tes; with its full name it is %s" name other.file (String.concat " or " (List.map (fun key -> Printf.sprintf "%s.%s.%s" other.file (plain key) name) types))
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

(* ---- cases and types ---- *)

(* An opaque type of another file: this one does not see what is in it. *)
let is_foreign world key = is_opaque world.table key && fst (split_file key) <> world.file
let opaque_words key = Printf.sprintf "%s is opaque: only %s.tes knows what is in it" (plain key) (fst (split_file key))
let no_record env ty = match look ty with Con (key, _) when is_foreign env.world key -> opaque_words key | _ -> show ty ^ " is no record"

let rec find_case env pos name =
  match String.rindex_opt name '.' with
  (* Edge.Skip, or shapes.Edge.Skip *)
  | Some i when is_upper_name (String.sub name 0 i) -> case_of_type env pos (String.sub name 0 i) (String.sub name (i + 1) (String.length name - i - 1))
  | _ -> find_case_alone env pos name

and case_of_type env pos typ name =
  let world, own =
    match of_file env.world typ with
    | Some (other, own) -> need_pub other pos "type" own; (other, own)
    | None -> need_use env.world ~library:env.in_library pos typ; (env.world, Option.value (imported env.world ~library:env.in_library "type" typ) ~default:typ)
  in
  let in_library = Hashtbl.mem env.world.library.types own && not (is_hidden env.world ~library:env.in_library "type" own) in
  match Hashtbl.find_opt world.program.types own with
  | None when not in_library -> error pos "there is no type %s" typ
  | found -> (
      let key = Option.value found ~default:own in
      if is_foreign env.world key then error pos "%s" (opaque_words key);
      let d : declared = Hashtbl.find env.world.table key in
      match d.shape with
      | Cases all when List.mem_assoc name all ->
          let tag = Option.get (List.find_index (fun (case, _) -> case = name) all) in
          { type_name = key; type_params = d.params; tag; parts = List.assoc name all }
      | _ -> error pos "%s has no case %s" typ name)

and find_case_alone env pos name =
  match of_file env.world name with
  | Some (other, name) ->
      (match Hashtbl.find_opt other.program.cases name with Some case when is_foreign env.world case.type_name -> error pos "%s" (opaque_words case.type_name) | _ -> ());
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
      (* Of an opaque type that is imported by name. *)
      let has_it _ key found = match (Hashtbl.find env.world.table key).shape with Cases all when is_foreign env.world key && List.mem_assoc name all -> key :: found | _ -> found in
      List.iter (fun key -> error pos "%s" (opaque_words key)) (List.sort compare (Hashtbl.fold has_it env.world.program.types []));
      let ends full _ found = if split_name full |> fun (m, own) -> m <> "" && own = name && not (Hashtbl.mem env.world.library.hidden ("case " ^ full)) then full :: found else found in
      let others = List.sort compare (Hashtbl.fold ends env.world.library.cases []) in
      error pos "there is no case %s%s" name (instead (others @ elsewhere env.world "case" name))

(* What this side may know of a type: programs do not see the fields of a record of the library. *)
let seen_shape env name parts =
  match shape env.world.table name parts with
  | _ when is_foreign env.world name -> Basic
  | Types.Record _ when (not env.in_library) && (not env.world.helpers) && Hashtbl.mem env.world.library.types name -> Basic
  | shape -> shape

(* The library types whose fields the guide names. A program reads them, and makes such a value with a function. *)
let is_readable name = name = "date.Date"

let grows env name =
  is_foreign env.world name || ((not env.in_library) && Hashtbl.mem env.world.library.types name && not (List.mem name [ "Option"; "Result" ]))

let cover env = Cover.check ~grows:(grows env) ~name:(written env.world) env.world.table

let is_reached env = Cover.is_reached ~grows:(grows env) env.world.table

let cover_impossible env = Impossible.check ~grows:(grows env) ~is_foreign:(is_foreign env.world) ~name:(written env.world) env.world.table

(* The types that a record without a hint can have, if `fits` says yes: those that this file can name. *)
let seen_types env fits =
  let add key found = if fits (Hashtbl.find env.world.table key) then key :: found else found in
  let all table = Hashtbl.fold (fun _ key found -> add key found) table [] in
  let pub other = Hashtbl.fold (fun name key found -> match add key [] with [] -> found | one -> if is_pub other.program "type" name then one @ found else found) other.program.types [] in
  if env.in_library || env.world.helpers then List.filter (fun key -> add key [] <> []) (List.of_seq (Hashtbl.to_seq_keys env.world.table))
  else List.sort_uniq compare (all env.world.program.types @ List.concat_map pub (List.of_seq (Hashtbl.to_seq_values env.world.files)))

(* The others of the files that this one uses, also through others: those that it could name with one more `use`. *)
let unseen_types env fits =
  let seen = seen_types env fits in
  let could key declared found =
    if not (fits declared) then found else
    let file = fst (split_file key) in
    if file <> "" && file <> env.world.file && Hashtbl.mem env.world.reaches file && (not (Hashtbl.mem env.world.closed key)) && (not declared.opaque) && not (List.mem key seen) then key :: found
    else found
  in
  List.sort compare (Hashtbl.fold could env.world.table [])

(* ---- functions ---- *)

let library_function env id =
  if is_hidden env.world ~library:env.in_library "function" id then None else Hashtbl.find_opt env.world.library.functions id

(* sort for Array.sort, but fs.readText for that of a module, and report.total for that of another file *)
let short ~file id =
  match split_file id with
  | "", _ when Lexer.is_lower id.[0] && not (is_upper_name id) -> id
  | "", _ -> ( match String.rindex_opt id '.' with Some i -> String.sub id (i + 1) (String.length id - i - 1) | None -> id)
  | own, name -> if own = file then name else own ^ "." ^ name

(* May this file call the function of this name below this type? *)
let is_there env name key =
  let file = fst (split_file key) in
  (not env.in_library)
  && match Hashtbl.find_opt env.world.below (below_id key name) with Some (_, is_open) -> file = env.world.file || (is_open && Hashtbl.mem env.world.reaches file) | None -> false

(* Is this type its first argument? Then cents(price) is enough, else it needs the full name: Money.ofCents(250). *)
let is_about key (f : signature) = match List.map look f.ptypes with Con (first, _) :: _ -> first = key | _ -> false
let type_name env key = written env.world "type" key (plain key)

(* The types that have a function of this name below them which this file may call. *)
let types_with_own env name = List.sort compare (List.filter (is_there env name) (types_below env.world name))
let takes_first env name key = is_about key (fst (Hashtbl.find env.world.below (below_id key name)))

let library_types_with env name =
  let add full _ found =
    let i = String.length full - String.length name - 1 in
    if i > 0 && full.[i] = '.' && String.ends_with ~suffix:name full && is_upper_name (String.sub full 0 i) && library_function env full <> None then String.sub full 0 i :: found
    else found
  in
  Hashtbl.fold add env.world.library.functions []

(* Those where `name(value)` is enough, as this file writes them. *)
let types_with env name =
  let own = List.filter (takes_first env name) (types_with_own env name) in
  List.sort compare (library_types_with env name @ List.map (type_name env) own)

(* Is there one of types_with_own, and one of types_with? Each call of a function asks this, and in a large program a name such as `show` can stand below thousands of types. *)
let in_owners env name =
  match if env.in_library then Some (false, lazy (library_types_with env name <> [])) else Hashtbl.find_opt env.world.has_owners name with
  | Some found -> found
  | None ->
      (* The oldest first: those are in the files that most of the others use. *)
      let all = List.rev (types_below env.world name) in
      let found = (List.exists (is_there env name) all, lazy (List.exists (fun key -> is_there env name key && takes_first env name key) all || library_types_with env name <> [])) in
      Hashtbl.replace env.world.has_owners name found;
      found

let has_owner env name = fst (in_owners env name)

(* The function of this file, or that `use self.report (total)` brought here. *)
let own_function env name = if env.in_library then None else Hashtbl.find_opt env.world.program.functions name

let in_library_too env name = library_function env ("." ^ name) <> None || Lazy.force (snd (in_owners env name))

let of_library env name first =
  let of_type =
    match look first with
    | Con (key, _) when is_there env name key ->
        let f, _ = Hashtbl.find env.world.below (below_id key name) in
        if is_about key f then Some f else None
    | Con (head, _) -> library_function env (head ^ "." ^ name)
    | _ -> None
  in
  if of_type = None then library_function env ("." ^ name) else of_type

(* The function that `use std.fs (readText)` brought here. *)
let imported_function env name =
  if List.mem_assoc name env.locals then None
  else Option.bind (imported env.world ~library:env.in_library "function" name) (library_function env)

(* fs in fs.readText, if nothing else here has this name. *)
let is_module env m =
  (List.mem m modules || Hashtbl.mem env.world.files m)
  && (env.in_library || not (List.mem_assoc m env.locals || Hashtbl.mem env.world.program.functions m || Hashtbl.mem env.world.program.constants m))

(* Nothing has this name, as far as one can see without a type. *)
let is_nothing env name =
  (not env.in_library)
  && not (List.mem_assoc name env.locals || has env.world.program "value" name || imported_function env name <> None || in_library_too env name)

(* A value called `count` does not get in the way of the function `count(...)`. *)
let is_function_local env name =
  match List.assoc_opt name env.locals with
  | Some (_, ty) -> ( match look ty with Fun _ -> true | Unknown _ -> true | _ -> false)
  | None -> false
