(* What a place in a program can see: the names of the library, of its file and of the files that this one uses, and its locals.
   Looks names up and says when one is missing. Works out no types of expressions. *)

open Types
open Syntax
module T = Typed
module Names = Map.Make (String)

type signature = {
  id : string;
  tparams : string list;
  ptypes : ty list;
  result : ty;
  where : (string * string) list; (* group, parameter *)
  sizes : (limits list * limits) option; (* those of the parameters and of the result; None: there are none *)
  asks : string option; (* what a caller should see: "uses", or "requires" *)
}

type case = { type_name : string; type_params : string list; tag : int; parts : ty list }

(* Names of the library, or of one file of the program with the types of other files that stand alone in it. *)
type names = {
  functions : (string, signature) Hashtbl.t;
  constants : (string, string) Hashtbl.t; (* as it is written, and its name among those of all files *)
  types : (string, string) Hashtbl.t; (* as it is written, and as it stands in the table *)
  aliases : (string, alias) Hashtbl.t;
  hidden : (string, unit) Hashtbl.t; (* "type Row": without pub. Programs do not see it in the library, nor other files in a file *)
}

(* type Index [n] ← I64[0..<n]: `counted` is n, and `home` the file where it stands. *)
and alias = { aparams : string list; counted : string option; target : typ; home : world }

(* The files with a type that has a function of one name below it which others may call, and those where that takes a value of the type first. *)
and owners = { any : Below.set; first : Below.set }

(* What one file sees. All files of a program share the tables up to `closed`, `others`, `below`, `below_names` and `owners`. *)
and world = {
  table : Types.table;
  library : names;
  sources : (string, typ option * expr * pos * world) Hashtbl.t; (* constants, checked when somebody asks *)
  done_constants : (string, T.expr) Hashtbl.t;
  open_constants : string list ref;
  closed : (string, unit) Hashtbl.t; (* types of the program without pub, as they stand in the table *)
  file : string; (* report for report.tes, markdown@inline for one of a package, "" for the file that the compiler was given and for the library; markdown@ is all that a package offers *)
  program : names;
  offers : names; (* of a lib.tes: what others may use of this package *)
  others : (string, world Lazy.t) Hashtbl.t; (* all files so far. The names of one that is the same as before are made when somebody asks for the first of them, see Check *)
  files : (string, world Lazy.t) Hashtbl.t; (* those that stand in full somewhere in this one: `self.report`, and `markdown` for a package *)
  alone : (string, world Lazy.t) Hashtbl.t; (* those of the types in `program` that stand alone here, though another file declares them: which one *)
  below : (string, signature Lazy.t * bool) Hashtbl.t; (* side/Mark.name: the functions below the types of all files so far, and whether others may call them *)
  below_names : (string, string list) Hashtbl.t; (* the same by their names: for `name` all types that have one *)
  owners : (string, owners) Hashtbl.t; (* the same for each name: only the files *)
  own_below : (string, string list) Hashtbl.t; (* the types of this file that have a function of this name, also one that others may not call *)
  has_owners : (string, bool * bool) Hashtbl.t; (* has_owner and has_first below, for the names that somebody has asked for in this file: see Asked.once *)
  has_firsts : (string, bool * bool) Hashtbl.t;
  reaches : Below.t; (* this file and those that it uses, also through others: a value of their types can come here *)
  seen_fields : by_field option ref; (* of the types that this file can name: made when somebody first asks, see Records *)
  all_fields : by_field option ref; (* of all types *)
  helpers : bool; (* for tests of the library itself: nothing is hidden *)
}

(* For the name of a field all record types that have one. `among`: how many types there were, since a table is made anew when there are more,
   and for another file (`by`) or another program (`source`). *)
and by_field = { heard : bool (* Asked.once *); among : int; by : string; source : Types.table; having : (string, string list) Hashtbl.t; alike : (string, string list) Hashtbl.t Lazy.t (* see `shorter` *) }

type env = {
  world : world;
  in_library : bool;
  locals : (string * ty) Names.t; (* maps, since a function may have thousands of them *)
  written : string Names.t; (* the name in the program for each of the others *)
  tparams : string list; (* of the function around it *)
  given : (string * string) list;
  outside : (string * ty) Names.t; (* the names that were there when the present lambda or `for` began *)
  around : string; (* which of them it is, for messages *)
  owner : string; (* the type that this function stands below, or "" *)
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

(* How often the right side of an operator was looked at with a hint, in this definition. Such looks inside each other can double at each step.
   Not a Mistake, since no attempt may catch it. *)
let hints = ref 0
let most_hints = 5000

exception Too_many_hints of pos

let too_many_hints = "too many calls inside each other to find out which functions are meant; give this value a name and a type on a line of its own"

let rename name =
  incr local_count;
  Printf.sprintf "%s.%d" name !local_count

(* A name that stands in no program: messages do not show it. *)
let made what = rename ("?" ^ what)

(* The type of an expression, and the expression with it. `want` is the type that is wanted at this place, or an unknown one. *)
let expr env want e = env.expr env want e

(* Is the type not known here yet? Then a record and the case of a pattern need their full names; nothing is searched for. *)
let is_unknown ty = match look ty with Unknown _ -> true | _ -> false

let instantiate names = List.map (fun name -> (name, fresh ())) names

let bind env names =
  (* If a name stands twice, the first one counts. *)
  let add (name, (own, ty)) (locals, written) = (Names.add name (own, ty) locals, Names.add own name written) in
  let locals, written = List.fold_right add names (env.locals, env.written) in
  { env with locals; written }

let distinct names = List.fold_left (fun seen name -> if List.mem name seen then seen else seen @ [ name ]) [] names

(* ---- names of other files ---- *)

let is_hidden world ~library what name = (not library) && (not world.helpers) && Hashtbl.mem world.library.hidden (what ^ " " ^ name)

(* The name of a definition of this file among those of all files. *)
let own_id_in file name = if file = "" then name else file ^ "/" ^ name
let own_id world name = own_id_in world.file name

(* The functions that can say how a type looks as JSON. *)
let is_json name = name = "toJson" || name = "fromJson"

(* What a program calls to read a table straight into its own type. *)
let reads_tables name = List.mem name [ "fromCsv"; "fromCsvStrict"; "fromCsvRows"; "fromCsvEach" ]

(* What stands below a type and counts in all files without pub, since nobody calls it by its name there. *)
let counts_everywhere name = is_json name || is_unnamed name

(* The sign as a program writes it. *)
let sign_text name =
  let name = if String.starts_with ~prefix:"…" name then String.sub name 3 (String.length name - 3) else name in
  if name = operator FloorDiv then "//" else if name = own_negative then "-" else name

(* Money.cents and self.report.total, or for what has no name of its own the way it is written. *)
let title ?(full = false) id =
  let id =
    if package_of id <> "" then shown id
    else
    match split_file id with
    | "", _ -> in_std (without_mark id)
    (* A type with pub stands alone. *)
    | _, own when (not full) && is_upper_name own -> plain id
    | _ -> in_full id
  in
  (* .toJson, which the library writes for each type. *)
  let id = if String.starts_with ~prefix:"." id then String.sub id 1 (String.length id - 1) else id in
  if is_rule id then "the rule of " ^ String.sub id 0 (String.length id - String.length (rule_id "")) else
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

let function_below world key name = Option.map (fun (f, _) -> Lazy.force f) (Hashtbl.find_opt world.below (below_id key name))

(* What stands below this type for a sign. *)
let own_operator env name ty = match look ty with Con (key, _) when not env.in_library -> function_below env.world key name | _ -> None

(* The file of another package, or all that it offers. *)
let package_file world file = match split_package file with "", _ -> None | package, _ -> if package = fst (split_package world.file) then None else Some package
let is_offer world = String.ends_with ~suffix:(String.make 1 package_sign) world.file
let own_file file = snd (split_package file)

let in_file world = if world.file = "" then "" else Printf.sprintf " in %s.tes" (own_file world.file)

(* `what`: type or value. *)
let has names what name =
  match what with
  | "type" -> Hashtbl.mem names.types name || Hashtbl.mem names.aliases name
  | _ -> Hashtbl.mem names.functions name || Hashtbl.mem names.constants name

let is_pub names what name = has names what name && not (Hashtbl.mem names.hidden (what ^ " " ^ name))

let types_below_unheard world name = Option.value ~default:[] (Hashtbl.find_opt world.below_names name)

(* Only messages need all of them. For whoever has no mistake it matters whether there is one, and one that takes the type first. *)
let types_below world name = Asked.owner name; Asked.first name; types_below_unheard world name

(* Of a file: may another one that has no mistake see nothing of this definition? Those without pub, but toJson, fromJson and the look in a text. A constant without a type gets that of its
   value, and so any function of its file can matter to others. *)
let is_unseen definitions =
  let is_open = List.exists (function Constant { annotation = None; _ } -> true | _ -> false) definitions in
  function Function { pub; name; _ } -> not (pub || is_open || counts_everywhere (snd (split_name name))) | _ -> false

(* Is this type its first argument? Then cents(price) is enough, else it needs the full name: Money.ofCents(250). *)
let is_about key (f : signature) = match List.map look f.ptypes with Con (first, _) :: _ -> first = key | _ -> false

(* `f` stands below the type `key`, and is called `name` there. `takes_it`: see is_about; known also if nobody has made the signature yet. *)
let stands_below world key name f ~takes_it is_open =
  let id = below_id key name and file = fst (split_file key) in
  if not (Hashtbl.mem world.below id) then (
    Hashtbl.replace world.below_names name (key :: types_below_unheard world name);
    if file = world.file then Hashtbl.replace world.own_below name (key :: Option.value ~default:[] (Hashtbl.find_opt world.own_below name)));
  if is_open then (
    let owners =
      match Hashtbl.find_opt world.owners name with
      | Some found -> found
      | None -> let made = { any = Below.empty (); first = Below.empty () } in Hashtbl.replace world.owners name made; made
    in
    Below.add owners.any world.reaches file;
    if takes_it then Below.add owners.first world.reaches file);
  Hashtbl.replace world.below id (f, is_open)

let need_pub other pos what name =
  if is_offer other then (
    if not (has other.program what name) then
      let package = fst (split_package other.file) in
      error pos "the package %s offers no %s %s; all that it offers stands in its src/lib.tes" package what name)
  else
  if not (has other.program what name) then
    let is_below key = fst (split_file key) = other.file in
    let types = if what <> "value" then [] else List.sort compare (List.filter is_below (types_below other name)) in
    if types = [] then error pos "there is no %s %s in %s.tes" what name (own_file other.file)
    else error pos "%s stands below a type in %s.tes; with its full name it is %s" name (own_file other.file) (String.concat " or " (List.map (fun key -> Printf.sprintf "%s.%s" (plain key) name) types))
  else if not (is_pub other.program what name) then error pos "%s has no pub in %s.tes, so other files cannot use it" name (own_file other.file)

(* The file and the name in it, for self.report.Row. *)
let of_file world name = match split_name name with m, own -> Option.map (fun other -> (Lazy.force other, own)) (Hashtbl.find_opt world.files m)

(* The name of a file in front of what stands in it, or of the package if it is one of another. *)
let file_word world file =
  let package = fst (split_package file) in
  if package <> fst (split_package world.file) then package else "self." ^ own_file file

(* Types with pub stand alone in their package; std.date.Date for one of the library. *)
let type_word world key =
  if not (String.contains key '/') then Types.in_std (without_mark key) else if package_of key <> fst (split_package world.file) then shown key else plain key

(* cli.Exit for std.cli.Exit, as the library calls it. *)
let of_std name = if String.starts_with ~prefix:"std." name then String.sub name 4 (String.length name - 4) else name

(* And back, as a program writes it. *)
let in_std = Types.in_std

(* A name that is not here, but in a file that this one uses or in a module of the library. *)
let elsewhere world what name =
  let own = List.sort compare (Hashtbl.fold (fun m (lazy other) found -> if is_pub other.program what name then (m ^ "." ^ name) :: found else found) world.files []) in
  let in_library m =
    let full = m ^ "." ^ name in
    let there = if what = "type" then Hashtbl.mem world.library.types full else Hashtbl.mem world.library.functions full in
    if there && not (Hashtbl.mem world.library.hidden ((if what = "type" then "type " else "function ") ^ full)) then Some (in_std full) else None
  in
  own @ List.filter_map in_library modules

(* `taken`: what has the name of the package in front of this one here, so that money.cents would be a field of it. The others come first. *)
let instead ?(taken = fun _ -> None) all =
  let free, others = List.partition (fun full -> taken full = None) all in
  let one full = match taken full with Some what -> Printf.sprintf "%s, and give the %s %s another name" full what (List.hd (String.split_on_char '.' full)) | None -> full in
  match free @ others with [] -> "" | _ -> "; write " ^ String.concat ", or " (List.filter (( <> ) "") (String.concat " or " free :: List.map one others))

(* money.cents where a value has the name money. *)
let taken_by_local locals full = if Names.mem (List.hd (String.split_on_char '.' full)) locals then Some "value" else None

(* The values around a function or a value that is nowhere: Files looks for it in the packages, and knows only the place. Not for a type: money.Amount means the package,
   whatever has the name money. *)
let locals_at : (pos, (string * ty) Names.t) Hashtbl.t = Hashtbl.create 16
let note_locals env pos = if not (Names.is_empty env.locals) then Hashtbl.replace locals_at pos env.locals

let file_is world key name =
  match Hashtbl.find_opt world.program.types name with Some own -> own = key | None -> not (Hashtbl.mem world.closed key || Hashtbl.mem world.library.types name)

(* The way this file writes a type, or a case of it in a pattern. One with pub stands alone, unless the library has its name. *)
let written world what key name =
  match split_file key with
  | "", _ -> in_std name
  | _ when what = "case" -> name
  | file, _ -> if package_of key = fst (split_package world.file) && file_is world key name then name else file_word world file ^ "." ^ name

(* The type of a first argument, for the words of other languages. *)
let first_word ty = match look ty with Con (key, _) -> key | Unknown _ | Var _ -> "" | Tuple _ | Fun _ -> "?"

(* Whoever writes a name of another language gets an answer behind the message. Files gives it, if no package has such a name: so the words are nothing that this file or the
   machine code depends on. `instead`: the message in front of an answer, if that is another one. *)
type question = { message : string; instead : string; word : string; first : string; is_there : bool }

let questions : (pos, question) Hashtbl.t = Hashtbl.create 16

let ask_words pos ?instead ?(first = "") ?(is_there = false) word message =
  Hashtbl.replace questions pos { message; instead = Option.value ~default:message instead; word; first; is_there };
  error pos "%s" message

let no_module ?(name = "") pos = function
  | "math" -> error pos "there is no module std.math; functions such as sin, exp and ln need no module: sin(x). π is F64.pi"
  | m -> ask_words pos (m ^ "." ^ name) ~instead:("there is no module std." ^ m) (Printf.sprintf "there is no module std.%s, or it is not built yet" m)

(* Of a name with a module in front: may it stand here? *)
let need_full ~library pos name =
  match split_name name with
  | "", _ -> ()
  | m, _ when library || (of_std m <> m && List.mem (of_std m) modules) -> ()
  | m, own when of_std m <> m -> no_module ~name:own pos (of_std m)
  | m, _ when List.mem m modules -> ask_words pos name ~instead:("there is no " ^ name) (Printf.sprintf "there is no %s; its full name is std.%s" name name)
  | m, own when is_upper_name own -> ask_words pos name ~instead:("there is no " ^ name) (Printf.sprintf "there is no module %s; a type of a file of your own stands alone, as %s, and a case behind its type" m own)
  | m, own -> ask_words pos name ~instead:("there is no " ^ name) (Printf.sprintf "there is no module %s; for a file of your own write self.%s.%s" m m own)

(* ---- cases and types ---- *)

(* An opaque type of another file: this one does not see what is in it. *)
let is_foreign world key = is_opaque world.table key && fst (split_file key) <> world.file
let opaque_words world key =
  match package_of key with
  | package when package = fst (split_package world.file) -> Printf.sprintf "%s is opaque: only %s.tes knows what is in it" (plain key) (own_file (fst (split_file key)))
  | package -> Printf.sprintf "%s is opaque: only the package %s knows what is in it" (shown key) package
let no_record env ty = match look ty with Con (key, _) when is_foreign env.world key -> opaque_words env.world key
  | _ -> show ty ^ " is no record"

(* The case of this type with this name. *)
let case_in table key name =
  match Hashtbl.find_opt table key with
  | Some { shape = Cases all; params; _ } ->
      Option.map (fun tag -> { type_name = key; type_params = params; tag; parts = snd (List.nth all tag) }) (List.find_index (fun (case, _) -> case = name) all)
  | _ -> None

(* These stand without their type wherever they are made. So does the only case of a type, if both have the same name: Cents(250). *)
let always_short = [ ("Some", "Option"); ("None", "Option"); ("Ok", "Result"); ("Err", "Result") ]

(* Edge.Skip: the type and the case. shapes.Dot has no type in front, only a file. *)
let split_case name =
  match String.rindex_opt name '.' with
  | Some i when is_upper_name (String.sub name 0 i) -> Some (String.sub name 0 i, String.sub name (i + 1) (String.length name - i - 1))
  | _ -> None

(* The type that this name means here, as it stands in the table. None: there is none. *)
let rec type_key env pos typ =
  let world, own =
    match of_file env.world typ with
    | Some (other, own) -> if has other.program "type" own then need_pub other pos "type" own; (other, own)
    | None -> (env.world, of_std typ)
  in
  match (Hashtbl.find_opt world.program.types own, Hashtbl.find_opt world.program.aliases own) with
  | Some key, _ -> Some key
  | None, Some { target = { t = TName (target, _); _ }; home; _ } -> type_key { env with world = home } pos target
  | None, _ when world == env.world && Hashtbl.mem env.world.library.types own && not (is_hidden env.world ~library:env.in_library "type" own) -> Some own
  | None, _ -> None

(* How this file gets a value of an opaque type, which it calls `typ`: a function with pub in the file of that type, one that needs no such value itself. *)
let giver env key typ =
  let file = fst (split_file key) in
  let rec has ty = match look ty with Con (name, parts) -> name = key || List.exists has parts | Tuple parts -> List.exists has parts | Fun (params, result) -> List.exists has (result :: params) | _ -> false in
  let is_it ty = match look ty with Con (name, _) -> name = key | _ -> false in
  let one place name (f : signature) found =
    let add wrapped behind = ((wrapped, place, name), Printf.sprintf "; %s(%s) gives one%s" name (if f.ptypes = [] then "" else "…") behind) :: found in
    if List.exists has f.ptypes then found
    else
      match look f.result with
      | Con (name, _) when name = key -> add 0 ""
      | Con ("Option", [ inner ]) when is_it inner -> add 1 ", in an Option"
      | Con ("Result", inner :: _) when is_it inner -> add 1 ", in a Result"
      | _ -> found
  in
  let start = below_id key "" in
  let below id (f, is_open) found =
    if not (is_open && String.starts_with ~prefix:start id) then found
    else
      let name = String.sub id (String.length start) (String.length id - String.length start) in
      if counts_everywhere name then found else one 0 (typ ^ "." ^ name) (Lazy.force f) found
  in
  let own name (f : signature) found = if fst (split_file f.id) = file then one 1 name f found else found in
  let found = Hashtbl.fold own env.world.program.functions (Hashtbl.fold below env.world.below []) in
  let found =
    let word = file_word env.world file in
    match (Hashtbl.find_opt env.world.files word, Hashtbl.find_opt env.world.alone (plain key)) with
    | Some (lazy other), _ | None, Some (lazy other) -> Hashtbl.fold (fun name f found -> if is_pub other.program "value" name && fst (split_file f.id) = file then one 1 (word ^ "." ^ name) f found else found) other.program.functions found
    | None, None -> found
  in
  match List.sort compare found with (_, words) :: _ -> words | [] -> ""

(* `by`: how the file calls the type, where it tries to make such a value. *)
let need_seen ?by env pos key = if is_foreign env.world key then error pos "%s%s" (opaque_words env.world key) (match by with Some typ -> giver env key typ | None -> "")

(* Has this file a type of its own with the name of one of the library? Then that one has no name here. *)
let hides env typ = (not env.in_library) && has env.world.program "type" typ

(* All types with this case, as this file writes them: those of the program, and those of the library. *)
let types_with_case env name =
  let has key = (not (is_foreign env.world key)) && case_in env.world.table key name <> None in
  let own = if env.in_library then [] else Hashtbl.fold (fun typ key found -> if has key then (typ, key) :: found else found) env.world.program.types [] in
  let of_other _ (lazy other) found =
    Hashtbl.fold (fun typ key found -> if has key && is_pub other.program "type" typ && not (List.exists (fun (_, one) -> one = key) own) then (written env.world "type" key typ, key) :: found else found) other.program.types found
  in
  let files = if env.in_library then [] else Hashtbl.fold of_other env.world.files [] in
  let library = Hashtbl.fold (fun typ key found -> if has key && not (is_hidden env.world ~library:env.in_library "type" typ || hides env typ) then (in_std typ, key) :: found else found) env.world.library.types [] in
  (List.sort compare (own @ files), List.sort compare library)

let the_cases table key =
  let names = match (Hashtbl.find table key).shape with Cases all -> List.map fst all | _ -> [] in
  match List.rev (if List.length names > 12 then List.filteri (fun i _ -> i < 12) names @ [ "others" ] else names) with
  | [ one ] -> "its only case is " ^ one
  | last :: others -> Printf.sprintf "its cases are %s and %s" (String.concat ", " (List.rev others)) last
  | [] -> "it has none"

(* Edge.Skip or Side.Skip, but money.Cents if that is the only case of this type. Of a type in another file of the package it is Cents.Cents, whether this file names the type elsewhere or not. *)
let ways env own types =
  let is_short typ key = String.contains typ '.' || (Hashtbl.find_opt env.world.program.types typ = Some key && not (Hashtbl.mem env.world.alone typ)) in
  let one (typ, key) = match (Hashtbl.find env.world.table key).shape with Cases [ (case, _) ] when case = snd (split_name typ) && is_short typ key -> typ | _ -> typ ^ "." ^ own in
  String.concat " or " (List.map one types)

(* How this file makes the case `own` of the type that is wanted, if that has one. *)
let wanted_way env want own =
  match Option.map look want with
  | Some (Con (key, _)) when case_in env.world.table key own <> None && not (is_foreign env.world key) -> (
      let mine, library = types_with_case env own in
      match (List.find_opt (fun (_, other) -> other = key) (mine @ library), split_file key) with
      | Some one, _ -> Some (ways env own [ one ])
      | None, ("", _) -> None
      | None, (_, typ) -> if Hashtbl.mem env.world.closed key then None else Some (ways env own [ (typ, key) ]))
  | _ -> None

(* type Row ← Array Shape. *)
let is_second_name env typ = match of_file env.world typ with Some (other, own) -> Hashtbl.mem other.program.aliases own | None -> Hashtbl.mem env.world.program.aliases typ

let case_of_type env ?want ?(making = false) pos typ name =
  match type_key env pos typ with
  | None when is_second_name env typ -> error pos "%s has no cases" typ
  | None -> (match of_file env.world typ with Some _ -> () | None -> need_full ~library:env.in_library pos typ); error pos "there is no type %s%s" typ (instead (match wanted_way env want name with Some way -> [ way ] | None -> List.map (fun full -> full ^ "." ^ name) (elsewhere env.world "type" typ)))
  | Some key -> (
      need_seen ?by:(if making then Some typ else None) env pos key;
      match (case_in env.world.table key name, (Hashtbl.find env.world.table key).shape) with
      | Some case, _ -> case
      | None, Cases _ -> error pos "%s has no case %s; %s" typ name (the_cases env.world.table key)
      | None, _ -> error pos "%s has no cases" typ)

(* The only case of a type with the same name: Cents, or money.Cents for that of another file. Not Cents for a type of another file that only stands alone here:
   whoever adds one somewhere, or names it in another function, would change what this line means. *)
let only_case ~making env pos name =
  match type_key env pos name with
  | None -> None
  | Some key -> (
      let own = snd (split_name name) in
      match (Hashtbl.find env.world.table key).shape with
      | Cases [ (case, _) ] when case = own && not (Hashtbl.mem env.world.alone name) -> need_seen ?by:(if making then Some name else None) env pos key; case_in env.world.table key own
      | _ -> None)

let short_case ?(making = false) env pos name = match List.assoc_opt name always_short with Some key -> case_in env.world.table key name | None -> only_case ~making env pos name

(* A field as it stands in a record: in quotes if it is no name. *)
let field_text name =
  let is_first c = ('a' <= c && c <= 'z') || c = '_' in
  let is_name c = is_first c || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') in
  if name <> "" && name <> "_" && is_first name.[0] && String.for_all is_name name && not (List.mem name Spelling.reserved) then name else quoted name

(* How a record with these fields is written, without its values. *)
let blank fields =
  let all = List.map (fun field -> field_text field ^ ": …") fields in
  "⟨" ^ String.concat ", " (if List.length all > 6 then List.filteri (fun i _ -> i < 6) all @ [ "…" ] else all) ^ "⟩"

(* For Input(…), … → Input and Input.from(…), where Input is a record type whose fields are seen here: the way to write one. *)
let record_words env key name =
  let hidden = is_foreign env.world key || ((not env.in_library) && Hashtbl.mem env.world.library.types key) in
  let declared : declared = Hashtbl.find env.world.table key in
  match declared.shape with
  | Record fields when not hidden ->
      Some (Printf.sprintf "%s is a record type: write %s%s" name name (blank (List.map fst fields)))
  | _ -> None

let no_case ?(making = false) env pos name =
  let own = snd (split_name name) in
  (* Of an opaque type that this file names. *)
  let has_it typ key found = if is_foreign env.world key && case_in env.world.table key own <> None then (key, typ) :: found else found in
  List.iter (fun (key, typ) -> need_seen ?by:(if making then Some typ else None) env pos key) (List.sort compare (Hashtbl.fold has_it env.world.program.types []));
  (match of_file env.world name with
  | Some (other, _) -> List.iter (fun (typ, key) -> need_seen ?by:(if making then Some ((if is_offer other then file_word env.world other.file else own_file other.file) ^ "." ^ typ) else None) env pos key; need_pub other pos "type" typ) (List.sort compare (Hashtbl.fold (fun typ key found -> if case_in env.world.table key own <> None then (typ, key) :: found else found) other.program.types []))
  | None -> need_full ~library:env.in_library pos name);
  match type_key env pos name with
  | Some key when is_foreign env.world key -> error pos "%s%s" (opaque_words env.world key) (if making then giver env key name else "")
  | Some key when (match (Hashtbl.find env.world.table key).shape with Cases _ -> true | _ -> false) -> error pos "%s is a type; %s" name (the_cases env.world.table key)
  | Some key when record_words env key name <> None -> error pos "%s" (Option.get (record_words env key name))
  | _ -> ( match of_file env.world name with Some (other, own) -> if is_offer other then need_pub other pos "case" own; error pos "there is no case %s in %s.tes" own (own_file other.file) | None -> error pos "there is no case %s" name)

(* A case where it is made: Skip, if `want`, the type that is wanted there, has it. That alone decides, whatever other types have a Skip. If nothing says
   the type, its name stands in front, as in Edge.Skip; only Some, None, Ok, Err and the only case of a type with the same name do without. `behind`: what
   it holds, for the message. *)
let find_case env ?want ?(behind = fun () -> "") pos name =
  match split_case name with
  | Some (typ, own) -> case_of_type env ?want ~making:true pos typ own
  | None -> (
      let front, own = split_name name in
      let wanted =
        match Option.map look want with
        | Some (Con (key, _)) when front = "" && not (is_foreign env.world key) -> case_in env.world.table key own
        | _ -> None
      in
      match wanted with
      | Some case -> case
      | None -> (
          match short_case ~making:true env pos name with
          | Some case -> case
          | None -> (
              let mine, library = types_with_case env own in
              match (Option.map look want, mine @ library) with
              (* A misspelled one, or one of another type. *)
              | Some (Con (key, _)), _ when front = "" && (not (is_foreign env.world key)) && (match Hashtbl.find_opt env.world.table key with Some { shape = Cases _; _ } -> not (is_kinds key || key = "Option" || key = "Result") | _ -> false) ->
                  error pos "%s has no case %s; %s" (written env.world "type" key (plain key)) own (the_cases env.world.table key)
              | _, [] -> no_case ~making:true env pos name
              | Some (Con (key, _)), all when List.exists (fun (_, one) -> one = key) all -> error pos "write %s: the type that is wanted is known here" own
              | (None | Some (Unknown _ | Var _)), all ->
                  let full (typ, key) = ways env own [ (typ, key) ] ^ behind () in
                  error pos "nothing here says the type of this case; write %s" (String.concat " or " (List.map full all))
              | Some ty, all -> error pos "expected %s; %s is a case of %s" (show ty) name (String.concat " and " (List.map fst all)))))

(* A case in a pattern for a value of type `ty`: Skip, and Edge.Skip too. The known type decides; if it is not known yet, the
   full name has to stand there. *)
let find_case_in_pattern env pos ty name =
  match split_case name with
  | Some (typ, own) -> case_of_type env pos typ own
  | None -> (
      let front, own = split_name name in
      let ask all = error pos "the type of this value is not known here; write %s" (String.concat " or " (List.map (fun (typ, _) -> typ ^ "." ^ own) all)) in
      let by_name () =
        let mine, library = types_with_case env own in
        match (short_case env pos name, if mine = [] then library else mine) with
        (* Some, or Cents as the only case of Cents: that is its full name, also if other types have such a case. *)
        | Some case, _ -> case
        | None, [] -> no_case env pos name
        (* Never a search: another type with this case, added somewhere, would change what a good program means or stop it. *)
        | None, _ when is_unknown ty -> ask (mine @ library)
        (* From here on it is a mistake: what fits says which. *)
        | None, [ (_, key) ] -> Option.get (case_in env.world.table key own)
        | None, _ -> error pos "%s has no case %s" (show ty) own
      in
      match look ty with
      | Con (key, _) when (match Hashtbl.find_opt env.world.table key with Some { shape = Cases _; _ } -> not (is_kinds key) | _ -> false) -> (
          need_seen env pos key;
          match case_in env.world.table key own with
          (* Ok for an Option: what fits says how to get there. *)
          | None when front = "" && List.mem_assoc own always_short -> by_name ()
          | None -> error pos "%s has no case %s; %s" (show ty) own (the_cases env.world.table key)
          | Some case when front = "" -> case
          (* As it is made: money.Cents(250). *)
          | Some case -> ( match short_case env pos name with Some other when other.type_name = key -> case | _ -> error pos "write %s: the type of this value is known here" own))
      | _ -> by_name ())

(* What this side may know of a type: programs do not see the fields of a record of the library, unless its rule says all that its functions rely on, as with date.Date. *)
let seen_shape env name parts =
  match shape env.world.table name parts with
  | _ when is_foreign env.world name -> Basic
  | Types.Record _ when (not env.in_library) && (not env.world.helpers) && Hashtbl.mem env.world.library.types name && not (is_ruled env.world.table name) -> Basic
  | shape -> shape

let is_readable = Common.is_readable

(* What ⟨..old, field: …⟩ sees of a type. A command is the only one of the library without a rule that a program may change, all but its program: that name is what somebody has allowed. *)
let command = "process.Command"
let changed_shape env name parts = if name = command then shape env.world.table name parts else seen_shape env name parts

let grows env name =
  is_foreign env.world name || ((not env.in_library) && Hashtbl.mem env.world.library.types name && not (List.mem name [ "Option"; "Result"; "csv.RowsError"; "process.Error"; "task.Ending" ]))

let cover env = Cover.check ~grows:(grows env) ~name:(written env.world) env.world.table

let is_reached env = Cover.is_reached ~grows:(grows env) env.world.table

let cover_impossible env = Impossible.check ~grows:(grows env) ~is_foreign:(is_foreign env.world) ~name:(written env.world) env.world.table

(* The types that a record without a hint can have: those that this file can name. Not those of a file that only stands in full somewhere: else a line in one function would
   change what the record in another one is. *)
let seen_types env =
  let all table = Hashtbl.fold (fun _ key found -> key :: found) table [] in
  if env.in_library || env.world.helpers then List.of_seq (Hashtbl.to_seq_keys env.world.table)
  else List.sort_uniq compare (List.filter (fun key -> not (Hashtbl.mem env.world.alone (plain key)) || fst (split_file key) = env.world.file) (all env.world.program.types))

(* A word, and what is left of it without one of its letters. Two words that differ by one letter, or in which two have changed places, have one of these in common. *)
let shorter word =
  let rec go i found =
    if i >= String.length word then found
    else
      let next = i + Uchar.utf_decode_length (String.get_utf_8_uchar word i) in
      go next ((String.sub word 0 i ^ String.sub word next (String.length word - next)) :: found)
  in
  List.sort_uniq compare (word :: go 0 [])

(* There can be thousands of types and hundreds of such records, so nothing goes through all types for one record. *)
let by_field kept env keys =
  let among = Hashtbl.length_unheard env.world.table in
  match !kept with
  | Some made when made.among = among && made.by = env.world.file && made.source == env.world.table && (made.heard || not (Asked.is_for_signature ())) -> made
  | _ ->
      let having = Hashtbl.create 64 in
      let add key =
        match (Hashtbl.find env.world.table key).shape with
        | Record fields -> List.iter (fun (field, _) -> Hashtbl.replace having field (key :: Option.value ~default:[] (Hashtbl.find_opt having field))) fields
        | _ -> ()
      in
      List.iter add (keys ());
      let alike =
        lazy
          (let all = Hashtbl.create 64 in
           Hashtbl.iter (fun field _ -> List.iter (fun part -> Hashtbl.replace all part (field :: Option.value ~default:[] (Hashtbl.find_opt all part))) (shorter field)) having;
           all)
      in
      let made = { heard = Asked.is_for_signature (); among; by = env.world.file; source = env.world.table; having; alike } in
      kept := Some made;
      made

let seen_fields env = by_field env.world.seen_fields env (fun () -> seen_types env)
let all_fields env = by_field env.world.all_fields env (fun () -> List.of_seq (Hashtbl.to_seq_keys env.world.table))

(* These fields, each with the types that have it: the one that the fewest have comes first. *)
let rarest_first (table : by_field) mine =
  let one field = let types = Option.value ~default:[] (Hashtbl.find_opt table.having field) in (List.length types, field, types) in
  List.map (fun (_, _, types) -> types) (List.sort (fun (n, a, _) (m, b, _) -> compare (n, a) (m, b)) (List.map one mine))

(* The types with just these fields, which are in order. *)
let just_these env table mine =
  let fits key = match (Hashtbl.find env.world.table key).shape with Record fields -> List.compare_lengths fields mine = 0 && List.sort compare (List.map fst fields) = mine | _ -> false in
  match rarest_first table mine with types :: _ -> List.filter fits types | [] -> List.filter fits (seen_types env)

(* The others of the files that this one uses, also through others: those that it could name. *)
let unseen_types env mine =
  let could key =
    let file = fst (split_file key) in
    file <> "" && file <> env.world.file && Below.has env.world.reaches file && (not (Hashtbl.mem env.world.closed key)) && not (Hashtbl.find env.world.table key).opaque
  in
  match List.filter could (just_these env (all_fields env) mine) with
  | [] -> []
  | all -> let seen = just_these env (seen_fields env) mine in List.sort compare (List.filter (fun key -> not (List.mem key seen)) all)

(* ---- functions ---- *)

let library_function env id =
  if is_hidden env.world ~library:env.in_library "function" id then None else Hashtbl.find_opt env.world.library.functions id

(* sort for Array.sort, but std.fs.readText for that of a module, and self.report.total for that of another file. What stands below a type of that is Row.name. *)
let short ~file id =
  match split_file id with
  | "", _ when Spelling.is_lower id.[0] && not (is_upper_name id) -> in_std id
  | "", _ -> ( match String.rindex_opt id '.' with Some i -> String.sub id (i + 1) (String.length id - i - 1) | None -> id)
  | own, name ->
      let package = fst (split_package own) in
      if package <> fst (split_package file) then package ^ "." ^ name
      else if own = file || is_upper_name name then name else Printf.sprintf "self.%s.%s" (own_file own) name

(* The name of a function in what it promises, which is also said where the program stops: total, but p.total for one of a package. *)
let name_in_promise id =
  let file = fst (split_file id) in
  match fst (split_package file) with "" -> short ~file id | package -> package ^ "." ^ short ~file id

(* `total requires n > 0` where another file reads it: self.report.total requires n > 0. *)
let seen_from ~file id words =
  let own = name_in_promise id in
  if String.starts_with ~prefix:(own ^ " ") words then short ~file id ^ String.sub words (String.length own) (String.length words - String.length own) else words

(* May this file call the function of this name below this type? *)
let is_there env name key =
  let file = fst (split_file key) in
  let is_own = file = env.world.file in
  (* First whether it can be seen at all, else this file would hang on all that have such a name. *)
  (not env.in_library) && (is_own || Below.has env.world.reaches file)
  && match Hashtbl.find_opt env.world.below (below_id key name) with Some (_, is_open) -> is_own || is_open | None -> false

let type_name env key = written env.world "type" key (plain key)

(* The types that have a function of this name below them which this file may call. *)
let types_with_own env name = List.sort compare (List.filter (is_there env name) (types_below env.world name))
let takes_first env name key = is_about key (Lazy.force (fst (Hashtbl.find env.world.below (below_id key name))))

(* The functions of the library by what stands behind their last dot: made once, since each file asks for each of its names. The table only grows, while the library itself is
   checked. *)
let by_last_name : ((string, signature) Hashtbl.t * int * (string, string) Hashtbl.t) option ref = ref None

let library_by_last_name functions =
  match !by_last_name with
  | Some (known, n, found) when known == functions && n = Hashtbl.length functions -> found
  | _ ->
      let found = Hashtbl.create 1024 in
      let add full _ = match String.rindex_opt full '.' with Some i when i > 0 -> Hashtbl.add found (String.sub full (i + 1) (String.length full - i - 1)) full | _ -> () in
      Hashtbl.iter add functions;
      by_last_name := Some (functions, Hashtbl.length functions, found);
      found

let library_types_with env name =
  let own full =
    let own = String.sub full 0 (String.length full - String.length name - 1) in
    if is_upper_name own && library_function env full <> None then Some own else None
  in
  List.filter_map own (Hashtbl.find_all (library_by_last_name env.world.library.functions) name)

(* Those where `name(value)` is enough, as this file writes them. *)
let types_with env name =
  let own = List.filter (takes_first env name) (types_with_own env name) in
  List.sort compare (library_types_with env name @ List.map (type_name env) own)

(* Is there one of types_with_own, and one of types_with? Each call of a function asks this, and in a large program a name such as `show` can stand below thousands of types: to go
   through them for each file cost 8 times as much for 4 times the files (bn-3m0r).
   `make` of a type with a rule stands in `below` alone, so it does not count here. That changes nothing: the library has a make, too. *)
let own_with env name = Option.value ~default:[] (Hashtbl.find_opt env.world.own_below name)

let has_owner env name =
  (not env.in_library)
  && Asked.once env.world.has_owners name (fun () ->
         own_with env name <> []
         || (Asked.owner name;
             match Hashtbl.find_opt env.world.owners name with Some { any; _ } -> Below.has_one_of env.world.reaches any | None -> false))

let has_first env name =
  if env.in_library then library_types_with env name <> []
  else
    Asked.once env.world.has_firsts name (fun () ->
        library_types_with env name <> []
        || List.exists (takes_first env name) (own_with env name)
        || (Asked.first name;
            match Hashtbl.find_opt env.world.owners name with Some { first; _ } -> Below.has_one_of env.world.reaches first | None -> false))

(* The function of this file. *)
let own_function env name = if env.in_library then None else Hashtbl.find_opt env.world.program.functions name

let in_library_too env name = library_function env ("." ^ name) <> None || has_first env name

let of_library env name first =
  let of_type =
    match look first with
    | Con (key, _) when is_there env name key ->
        let f = Option.get (function_below env.world key name) in
        if is_about key f then Some f else None
    | Con (head, _) -> library_function env (head ^ "." ^ name)
    | _ -> None
  in
  if of_type = None then library_function env ("." ^ name) else of_type

(* std.fs, self.report and the package markdown. The library writes fs.readText, and in a program that says what the full name is, if nothing else has this name. *)
let is_module env m =
  in_root m || ((List.mem m modules || Hashtbl.mem env.world.files m) && (env.in_library || not (Names.mem m env.locals || Hashtbl.mem env.world.program.functions m || Hashtbl.mem env.world.program.constants m)))

(* Nothing has this name, as far as one can see without a type. *)
let is_nothing env name =
  (not env.in_library)
  && not (Names.mem name env.locals || has env.world.program "value" name || in_library_too env name)

(* A value called `count` does not get in the way of the function `count(...)`. *)
let is_function_local env name =
  match Names.find_opt name env.locals with
  | Some (_, ty) -> ( match look ty with Fun _ -> true | Unknown _ -> true | _ -> false)
  | None -> false
