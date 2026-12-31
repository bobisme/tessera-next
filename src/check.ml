(* A whole program: the library first, then the files, each behind those that it uses. Gives the checked program or all mistakes. *)

open Types
open Syntax
open Scope
open Type_names
open Definitions
open Declarations
module T = Typed

(* The library, checked: once, however many programs a process looks at. The tests look at hundreds. *)
let check_library text =
  let world =
    {
      table = Hashtbl.create 32;
      library = new_names ();
      program = new_names ();
      offers = new_names ();
      sources = Hashtbl.create 16;
      done_constants = Hashtbl.create 16;
      open_constants = ref [];
      others = Hashtbl.create 1;
      closed = Hashtbl.create 1;
      file = "";
      files = Hashtbl.create 1;
      alone = Hashtbl.create 1;
      below = Hashtbl.create 16;
      below_names = Hashtbl.create 16;
      owners = Hashtbl.create 16;
      own_below = Hashtbl.create 1;
      has_owners = Hashtbl.create 1;
      has_firsts = Hashtbl.create 1;
      reaches = Below.none ();
      seen_fields = ref None;
      all_fields = ref None;
      helpers = false;
    }
  in
  List.iter
    (fun (name, n) -> Hashtbl.replace world.table name (declared (List.init n (fun _ -> "a")) Basic))
    basic;
  (* type Index [n] ← I64[0..<n]. In lib/prelude.tes the compiler in Tessera could not read it. *)
  let at = { file = "library"; line = 1; col = 1 } in
  let below_n = { names = [ ("n", 1L, at) ]; plus = -1L } in
  let target = { t = TSized ({ t = TName ("I64", []); tpos = at }, Between ({ names = []; plus = 0L }, Some below_n), "0..<n"); tpos = at } in
  Hashtbl.replace world.library.aliases "Index" { aparams = []; counted = Some "n"; target; home = world };
  let functions = Hashtbl.create 64 in
  let library = Parser.program ~library:true "library" text in
  declare world world.library ~library:true library;
  List.iter (fun d -> hints := 0; ignore (define world world.library functions ~library:true d)) library;
  (match Effects.check_effects functions [ Effects.summary ~table:world.table ~has_rules:(Rules.any_rules world.table) functions (uses_of world ~library:true library) [] [] ] with
  | (pos, message) :: _, _ -> raise (Mistake (pos, message))
  | [], (lazy ({ at; who; what } :: _)) -> error at "%s does not use %s" who what
  | [], (lazy []) -> ());
  (match Unused.take () with (pos, message) :: _ -> raise (Mistake (pos, message)) | [] -> ());
  (* Now, and not at the first copy: so it is the same before and after any program. *)
  Hashtbl.share functions;
  Hashtbl.share world.table;
  Hashtbl.share world.sources;
  Hashtbl.share world.done_constants;
  (world, functions)

(* How many unknown types and locals it has: what comes later counts on from there. *)
let library_counts = ref (0, 0)

let library =
  lazy
    ((* So that it is the same in every process, whatever was checked there before. *)
     Types.count := 0;
     local_count := 0;
     let found = check_library Prelude_text.text in
     library_counts := (!Types.count, !local_count);
     found)

(* Another one only in test/affected.ml. *)
let library_now = ref library

(* The checked library as a text. It is made when the compiler is built, and is part of it (bin/dune), since checking the library took five sixths of
   the time for a small program. *)
let snapshot () =
  let world, functions = Lazy.force library in
  (* All bodies, one behind the other, and in front of them the rest, with the place of each. The numbers
     count from the first body. *)
  let bodies = Buffer.create 300_000 in
  let store (f : T.func) =
    let body = Option.map (fun body -> let at = Buffer.length bodies in Buffer.add_string bodies (Marshal.to_string body []); T.Stored at) (T.the_body f) in
    { f with body }
  in
  let short = Hashtbl.copy functions in
  List.iter (fun (id, f) -> Hashtbl.replace short id (store f)) (List.sort (fun (a, _) (b, _) -> compare a b) (List.of_seq (Hashtbl.to_seq functions)));
  Marshal.to_string (!library_counts, (world, short)) [] ^ Buffer.contents bodies

(* An empty one: the library has a mistake, or the checker. Then it is checked here, and that says so. *)
let use_snapshot text =
  if text <> "" then
    library_now :=
      lazy
        (let rest = Marshal.total_size (Bytes.unsafe_of_string text) 0 in
         let (types, locals), found = (Marshal.from_string text 0 : (int * int) * (world * (string, T.func) Hashtbl.t)) in
         T.stored := String.sub text rest (String.length text - rest);
         Hashtbl.reset T.read;
         Types.count := types;
         local_count := locals;
         found)

(* `shrinks` looks only at where a function calls itself by its name in its body. If it comes back to itself in another way, nothing would ask there, so that is refused: through another
   function, a constant that holds it, an operator, the look or the JSON of a type, or a line of its own signature. *)
let shrinks_nowhere (program : T.program) ~looked smaller =
  let one smaller =
    let id = Types.own_of_smaller smaller in
    let f = Hashtbl.find program.functions id in
    let names other = List.exists (fun (e : T.expr) -> match e.e with T.Global (found, _) -> found = other | _ -> false) in
    let title = Scope.title id in
    let refused text = [ ((Hashtbl.find program.functions smaller).at, text ^ "; leave it out") ] in
    if names id (List.concat_map Places.all_of (T.conditions f)) then refused (Printf.sprintf "shrinks looks only at calls below ←, and %s calls itself above it, too" title)
    else
      match Places.way_back ~looked program id with
      | Some other -> refused (Printf.sprintf "shrinks is built only for a function that calls itself, and %s uses %s, which leads back to %s" title (Scope.title other) title)
      | None when not (names smaller (List.concat_map Places.all_of (Option.to_list (T.the_body f)))) -> refused (Printf.sprintf "%s never calls itself, so shrinks says nothing here" title)
      | None -> []
  in
  List.concat_map one smaller

(* Only for test/proven_random.ml: lengths and limits that are not proven come here, and the program runs all the same. *)
let let_through : (pos * string) list ref option ref = ref None

type source = {
  name : string; (* report for report.tes, or "" for the one that the compiler was given *)
  is_lib : bool; (* it says what its package offers *)
  path : string;
  text : string; (* its digest *)
  uses : string list; (* files of the program *)
  alone : (string * string) list; (* the types of other files that stand alone in this one, and those files *)
  definitions : definition list Lazy.t;
  outline : definition list Lazy.t; (* the same without bodies and tests, for `declare` *)
  index : Kept.index Lazy.t;
  signatures : string Lazy.t; (* Kept.header *)
  own_key : string option Lazy.t; (* digest of its text and place: under this stands what it asks of others. None: nothing is kept *)
  asked : string Lazy.t; (* Kept.header *)
  keep_asked : string -> unit;
  offers : string Lazy.t; (* Kept.header *)
  below : string Lazy.t; (* digest of what all files below it offer *)
  mutable key : string option; (* of what is kept: `own_key` with the answers. Found out by `check_files` *)
}

(* A program of one file, of which nothing is kept. *)
let single path definitions =
  { name = ""; is_lib = false; path; text = ""; uses = []; alone = []; definitions = Lazy.from_val definitions; outline = Lazy.from_val definitions; index = Lazy.from_val { Kept.named = []; below = [] }; signatures = Lazy.from_val ""; own_key = Lazy.from_val None; asked = Lazy.from_val ""; keep_asked = ignore; offers = Lazy.from_val ""; below = Lazy.from_val ""; key = None }

(* What is known of one file without mistakes: kept from another time, or found out now. *)
type known = { source : source; mutable facts : Kept.facts; effects : Effects.summary Lazy.t; rest : Kept.rest Lazy.t; mutable changed : bool (* since it was kept *); fresh : bool; packed : string (* the rest as it is written, of a fresh one that is kept *) }

(* The files that the tests of one file reach are listed if they are few; and looking for them has to end soon, since each file does it. *)
let most_reached = 32
let most_steps = 1000

(* Only for test/kept_same.ml: the files of the last check, and whether each was checked anew. *)
let last : (source * bool) list ref = ref []

(* The files with a function of one name below a type, as Scope.owners. That knows only the files whose names somebody needs, this all of them, from the index. *)
type with_name = { any : Below.set; first : Below.set }

(* The number of the first local of each file: more than the library has. *)
let first_local = 100_000

(* `reuse`: also what is kept. `whole`: with the functions and tests of files that are the same as before. *)
let check_files ~reuse ~wanted ~helpers ~on_call ~on_dropped ~on_unused ~on_untried ~packages ~rights ~file sources =
  let checked, library_functions = Lazy.force !library_now in
  (* Of a small program nothing is kept, so all of it is here. *)
  let wanted : Reach.wanted = match (wanted : Reach.wanted) with (Main | Tests _) when List.for_all (fun source -> Lazy.force source.own_key = None) sources -> Whole | wanted -> wanted in
  let whole = match wanted with Whole -> true | Mistakes | Main | Tests _ | Files _ -> false in
  ignore (Unused.take ());
  T.some_kept := false;
  (* Copies of all tables that a program adds to. Nobody changes `checked.library` any more. *)
  let functions = Hashtbl.copy library_functions in
  let shared =
    {
      table = Hashtbl.copy checked.table;
      library = checked.library;
      sources = Hashtbl.copy checked.sources;
      done_constants = Hashtbl.copy checked.done_constants;
      open_constants = ref [];
      others = Hashtbl.create 64;
      closed = Hashtbl.create 16;
      file = "";
      program = new_names ();
      offers = new_names ();
      files = Hashtbl.create 4;
      alone = Hashtbl.create 4;
      below = Hashtbl.create 16;
      below_names = Hashtbl.create 16;
      owners = Hashtbl.create 16;
      own_below = Hashtbl.create 1;
      has_owners = Hashtbl.create 1;
      has_firsts = Hashtbl.create 1;
      reaches = Below.none ();
      seen_fields = ref None;
      all_fields = ref None;
      helpers;
    }
  in
  Asked.watch_ids shared.table;
  Asked.watch_ids shared.sources;
  Asked.watch_ids shared.done_constants;
  Asked.watch_ids shared.closed;
  Asked.watch_ids shared.below;
  (* First those in the names of files, then those in bodies. *)
  let mistakes = ref [] and in_bodies = ref [] in
  (* Any mistake but a name that nobody uses: such a program is not looked at any further. A file with an unused name is, but it is not kept. *)
  let serious = ref false and has_unused = Hashtbl.create 4 in
  let noted = Hashtbl.create 16 in
  let note_in list (found : pos * string) =
    if not (Hashtbl.mem noted found) then (
      Hashtbl.replace noted found ();
      list := found :: !list)
  in
  let note = note_in in_bodies in
  (* ---- what is kept ---- *)
  let known = Hashtbl.create 64 in
  let is_fresh source = not (Hashtbl.mem known source.name) in
  let numbers = Hashtbl.create 64 and reaches = Hashtbl.create 64 and indexes = Hashtbl.create 64 in
  let failed = Hashtbl.create 4 in
  (* What each file answers to those that ask it for something, and for the name of a function the files that have a type with one below it which others may call. *)
  let answers = Hashtbl.create 64 and with_name = Hashtbl.create 64 and firsts_of = Hashtbl.create 64 in
  let is_large = List.exists (fun source -> Lazy.force source.own_key <> None) sources in
  (* For a name only what is there: whoever wants to know which are not there needs the questions beside it. *)
  let replies source (asked : Asked.kept) =
    let below = Hashtbl.find reaches source.name in
    let of_file file = [ file; (if Below.has below file then Option.value ~default:"" (Hashtbl.find_opt answers file) else "") ] in
    let owner name = match Hashtbl.find_opt with_name name with Some { any; _ } -> Below.has_one_of below any | None -> false in
    let first name = match Hashtbl.find_opt with_name name with Some { first; _ } -> Below.has_one_of below first | None -> false in
    if asked.whole then [ Lazy.force source.below ] else List.concat_map of_file asked.files @ ("" :: List.filter owner asked.owners) @ ("" :: List.filter first asked.firsts)
  in
  (* `firsts`: see Kept.facts. *)
  let answer source (asked : Asked.questions) firsts =
    Hashtbl.replace firsts_of source.name firsts;
    let own = Lazy.force source.offers and reaches = Hashtbl.find reaches source.name in
    Hashtbl.replace answers source.name (let others = replies source asked.signature in if List.for_all (( = ) "") others then own else Kept.digest (own :: others));
    let add i (_, own, is_open) =
      if is_open then (
        let files =
          match Hashtbl.find_opt with_name own with
          | Some files -> files
          | None -> let files = { any = Below.empty (); first = Below.empty () } in Hashtbl.replace with_name own files; files
        in
        Below.add files.any reaches source.name;
        if firsts.[i] = '+' then Below.add files.first reaches source.name)
    in
    List.iteri add (Lazy.force source.index).Kept.below
  in
  (* Of all signatures in a file, with what the others have answered to it: a type in one of them can come from a file that whoever sees it has never asked. *)
  let signatures_of = Hashtbl.create 64 in
  (* `text`: the questions as they are kept. They belong to the key: they can be those of another time, and then the same answers mean something else. *)
  let key_of source text (asked : Asked.questions) own =
    let all = text :: replies source asked.body in
    Hashtbl.replace signatures_of source.name (lazy (Kept.digest (Lazy.force source.signatures :: all)));
    Kept.digest (own :: all)
  in
  let reused source =
    let use key =
      Option.iter
        (fun (facts : Kept.facts) ->
          List.iter (fun (name, declared) -> Hashtbl.replace shared.table name declared) facts.types;
          List.iter (fun (name, value) -> Hashtbl.replace shared.done_constants name value) facts.constants;
          source.key <- Some key;
          Hashtbl.replace known source.name { source; facts; effects = lazy (Kept.read_effects key); rest = lazy (Kept.read_rest key); changed = false; fresh = false; packed = "" })
        (Kept.read_facts key)
    in
    let ask own =
      let text = Lazy.force source.asked in
      if text <> "" then (
        let asked = Asked.of_text text in
        use (key_of source text asked own);
        Option.iter (fun one -> answer source asked one.facts.firsts) (Hashtbl.find_opt known source.name))
    in
    if reuse then Option.iter ask (Lazy.force source.own_key)
  in
  (* ---- the names of a file, then its bodies: one file behind the other ---- *)
  (* Another name of a type has no name in the table. *)
  let alone_in source =
    let one (name, file) =
      let other = Hashtbl.find shared.others file in
      let key =
        if Lazy.is_val other then Hashtbl.find_opt (Lazy.force other).program.types name
        else List.find_map (fun (own, _, is_alias) -> if own = name && not is_alias then Some (own_id_in file name) else None) (Hashtbl.find indexes file : Kept.index).named
      in
      (name, file, key)
    in
    List.map one source.alone
  in
  (* The names of a file that is the same as before. Few files need more of most others than which functions stand below their types, and that stands in the index. The rest
     is made when somebody asks for the first of these names, perhaps while he tries something out. *)
  let declare_later source world =
    let index = Lazy.force source.index in
    let whole =
      lazy
        (let kinds = !made_kinds in
         (* What it asks of others is a matter of its own: whoever asks for its names hangs on `answer`. *)
         (match Asked.within None @@ fun () -> Types.apart (fun () -> declare ~is_lib:source.is_lib ~alone:(alone_in source) world world.program ~library:false (Lazy.force source.outline)) with
         | () -> ()
         (* It had none when it was kept. *)
         | exception Mistake _ -> raise Kept.Lost);
         made_kinds := kinds;
         world)
    in
    let key name = own_id_in source.name name in
    let below name own = 
      let id = below_id (key name) own in
      lazy
        (ignore (Lazy.force whole);
         match Hashtbl.find shared.below id with f, _ when Lazy.is_val f -> Lazy.force f | _ -> raise Kept.Lost)
    in
    List.iter (fun (name, pub, is_alias) -> if not (pub || is_alias) then Hashtbl.replace shared.closed (key name) ()) index.named;
    let firsts = Hashtbl.find firsts_of source.name in
    List.iteri (fun i (name, own, is_open) -> stands_below world (key name) own (below name own) ~takes_it:(firsts.[i] = '+') is_open) index.below;
    let maker (type_key, (d : declared)) =
      let name = plain type_key in
      if d.makes && not (Hashtbl.mem shared.below (maker_id type_key)) then
        Hashtbl.replace shared.below (maker_id type_key) (below name "make", List.exists (fun (own, pub, _) -> own = name && pub) index.named)
    in
    List.iter maker (Hashtbl.find known source.name).facts.types;
    Hashtbl.replace indexes source.name index;
    Hashtbl.replace shared.others source.name whole
  in
  let world_of source =
    { shared with file = source.name; program = new_names (); offers = new_names (); files = Hashtbl.create 4; alone = Hashtbl.create 4; own_below = Hashtbl.create 8; has_owners = Hashtbl.create 8; has_firsts = Hashtbl.create 8; reaches = Hashtbl.find reaches source.name; seen_fields = ref None; all_fields = ref None }
  in
  let watched world =
    let watch table = Asked.watch_file table world.file in
    let watch (names : names) = watch names.functions; watch names.constants; watch names.types; watch names.aliases; watch names.hidden in
    if is_large then (watch world.program; watch world.offers);
    world
  in
  (* The names of a file that is the same as before matter only if one that is not uses it, also through others. *)
  let by_name = Hashtbl.create 64 in
  List.iter (fun source -> Hashtbl.replace by_name source.name source) sources;
  let is_there = Hashtbl.create 64 in
  let put_below source =
    let found = ref [] in
    let rec go name =
      if not (Hashtbl.mem is_there name) then (
        Hashtbl.replace is_there name ();
        let other = Hashtbl.find by_name name in
        List.iter go other.uses;
        if not (is_fresh other || Hashtbl.mem failed name) then found := other :: !found)
    in
    List.iter go source.uses;
    let number (source : source) = Hashtbl.find numbers source.name in
    List.iter (fun other -> declare_later other (watched (world_of other))) (List.sort (fun a b -> compare (number a) (number b)) !found)
  in
  let asked_by = Hashtbl.create 64 in
  let declared source =
    Hashtbl.replace is_there source.name ();
    let world = watched (world_of source) and definitions = Lazy.force source.definitions in
    made_kinds := [];
    match
      let alone = alone_in source in
      Asked.for_signature (fun () -> declare ~is_lib:source.is_lib ~alone world world.program ~library:false definitions)
    with
    | () ->
        Hashtbl.replace shared.others source.name (Lazy.from_val world);
        Some (source, world, definitions, !made_kinds)
    | exception Mistake (pos, message) ->
        Hashtbl.replace failed source.name ();
        serious := true;
        note_in mistakes (pos, message);
        None
  in
  let define_file (source, world, definitions, kinds) =
    (* Each file starts anew with the numbers of locals, so that nothing in it depends on other files. *)
    local_count := first_local;
    Hashtbl.reset Unused.notes;
    made_kinds := kinds;
    let own = Hashtbl.create 64 and good = ref true in
    let failed found =
      good := false;
      serious := true;
      note found;
      []
    in
    let one d =
      hints := 0;
      match define world world.program own ~library:false d with
      | tests ->
          let unused = Unused.take () in
          if unused <> [] then Hashtbl.replace has_unused source.name ();
          List.iter note unused;
          tests
      | exception Mistake (pos, message) ->
          world.open_constants := [];
          (* Most of a definition with a mistake is not looked at. So nothing is said about its names, and nobody else may get what was found in it. *)
          ignore (Unused.take ());
          failed (pos, message)
      | exception Too_many_hints pos ->
          ignore (Unused.take ());
          world.open_constants := [];
          trying := false;
          undo := [];
          failed (pos, too_many_hints)
    in
    let tests = List.concat_map one definitions in
    ((source, own, uses_of world ~library:false definitions, tests, !made_kinds, !good), if source.is_lib && !good then Some (world, definitions) else None)
  in
  let one source =
    let below = Below.start numbers source.name in
    List.iter (fun other -> Option.iter (Below.use below) (Hashtbl.find_opt reaches other)) source.uses;
    Hashtbl.replace reaches source.name below;
    (* Nothing is known of what a file with a mistake in its names offers, so nothing is said about those that use it. *)
    if List.exists (Hashtbl.mem failed) source.uses then (
      Hashtbl.replace failed source.name ();
      None)
    else (
      reused source;
      if not (is_fresh source) then None
      else (
        put_below source;
        let asked = Asked.start source.name in
        Hashtbl.replace asked_by source.name asked;
        Asked.within (if is_large then Some asked else None) @@ fun () ->
        match declared source with
        | None -> None
        | Some found ->
            let defined = define_file found in
            if is_large then (
              List.iter (fun (_, file) -> Asked.file file) source.alone;
              (* What it offers is looked at with all types below others in view. *)
              if source.is_lib then asked.body.whole <- true;
              Asked.within None (fun () ->
                  let questions = Asked.questions asked in
                  source.key <- Option.map (key_of source (Asked.to_text asked) questions) (Lazy.force source.own_key);
                  let takes_first (name, own, _) =
                    let key = own_id_in source.name name in
                    match Hashtbl.find_opt shared.below (below_id key own) with Some (f, _) when is_about key (Lazy.force f) -> "+" | _ -> "-"
                  in
                  answer source questions (String.concat "" (List.map takes_first (Lazy.force source.index).Kept.below))));
            Some defined))
  in
  let defined = List.filter_map one sources in
  last := List.map (fun source -> (source, is_fresh source)) sources;
  mistakes := !in_bodies @ !mistakes;
  let note = note_in mistakes in
  (* All of them together, so that what stands below types is sorted once. *)
  let below = lazy (Offered.below_types shared.below) in
  let offered ((source, own, uses, tests, kinds, good), lib) =
    let found = match lib with Some (world, definitions) -> Offered.check world ~below:(Lazy.force below) definitions | None -> [] in
    if found <> [] then serious := true;
    List.iter note found;
    (source, own, uses, tests, kinds, good && found = [])
  in
  let defined = List.map offered defined in
  let has_rules = lazy (Rules.any_rules shared.table) in
  (* ---- what is known of the new ones ---- *)
  (* Of each file, by the name of the file in front of a name. *)
  let by_file table of_library =
    let all = Hashtbl.create 64 in
    let add name value =
      if not (Hashtbl.mem of_library name || is_kinds name) then
        let own = fst (split_file name) in
        Hashtbl.replace all own ((name, value) :: Option.value ~default:[] (Hashtbl.find_opt all own))
    in
    if defined <> [] then Hashtbl.iter add table;
    fun name -> Option.value ~default:[] (Hashtbl.find_opt all name)
  in
  let types = by_file shared.table checked.table and constants = by_file shared.done_constants checked.done_constants in
  List.iter
    (fun (source, own, uses, tests, kinds, good) ->
      if good then
        let constants = constants source.name in
        let effects = Effects.summary ~library:library_functions ~table:shared.table ~has_rules:(Lazy.force has_rules) own uses constants tests in
        let has_limit (f : T.func) = List.exists (fun (c : T.condition) -> c.limit <> None) (f.requires @ List.map (fun (one : T.promise) -> one.holds) f.ensures) in
        let limited = Hashtbl.fold (fun id f found -> if has_limit f || Types.is_smaller id then id :: found else found) own [] in
        let rest = { Kept.functions = List.of_seq (Hashtbl.to_seq_values own); tests } in
        let types = List.sort_uniq compare (kinds @ types source.name) in
        let packed = if source.key = None then "" else Kept.pack rest in
        let typed = if packed = "" then "" else Digest.string (Digest.string packed ^ Marshal.to_string (types, constants) []) in
        let silent = List.exists (fun (name, d) -> (not (is_kinds name)) && T.is_silent own name d) types in
        let facts = { Kept.effectful = Effects.effectful effects; typed; tests = List.length tests; firsts = Option.value ~default:"" (Hashtbl.find_opt firsts_of source.name); reaches = None; promising = List.exists (fun f -> T.can_be_wanted f && T.has_promises f) rest.functions; silent; signed = None; ruled = effects.ruled; shrinks = None; types; constants; limited = List.sort compare limited; promises = None; proven = None; calls = None; dropped = None; trials = None } in
        let rest = Lazy.from_val rest in
        Hashtbl.replace known source.name { source; facts; effects = Lazy.from_val effects; rest; changed = true; fresh = true; packed })
    defined;
  let all = List.filter_map (fun source -> Hashtbl.find_opt known source.name) sources in
  let hides = Hashtbl.fold (fun name d found -> found || (T.is_silent library_functions name d && not (Hashtbl.mem library_functions (name ^ ".shown"))) (* the library's way: T.own_text *)) checked.table false || List.exists (fun one -> one.facts.silent) all in
  (* ---- what only all files together show ---- *)
  let added = Hashtbl.create 64 in
  let add one =
    if not (Hashtbl.mem added one.source.name) then (
      Hashtbl.replace added one.source.name ();
      List.iter (fun (f : T.func) -> Hashtbl.replace functions f.id f) (Lazy.force one.rest).functions)
  in
  if not !serious then (
    List.iter (fun one -> if whole || one.fresh then add one) all;
    let find id =
      match Hashtbl.find_opt functions id with
      | Some f -> f
      | None ->
          add (Hashtbl.find known (fst (split_file id)));
          Hashtbl.find functions id
    in
    let by_path = Hashtbl.create 64 in
    List.iter (fun source -> Hashtbl.replace by_path source.path source) sources;
    (* What the evaluator says can depend on any file below this one. Then this stands in place of all their paths, and also if an answer has looked into more than
       a few of them: lists of them would grow with the square of the files. *)
    let all_below = "" and most_paths = 8 in
    let texts_below = Hashtbl.create 64 in
    List.iter (fun source -> Hashtbl.replace texts_below source.name (lazy (Kept.digest (source.path :: source.text :: List.map (fun other -> Lazy.force (Hashtbl.find texts_below other)) source.uses)))) sources;
    let of_path one digest path = if path = all_below then Some (Lazy.force (Hashtbl.find texts_below one.source.name)) else Option.map digest (Hashtbl.find_opt by_path path) in
    let text source = Option.value ~default:source.text source.key in
    let signatures source = match Hashtbl.find_opt signatures_of source.name with Some found -> Lazy.force found | None -> Lazy.force source.signatures in
    let are_same one { Kept.bodies; signatures = others } =
      let is_same digest (path, old) = of_path one digest path = Some old in
      List.for_all (is_same text) bodies && List.for_all (is_same signatures) others
    in
    (* Two functions that get the path of each file which counts for an answer about `one`, with its bodies and with its signatures alone; and what they got. *)
    let looking one =
      let into_bodies = Hashtbl.create 8 and at_signatures = Hashtbl.create 8 in
      let look all path = if path <> "library" && path <> one.source.path then Hashtbl.replace all path () in
      let noted all digest = List.map (fun path -> (path, Option.get (of_path one digest path))) (List.of_seq (Hashtbl.to_seq_keys all)) in
      let bodies () = if Hashtbl.length into_bodies > most_paths then [ (all_below, Option.get (of_path one text all_below)) ] else noted into_bodies text in
      (look into_bodies, look at_signatures, fun () -> { Kept.bodies = bodies (); signatures = noted at_signatures signatures })
    in
    (* Else nobody asks for the digests. *)
    let is_kept one = one.source.key <> None in
    let limited = Hashtbl.create 16 in
    List.iter (fun one -> List.iter (fun id -> Hashtbl.replace limited id ()) one.facts.limited) all;
    (* With all functions that code of this file can get to: they stand in the files below it. Each file is gone through once, whoever asks, and all get the same
       program: the evaluator keeps what it has made ready for one. *)
    let gone = Hashtbl.create 64 and program = { T.types = shared.table; functions; constants = shared.done_constants; tests = []; file; packages; hides } in
    let to_run one =
      let rec go name =
        if not (Hashtbl.mem gone name) then (
          Hashtbl.replace gone name ();
          let one = Hashtbl.find known name in
          add one;
          List.iter go one.source.uses)
      in
      go one.source.name;
      program
    in
    (* Lengths and limits in types. Only what is about a function with some, or makes a value of a type with some, is looked at, and most programs have none. *)
    let unproven one =
      if (Hashtbl.length limited = 0 && one.facts.ruled = []) || Option.fold ~none:false ~some:(are_same one) one.facts.proven then []
      else
        let into_bodies, at_signatures, looked = looking one in
        let effects = Lazy.force one.effects and constants = one.facts.constants in
        let ruled = Hashtbl.create 16 in
        List.iter (fun id -> Hashtbl.replace ruled id ()) effects.ruled;
        let is_about = List.exists (fun (id, _) -> Hashtbl.mem limited id) and is_ruled = Hashtbl.mem ruled in
        let is_wanted (f : Effects.one) = f.written <> None && (Hashtbl.mem limited f.id || is_ruled f.id || is_about (Option.value ~default:[] f.body) || List.exists is_about f.conditions) in
        let functions = List.filter_map (fun (f : Effects.one) -> if is_wanted f then Some (find f.id) else None) effects.functions in
        let constants = List.filter_map (fun (name, value) -> match List.assoc_opt name effects.constants with Some all when is_about all || is_ruled name -> Some Proven.(as_function a_constant value) | _ -> None) constants in
        let nowhere = { file = one.source.path; line = 1; col = 1 } in
        let tests = if List.exists is_about effects.tests || is_ruled "" then List.concat_map (Proven.of_test nowhere) (Lazy.force one.rest).tests else [] in
        let found = ref [] in
        (* ⟨month: 2, day: 28⟩ with a rule that calls daysIn: the evaluator does. Any file can count for that. *)
        let works_out id types (parts : T.expr list) =
          let program = to_run one in
          into_bodies all_below;
          let result = (Hashtbl.find program.functions id).result in
          let rule = { (List.hd parts) with e = T.Global (id, types); ty = Fun (List.map (fun (part : T.expr) -> part.ty) parts, result) } in
          Fitting.works_out program { rule with e = T.Call (rule, parts); ty = result }
        in
        ignore (Proven.calls ~file:one.source.name ~on_limit:(fun one -> found := one :: !found) ~works_out ~find ~looked:at_signatures ~table:shared.table ~has_rules:(Lazy.force has_rules) shared.done_constants (functions @ constants @ tests));
        if !found = [] && is_kept one then (
          one.facts <- { one.facts with proven = Some (looked ()) };
          one.changed <- true);
        List.sort_uniq compare !found
    in
    let promises one =
      match one.facts.promises with
      | Some looked when are_same one looked -> []
      | _ ->
          let into_bodies, _, looked = looking one in
          let own = List.filter_map (fun (f : Effects.one) -> Option.map (fun _ -> f.id) f.written) (Lazy.force one.effects).functions in
          let broken = Promises.check ~file:one.source.name ~find ~looked:into_bodies shared.done_constants own (List.map snd one.facts.constants) (Lazy.force one.rest).tests in
          if broken = [] && is_kept one then (
            one.facts <- { one.facts with promises = Some (looked ()) };
            one.changed <- true);
          broken
    in
    (* Of what is certain to be wrong one message is enough. *)
    let both one =
      let broken = promises one in
      let unproven = List.filter (fun ((at : pos), _) -> not (List.exists (fun ((other : pos), _) -> other.line = at.line) broken)) (unproven one) in
      match !let_through with Some all -> all := unproven @ !all; broken | None -> broken @ unproven
    in
    let path_of id = if Hashtbl.mem library_functions id then "library" else (Hashtbl.find known (fst (split_file id))).source.path in
    let shrinks one =
      match (List.filter Types.is_smaller one.facts.limited, one.facts.shrinks) with
      | [], _ -> []
      | _, Some looked when are_same one looked -> []
      | smaller, _ ->
          let into_bodies, _, looked = looking one in
          let broken = shrinks_nowhere (to_run one) ~looked:(fun id -> into_bodies (path_of id)) smaller in
          if broken = [] && is_kept one then (
            one.facts <- { one.facts with shrinks = Some (looked ()) };
            one.changed <- true);
          broken
    in
    let broken = List.concat_map both all @ List.concat_map shrinks all in
    let said = lazy (let said = Hashtbl.create 64 in List.iter (fun one -> List.iter (fun (f : Effects.one) -> Hashtbl.replace said f.id f.says) one.facts.effectful) all; said) in
    let says id = match Hashtbl.find_opt library_functions id with Some f -> f.uses | None -> Option.value ~default:[] (Hashtbl.find_opt (Lazy.force said) id) in
    let is_signed one =
      match one.facts.signed with
      | Some looked when are_same one looked -> true
      | _ ->
          let into_bodies, _, looked = looking one in
          (* Only asked for functions of a program: of the library, `given` says itself what they do. *)
          let given id =
            into_bodies (path_of id);
            match List.find_opt (fun (f : Effects.one) -> f.id = id) (Lazy.force (Hashtbl.find known (fst (split_file id))).effects).functions with Some f -> f.given | None -> []
          in
          let is_signed = Effects.is_signed ~says ~given (Lazy.force one.effects) in
          if is_signed && is_kept one then (
            one.facts <- { one.facts with signed = Some (looked ()) };
            one.changed <- true);
          is_signed
    in
    let effects, unused =
      if List.for_all Fun.id (List.map is_signed all) then ([], Effects.unused library_functions (List.map (fun one -> one.facts.effectful) all))
      else Effects.check_effects library_functions (List.map (fun one -> Lazy.force one.effects) all)
    in
    let refused = match rights with Some rights when effects = [] -> Permissions.check ~rights ~library:says (List.map (fun one -> Lazy.force one.effects) all) | _ -> [] in
    (match effects @ refused @ broken with
    | [] -> ()
    | found -> mistakes := List.rev (List.sort compare (found @ !mistakes)));
    (* Only `tessera check` asks. *)
    let written one = List.filter_map (fun (f : Effects.one) -> Option.map (fun _ -> find f.id) f.written) (Lazy.force one.effects).functions in
    let calls one =
      match one.facts.calls with
      | Some (looked, calls) when are_same one looked -> calls
      | _ ->
          let _, at_signatures, looked = looking one in
          let calls = Proven.calls ~file:one.source.name ~find ~looked:at_signatures ~table:shared.table ~has_rules:(Lazy.force has_rules) shared.done_constants (written one) in
          if is_kept one then (
            one.facts <- { one.facts with calls = Some (looked (), calls) };
            one.changed <- true);
          calls
    in
    let is_own name = (not (is_kinds name || Hashtbl.mem checked.table name)) && Hashtbl.mem shared.table name in
    (* It looks into no other function, so nothing has to be noted about other files. *)
    let dropped one =
      match one.facts.dropped with
      | Some found -> found
      | None ->
          let found = Dropped.find ~is_own ~table:shared.table (written one) in
          one.facts <- { one.facts with dropped = Some found };
          one.changed <- true;
          found
    in
    let trials one =
      match one.facts.trials with
      | Some found -> found
      | None ->
          let found = Csv.trials shared.table (written one) one.facts.constants (Lazy.force one.rest).tests in
          one.facts <- { one.facts with trials = Some found };
          one.changed <- true;
          found
    in
    let has_parse key =
      is_own key && words shared.table key = [] && Csv.can_be_drawn shared.table key
      && match Hashtbl.find_opt shared.below (below_id key "parse") with Some (f, _) -> belongs shared.table [] "Eq" (Lazy.force f).result | None -> false
    in
    (* What a package could do better is told to its owner. *)
    let all = List.filter (fun one -> fst (split_package one.source.name) = "") all in
    if !mistakes = [] then (
      Option.iter (fun on_call -> List.iter (fun one -> List.iter on_call (calls one)) all) on_call;
      Option.iter (fun on_dropped -> List.iter (fun one -> List.iter on_dropped (dropped one)) all) on_dropped;
      Option.iter (fun on_unused -> List.iter (fun (one : Effects.unused) -> if List.exists (fun known -> known.source.path = one.at.file) all then on_unused one) (Lazy.force unused)) on_unused;
      Option.iter (fun on_untried -> List.iter on_untried (Csv.untried ~has_parse (List.map trials all))) on_untried));
  (* ---- what is wanted of it ---- *)
  let program tests = { T.types = shared.table; functions; constants = shared.done_constants; tests; file; packages; hides } in
  let tests_of all = List.concat_map (fun one -> (Lazy.force one.rest).tests) all in
  let is_library name = Hashtbl.mem checked.table name || Hashtbl.mem library_functions name || Hashtbl.mem checked.done_constants name in
  let load name =
    match Hashtbl.find_opt known name with
    | Some one -> add one; { Reach.functions = (Lazy.force one.rest).functions; constants = one.facts.constants }
    | None -> { functions = []; constants = [] }
  in
  let everything () = List.iter add all in
  let of_tests setup passed on_part =
    let way = Reach.start ~makers:false ~table:shared.table ~is_library ~load and with_makers = Reach.start ~makers:true ~table:shared.table ~is_library ~load in
    let below = Hashtbl.create 64 in
    List.iter (fun one -> Hashtbl.replace below one.source.name (lazy (Digest.string (String.concat "" (one.facts.typed :: List.map (fun other -> Lazy.force (Hashtbl.find below other)) one.source.uses))))) all;
    let key one reaches =
      let typed name = Option.map (fun one -> (name, one.facts.typed)) (Hashtbl.find_opt known name) in
      (* The file itself too: a test can name only what is in the library. *)
      Unchanged.digest (setup, hides, packages, one.source.name, one.facts.typed, match reaches with Kept.All_below -> [ Some ("", Lazy.force (Hashtbl.find below one.source.name)) ] | Files names -> List.map typed names)
    in
    let nodes one = List.concat_map (Reach.of_test way) (Lazy.force one.rest).tests in
    let with_tests = List.filter (fun one -> one.facts.tests > 0) all in
    let is_known =
      let keys = List.filter_map (fun one -> Option.map (fun reaches -> (one.source.name, key one reaches)) one.facts.reaches) with_tests in
      let good = Hashtbl.create 64 in
      List.iter2 (fun (name, _) passed -> if passed then Hashtbl.replace good name ()) keys (passed (List.map snd keys));
      fun one -> Hashtbl.mem good one.source.name
    in
    (* A function with promises is tried with what the tests hand to it, so the keys of these tests have to be known. *)
    let promising = List.filter (fun one -> one.facts.promising) all in
    let names_promising = List.map (fun one -> one.source.name) promising in
    let may_hand_over one = match one.facts.reaches with Some (Files names) -> List.exists (fun name -> List.mem name names) names_promising | Some All_below | None -> names_promising <> [] in
    let looked_at = List.filter (fun one -> not (is_known one) || may_hand_over one) with_tests in
    let one_key one =
      let reaches = try Kept.Files (Reach.files ~most:most_reached ~steps:most_steps way (nodes one)) with Reach.Too_far -> All_below in
      if one.facts.reaches <> Some reaches then (
        one.facts <- { one.facts with reaches = Some reaches };
        one.changed <- true);
      (key one reaches, one.facts.tests)
    in
    let keys = List.map one_key looked_at in
    ignore (Reach.files way (List.concat_map nodes looked_at));
    if promising <> [] then ignore (Reach.files with_makers (List.map (fun one -> Reach.File one.source.name) promising));
    let names = Hashtbl.create 16 in
    List.iter (fun one -> Hashtbl.replace names one.source.name ()) looked_at;
    let rec for_all with_tests good =
      match with_tests with
      | [] -> []
      | one :: rest when Hashtbl.mem names one.source.name -> List.take one.facts.tests good @ for_all rest (List.drop one.facts.tests good)
      | one :: rest -> List.init one.facts.tests (fun _ -> true) @ for_all rest good
    in
    let left_out = List.fold_left (fun sum one -> if Hashtbl.mem names one.source.name then sum else sum + one.facts.tests) 0 with_tests in
    on_part { Reach.looked_at = keys; left_out; load = (fun name -> ignore (load name)); for_all = for_all with_tests; everything = (fun good -> everything (); (program (tests_of all), for_all with_tests good)) };
    tests_of looked_at
  in
  let tests =
    if !mistakes <> [] then []
    else
      match wanted with
      | Whole -> tests_of all
      | Mistakes -> []
      | Files on_files ->
          let open_file name =
            match Hashtbl.find_opt known name with
            | Some one -> add one; let rest = Lazy.force one.rest in { Reach.own = rest.functions; values = one.facts.constants; tests = rest.tests }
            | None -> { own = []; values = []; tests = [] }
          in
          let has_unused name = Hashtbl.mem has_unused name in
          on_files { key_of = (fun name -> if has_unused name then None else Option.bind (Hashtbl.find_opt known name) (fun one -> one.source.key)); open_file };
          []
      | Main ->
          ignore (Reach.files (Reach.start ~makers:false ~table:shared.table ~is_library ~load) [ Value "main" ]);
          []
      | Tests { setup; passed; on_part } -> of_tests setup passed on_part
  in
  (* Each file without mistakes is kept, also if there are some in others. *)
  let save one key =
    if one.fresh then (
      one.source.keep_asked (Asked.to_text (Hashtbl.find asked_by one.source.name));
      Kept.save_rest key one.packed;
      Kept.save_effects key (Lazy.force one.effects));
    if one.changed then Kept.save_facts key one.facts
  in
  List.iter (fun one -> if not (Hashtbl.mem has_unused one.source.name) then Option.iter (save one) one.source.key) all;
  if !mistakes <> [] then Error (List.rev !mistakes)
  else Ok (program tests)

(* The files of a program, each behind those that it uses; `file` is the path of the last one, that the compiler was given. All
   mistakes, one for each definition. *)
let program ?(reuse = true) ?(helpers = false) ?(wanted = Reach.Whole) ?on_call ?on_dropped ?on_unused ?on_untried ?(packages = []) ?rights ~file sources =
  (* Handed on at the end, since what is kept can get lost halfway. *)
  let calls = ref [] and dropped = ref [] and unused = ref [] and untried = ref [] in
  let noted all = Option.map (fun _ one -> all := one :: !all) in
  let rec check ?(wanted = wanted) reuse =
    calls := [];
    dropped := [];
    unused := [];
    untried := [];
    (* What is kept can also be gone when somebody asks for the other files, long after this. *)
    let wanted =
      match wanted with
      | Reach.Tests tests ->
          let on_part (part : Reach.part) =
            let everything good = try part.everything good with Kept.Lost ->
              (match check ~wanted:Whole false with Ok program -> (program, part.for_all good) | Error _ -> raise Kept.Lost)
            in
            tests.on_part { part with everything }
          in
          Reach.Tests { tests with on_part }
      | other -> other
    in
    check_files ~reuse ~wanted ~helpers ~on_call:(noted calls on_call) ~on_dropped:(noted dropped on_dropped) ~on_unused:(noted unused on_unused) ~on_untried:(noted untried on_untried) ~packages ~rights ~file sources
  in
  let found = try check reuse with Kept.Lost -> check false in
  Kept.finish ();
  Option.iter (fun on_call -> List.iter on_call (List.rev !calls)) on_call;
  Option.iter (fun on_dropped -> List.iter on_dropped (List.rev !dropped)) on_dropped;
  Option.iter (fun on_unused -> List.iter on_unused (List.rev !unused)) on_unused;
  Option.iter (fun on_untried -> List.iter on_untried (List.rev !untried)) on_untried;
  found
