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
      sources = Hashtbl.create 16;
      done_constants = Hashtbl.create 16;
      open_constants = ref [];
      closed = Hashtbl.create 1;
      file = "";
      files = Hashtbl.create 1;
      used = Hashtbl.create 4;
      alone = Hashtbl.create 1;
      imports = Hashtbl.create 4;
      below = Hashtbl.create 16;
      below_names = Hashtbl.create 16;
      has_owners = Hashtbl.create 1;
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
let shrinks_nowhere program ~unnamed (functions : Effects.one list) =
  let one (smaller : Effects.one) =
    let id = Types.own_of_smaller smaller.id in
    let f : T.func = Hashtbl.find (Lazy.force program).T.functions id in
    let names other = List.exists (fun (e : T.expr) -> match e.e with T.Global (found, _) -> found = other | _ -> false) in
    let title = Scope.title id in
    let refused text = [ ((Hashtbl.find (Lazy.force program).functions smaller.id).at, text ^ "; leave it out") ] in
    if names id (List.concat_map Places.all_of (T.conditions f)) then refused (Printf.sprintf "shrinks looks only at calls below ←, and %s calls itself above it, too" title)
    else
      match Places.way_back ~unnamed (Lazy.force program) id with
      | Some other -> refused (Printf.sprintf "shrinks is built only for a function that calls itself, and %s uses %s, which leads back to %s" title (Scope.title other) title)
      | None when not (names smaller.id (List.concat_map Places.all_of (Option.to_list (T.the_body f)))) -> refused (Printf.sprintf "%s never calls itself, so shrinks says nothing here" title)
      | None -> []
  in
  List.concat_map one (List.filter (fun (f : Effects.one) -> Types.is_smaller f.id) functions)

(* Only for test/proven_random.ml: lengths and limits that are not proven come here, and the program runs all the same. *)
let let_through : (pos * string) list ref option ref = ref None

type source = {
  name : string; (* report for report.tes, or "" for the one that the compiler was given *)
  path : string;
  text : string; (* its digest *)
  uses : string list; (* files of the program *)
  alone : (string * string) list; (* the types of other files that stand alone in this one, and those files *)
  definitions : definition list Lazy.t;
  outline : definition list Lazy.t; (* the same without bodies and tests, for `declare` *)
  signatures : string Lazy.t; (* Kept.header *)
  key : string option Lazy.t; (* of what is kept; None: nothing is *)
}

(* A program of one file, of which nothing is kept. *)
let single path definitions =
  { name = ""; path; text = ""; uses = []; alone = []; definitions = Lazy.from_val definitions; outline = Lazy.from_val definitions; signatures = Lazy.from_val ""; key = Lazy.from_val None }

(* What is known of one file without mistakes: kept from another time, or found out now. *)
type known = { source : source; mutable facts : Kept.facts; rest : Kept.rest Lazy.t; mutable changed : bool (* since it was kept *); fresh : bool }

(* The number of the first local of each file: more than the library has. *)
let first_local = 100_000

(* `reuse`: also what is kept. `whole`: with the functions and tests of files that are the same as before. *)
let check ~reuse ~whole ~helpers ~on_call ~on_dropped ~on_unused ~file sources =
  let checked, library_functions = Lazy.force !library_now in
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
      closed = Hashtbl.create 16;
      file = "";
      program = new_names ();
      files = Hashtbl.create 4;
      used = Hashtbl.create 4;
      alone = Hashtbl.create 4;
      imports = Hashtbl.create 4;
      below = Hashtbl.create 16;
      below_names = Hashtbl.create 16;
      has_owners = Hashtbl.create 1;
      reaches = Below.none ();
      seen_fields = ref None;
      all_fields = ref None;
      helpers;
    }
  in
  let mistakes = ref [] in
  (* Any mistake but a name that nobody uses: such a program is not looked at any further. A file with an unused name is, but it is not kept. *)
  let serious = ref false and has_unused = Hashtbl.create 4 in
  let noted = Hashtbl.create 16 in
  let note (found : pos * string) =
    if not (Hashtbl.mem noted found) then (
      Hashtbl.replace noted found ();
      mistakes := found :: !mistakes)
  in
  (* ---- what is kept ---- *)
  let known = Hashtbl.create 64 in
  let reused source =
    let use key =
      Option.iter
        (fun (facts : Kept.facts) ->
          List.iter (fun (name, declared) -> Hashtbl.replace shared.table name declared) facts.types;
          List.iter (fun (name, value) -> Hashtbl.replace shared.done_constants name value) facts.constants;
          Hashtbl.replace known source.name { source; facts; rest = lazy (Kept.read_rest key); changed = false; fresh = false })
        (Kept.read_facts key)
    in
    if reuse then Option.iter use (Lazy.force source.key)
  in
  List.iter reused sources;
  (* The names of a file that is the same as before matter only if one that is not uses it, also through others. *)
  let needed = Hashtbl.create 64 in
  let is_fresh source = not (Hashtbl.mem known source.name) in
  List.iter (fun source -> if is_fresh source || Hashtbl.mem needed source.name then List.iter (fun other -> Hashtbl.replace needed other ()) source.uses) (List.rev sources);
  (* ---- the names of all files, then their bodies ---- *)
  let others = Hashtbl.create 16 and numbers = Hashtbl.create 64 in
  let failed = Hashtbl.create 4 in
  let declared source =
    let fresh = is_fresh source in
    if not (fresh || Hashtbl.mem needed source.name) then None
    else
      let world =
        { shared with file = source.name; program = new_names (); files = Hashtbl.create 4; used = Hashtbl.create 4; alone = Hashtbl.create 4; imports = Hashtbl.create 4; has_owners = Hashtbl.create 8; reaches = Below.start numbers source.name; seen_fields = ref None; all_fields = ref None }
      in
      let definitions = Lazy.force (if fresh then source.definitions else source.outline) in
      made_kinds := [];
      (* Nothing is known of what a file with a mistake in its names offers, so nothing is said about those that use it. *)
      let sure = not (List.exists (Hashtbl.mem failed) source.uses) in
      match if sure then declare ~others ~alone:source.alone world world.program ~library:false definitions with
      | () when sure ->
          Hashtbl.replace others source.name world;
          if fresh then Some (source, world, definitions, !made_kinds) else None
      | () ->
          Hashtbl.replace failed source.name ();
          None
      | exception Mistake (pos, message) ->
          Hashtbl.replace failed source.name ();
          serious := true;
          note (pos, message);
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
    (source, own, uses_of world ~library:false definitions, tests, !made_kinds, !good)
  in
  let defined = List.map define_file (List.filter_map declared sources) in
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
        let facts = { Kept.effects; types = List.sort_uniq compare (kinds @ types source.name); constants; limited = List.sort compare limited; promises = None; proven = None; calls = None; dropped = None } in
        let rest = Lazy.from_val { Kept.functions = List.of_seq (Hashtbl.to_seq_values own); tests } in
        Hashtbl.replace known source.name { source; facts; rest; changed = true; fresh = true })
    defined;
  let all = List.filter_map (fun source -> Hashtbl.find_opt known source.name) sources in
  (* ---- what only all files together show ---- *)
  let add one = List.iter (fun (f : T.func) -> Hashtbl.replace functions f.id f) (Lazy.force one.rest).functions in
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
    (* What the evaluator says can depend on any file. Then this stands in place of all their paths: a list of all files for each of them would grow with the
       square of their number. *)
    let any_file = "" in
    let all_texts = lazy (Kept.digest (List.concat_map (fun source -> [ source.path; source.text ]) sources)) in
    let of_path digest path = if path = any_file then Some (Lazy.force all_texts) else Option.map digest (Hashtbl.find_opt by_path path) in
    let text source = source.text and signatures source = Lazy.force source.signatures in
    let are_same { Kept.bodies; signatures = others } =
      let is_same digest (path, old) = of_path digest path = Some old in
      List.for_all (is_same text) bodies && List.for_all (is_same signatures) others
    in
    (* Two functions that get the path of each file which counts for an answer about `one`, with its bodies and with its signatures alone; and what they got. *)
    let looking one =
      let into_bodies = Hashtbl.create 8 and at_signatures = Hashtbl.create 8 in
      let look all path = if path <> "library" && path <> one.source.path then Hashtbl.replace all path () in
      let noted all digest = List.map (fun path -> (path, Option.get (of_path digest path))) (List.of_seq (Hashtbl.to_seq_keys all)) in
      (look into_bodies, look at_signatures, fun () -> { Kept.bodies = noted into_bodies text; signatures = noted at_signatures signatures })
    in
    (* Else nobody asks for the digests. *)
    let is_kept one = Lazy.force one.source.key <> None in
    let limited = Hashtbl.create 16 in
    List.iter (fun one -> List.iter (fun id -> Hashtbl.replace limited id ()) one.facts.limited) all;
    let to_run = lazy (List.iter add all; { T.types = shared.table; functions; constants = shared.done_constants; tests = []; file }) in
    (* Lengths and limits in types. Only what is about a function with some, or makes a value of a type with some, is looked at, and most programs have none. *)
    let unproven one =
      if (Hashtbl.length limited = 0 && one.facts.effects.ruled = []) || Option.fold ~none:false ~some:are_same one.facts.proven then []
      else
        let into_bodies, at_signatures, looked = looking one in
        let { Kept.effects; constants; _ } = one.facts in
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
          let program = Lazy.force to_run in
          into_bodies any_file;
          let result = (Hashtbl.find program.functions id).result in
          let rule = { (List.hd parts) with e = T.Global (id, types); ty = Fun (List.map (fun (part : T.expr) -> part.ty) parts, result) } in
          Fitting.works_out program { rule with e = T.Call (rule, parts); ty = result }
        in
        ignore (Proven.calls ~on_limit:(fun one -> found := one :: !found) ~works_out ~find ~looked:at_signatures ~table:shared.table ~has_rules:(Lazy.force has_rules) shared.done_constants (functions @ constants @ tests));
        if !found = [] && is_kept one then (
          one.facts <- { one.facts with proven = Some (looked ()) };
          one.changed <- true);
        List.sort_uniq compare !found
    in
    let promises one =
      match one.facts.promises with
      | Some looked when are_same looked -> []
      | _ ->
          let into_bodies, _, looked = looking one in
          let { Kept.effects; constants; _ } = one.facts in
          let own = List.filter_map (fun (f : Effects.one) -> Option.map (fun _ -> f.id) f.written) effects.functions in
          let broken = Promises.check ~find ~looked:into_bodies shared.done_constants own (List.map snd constants) (Lazy.force one.rest).tests in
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
    let unnamed = lazy (Places.has_unnamed ~json:true (Lazy.force to_run)) in
    let broken = List.concat_map both all @ List.concat_map (fun one -> shrinks_nowhere to_run ~unnamed one.facts.effects.Effects.functions) all in
    let effects, unused = Effects.check_effects library_functions (List.map (fun one -> one.facts.effects) all) in
    (match effects @ broken with
    | [] -> ()
    | found -> mistakes := List.rev (List.sort compare (found @ !mistakes)));
    (* Only `tessera check` asks. *)
    let written one = List.filter_map (fun (f : Effects.one) -> Option.map (fun _ -> find f.id) f.written) one.facts.effects.functions in
    let calls one =
      match one.facts.calls with
      | Some (looked, calls) when are_same looked -> calls
      | _ ->
          let _, at_signatures, looked = looking one in
          let calls = Proven.calls ~find ~looked:at_signatures ~table:shared.table ~has_rules:(Lazy.force has_rules) shared.done_constants (written one) in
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
    if !mistakes = [] then (
      Option.iter (fun on_call -> List.iter (fun one -> List.iter on_call (calls one)) all) on_call;
      Option.iter (fun on_dropped -> List.iter (fun one -> List.iter on_dropped (dropped one)) all) on_dropped;
      Option.iter (fun on_unused -> List.iter on_unused (Lazy.force unused)) on_unused));
  (* Each file without mistakes is kept, also if there are some in others. *)
  let save one key =
    if one.fresh then Kept.save_rest key (Lazy.force one.rest);
    if one.changed then Kept.save_facts key one.facts
  in
  List.iter (fun one -> if not (Hashtbl.mem has_unused one.source.name) then Option.iter (save one) (Lazy.force one.source.key)) all;
  if !mistakes <> [] then Error (List.rev !mistakes)
  else
    let tests = List.concat_map (fun one -> if whole || one.fresh then (Lazy.force one.rest).tests else []) all in
    Ok { T.types = shared.table; functions; constants = shared.done_constants; tests; file }

(* The files of a program, each behind those that it uses; `file` is the path of the last one, that the compiler was given. All
   mistakes, one for each definition. Not `whole`: only whether there are mistakes; the program lacks what is the same as before. *)
let program ?(helpers = false) ?(whole = true) ?on_call ?on_dropped ?on_unused ~file sources =
  (* Handed on at the end, since what is kept can get lost halfway. *)
  let calls = ref [] and dropped = ref [] and unused = ref [] in
  let noted all = Option.map (fun _ one -> all := one :: !all) in
  let check reuse =
    calls := [];
    dropped := [];
    unused := [];
    check ~reuse ~whole ~helpers ~on_call:(noted calls on_call) ~on_dropped:(noted dropped on_dropped) ~on_unused:(noted unused on_unused) ~file sources
  in
  let found = try check true with Kept.Lost -> check false in
  Kept.finish ();
  Option.iter (fun on_call -> List.iter on_call (List.rev !calls)) on_call;
  Option.iter (fun on_dropped -> List.iter on_dropped (List.rev !dropped)) on_dropped;
  Option.iter (fun on_unused -> List.iter on_unused (List.rev !unused)) on_unused;
  found
