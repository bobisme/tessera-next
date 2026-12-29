(* A whole program: the library first, then the files, each behind those that it uses. Gives the checked program or all mistakes. *)

open Types
open Syntax
open Scope
open Type_names
open Effects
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
      imports = Hashtbl.create 4;
      helpers = false;
    }
  in
  List.iter
    (fun (name, n) -> Hashtbl.replace world.table name (declared (List.init n (fun _ -> "a")) Basic))
    basic;
  let functions = Hashtbl.create 64 in
  let library = Parser.program ~library:true "library" text in
  declare world world.library ~library:true library;
  List.iter (fun d -> hints := 0; ignore (define world world.library functions ~library:true d)) library;
  (match check_effects functions (uses_of world ~library:true library) [] [] with (pos, message) :: _ -> raise (Mistake (pos, message)) | [] -> ());
  (match Unused.take () with (pos, message) :: _ -> raise (Mistake (pos, message)) | [] -> ());
  (world, functions)

let library = lazy (check_library Prelude_text.text)

(* Another one only in test/affected.ml. *)
let library_now = ref library

(* One file: report for report.tes, or "" for the one that the compiler was given. *)
type source = { name : string; definitions : definition list }

(* The files of a program, each behind those that it uses; `file` is the path of the last one, that the compiler was given. All
   mistakes, one for each definition. *)
let program ?(helpers = false) ~file sources =
  let checked, functions = Lazy.force !library_now in
  Hashtbl.reset Unused.notes;
  ignore (Unused.take ());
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
            match define world world.program functions ~library:false d with
            | tests ->
                List.iter note (Unused.take ());
                tests
            | exception Mistake (pos, message) -> failed pos message
            | exception Too_many_hints pos ->
                trying := false;
                undo := [];
                failed pos "too many calls inside each other to find out which functions are meant; give this value a name and a type on a line of its own")
          definitions)
      all
  in
  if !mistakes = [] then (
    let uses = List.concat_map (fun (world, definitions) -> uses_of world ~library:false definitions) all in
    let constants = List.of_seq (Hashtbl.to_seq shared.done_constants) in
    let broken = Promises.check functions shared.done_constants (List.map fst uses) (List.map snd constants) tests in
    mistakes := List.rev (List.sort compare (check_effects functions uses constants tests @ broken)));
  if !mistakes <> [] then Error (List.rev !mistakes)
  else Ok { T.types = shared.table; functions; constants = shared.done_constants; tests; file }
