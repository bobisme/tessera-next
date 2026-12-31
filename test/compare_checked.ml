(* The type checker in Tessera against the one in OCaml: for all .tes files with those that they use, the programs of test/refused, and
   damaged pieces of them.

   compare_checked SEED COUNT FOLDER   the files stand somewhere in this folder
   compare_checked FILE                only prints what OCaml finds in it; `library` in place of FILE: the library itself
   compare_checked cost FILE           only does the work, to count its instructions

   Each definition is compared by itself. What Tessera does not know yet it says: "not built here yet". That is counted, and is no difference. With TESSERA_MESSAGES=1
   it lists the messages that came up. *)

open Tessera

open Checked_same

(* ---- all of them ---- *)

let workers = 4

(* So many programs for one start of the command: it reads the library only once. *)
let batch = 100

let rec take n = function x :: rest when n > 0 -> let some, others = take (n - 1) rest in (x :: some, others) | rest -> ([], rest)

let build folder command =
  let source = Filename.concat folder "programs/compiler/src/checker.tes" in
  match Files.program ~read:Build.try_read source (Build.read_file source) with
  | Ok program, _ -> Build.link (Lower.run program) command
  | Error ((at, message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" at.file at.line at.col message)
  | Error [], _ -> assert false

(* What the command says to each of these programs. If it stops, each by itself, to find the one that did it. *)
let rec ask command library paths =
  let outcome = Build.execute command (library :: paths) in
  if outcome.code = 0 then
    let parts = answers outcome.out in
    if List.length parts <> List.length paths then failwith "not one answer for each program";
    parts
  else match paths with [ _ ] -> [ Printf.sprintf "%s(code %d)" outcome.err outcome.code ] | _ -> List.concat_map (fun path -> ask command library [ path ]) paths

let compare_all seed damaged_count folder =
  Random.init seed;
  let on_disk = Pieces.files folder in
  let small = List.map (fun (name, text) -> { Pieces.name; files = Pieces.split text }) (Pieces.refused ()) in
  let one path = Option.value (Pieces.small_program path) ~default:[ (Pieces.main, Build.read_file path) ] in
  let bases = Array.of_list (List.filter (List.for_all (fun (_, text) -> text <> "")) (List.map one on_disk @ List.map (fun (program : Pieces.program) -> program.files) small)) in
  let pieces = Pieces.phrases @ Pieces.phrases @ Pieces.signs in
  let damaged = List.init damaged_count (fun i -> { Pieces.name = Printf.sprintf "damaged %d" i; files = Pieces.damaged_program pieces bases }) in
  let odd = List.init (damaged_count / 5) (fun i -> { Pieces.name = Printf.sprintf "odd types %d" i; files = [ (Pieces.main, Odd_types.program ()) ] }) in
  let itself = Filename.concat folder "programs/compiler/src/checker.tes" in
  let at path = { Pieces.name = path; files = [] } in
  let groups = [ ("files", true, List.map at on_disk); ("refused programs", false, small); ("damaged programs", false, damaged); ("programs with odd types", false, odd); ("program, the checker itself with all its files", false, [ at itself ]) ] in
  let own = Filename.temp_dir "tessera-checked" "" in
  let command = Filename.concat own "check" and library = Filename.concat own "library" in
  build folder command;
  Build.write_file library Prelude_text.text;
  let of_library = Build.execute command [ library ] in
  let form = Checked.library_form () in
  (match form with
  | Some form when of_library.code <> 0 ->
      (* Without the library there is nothing to compare with. *)
      Printf.printf "NOTHING COMPARED: the library has a form that is new in OCaml, %s, and Tessera cannot read it: %s\n" form of_library.err;
      List.iter Sys.remove [ command; library ];
      Unix.rmdir own;
      exit 0
  | _ -> ());
  let of_it = compare_library ~whole:form ~kept:(fun _ -> library) (of_library.out ^ of_library.err) in
  let library_same = of_it.differ = 0 in
  Printf.printf "the library as a file: definitions: %d the same; %d not built here yet; %s\n" of_it.same of_it.missing (if library_same then "no difference" else Printf.sprintf "%d DIFFERENT" of_it.differ);
  flush_all ();
  let work n ~last_only cases =
    let found = nothing () in
    let mine = List.filteri (fun i _ -> i mod workers = n) cases in
    let rec go = function
      | [] -> ()
      | cases ->
          let some, rest = take batch cases in
          let folder i = Printf.sprintf "%s/%d-%d" own n i in
          let place i (program : Pieces.program) = if program.files = [] then program.name else (Pieces.write (folder i) program; Filename.concat (folder i) Pieces.main) in
          let paths = List.mapi place some in
          List.iter2 (compare_program ~last_only found) some (ask command library paths);
          List.iteri (fun i (program : Pieces.program) -> if program.files <> [] then Pieces.remove (folder i) program) some;
          go rest
    in
    go mine;
    found
  in
  let good = ref library_same in
  let messages = nothing () in
  List.iter
    (fun (what, last_only, cases) ->
      let worker n =
        let path = Filename.concat own (Printf.sprintf "%d.said" n) in
        flush_all ();
        match Child.fork () with
        | 0 -> Build.write_file path (Marshal.to_string (work n ~last_only cases) []); Unix._exit 0
        | pid -> (pid, path)
      in
      let said (pid, path) =
        (match snd (Unix.waitpid [] pid) with Unix.WEXITED 0 -> () | _ -> failwith "a worker ended early");
        let found : found = Marshal.from_string (Build.read_file path) 0 in
        Sys.remove path;
        found
      in
      let all = List.map said (List.init workers worker) in
      let sum f = List.fold_left (fun n one -> n + f one) 0 all in
      List.iter (fun one -> Hashtbl.iter (count messages.why) one.why; Hashtbl.iter (count messages.lacking) one.lacking; Hashtbl.iter (count messages.said) one.said; Hashtbl.iter (count messages.marked) one.marked; Hashtbl.iter (count messages.differing) one.differing) all;
      let differ = sum (fun one -> one.differ) in
      if differ > 0 then good := false;
      Printf.printf "%d %s: %d files handled completely; definitions: %d the same, %d of them with a mistake; %d not built here yet; %s\n%!" (List.length cases) what (sum (fun one -> one.whole))
        (sum (fun one -> one.same)) (sum (fun one -> one.refused)) (sum (fun one -> one.missing))
        (if differ = 0 then "no difference" else Printf.sprintf "%d DIFFERENT" differ))
    groups;
  (* The same from outside, with the lines of the program and in the order of `tessera check`. Each program is a start of both commands, so not all damaged ones. *)
  let compiler = Filename.concat folder "_build/default/bin/main.exe" in
  let outside = List.map at on_disk @ small @ List.filteri (fun i _ -> i mod 10 = 0) (damaged @ odd) in
  let worker n =
    let path = Filename.concat own (Printf.sprintf "%d.said" n) in
    flush_all ();
    match Child.fork () with
    | 0 ->
        let look (program : Pieces.program) =
          let folder = Printf.sprintf "%s/outside-%d" own n in
          let place = if program.files = [] then program.name else (Pieces.write folder program; Filename.concat folder Pieces.main) in
          let found = from_outside ~compiler ~command ~library place in
          let read path = Build.try_read path in
          (* Only OCaml has this form. *)
          let is_new () = List.exists (fun (one : Checked.said) -> one.whole <> None || List.exists Option.is_some one.each) (Checked.of_program ~package:Manifest.somewhere ~read place (Build.read_file place)) in
          let found = match found with Different _ when is_new () -> Not_built | _ -> found in
          if program.files <> [] then Pieces.remove folder program;
          match found with Different text -> Different (program.name ^ ": " ^ text) | _ -> found
        in
        Build.write_file path (Marshal.to_string (List.map look (List.filteri (fun i _ -> i mod workers = n) outside)) []);
        Unix._exit 0
    | pid -> (pid, path)
  in
  let said (pid, path) =
    (match snd (Unix.waitpid [] pid) with Unix.WEXITED 0 -> () | _ -> failwith "a worker ended early");
    let found : outside list = Marshal.from_string (Build.read_file path) 0 in
    Sys.remove path;
    found
  in
  let all = List.concat_map said (List.init workers worker) in
  let different = List.filter_map (function Different text -> Some text | _ -> None) all in
  let number kind = List.length (List.filter (( = ) kind) all) in
  Printf.printf "%d programs from outside, as tessera check prints their mistakes: %d the same, %d not built here yet, %s\n%!" (List.length outside) (number Same) (number Not_built)
    (if different = [] then "no difference" else Printf.sprintf "%d DIFFERENT" (List.length different));
  if different <> [] then good := false;
  List.iter print_endline (List.take 3 different);
  Sys.remove command;
  Sys.remove library;
  Unix.rmdir own;
  let list table = List.iter (fun (text, n) -> Printf.printf "%7d %s\n" n text) (List.sort (fun (_, a) (_, b) -> compare b a) (List.of_seq (Hashtbl.to_seq table))) in
  print_endline "not asked of either, so \"the same\" says nothing about them: lengths and limits in types";
  Printf.printf "calls and places that Tessera cannot judge, since a function of the library has a form that is not built there yet: %d\n" (Hashtbl.fold (fun _ n all -> n + all) messages.lacking 0);
  List.iter (fun name -> good := false; Printf.printf "WRONG: Tessera says that %s has a form that is not built there yet\n" name) (wrongly_lacking of_library.out messages);
  if form = None then (
    let more, built = not_listed of_library.out in
    List.iter (fun name -> good := false; Printf.printf "WRONG: %s of the library is not built, and does not stand in waiting_in_library\n" name) more;
    List.iter (fun name -> good := false; Printf.printf "%s of the library is built now: take it out of waiting_in_library\n" name) built);
  List.iter (fun why -> good := false; Printf.printf "WRONG: Tessera calls this not built, and it does not stand in waiting_forms: %s\n" why) (new_forms messages);
  print_endline "not built here yet:";
  list messages.why;
  if Sys.getenv_opt "TESSERA_MESSAGES" <> None then (
    print_endline "needs these functions of the library:"; list messages.lacking;
    print_endline "messages:"; list messages.said);
  Hashtbl.iter
    (fun form n -> if n >= 5 && not (Hashtbl.mem messages.differing form) then Printf.printf "\"%s\" is new in OCaml, but there is no difference: if Tessera has it, take the mark out of src/\n" form)
    messages.marked;
  if not !good then (
    print_endline "A mistake in one of the two. Or a new form that only OCaml has: then say so in src/, see src/not_in_tessera.ml.";
    exit 1)

let () =
  match Array.to_list Sys.argv with
  | [ _; seed; count; folder ] -> compare_all (int_of_string seed) (int_of_string count) folder
  | [ _; "library" ] -> print_string (Checked.library_text ())
  | [ _; "cost"; file ] -> Checked.work file (Build.read_file file)
  | [ _; file ] -> List.iter (fun (one : Checked.said) -> Printf.printf "-- %s\n%s" one.file one.text) (Checked.of_program ~read:Build.try_read file (Build.read_file file))
  | _ -> prerr_endline "compare_checked SEED COUNT FOLDER, compare_checked FILE or compare_checked library"; exit 2
