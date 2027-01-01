(* ./check plans [FILES] or random SEED COUNT: does plan_check.ml find a fault in the memory plan of a program? And is the plan with marks for what was taken out (Core.gone) the same, and
   does lost.ml find that something is gone without one, or plan_check.ml that a reason is not true? Of its main and of its tests, as they are always made, and without records in
   registers, without joined loops and without copies for known functions. Without FILES: all programs here, the texts of the suite too. It starts none of them. With SHOW=NAME in front it prints the
   functions whose names begin so, as they were and as they are planned. *)

open Tessera

(* What was counted, by name. A part of the random runs has numbers of its own, which are added up at the end. *)
let numbers : (string, int) Hashtbl.t = Hashtbl.create 32
let number name = Option.value ~default:0 (Hashtbl.find_opt numbers name)
let add name n = Hashtbl.replace numbers name (number name + n)
let bad () = number "faults"

let fault format = Printf.ksprintf (fun text -> add "faults" 1; print_endline text) format

(* The variables of a printed function numbered in the order in which they come. *)
let renumbered text =
  let seen = Hashtbl.create 64 in
  let one text =
    let v = Str.matched_string text in
    if not (Hashtbl.mem seen v) then Hashtbl.replace seen v (Hashtbl.length seen);
    "v" ^ string_of_int (Hashtbl.find seen v)
  in
  Str.global_substitute (Str.regexp "\\bv[0-9]+") one text

let kinds_of_marks = [ "is not"; "is"; "never gives"; "no jump"; "left out" ]

(* Not those inside of lost pieces. *)
let rec count_marks = function
  | Core.Gone (g, e) ->
      add (match g.because with Is_not _ -> "is not" | Is _ -> "is" | Never_gives -> "never gives" | No_jump _ -> "no jump" | Left_out _ -> "left out") 1;
      count_marks e
  | Dup (_, e) | Drop (_, e) | Release (_, e) | Open (_, _, _, _, e) | Return e | Once (_, e, _) -> count_marks e
  | Let (_, a, b) | Many (_, a, b) | Block (_, a, b) -> count_marks a; count_marks b
  | If (a, b, c) -> count_marks a; count_marks b; count_marks c
  | _ -> ()

(* With marks for what was taken out it is the same plan, and nothing is gone without one. *)
let with_marks what (lowered : Lower.lowered) plan =
  let next = ref lowered.last and before = ref [] in
  let shapes = Planned.no_shapes () in
  let ((marked, _, _) as with_reasons) = Memory.placed ~shapes ~before:(fun functions -> before := functions) lowered.code (fun () -> incr next; !next) in
  let show title functions =
    let one name (f : Core.func) = if String.starts_with ~prefix:name f.name then Printf.printf "%s: %s\n%s" what title (Core.print f) in
    Option.iter (fun name -> List.iter (one name) functions) (Sys.getenv_opt "SHOW")
  in
  show "in front of the passes" !before;
  show "the plan, with marks" marked;
  let same (f : Core.func) (g : Core.func) =
    count_marks g.body;
    let bare = { g with body = Core.without_marks g.body } in
    if bare <> f && renumbered (Core.print bare) <> renumbered (Core.print f) then
      fault "%s: marks change the plan of %s\n%s--- with them\n%s" what f.name (Core.print f) (Core.print g)
  in
  if List.compare_lengths plan marked <> 0 then fault "%s: with marks there are %d functions, not %d" what (List.length marked) (List.length plan) else List.iter2 same plan marked;
  List.iter (fault "%s: %s" what) (Lost.faults ~before:!before marked);
  List.iter (fault "%s, marks: %s" what) (Plan_check.faults ~shapes with_reasons)

(* Planning is most of the work here, and with marks each plan is made a second time. So of a random program only one of the four ways has them, each time the next one.
   A program in a file has them in all four: so `./check plans FILE` finds again what a random run found. *)
let one_way_with_marks = ref false
let looked = ref 0

let look what (lowered : unit -> Lower.lowered) =
  incr looked;
  let way = ref 0 in
  let one how =
    let marks = (not !one_way_with_marks) || !way = !looked mod 4 in
    incr way;
    match lowered () with
    | exception Syntax.Mistake _ -> ()
    | { code; last } as lowered ->
        let next = ref last in
        let shapes = Planned.no_shapes () in
        let ((functions, _, _) as plan) = Memory.placed ~shapes code (fun () -> incr next; !next) in
        add "plans" 1;
        add "functions" (List.length functions);
        List.iter (fault "%s%s: %s" what how) (Plan_check.faults ~shapes plan);
        let _, kinds, modes = plan in
        let filled = In_loops.program (fun () -> incr next; !next) ~shapes (functions, kinds) in
        if filled != functions then (
          add "with functions in loops" 1;
          List.iter (fault "%s%s, functions in loops: %s" what how) (Plan_check.faults ~shapes (filled, kinds, modes)));
        let unknown, known = Opened_as.unknown shapes in
        add "unknown" unknown;
        add "known" known;
        if marks then with_marks (what ^ how) lowered functions
  in
  one "";
  let off switch how = switch := false; Fun.protect ~finally:(fun () -> switch := true) (fun () -> one how) in
  off Flat.on " (records in objects)";
  off Lower.joins " (loops not joined)";
  off Known.on " (no copies for known functions)"

(* So many good programs each generator gave. *)
let from_generator = "from "

let program ?read ?(name = "") path source =
  (* Those of ./check proven call functions with what these do not allow. *)
  let is_from one = name = one || String.starts_with ~prefix:("plan-" ^ one) (Filename.basename path) in
  Check.let_through := if is_from "proven" || is_from "items" then Some (ref []) else None;
  match Files.program ~read:(Option.value read ~default:Build.try_read) path source with
  | exception Syntax.Mistake _ -> ()
  | Error _, _ -> ()
  | Ok program, _ ->
      add "programs" 1;
      if name <> "" then add (from_generator ^ name) 1;
      if Lower.can_run program then look path (fun () -> Lower.run_lowered program);
      if program.tests <> [] then look (path ^ ", tests") (fun () -> Lower.tests_lowered program)

(* Programs one behind the other, each with a line == NAME in front, and what is said of it behind --. *)
let listed path =
  let step (found, now) line =
    if String.starts_with ~prefix:"== " line then ((match now with Some one -> one :: found | None -> found), Some (line, []))
    else match now with Some (name, lines) when not (String.starts_with ~prefix:"-- " line) -> (found, Some (name, line :: lines)) | _ -> (found, now)
  in
  let found, last = List.fold_left step ([], None) (String.split_on_char '\n' (Build.read_file path)) in
  List.iter (fun (name, lines) -> program (path ^ " " ^ name) (String.concat "\n" (List.rev lines) ^ "\n")) (List.rev (Option.to_list last @ found))

let texts folder = List.filter (fun name -> Filename.check_suffix name ".txt") (List.map (Filename.concat folder) (List.sort compare (Array.to_list (Sys.readdir folder))))

(* COUNT programs, as many from each generator of test/. Those in Python write files, and only programs that compile. *)
let kinds = 12

let random_program kind seed =
  Random.init seed;
  let from_other words = (Build.execute "../_build/default/test/random_programs.exe" words).out in
  match kind with
  | 0 | 1 -> ("random", from_other [ "text"; string_of_int seed ])
  | 2 | 3 -> ("held", from_other [ "held"; "text"; string_of_int seed ])
  | 4 -> ("proven", Proven_random.program ())
  | 5 -> ("items", if seed mod 2 = 0 then Random_items.program () else Random_items.compared ())
  | 6 -> ("odd types", Odd_types.program ~sized:(seed mod 2 = 0) ())
  | 7 -> ("handed", from_other [ "handed"; "text"; string_of_int seed ])
  | 8 -> ("nested", from_other [ "nested"; "text"; string_of_int seed ])
  | _ -> if seed mod 2 = 0 then ("brackets", Bracket_model.(program (List.init 8 (fun i -> draw ~outside:(i mod 3 = 0) ())))) else ("tasks", Tasks_model.(program (List.init 8 (fun i -> draw (match i mod 3 with 0 -> Calm | 1 -> Stops | _ -> Signals)))))

let written_in_python seed count folder =
  let own name = Filename.concat folder name in
  let run words = if Sys.command (words ^ " > /dev/null") <> 0 then fault "fails: %s" words in
  run (Printf.sprintf "python3 state_loops.py %d %d --keep %s --every" seed count (own "loops"));
  run (Printf.sprintf "python3 shared_programs.py %d %d %s" seed count (own "shared"));
  Pieces.files (own "loops") @ Pieces.files (own "shared")

let random seed count =
  one_way_with_marks := true;
  let folder = Own_folder.make "plans" in
  let each = count / kinds in
  let files = Array.of_list (written_in_python seed each folder) in
  let workers = 8 in
  let work w =
    Array.iteri (fun i path -> if i mod workers = w then program ~name:(Filename.basename (Filename.dirname path)) path (Build.read_file path)) files;
    for kind = 0 to kinds - 3 do
      for i = 0 to each - 1 do
        if i mod workers = w then (
          let own = (seed * 1_000_000) + (kind * each) + i in
          let name, text = random_program kind own in
          let before = bad () in
          program ~name (Printf.sprintf "%s %d" name own) text;
          if bad () > before then (
            let kept = Printf.sprintf "../_build/plan-%s-%d.tes" name own in
            Build.write_file kept text;
            Printf.printf "  the program is in %s\n%!" kept))
      done
    done
  in
  let start_one w =
    flush_all ();
    let from, into = Unix.pipe () in
    match Child.fork () with
    | 0 ->
        Hashtbl.reset numbers;
        (try work w with e -> fault "%s" (Printexc.to_string e));
        flush_all ();
        let out = Unix.out_channel_of_descr into in
        Marshal.to_channel out (List.of_seq (Hashtbl.to_seq numbers)) [];
        close_out out;
        Unix._exit 0
    | pid -> Unix.close into; (pid, from)
  in
  let answers = List.map start_one (List.init workers Fun.id) in
  let finish (pid, from) =
    let found : (string * int) list = try Marshal.from_channel (Unix.in_channel_of_descr from) with End_of_file -> fault "a part ended: too much memory or time"; [] in
    ignore (Unix.waitpid [] pid);
    List.iter (fun (name, n) -> add name n) found
  in
  List.iter finish answers;
  let of_generator (name, n) = if String.starts_with ~prefix:from_generator name then Some (Printf.sprintf "%s %d" (String.sub name 5 (String.length name - 5)) n) else None in
  print_endline (String.concat ", " (List.filter_map of_generator (List.sort compare (List.of_seq (Hashtbl.to_seq numbers)))))

let small seed count =
  let one what found =
    if not (Small_plans.is_good found) then add "faults" 1;
    Printf.printf "%s: %s\n" what (Small_plans.said found)
  in
  one "what is there" (Small_plans.look seed count);
  one "who holds what" (Small_holds.look seed count)

let passes seed count =
  let found = Small_passes.look seed count in
  if found.faults <> [] then add "faults" 1;
  print_endline (Small_passes.said found)

let native seed count =
  let faults = Small_passes.native seed count "../_build/small-passes" in
  if faults <> [] then add "faults" 1;
  List.iter print_endline faults;
  Printf.printf "small programs as machine code: %d, %d of them do something else\n" count (List.length faults)

(* Whether the keys of src/passed_plans.ml say all that the checks read. *)
let changed seed count =
  let lowered path = match Files.program ~read:Build.try_read path (Build.read_file path) with Ok program, _ when program.tests <> [] -> [ Lower.tests_lowered program ] | _ -> [] | exception Syntax.Mistake _ -> [] in
  let found = Changed_plans.look seed count (List.concat_map lowered (Pieces.files "good")) in
  if not (Changed_plans.is_good found) then add "faults" 1;
  print_endline (Changed_plans.said found)

let () =
  let start = Unix.gettimeofday () in
  (match List.tl (Array.to_list Sys.argv) with
  | [] ->
      List.iter (fun path -> program path (Build.read_file path)) (Pieces.files "." @ Pieces.files "../programs" @ Pieces.files "../bench");
      List.iter listed (List.concat_map texts [ "."; "stops"; "look"; "explained"; "measured" ])
  (* Of 41 mistakes in the key 20,000 changed plans find 27, and 5,000 only 18. They take ten seconds.
     The small plans take a fiftieth of a millisecond each, the small programs half of one. *)
  | [ "random"; seed; count ] -> let seed = int_of_string seed and count = int_of_string count in random seed count; small seed (20 * count); passes seed (10 * count); native seed (min 300 count); changed seed (max 20_000 (5 * count))
  | [ "small"; seed; count ] -> small (int_of_string seed) (int_of_string count); exit (min 1 (bad ()))
  | [ "changed"; seed; count ] -> changed (int_of_string seed) (int_of_string count); exit (min 1 (bad ()))
  | [ "native"; seed; count ] -> native (int_of_string seed) (int_of_string count); exit (min 1 (bad ()))
  | [ "passes"; seed; count ] -> passes (int_of_string seed) (int_of_string count); exit (min 1 (bad ()))
  | files -> List.iter (fun path -> program path (Build.read_file path)) files);
  Printf.printf "marks: %s\n" (String.concat ", " (List.map (fun kind -> Printf.sprintf "%s %d" kind (number kind)) kinds_of_marks));
  (* Of two types in one group nothing is known, as of the states of streams: 1 of 5,000 objects. If it is 1 of 1,000, src/opened_as.ml or Flat loses them, and the checker sees less. *)
  let unknown = number "unknown" and all = number "unknown" + number "known" in
  Printf.printf "table of shapes: %d objects, %d of them unknown\n" all unknown;
  if (not !one_way_with_marks) && all > 10_000 && unknown * 1000 > all then fault "of %d objects of %d in the table of shapes it does not say as what they are opened" unknown all;
  Printf.printf "plans: %d programs, %d plans, %d of them with functions in loops, %d functions; %d faults, in %.0f seconds\n" (number "programs") (number "plans") (number "with functions in loops") (number "functions") (bad ()) (Unix.gettimeofday () -. start);
  if bad () > 0 || number "plans" = 0 then exit 1
