(* ./check plans [FILES] or random SEED COUNT: does plan_check.ml find a fault in the memory plan of a program? Of its main and of its tests, as they are always made, and without records in
   registers, without joined loops and without copies for known functions. Without FILES: all programs here, the texts of the suite too. It starts none of them. With SHOW=NAME in front it prints the plans of the
   functions whose names begin so. *)

open Tessera

let plans = ref 0
let functions = ref 0
let bad = ref 0
let programs = ref 0

let look what (lowered : unit -> Lower.lowered) =
  let one how =
    match lowered () with
    | exception Syntax.Mistake _ -> ()
    | { code; last } ->
        let next = ref last in
        let shapes = Planned.no_shapes () in
        let plan = Memory.placed ~shapes code (fun () -> incr next; !next) in
        let code, _, _ = plan in
        incr plans;
        functions := !functions + List.length code;
        Option.iter (fun name -> List.iter (fun (f : Core.func) -> if String.starts_with ~prefix:name f.name then print_endline (Core.print f)) code) (Sys.getenv_opt "SHOW");
        List.iter (fun why -> incr bad; Printf.printf "%s%s: %s\n%!" what how why) (Plan_check.faults ~shapes plan)
  in
  one "";
  let off switch how = switch := false; Fun.protect ~finally:(fun () -> switch := true) (fun () -> one how) in
  off Flat.on " (records in objects)";
  off Lower.joins " (loops not joined)";
  off Known.on " (no copies for known functions)"

(* How many good programs each generator gave. *)
let by_name : (string * int) list ref = ref []

let program ?read ?(name = "") path source =
  (* Those of ./check proven call functions with what these do not allow. *)
  let is_from one = name = one || String.starts_with ~prefix:("plan-" ^ one) (Filename.basename path) in
  Check.let_through := if is_from "proven" || is_from "items" then Some (ref []) else None;
  match Files.program ~read:(Option.value read ~default:Build.try_read) path source with
  | exception Syntax.Mistake _ -> ()
  | Error _, _ -> ()
  | Ok program, _ ->
      incr programs;
      if name <> "" then by_name := (name, 1 + Option.value ~default:0 (List.assoc_opt name !by_name)) :: List.remove_assoc name !by_name;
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
let kinds = 11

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
  | _ -> if seed mod 2 = 0 then ("brackets", Bracket_model.(program (List.init 8 (fun i -> draw ~outside:(i mod 3 = 0) ())))) else ("tasks", Tasks_model.(program (List.init 8 (fun i -> draw (match i mod 3 with 0 -> Calm | 1 -> Stops | _ -> Signals)))))

let written_in_python seed count folder =
  let own name = Filename.concat folder name in
  let run words = if Sys.command (words ^ " > /dev/null") <> 0 then (incr bad; print_endline ("fails: " ^ words)) in
  run (Printf.sprintf "python3 state_loops.py %d %d --keep %s --every" seed count (own "loops"));
  run (Printf.sprintf "python3 shared_programs.py %d %d %s" seed count (own "shared"));
  Pieces.files (own "loops") @ Pieces.files (own "shared")

let random seed count =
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
          let before = !bad in
          program ~name (Printf.sprintf "%s %d" name own) text;
          if !bad > before then (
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
        (try work w with e -> incr bad; print_endline (Printexc.to_string e));
        flush_all ();
        let out = Unix.out_channel_of_descr into in
        Marshal.to_channel out (!programs, !plans, !functions, !bad, !by_name) [];
        close_out out;
        Unix._exit 0
    | pid -> Unix.close into; (pid, from)
  in
  let failed = !bad in
  let answers = List.map start_one (List.init workers Fun.id) in
  List.iter
    (fun (pid, from) ->
      let a, b, c, d, names = try Marshal.from_channel (Unix.in_channel_of_descr from) with End_of_file -> print_endline "a part ended: too much memory or time"; (0, 0, 0, 1, []) in
      ignore (Unix.waitpid [] pid);
      programs := !programs + a; plans := !plans + b; functions := !functions + c; bad := !bad + d - failed;
      List.iter (fun (name, n) -> by_name := (name, n + Option.value ~default:0 (List.assoc_opt name !by_name)) :: List.remove_assoc name !by_name) names)
    answers;
  print_endline (String.concat ", " (List.map (fun (name, n) -> Printf.sprintf "%s %d" name n) (List.sort compare !by_name)))

let small seed count =
  let found = Small_plans.look seed count in
  if not (Small_plans.is_good found) then incr bad;
  print_endline (Small_plans.said found)

let () =
  let start = Unix.gettimeofday () in
  (match List.tl (Array.to_list Sys.argv) with
  | [] ->
      List.iter (fun path -> program path (Build.read_file path)) (Pieces.files "." @ Pieces.files "../programs" @ Pieces.files "../bench");
      List.iter listed (List.concat_map texts [ "."; "stops"; "look"; "explained"; "measured" ])
  (* The small ones take a fiftieth of a millisecond each. *)
  | [ "random"; seed; count ] -> random (int_of_string seed) (int_of_string count); small (int_of_string seed) (20 * int_of_string count)
  | [ "small"; seed; count ] -> small (int_of_string seed) (int_of_string count); exit (min 1 !bad)
  | files -> List.iter (fun path -> program path (Build.read_file path)) files);
  Printf.printf "plans: %d programs, %d plans, %d functions; %d faults, in %.0f seconds\n" !programs !plans !functions !bad (Unix.gettimeofday () -. start);
  if !bad > 0 || !plans = 0 then exit 1
