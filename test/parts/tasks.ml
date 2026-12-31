(* std.task.mapConcurrent: tasks.tes, random programs with what has to hold for them (tasks_model.ml), and a signal at some moments. More of them: ./check tasks. *)

open Tessera
open Harness

(* The programs that a canceled one has started have to be gone. *)
let numbers_of file = if Sys.file_exists file then String.split_on_char '\n' (String.trim (Build.read_file file)) else []

let rec are_gone tries numbers =
  let there = List.filter (fun n -> Sys.file_exists ("/proc/" ^ n)) numbers in
  if there = [] then "gone" else if tries = 0 then "still there: " ^ String.concat " " there else (Unix.sleepf 0.01; are_gone (tries - 1) there)

let show (o : Eval.outcome) = if o.code = 1000 + abs Sys.sigint then Printf.sprintf "%s%s(ended by SIGINT)" o.out o.err else show o

(* Where it says the same in this order when one item comes after the other. Not "lines": the evaluator collects all memory each time a program starts while another one is read, 0.3 G. *)
let in_order = [ "limit"; "none"; "limit 0"; "errors"; "first error"; "codes" ]

(* With a mistake in the runtime many of them can wait for ever: the first one says enough. *)
let until_one_hangs () =
  let hangs = ref false in
  fun work ->
    if !hangs then { Eval.out = "not run, since one before it hangs"; err = ""; code = 0 }
    else
      let began = Unix.gettimeofday () in
      let o = work () in
      if Unix.gettimeofday () -. began > 9.5 then hangs := true;
      o

let fixed () =
  let one entry =
    let at = String.index entry '\n' in
    (String.sub entry 0 at, String.sub entry (at + 1) (String.length entry - at - 1))
  in
  let entries = List.map one (Str.split (Str.regexp "^== ") (Build.read_file "tasks.txt")) in
  match mistakes "tasks.tes" (Build.read_file "tasks.tes") with
  | Error why -> check "tasks.tes" ~got:why ~wanted:"no mistake"
  | Ok program ->
      native_job "tasks.tes" program ~made:"tasks" Lower.run_lowered ~inputs:[ "1" ]
        (fun text base ->
          Build.link_text text base;
          let guarded = until_one_hangs () in
          List.concat_map
            (fun (word, wanted) ->
              let run check =
                let folder = Filename.temp_dir ~temp_dir:folder "tasks" "" in
                let o = guarded (fun () -> Tasks_model.execute ~check base [ word; folder ]) in
                match numbers_of (Filename.concat folder "numbers") with [] -> o | numbers -> { o with out = Printf.sprintf "%s%d programs, %s\n" o.out (List.length numbers) (are_gone 300 numbers) }
              in
              (* A stack of 64 MB takes a while to fill, and that of the checking mode has 1 MB. *)
              let checked = run true in
              [ (if Shown.contains wanted "too deeply" then checked else run false); checked ])
            entries)
        (fun outcomes ->
          let got = List.map show outcomes in
          List.iteri
            (fun i (word, wanted) ->
              let nth k = Option.value (List.nth_opt got k) ~default:(String.concat "" got) ^ "\n" in
              check ("tasks.tes: " ^ word) ~got:(nth (2 * i)) ~wanted;
              check ("tasks.tes, checked: " ^ word) ~got:(nth ((2 * i) + 1)) ~wanted)
            entries);
      let here = List.filter (fun (word, _) -> List.mem word in_order) entries in
      main_in_evaluator_with program (List.map (fun (word, _) -> [ word; "" ]) here) (fun outcomes ->
          List.iter2 (fun (word, wanted) o -> check ("tasks.tes, evaluator: " ^ word) ~got:(show o ^ "\n") ~wanted) here outcomes)

let by_chance () =
  let open Tasks_model in
  Random.init 11;
  let count = if everything then 9 else 3 and moments = 3 in
  let cases = List.init count (fun i -> draw (match i mod 3 with 0 -> Calm | 1 -> Stops | _ -> Signals)) in
  let all = List.init count Fun.id in
  let quiet = List.filter (fun i -> not (exists (( = ) Signal) (List.nth cases i))) all in
  match mistakes "random_tasks.tes" (program cases) with
  | Error why -> check "random tasks" ~got:why ~wanted:"no mistake"
  | Ok program ->
      native_job "random tasks" program ~made:"tasks" Lower.run_lowered ~inputs:[ string_of_int moments ]
        (fun text base ->
          Build.link_text text base;
          let into = base ^ ".said" and guarded = until_one_hangs () in
          let at_moment i at =
            let code, steps = Bracket_model.moment base (string_of_int i) into at 2 in
            let err, said = List.partition (String.starts_with ~prefix:"stopped: ") (split (Build.read_file into)) in
            ({ Eval.out = String.concat "\n" said; err = String.concat "\n" err; code }, steps)
          in
          List.concat_map (fun check -> List.map (fun i -> guarded (fun () -> execute ~check base [ string_of_int i ])) all) [ false; true ]
          @ List.concat_map (fun i -> let _, steps = at_moment i max_int in List.init moments (fun k -> guarded (fun () -> fst (at_moment i (((2 * k) + 1) * steps / (2 * moments)))))) quiet)
        (fun outcomes ->
          let runs = List.map (fun i -> (i, false)) (all @ all) @ List.concat_map (fun i -> List.init moments (fun _ -> (i, true))) quiet in
          if List.compare_lengths runs outcomes <> 0 then check "random tasks" ~got:(String.concat "\n" (List.map show outcomes)) ~wanted:"an answer for each"
          else
            main_in_evaluator_with program (List.map (fun i -> [ string_of_int i ]) quiet) (fun alone ->
                List.iter2
                  (fun (i, may_end) (o : Eval.outcome) ->
                    let acts = List.nth cases i in
                    let alone = List.assoc_opt i (List.combine quiet alone) in
                    let got = match wrong ?alone ~may_end acts ~code:o.code ~out:o.out ~err:o.err with None -> "right" | Some why -> Printf.sprintf "%s\n%s%s" why (show_case acts) (show o) in
                    check (Printf.sprintf "random tasks, %d%s" i (if may_end then ", with a signal" else "")) ~got ~wanted:"right")
                  runs outcomes))

let () = part __FILE__ (fun () -> Bracket_model.hear_all (); fixed (); by_chance ())
