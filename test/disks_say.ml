(* ./check disks SEED COUNT: see both_disks.ml. ./check disks write: both_disks.txt anew, from the real disk. Look at the diff. *)
open Tessera

let () =
  let text = Build.read_file Both_disks.path in
  (* Its own tests are for the suite; three of them fail. *)
  let without = String.sub text 0 (Str.search_forward (Str.regexp "^# ---- tests have") text 0) in
  let program text = match Files.program ~read:Build.try_read Both_disks.path text with Ok program, _ -> program | Error found, _ -> List.iter (fun (_, why) -> prerr_endline why) found; exit 1 in
  let folder = Filename.temp_dir "tessera-disks" "" in
  let base = Filename.concat folder "main" and where = Filename.concat folder "empty" in
  let main = program text in
  Build.link_text (Clif.program (Lower.run main)) base;
  let native words = Both_disks.said (Both_disks.on_real_disk where (Build.execute base) words) in
  let evaluated words = Both_disks.said (Both_disks.on_real_disk where (fun words -> Eval.run_main ~arguments:words main "") words) in
  let wrong = ref 0 in
  let ways, runs =
    match Array.to_list Sys.argv with
    | _ :: "write" :: _ ->
        let runs = [ [ "everywhere" ]; [ "steps"; "2" ] ] in
        Build.write_file "both_disks.txt" (Both_disks.to_text (List.map (fun words -> (words, native words)) runs));
        (0, List.length runs)
    | _ ->
        let first = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
        let part from =
          let runs = List.init (min 50 (first + count - from)) (fun i -> [ "steps"; string_of_int (from + i) ]) in
          let answers = List.map (fun words -> (words, native words)) runs in
          let differ (words, answer) = if evaluated words <> answer then (incr wrong; Printf.printf "%s: the evaluator on the real disk\n%!" (String.concat " " words)) in
          List.iter differ answers;
          let tests = program (Both_disks.with_tests without answers) in
          let tested = Filename.concat folder "tests" in
          Build.link_text (Clif.program (Lower.tests tests)) tested;
          let look how (o : Eval.outcome) = if o.code <> 0 then (incr wrong; Printf.printf "%s, on the disk in memory:\n%s%s\n%!" how o.out o.err) in
          look "native" (Build.execute tested []);
          look "the evaluator" (Eval.run_tests tests)
        in
        let rec go from = if from < first + count then (part from; go (from + 50)) in
        go first;
        (4, count)
  in
  List.iter (fun name -> let path = Filename.concat folder name in if Sys.file_exists path then Sys.remove path) (Array.to_list (Sys.readdir folder));
  Unix.rmdir folder;
  Printf.printf "%d runs in %d ways, %d wrong\n" runs ways !wrong;
  if !wrong > 0 then exit 1
