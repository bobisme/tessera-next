(* Files, folders and variables: outside.tes, on the real disk and on the one in memory. *)

open Tessera
open Harness

(* Each run in a folder of its own that has what World says. The answer is what the program printed, and what it left there. *)
let outside_files () =
  let path = "outside.tes" in
  (* What does the same on the real disk and in tests. *)
  let on_both = Both_disks.of_text (Build.read_file "both_disks.txt") in
  match mistakes path (Both_disks.with_tests (Build.read_file path) on_both ^ Both_disks.not_the_real_one (Filename.concat (Sys.getcwd ()) "look")) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      World.set_variables ();
      let contents = this_file () :: List.map (fun file -> Digest.string (Build.read_file file)) [ "world.ml"; "both_disks.ml"; "both_disks.txt" ] in
      let wanted = Build.read_file "outside.txt" in
      let same how (o : Eval.outcome) = check (path ^ ", without links and permissions" ^ how) ~got:o.out ~wanted:(Build.read_file "both_disks.txt") in
      let on_real_disk where run = { Eval.out = Both_disks.to_text (List.map (fun (words, _) -> (words, Both_disks.said (Both_disks.on_real_disk where run words))) on_both); err = ""; code = 9 } in
      let last_first outcomes = match List.rev outcomes with last :: rest -> (last, List.rev rest) | [] -> assert false in
      let compare how outcomes = check (path ^ how) ~got:(all show outcomes) ~wanted in
      check "what asks the system past Disk" ~got:(Both_disks.past_disk ~read:Build.read_file) ~wanted:Both_disks.allowed;
      let count = List.length program.tests in
      let in_tests how outcome = check (path ^ ", in tests" ^ how) ~got:(Both_disks.without_lines (show outcome)) ~wanted:(Both_disks.wanted count) in
      native_job path program ~made:(fst tests) (snd tests) ~inputs:contents
        (fun text base -> Build.link_text text base; [ Build.execute base [] ])
        (fun outcomes -> in_tests ", native" (List.hd outcomes));
      (* The tests come first, so main shows that the disk in memory is left again behind them. *)
      in_evaluator program ~inputs:("outside" :: contents)
        (fun program ->
          let run words = Eval.run_main ~arguments:words program "" in
          let tested = Eval.run_tests program in
          let outside = World.within (folder ^ "/evaluated") (fun () -> List.map run World.runs) in
          (tested :: outside) @ [ on_real_disk (folder ^ "/empty") run ])
        (fun outcomes ->
          let last, outcomes = last_first outcomes in
          in_tests ", evaluator" (List.hd outcomes);
          same ", evaluator" last;
          compare ", evaluator" (List.tl outcomes));
      (* Dear, so only in ./check all. *)
      let long = [ "long lines" ] and long_wanted = "true\ntrue\ntrue\nOk(2)\nErr(LimitExceeded: a line, or a file that is read or written whole, may have at most 8 MiB)\n(code 0)" in
      if everything then
        in_evaluator program ~inputs:("long lines" :: contents)
          (fun program -> World.within (folder ^ "/long") (fun () -> [ Eval.run_main ~arguments:long program "" ]))
          (fun outcomes -> check (path ^ ", long lines, evaluator") ~got:(show (List.hd outcomes)) ~wanted:long_wanted);
      native_job path program ~made:"main" Lower.run_lowered ~inputs:contents
        (fun text base ->
          Build.link_text text base;
          let within work = World.within (base ^ ".world") work in
          let run check = within (fun () -> List.map (Build.execute ~check base) World.runs) in
          let usual = run false and checked = run true in
          (* The evaluator runs in this process, which has to write larger files itself. *)
          let limited = within (fun () -> [ Build.execute "/bin/sh" [ "-c"; "ulimit -f 1; exec \"$0\" \"too large\""; base ] ]) in
          (* To print into a file and to replace it at the same time would lose what is printed. *)
          let printed = within (fun () -> [ Build.execute "/bin/sh" [ "-c"; "\"$0\" \"own output\" > printed; cat printed; exit 7"; base ] ]) in
          let lines = if everything then [ List.hd (within (fun () -> [ Build.execute ~check:true base long ])) ] else [] in
          (if usual = checked then usual else checked) @ limited @ printed @ lines @ [ on_real_disk (base ^ ".empty") (Build.execute base) ])
        (fun outcomes ->
          let last, outcomes = last_first outcomes in
          same ", native" last;
          let printed, outcomes = List.partition (fun (o : Eval.outcome) -> o.code = 7) outcomes in
          check (path ^ ", the file to which it prints") ~got:(all show printed) ~wanted:"before\n190 dropped, closed: true\nErr(Failed(\"Device or resource busy\"))\nErr(Failed(\"Device or resource busy\"))\nbehind\n(code 7)";
          let lines, outcomes = List.partition (fun (o : Eval.outcome) -> String.starts_with ~prefix:"true\n" o.out) outcomes in
          if everything then check (path ^ ", long lines, native") ~got:(all show lines) ~wanted:long_wanted;
          let limited, usual = List.partition (fun (o : Eval.outcome) -> String.starts_with ~prefix:"Err(Failed(\"File too large" o.out) outcomes in
          check (path ^ ", a file that can only be written in part") ~got:(all show limited)
            ~wanted:"Err(Failed(\"File too large\")) Err(Failed(\"File too large\")) Ok(\"text\\n\")\n(code 0)";
          (* What is left there is as World.make made it, and nothing beside it. *)
          match List.tl (List.rev usual) with
          | left :: usual ->
              check (path ^ ", nothing stays beside it") ~got:(string_of_bool (String.starts_with ~prefix:".hidden \"\"\nZ \"\"\na \"text\\n\"\nalso_kept\n" left.out)) ~wanted:"true";
              compare ", native" (List.rev usual)
          | [] -> check (path ^ ", native") ~got:(all show outcomes) ~wanted)

let () = part __FILE__ outside_files
