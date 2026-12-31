(* All tests of the compiler. What they are stands in parts/, one file for each program and area; harness.ml has what they share. *)

open Tessera
open Harness

let suite () =
  (* A form that reader.rs does not know is a failure here, not only slower. *)
  Unix.putenv "TESSERA_OWN_READER" "1";
  (* Before anything runs beside this process, so that the others do not check the library again. *)
  Cost.part "checking the library";
  ignore (Lazy.force checked_library);
  (* All bodies too, once: each process would read those that it needs again. The command reads them one by one: see `command`. *)
  Hashtbl.iter (fun _ f -> ignore (Typed.the_body f)) (snd (Lazy.force !Check.library_now));
  ignore (Lazy.force library);
  ignore (Scope.library_by_last_name (fst (Lazy.force !Check.library_now)).library.functions);
  (* A program or two reach this limit, and take longer than all others together. ./check all takes a third of
     the real one, 3,000,000, which alone was 1.9 of its 60 G. *)
  Cover.most_steps := if everything then 1_000_000 else 100_000;
  let made = Filename.concat folder "made-code" and code = Build.cache_folder "code" in
  Unix.putenv Cost.made_file made;
  Cost.part "starting the parts";
  start_parts ();
  Cost.part "end";
  collect_sides ();
  let made = if Sys.file_exists made then Cost.made_anew ~folder:code (Build.read_file made) else 0 in
  remove folder;
  Results.forget_old ();
  print_string (Buffer.contents complaints);
  Cost.show ();
  Printf.printf "suite: %d checks passed, %d failed; %d of %d programs unchanged, not run again\n" !passed !failures !unchanged !programs;
  let by = lazy (Digest.to_hex (Digest.file Sys.executable_name)) in
  let most, why = Results.limit ~setup ~by ~programs:!programs ~unchanged:!unchanged in
  let cheap = Cost.within_limit ~why "suite" most in
  let as_written = Cost.as_written () in
  print_string (Cost.made_line made);
  (* What the evaluator said is kept, and would cost nothing the next time: then the same tests would pass. *)
  if not as_written then Results.failed ~setup:evaluator None;
  if not (cheap && as_written) || !failures > 0 then exit 1

(* Nothing old is collected, here and in the processes that fork: each is over before that would pay. *)
let () = ignore (Gc.ramp_up suite)
