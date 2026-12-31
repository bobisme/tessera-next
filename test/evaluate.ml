(* evaluate PROGRAM INPUT...: what a program says in the evaluator, for each of these files. For test/against_python.py.
   evaluate --test PROGRAM: what its tests say. For test/names.py. *)

open Tessera

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [] -> prerr_endline "evaluate PROGRAM INPUT..."; exit 2
  | words -> (
      let testing = List.hd words = "--test" in
      let words = if testing then List.tl words else words in
      let path = List.hd words and inputs = List.tl words in
      match Files.program ~read:Build.try_read path (Build.read_file path) with
      | Error found, _ -> List.iter (fun (_, why) -> prerr_endline why) found; exit 1
      | Ok program, _ ->
          let one input =
            let said = Eval.run_main program (Build.read_file input) in
            print_string said.out;
            prerr_string said.err
          in
          if testing then print_string (Eval.run_tests program).out else List.iter one inputs)
