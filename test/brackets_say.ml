(* ./check brackets SEED COUNT [EVERY]: random programs with task.bracket against the model in bracket_model.ml, natively, natively with checked memory, and those without signals in the
   evaluator. Then each of those without signals of its own gets SIGINT at each EVERYth instruction: 1 by default. *)

open Tessera
open Bracket_model

let () =
  let seed = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  let every = if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else 1 in
  hear_all ();
  Random.init seed;
  let cases = List.init count (fun i -> draw ~outside:(i mod 3 = 0) ()) in
  let text = program cases in
  let folder = Filename.temp_dir "tessera-brackets" "" in
  let file name = Filename.concat folder name in
  Build.write_file (file "brackets.tes") text;
  let program = match Files.program ~read:Build.try_read "brackets.tes" text with
    | Ok program, _ -> program
    | Error ((pos, why) :: _), _ -> Printf.printf "%s:%d:%d: %s\n" (file "brackets.tes") pos.line pos.col why; exit 1
    | Error [], _ -> assert false
  in
  let base = file "brackets" in
  Build.link (Lower.run program) base;
  let wrong = ref 0 in
  let differs i how ~got ~wanted =
    incr wrong;
    Printf.printf "case %d, %s\n  wanted %s\n  got    %s\n%s%!" i how wanted got (case i (List.nth cases i))
  in
  let each i acts =
    let word = string_of_int i and wanted = show (fst (model acts)) in
    let look how got = if got <> wanted then differs i how ~got ~wanted in
    look "native" (of_outcome (Build.execute base [ word ]));
    look "checked" (of_outcome (Build.execute ~check:true base [ word ]));
    if not (sends acts) then look "evaluator" (of_outcome (Eval.run_main ~arguments:[ word ] program ""))
  in
  List.iteri each cases;
  Printf.printf "brackets: %d programs, %d wrong\n%!" count !wrong;
  (* Each moment is a run of its own, so many processes share them. *)
  let workers = 32 in
  let moments i acts =
    let possible = possible acts in
    let _, all = at_moment base i ~into:(file "count") max_int in
    let one w =
      match Child.fork () with
      | 0 ->
          let into = file (Printf.sprintf "out %d" w) and bad = ref 0 in
          let rec go at =
            if at <= all then (
              let got, _ = at_moment base i ~into at in
              if not (List.mem got possible) then (
                incr bad;
                if !bad < 3 then differs i (Printf.sprintf "the signal behind %d of %d instructions" at all) ~got ~wanted:("one of\n    " ^ String.concat "\n    " possible));
              go (at + (every * workers)))
          in
          go (w * every);
          Unix._exit (min 1 !bad)
      | pid -> pid
    in
    let pids = List.init workers one in
    let failed = List.filter (fun pid -> snd (Unix.waitpid [] pid) <> Unix.WEXITED 0) pids in
    if failed <> [] then incr wrong;
    all / every
  in
  let tried = List.fold_left ( + ) 0 (List.mapi (fun i acts -> if i mod 3 = 0 then moments i acts else 0) cases) in
  Printf.printf "brackets: a signal at %d moments; %d wrong in all\n" tried !wrong;
  if !wrong = 0 then ignore (Sys.command (Printf.sprintf "rm -rf %s" (Filename.quote folder))) else exit 1
