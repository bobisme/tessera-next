(* ./check tasks SEED COUNT [MOMENTS]: random programs with std.task.mapConcurrent, natively and with checked memory, each a few times since the times differ. Then those without a
   signal of their own get SIGINT at so many moments: 20 by default. *)

open Tessera
open Tasks_model

let () =
  let seed = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  let moments = if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else 20 in
  Bracket_model.hear_all ();
  Random.init seed;
  let cases = List.init count (fun i -> draw (match i mod 3 with 0 -> Calm | 1 -> Stops | _ -> Signals)) in
  let text = program cases in
  let folder = Filename.temp_dir "tessera-tasks" "" in
  let file name = Filename.concat folder name in
  Build.write_file (file "tasks.tes") text;
  let program = match Files.program ~read:Build.try_read "tasks.tes" text with
    | Ok program, _ -> program
    | Error ((pos, why) :: _), _ -> Printf.printf "%s:%d:%d: %s\n" (file "tasks.tes") pos.line pos.col why; exit 1
    | Error [], _ -> assert false
  in
  let base = file "tasks" in
  Build.link (Lower.run program) base;
  let has_signal = exists (( = ) Signal) in
  (* Each case is a process, some at the same time. *)
  let one i acts =
    let word = string_of_int i and bad = ref 0 in
    let alone = if has_signal acts then None else Some (Eval.run_main ~arguments:[ word ] program "") in
    let look how ~may_end ~code ~out ~err =
      match wrong ?alone ~may_end acts ~code ~out ~err with
      | None -> ()
      | Some why ->
          incr bad;
          if !bad < 3 then Printf.printf "case %d, %s: %s\n%s--- it said\n%s%s(code %d)\n%s%!" i how why (show_case acts) out err code
            (match alone with Some o -> Printf.sprintf "--- alone\n%s%s(code %d)\n" o.out o.err o.code | None -> "")
    in
    for _ = 1 to 3 do
      List.iter (fun check -> let o = execute ~check base [ word ] in look (if check then "checked" else "native") ~may_end:false ~code:o.code ~out:o.out ~err:o.err) [ false; true ]
    done;
    if not (has_signal acts) then (
      let into = file ("said " ^ word) in
      let at_moment at =
        let code, steps = Bracket_model.moment base word into at 2 in
        let said, err = List.partition (fun line -> not (String.starts_with ~prefix:"stopped: " line)) (split (Build.read_file into)) in
        let lines lines = String.concat "" (List.map (fun line -> line ^ "\n") lines) in
        look (Printf.sprintf "a signal behind %d instructions" at) ~may_end:true ~code ~out:(lines said) ~err:(lines err);
        steps
      in
      let all = at_moment max_int in
      if all > 0 then for _ = 1 to moments do ignore (at_moment (Random.int all)) done);
    Unix._exit (min 1 !bad)
  in
  let failed = ref 0 and running = ref 0 in
  let wait () = (match Unix.wait () with _, Unix.WEXITED 0 -> () | _ -> incr failed); decr running in
  List.iteri
    (fun i acts ->
      if !running >= 12 then wait ();
      flush_all ();
      incr running;
      if Child.fork () = 0 then (Random.init (seed + i); one i acts))
    cases;
  while !running > 0 do wait () done;
  Printf.printf "tasks: %d programs, %d wrong\n" count !failed;
  if !failed = 0 then ignore (Sys.command (Printf.sprintf "rm -rf %s" (Filename.quote folder))) else exit 1
