(* ./check code SEED COUNT: is each object the same to the byte with and without the machine code that was kept? All programs here, a random one for each hundred of
   COUNT, and COUNT random changes of their texts for Cranelift and of the programs themselves. Eight processes share one store that is small, so that it is often
   full, and some damage it. *)

open Tessera

let () = Check.use_snapshot (Harness.unquoted (Build.read_file "../bin/library_snapshot.ml"))

let text_of ?read path source =
  match Files.program ~read:(Option.value read ~default:Build.try_read) path source with
  | Ok program, _ -> (
      let tests () = Clif.program (Lower.tests program) in
      try Some (if Hashtbl.mem program.functions "main" then Clif.program (Lower.run program) else tests ()) with Syntax.Mistake _ | Not_found -> None)
  | Error _, _ | (exception Syntax.Mistake _) -> None

let rec below folder =
  let one name =
    let path = Filename.concat folder name in
    if Sys.is_directory path then below path else if Filename.check_suffix name ".tes" then [ path ] else []
  in
  List.concat_map one (List.sort compare (Array.to_list (Sys.readdir folder)))

(* A change of a program as somebody makes it. *)
let source_changes =
  Kept_code.[
    one_place "\\b[0-9]+\\b" any_number;
    one_place " [-+×] " (fun _ -> pick [ " + "; " - "; " × " ]);
    one_place " [<>≤≥=≠] " (fun _ -> pick [ " < "; " = "; " ≥ " ]);
    one_place "\n  [^\n]*" (fun _ -> "");
    one_place "\"[a-z ]+\"" (fun _ -> "\"other\"");
    (fun text -> "more(n: I64) → I64 ← n + 1\n" ^ text);
  ]

let () =
  let seed = int_of_string Sys.argv.(1) and wanted = int_of_string Sys.argv.(2) in
  let start = Unix.gettimeofday () in
  Harness.(
    Unix.putenv "TESSERA_KEPT_CODE_MOST" "3000000";
    Unix.putenv "TESSERA_OWN_READER" "0";
    let store = Filename.concat folder "code" in
    let paths = Array.of_list (List.concat_map below [ "good"; "files"; "../programs" ]) in
    let random i = (Build.execute "./random_programs.exe" [ "text"; string_of_int (seed + i) ]).out in
    let workers = 8 in
    let work w =
      Random.init ((seed * 100) + w);
      let own = Filename.concat folder (string_of_int w) in
      Sys.mkdir own 0o700;
      let wrong = ref 0 and programs = ref 0 and edits = ref 0 and good = ref 0 and small = ref [] in
      let bad what why text =
        incr wrong;
        let kept = Printf.sprintf "code-%d-%d-%d.clif" seed w !wrong in
        Build.write_file kept text;
        Printf.printf "%s: %s; the text is in test/%s\n%!" what why kept
      in
      let ask what text =
        (* The second time all of it is kept. *)
        List.iter (fun () -> Option.iter (fun why -> bad what why text) (Kept_code.difference ~store own text)) [ (); () ]
      in
      let program what source ?read path =
        match text_of ?read path source with
        | None -> ()
        | Some text ->
            incr programs;
            if String.length text < 150_000 then small := text :: !small;
            ask what text;
            (* Some changes of the program itself, on top of each other. *)
            let now = ref source in
            for _ = 1 to wanted / 400 do
              let next = (Kept_code.pick source_changes) !now in
              match text_of ?read path next with
              | Some text when next <> !now -> incr edits; incr good; now := next; ask (what ^ ", changed") text
              | _ -> ()
            done
      in
      Array.iteri (fun i path -> if i mod workers = w then program path (Build.read_file path) path) paths;
      for i = 1 to wanted / 100 do if i mod workers = w then program (Printf.sprintf "random program %d" (seed + i)) (random i) "random.tes" done;
      let some = wanted / workers in
      let fine, found = Kept_code.rounds ~store ~folder:own ~count:some ~harm:(w < 3) !small in
      List.iter (fun (why, text) -> bad "a changed text" why text) found;
      (!programs, !edits + some, !good + fine, !wrong)
    in
    let start_one w =
      flush_all ();
      let from, into = Unix.pipe () in
      match Child.fork () with
      | 0 ->
          let answer = try work w with e -> print_endline (Printexc.to_string e); (0, 0, 0, 1) in
          let out = Unix.out_channel_of_descr into in
          Marshal.to_channel out answer [];
          close_out out;
          Unix._exit 0
      | pid -> Unix.close into; (pid, from)
    in
    let collect_one (pid, from) =
      let answer = try Marshal.from_channel (Unix.in_channel_of_descr from) with End_of_file -> print_endline "a part ended: too much memory or time"; (0, 0, 0, 1) in
      ignore (Unix.waitpid [] pid);
      answer
    in
    let answers = List.map collect_one (List.map start_one (List.init workers Fun.id)) in
    let sum f = List.fold_left (fun sum answer -> sum + f answer) 0 answers in
    remove folder;
    let wrong = sum (fun (_, _, _, n) -> n) in
    Printf.printf "code: %d programs, %d changes, %d of them good; %d wrong, in %.0f seconds\n" (sum (fun (n, _, _, _) -> n)) (sum (fun (_, n, _, _) -> n)) (sum (fun (_, _, n, _) -> n)) wrong
      (Unix.gettimeofday () -. start);
    if wrong > 0 then exit 1)
