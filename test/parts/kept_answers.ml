(* When a program does not have to run again: results.ml. *)

open Tessera
open Harness

let switches () =
  let without switch = switch := false; Fun.protect ~finally:(fun () -> switch := true) Results.switches in
  check "each switch counts for a kept answer" ~got:(string_of_int (List.length (List.sort_uniq compare (Results.switches () :: List.map without [ Lower.joins; Flat.on; Known.on ])))) ~wanted:"4"

let results () =
  let digest = Results.digest in
  let key ?(setup = "s") ?(text = "t") ?(inputs = [ "i"; "" ]) () = Results.key ~setup ~text ~inputs in
  let setup ?(words = [ "a"; "b" ]) ?(files = [ "f" ]) () = Results.setup_of ~commands:[ ("p", words) ] ~files in
  let all =
    [
      key (); key ~setup:"r" (); key ~text:"u" (); key ~inputs:[ "i" ] (); key ~inputs:[ "i"; ""; "" ] (); key ~inputs:[ ""; "i" ] ();
      key ~setup:"st" ~text:"" (); setup (); setup ~words:[ "ab" ] (); setup ~words:[ "a"; "c" ] (); setup ~files:[ "g" ] ();
    ]
  in
  let texts = List.concat_map (fun n -> [ String.make n '\000'; String.make n 'a' ]) (List.init 100 succ) @ List.init 800 (fun i -> String.init 100 (fun k -> Char.chr (if k = i / 8 then 1 lsl (i mod 8) else 0))) in
  let place file = Place.place ~main:"a/main.tes" { Syntax.file; line = 3; col = 5 } in
  (* The library stops at a line of its own only if something is wrong in it, so no program shows this. *)
  check "the place of a stop" ~got:(String.concat "| " (List.map place [ "a/main.tes"; "a/other.tes"; "library" ])) ~wanted:"line 3: | in other.tes, line 3: | in the library, line 3: ";
  check "another digest for another text" ~got:(string_of_int (List.length (List.sort_uniq compare (List.map Digest.string texts)))) ~wanted:"1000";
  check "another key for whatever is different" ~got:(string_of_int (List.length (List.sort_uniq compare all))) ~wanted:"11";
  check "the same key for the same" ~got:(key ()) ~wanted:(List.hd all);
  (* What the evaluator said. The key has to change with its files, the library, the program and what the evaluator does with it. *)
  (* not_in_tessera.ml: whoever uses it in types.ml changes nothing in the evaluator. *)
  check "the files of the evaluator" ~got:(String.concat " " (List.filter (( <> ) "not_in_tessera") (Results.evaluator_files (Build.read_file "modules.txt"))))
    ~wanted:"child common csv derived disk drawn eval file_names hashtbl json letter_tables letters outside place process ranges rules sha256 spelling typed types";
  check "the files that make the machine code" ~got:(String.concat " " (List.filter (( <> ) "not_in_tessera") (Results.maker_files (Build.read_file "modules.txt"))))
    ~wanted:"asked below cases circles clif common core cover csv derived digest drawn flat floats hashtbl impossible in_loops joined json known late lost lower machine_text memory never_stops numbered opened_as out passed_plans place plan_check planned ranges rules runtime_holds scope spelling syntax texts typed types";
  let setups = List.map (fun changed -> Results.evaluator_setup ~read:(fun name -> if name = changed then "changed" else name) (Build.read_file "modules.txt")) [ ""; "eval"; "json"; "derived"; "spelling"; "hashtbl_stubs.c"; "rights_stubs.c" ] in
  check "another file of the evaluator" ~got:(string_of_int (List.length (List.sort_uniq compare setups))) ~wanted:"7";
  check "each file in C belongs to one that calls it" ~got:(String.concat " " (List.sort compare (List.map snd Results.stubs)))
    ~wanted:(String.concat " " (List.filter (String.ends_with ~suffix:".c") (List.sort compare (Array.to_list (Sys.readdir "../src")))));
  let maker ?(setup = "s") changed = Results.maker_setup ~setup ~read:(fun name -> if name = changed then "changed" else name) (Build.read_file "modules.txt") in
  check "another file behind the checked program" ~got:(string_of_int (List.length (List.sort_uniq compare (maker ~setup:"r" "" :: List.map maker [ ""; "clif"; "json"; "memory"; "types"; "eval"; "hashtbl_stubs.c" ])))) ~wanted:"7";
  let runner changed = Results.runner ~read:(fun name -> if name = changed then "changed" else name) in
  check "another file that runs the programs" ~got:(string_of_int (List.length (List.sort_uniq compare (List.map runner [ ""; "build.ml"; "child.ml"; "child_stubs.c"; "dune" ])))) ~wanted:"5";
  (* If something new comes here that can change what a program is taken to say, it belongs to Results.runner_files. *)
  let uses_of_build = List.find (String.starts_with ~prefix:"../src/build.ml:") (String.split_on_char '\n' (Build.read_file "modules.txt")) in
  let is_ours name = Sys.file_exists (Printf.sprintf "../src/%s.ml" (String.uncapitalize_ascii name)) in
  (* Of eval.ml it has only the type of an outcome, and digest.ml makes the keys themselves. *)
  check "what build.ml uses" ~got:(String.concat " " (List.filter is_ours (List.tl (String.split_on_char ' ' uses_of_build)))) ~wanted:"Child Clif Digest Eval";
  check "the files behind the lowered program" ~got:(String.concat " " (Results.counted_files (Build.read_file "modules.txt"))) ~wanted:"cases circles clif core digest flat floats hashtbl in_loops known late lost machine_text memory numbered opened_as out passed_plans place plan_check planned runtime_holds texts";
  let counted ?(setup = "s") changed = Results.counted_setup ~setup ~read:(fun name -> if name = changed then "changed" else name) (Build.read_file "modules.txt") in
  check "another file behind the lowered program" ~got:(string_of_int (List.length (List.sort_uniq compare (counted ~setup:"r" "" :: List.map counted [ ""; "clif"; "memory"; "flat"; "types"; "hashtbl_stubs.c" ])))) ~wanted:"6";
  let lowered ?(setup = "s") ?(inputs = [ "i" ]) ?(last = 1) name = Results.key_of_lowered ~setup ~lowered:{ code = [ { name; params = []; results = []; body = Core.Int 0L } ]; last } ~inputs in
  check "another key for another lowered program" ~got:(string_of_int (List.length (List.sort_uniq compare [ lowered "f"; lowered "g"; lowered "f"; lowered ~last:2 "f"; lowered ~setup:"r" "f"; lowered ~inputs:[ "j" ] "f" ]))) ~wanted:"5";
  let program text = match mistakes "p.tes" text with Ok program -> program | Error why -> failwith why in
  let world, functions = Lazy.force !Check.library_now in
  let types = world.table in
  let library = Results.library_for_keys ~types functions in
  let key ?(setup = "s") ?(library = library) ?(inputs = [ "i" ]) text = Results.key_of_program ~setup ~program:(Results.program_digest ~library (program text)) ~inputs in
  let base = "type A ← B | C\nlimit ← 1\nlist ← map([1], n ↦ n)\nf(n: I64) → I64 ← n\ntest f\n  \"a\": 1 ⇒ 1\n" in
  let changed (old, new_) = key (Str.replace_first (Str.regexp_string old) new_ base) in
  let other = Hashtbl.copy functions in
  Hashtbl.remove other "Array.map";
  (* Only the digest: a function that is not in the table counts as one of the program, which would change the key as well. *)
  let other = { library with digest = (Results.library_for_keys ~types other).digest } in
  let other_types = Hashtbl.copy types in
  Hashtbl.remove other_types "Option";
  let other_types = { library with digest = (Results.library_for_keys ~types:other_types functions).digest } in
  (* The bodies of the library, which stand in a text of their own. *)
  let stored = !Typed.stored in
  Typed.stored := stored ^ " ";
  let bodies = Results.library_for_keys ~types functions in
  Typed.stored := stored;
  let keys =
    [ key base; key ~library:bodies base; key ~setup:"r" base; key ~inputs:[] base; key ~inputs:[ "i"; "" ] base; key ~library:other base; key ~library:other_types base ]
    @ List.map changed [ ("| C", "| D"); ("limit ← 1", "limit ← 2"); ("← n\n", "← n + 0\n"); ("1 ⇒ 1", "1 ⇒ 2"); ("\"a\"", "\"b\""); ("limit", "\nlimit") ]
  in
  check "another key for whatever the evaluator could say otherwise" ~got:(string_of_int (List.length (List.sort_uniq compare keys))) ~wanted:"13";
  check "the same key for the same program" ~got:(key base) ~wanted:(List.hd keys);
  let native = [ key_of_native "p" ~made:"main" [ "i" ]; key_of_native "p" ~made:"not joined" [ "i" ]; key_of_native "p" ~made:"main" [ "j" ]; key_of_native "q" ~made:"main" [ "i" ] ] in
  check "another key for a program that is made in another way" ~got:(string_of_int (List.length (List.sort_uniq compare native))) ~wanted:"4";
  (* What `everything` and Results.runs_all ask for. *)
  let rules = String.split_on_char '\n' (Build.read_file "dune") in
  let known name = List.mem ("  (env_var " ^ name ^ ")") rules in
  check "dune runs the tests again if something else is asked for" ~got:(String.concat " " (List.filter known [ "TESSERA_TEST_ALL"; "TESSERA_TEST_KEPT" ])) ~wanted:"TESSERA_TEST_ALL TESSERA_TEST_KEPT";
  let outcomes = [ { Eval.out = "a\n1 2 3\n"; err = ""; code = 0 }; { out = ""; err = "é"; code = 101 } ] in
  let cost = { Results.making = 1234567.0; running = 89.0 } in
  let text = Results.to_text ~cost outcomes in
  let read text = match Results.of_text text with Some found when found = (outcomes, cost) -> "the same" | Some _ -> "wrong" | None -> "damaged" in
  check "outcomes as text" ~got:(read text) ~wanted:"the same";
  let damaged = List.init (String.length text) (fun i -> [ String.sub text 0 i; String.mapi (fun k c -> if k = i then '~' else c) text ]) in
  check "damaged outcomes" ~got:(String.concat " " (List.sort_uniq compare (List.map read (List.concat damaged)))) ~wanted:"damaged";
  let real = !Results.folder in
  Results.folder := Own_folder.make "results";
  let setup = "setup" and one = "one" and two = "two" and other = [ { Eval.out = "b"; err = ""; code = 0 } ] in
  let found key = if Results.find ~setup key = None then "no" else "yes" in
  Results.passed one outcomes;
  let shown { Results.making; running } = Printf.sprintf "%.0f %.0f" (making /. 1e6) (running /. 1e6) in
  let cost_of making made = shown (Results.cost_of ~all:100e6 ~making ~made) in
  check "without what the next run finds" ~got:(String.concat ", " [ cost_of None 0; cost_of (Some 30e6) 0; cost_of (Some 30e6) 20; cost_of (Some 30e6) 1000 ]) ~wanted:"100 0, 30 70, 30 37, 30 0";
  check "making counts once" ~got:(shown (Results.but_made { making = 30e6; running = 70e6 })) ~wanted:"0 70";
  let costs key = match Results.find_with_cost ~setup key with Some (_, found) -> found = cost | None -> false in
  Results.passed ~cost "costly" outcomes;
  check "and with it what it cost" ~got:(string_of_bool (costs "costly")) ~wanted:(string_of_bool (not (Results.runs_all ())));
  check "what passed is used again" ~got:(found one) ~wanted:(if Results.runs_all () then "no" else "yes");
  Results.passed two outcomes;
  Results.failed ~setup (Some (one, other));
  check "the program that failed is kept only under its text" ~got:(String.concat " " (Results.keys_to_keep one [ "a"; "b" ] @ Results.keys_to_keep two [ "a"; "b" ])) ~wanted:"one two a b";
  check "after a failure nothing is" ~got:(found one ^ found two) ~wanted:"nono";
  Results.passed two outcomes;
  check "nor what started before the failure" ~got:(found two) ~wanted:"no";
  Results.write two ~time:(Unix.gettimeofday () +. 0.5) (Results.to_text outcomes);
  Results.write one ~time:(Unix.gettimeofday () +. 0.5) (Results.to_text outcomes);
  check "what started later is, but not the program that failed" ~got:(found two ^ found one) ~wanted:(if Results.runs_all () then "nono" else "yesno");
  let marked count =
    let keys = List.init count (Printf.sprintf "%d of %d together" count) in
    Results.failed_together ~setup:"together" (List.map (fun key -> (key, other)) keys);
    List.length (List.filter Results.has_failed keys)
  in
  check "ten that fail are marked, of eleven none" ~got:(Printf.sprintf "%d %d" (marked 10) (marked 11)) ~wanted:"10 0";
  (* 8 s where every program has to run again, and only there. *)
  let limits = Buffer.create 100 in
  let limit ?(setup = "new") ?(by = "a") ?(programs = 9) unchanged = Printf.bprintf limits "%.0f " (fst (Results.limit ~setup ~by:(lazy by) ~programs ~unchanged)) in
  let ran_before setup = Results.write (digest [ "everything ran"; setup; "a" ]) ~time:(Results.started -. 10.0) (string_of_float (Results.started -. 20.0)) in
  let failed_before setup ago = Results.write (setup ^ ".failed") ~time:(Results.started -. ago) "" in
  limit 9; limit 8; limit ~programs:0 0; limit 5; limit 1;
  (* The second one ran at the same time, in another workspace. *)
  limit 0; limit 0;
  ran_before "new"; limit 0;
  limit ~by:"b" 0; limit ~setup:"other" 0;
  failed_before "new" 30.0; limit 0;
  failed_before "new" 15.0; limit 0;
  check "8 s only where every program has to run again" ~got:(Buffer.contents limits) ~wanted:(if everything then "8 8 8 8 8 8 8 8 8 8 8 8 " else "4 4 4 6 8 8 8 4 8 8 4 8 ");
  Results.folder := Filename.concat (Filename.concat !Results.folder one) "below a file";
  Results.passed two outcomes;
  check "a folder that cannot be written" ~got:(found two) ~wanted:"no";
  Results.folder := Filename.dirname (Filename.dirname !Results.folder);
  remove !Results.folder;
  Results.folder := real

let () = part __FILE__ ~side:"small ones" (fun () -> switches (); results ())
