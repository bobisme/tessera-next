(* All tests of the compiler. Whatever runs, runs twice: as a native program and in the evaluator. *)

open Tessera

let failures = ref 0
let passed = ref 0

let check name ~got ~wanted =
  if got = wanted then incr passed
  else (
    incr failures;
    Printf.printf "FAILED %s\n--- wanted\n%s\n--- got\n%s\n" name wanted got)

(* A new folder, removed at the end. *)
let folder = Filename.temp_dir "tessera-suite" ""

let remove folder =
  Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  Sys.rmdir folder

let mistakes ?helpers file text =
  let show (pos : Syntax.pos) message = Printf.sprintf "%d:%d: %s" pos.line pos.col message in
  match Check.program ?helpers (Parser.program file text) with
  | Ok program -> Ok program
  | Error found -> Error (String.concat "\n" (List.map (fun (pos, message) -> show pos message) found))
  | exception Syntax.Mistake (pos, message) -> Error (show pos message)

let show (o : Eval.outcome) = Printf.sprintf "%s%s(code %d)" o.out o.err o.code

(* Everything runs in processes of its own, all at the same time, so one that does not end has a name and takes nobody along.
   The answer comes back in a file. *)
type job = { pid : int; answer : string; compare : Eval.outcome list -> unit }

let jobs = ref []
let count = ref 0
let failure why = [ { Eval.out = ""; err = why; code = -1 } ]

let job work compare =
  incr count;
  let base = Filename.concat folder (string_of_int !count) in
  let answer = base ^ ".answer" in
  flush_all ();
  match Unix.fork () with
  | 0 ->
      let outcomes = try work base with Build.Failed why -> failure why | e -> failure (Printexc.to_string e) in
      Out_channel.with_open_bin answer (fun out -> Marshal.to_channel out outcomes []);
      Unix._exit 0
  | pid -> jobs := { pid; answer; compare } :: !jobs

let evaluated work = job (fun _ -> work ())

let native functions inputs =
  job (fun base ->
      Build.link functions base;
      let run input =
        let usual = Build.execute ~input base [] and checked = Build.execute ~check:true ~input base [] in
        if usual = checked then usual else { checked with err = "memory: " ^ checked.err }
      in
      List.map run inputs)

let collect () =
  List.iter
    (fun job ->
      match Unix.waitpid [] job.pid with
      | _, Unix.WEXITED 0 -> job.compare (In_channel.with_open_bin job.answer Marshal.from_channel)
      | _ -> job.compare (failure "ended: too much memory or time"))
    (List.rev !jobs);
  jobs := []

let all show outcomes = String.concat "\n" (List.map show outcomes)

(* ---- programs with tests ---- *)

let test_file ?helpers path ~wanted =
  match mistakes ?helpers path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      evaluated (fun () -> [ Eval.run_tests program ]) (fun o -> check (path ^ ", evaluator") ~got:(all show o) ~wanted);
      native (Lower.tests program) [ "" ] (fun outcomes ->
          check (path ^ ", native") ~got:(String.concat "\n" (List.map show outcomes)) ~wanted)

let failing =
  "FAILED double \"bad\"\n  got 4, expected 5\nFAILED \"a block\"\n  line 11: this does not hold: 3 = 4\n\
   FAILED \"a condition\"\n  line 15: this does not hold\nFAILED \"never above 100\"\n  line 19: this does not hold\n\
  \  with n = 8392123148533390784\n  with word = \"b \"\n5 tests, 4 failed\n(code 1)"

(* ---- a program with input ---- *)

let run_file path cases =
  match mistakes path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      let name input = Printf.sprintf "%s with %S" path input in
      let compare how outcomes =
        if List.length outcomes <> List.length cases then check (path ^ how) ~got:(all show outcomes) ~wanted:"an answer for each input"
        else List.iter2 (fun (input, wanted) o -> check (name input ^ how) ~got:(show o) ~wanted) cases outcomes
      in
      let inputs = List.map fst cases in
      evaluated (fun () -> List.map (Eval.run_main program) inputs) (compare ", evaluator");
      native (Lower.run program) inputs (compare ", native")

let table rows = String.concat "\n" ("bird    total   mean" :: rows) ^ "(code 0)"

let birds_cases =
  [
    (* The example of the guide. *)
    ( "owl forest 2\nheron marsh 4\nheron lake 11\nowl desert 1\n",
      table [ "heron      15    7.5"; "owl         2    2.0"; "line 4: unknown place desert" ] );
    ("", table []);
    ("\n  \n\t\n", table []);
    ("a lake 500\nb lake 501\nc lake 0\nd lake 1", table [ "a         500  500.0"; "d           1    1.0"; "line 2: 501 is not in 1 to 500"; "line 3: 0 is not in 1 to 500" ]);
    ("a lake x\na lake\na lake 1 2\n", table [ "line 1: \"x\" is not a number"; "line 2: expected 3 words, got 2"; "line 3: expected 3 words, got 4" ]);
    ("b lake 1\na lake 1\nc lake 1\nc lake 2\n", table [ "c           3    1.5"; "a           1    1.0"; "b           1    1.0" ]);
    ("kåkå lake 3\r\n鳥 marsh 1\n", table [ "kåkå        3    3.0"; "鳥           1    1.0" ]);
    ("x lake 1\nx lake 1\nx lake 2\nx lake 1\n", table [ "x           5    1.2" ]);
  ]

(* ---- lists of small programs: == name, the program, -- what is said ---- *)

(* `size`: so that nobody loses some of them unnoticed. *)
let read_list path ~size =
  let finish (name, program, said) = (name, String.concat "\n" (List.rev program) ^ "\n", String.concat "\n" (List.rev said)) in
  let starts prefix line = String.starts_with ~prefix line in
  let rest line = String.sub line 3 (String.length line - 3) in
  let step (found, now) line =
    match now with
    | _ when starts "== " line -> (Option.to_list (Option.map finish now) @ found, Some (rest line, [], []))
    | Some (name, program, said) when starts "-- " line -> (found, Some (name, program, rest line :: said))
    | Some (name, program, []) -> (found, Some (name, line :: program, []))
    | _ -> (found, now)
  in
  let found, last = List.fold_left step ([], None) (String.split_on_char '\n' (Build.read_file path)) in
  let all = List.rev (Option.to_list (Option.map finish last) @ found) in
  check (path ^ ", number of programs") ~got:(string_of_int (List.length all)) ~wanted:(string_of_int size);
  all

let refused () =
  List.iter
    (fun (name, program, wanted) ->
      let got = match mistakes "p.tes" program with Ok _ -> "good" | Error found -> found in
      check ("refused: " ^ name) ~got ~wanted)
    (read_list "refused.txt" ~size:60)

let stops () =
  List.iter
    (fun (name, program, wanted) ->
      match mistakes "p.tes" program with
      | Error found -> check ("stops: " ^ name) ~got:found ~wanted
      | Ok program ->
          let said (o : Eval.outcome) =
            match o.code with 101 when o.out = "" -> String.trim o.err | 0 when o.err = "" -> o.out | _ -> show o
          in
          let compare how o = check ("stops: " ^ name ^ how) ~got:(all said o) ~wanted in
          evaluated (fun () -> [ Eval.run_main program "" ]) (compare ", evaluator");
          native (Lower.run program) [ "" ] (compare ", native"))
    (read_list "stops.txt" ~size:20)

(* ---- the guide ---- *)

(* The programs that the guide shows as a whole stand there word by word. *)
let guide () =
  let step (blocks, now) line =
    match now with
    | None -> (blocks, if line = "```tessera" then Some [] else None)
    | Some lines when line = "```" -> (String.concat "\n" (List.rev ("" :: lines)) :: blocks, None)
    | Some lines -> (blocks, Some (line :: lines))
  in
  let blocks, _ = List.fold_left step ([], None) (String.split_on_char '\n' (Build.read_file "../guide/WRITING.md")) in
  let one name =
    let path = Printf.sprintf "../programs/%s/program.tes" name in
    let got = if List.mem (Build.read_file path) blocks then "in the guide" else "not in the guide" in
    check (path ^ " and guide/WRITING.md") ~got ~wanted:"in the guide"
  in
  List.iter one [ "birds"; "scores" ]

(* ---- the command itself ---- *)

let command () =
  let birds = "../programs/birds/program.tes" and target = Filename.concat folder "birds" in
  let input, table = List.hd birds_cases in
  let tessera ?input words ~wanted =
    check ("tessera " ^ String.concat " " words) ~got:(show (Build.execute ?input "../bin/main.exe" words)) ~wanted
  in
  let wrong = Filename.concat folder "wrong.tes" in
  Build.write_file wrong "f(n: I64) → String ← n\n";
  tessera [ "check"; birds ] ~wanted:"(code 0)";
  tessera [ "check"; wrong ]
    ~wanted:(Printf.sprintf "%s:1:22: expected String, got I64\n  f(n: I64) → String ← n\n  %s^\n(code 1)" wrong (String.make 21 ' '));
  tessera [ "build"; birds; "-o"; target ] ~wanted:"(code 0)";
  check "the program that tessera build made" ~got:(show (Build.execute ~input target [])) ~wanted:table;
  tessera ~input [ "run"; birds ] ~wanted:table;
  tessera [ "test"; birds ] ~wanted:"3 tests, 0 failed\n(code 0)";
  tessera [ "test"; "failing.tes" ] ~wanted:failing;
  check "tessera without words" ~got:(string_of_int (Build.execute "../bin/main.exe" []).code) ~wanted:"2"

(* Too much for the evaluator. If an append copied the list each time, the limit of time would end it. *)
let large () =
  let text =
    "grouped(n: I64, d: Dict String (Array String)) → Dict String (Array String) ←\n\
    \   if n = 0 then d else grouped(n - 1, insert(d, \"a\", [..getOr(get(d, \"a\"), []), \"x\"]))\n\
     main(input: String) → String ← f\"{length(getOr(grouped(300000, Dict.from([]))[\"a\"], []))}\"\n"
  in
  match mistakes "large.tes" text with
  | Error found -> check "an append to a list that a Dict still holds" ~got:found ~wanted:"a good program"
  | Ok program ->
      native (Lower.run program) [ "" ] (fun o ->
          check "an append to a list that a Dict still holds does not copy it" ~got:(all show o) ~wanted:"300000(code 0)")

let () =
  refused ();
  large ();
  command ();
  guide ();
  stops ();
  test_file "language.tes" ~wanted:"79 tests, 0 failed\n(code 0)";
  test_file "memory.tes" ~wanted:"28 tests, 0 failed\n(code 0)";
  test_file ~helpers:true "library.tes" ~wanted:"1 tests, 0 failed\n(code 0)";
  test_file "own_types.tes" ~wanted:"1 tests, 0 failed\n(code 0)";
  test_file "../programs/birds/program.tes" ~wanted:"3 tests, 0 failed\n(code 0)";
  test_file "failing.tes" ~wanted:failing;
  run_file "../programs/birds/program.tes" birds_cases;
  collect ();
  remove folder;
  Printf.printf "suite: %d checks passed, %d failed\n" !passed !failures;
  if not (Build.within_limit "suite" 4.0) || !failures > 0 then exit 1
