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

let mistakes file text =
  let show (pos : Syntax.pos) message = Printf.sprintf "%d:%d: %s" pos.line pos.col message in
  match Check.program (Parser.program file text) with
  | Ok program -> Ok program
  | Error found -> Error (String.concat "\n" (List.map (fun (pos, message) -> show pos message) found))
  | exception Syntax.Mistake (pos, message) -> Error (show pos message)

let show (o : Eval.outcome) = Printf.sprintf "%s%s(code %d)" o.out o.err o.code

(* Native programs are built and run by processes of their own, all at the same time. The answer comes back in a file. *)
type job = { pid : int; answer : string; compare : Eval.outcome list -> unit }

let jobs = ref []
let count = ref 0

let native functions inputs compare =
  incr count;
  let base = Filename.concat folder (string_of_int !count) in
  let answer = base ^ ".answer" in
  flush_all ();
  match Unix.fork () with
  | 0 ->
      let outcomes =
        try
          Build.link functions base;
          let run input =
            let usual = Build.execute ~input base [] and checked = Build.execute ~check:true ~input base [] in
            if usual = checked then usual else { checked with err = "memory: " ^ checked.err }
          in
          List.map run inputs
        with Build.Failed why -> [ { Eval.out = ""; err = why; code = -1 } ]
      in
      Out_channel.with_open_bin answer (fun out -> Marshal.to_channel out outcomes []);
      Unix._exit 0
  | pid -> jobs := { pid; answer; compare } :: !jobs

let collect () =
  List.iter
    (fun job ->
      ignore (Unix.waitpid [] job.pid);
      job.compare (In_channel.with_open_bin job.answer Marshal.from_channel))
    (List.rev !jobs);
  jobs := []

(* ---- programs with tests ---- *)

let test_file path ~wanted =
  match mistakes path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      let evaluated = Eval.run_tests program in
      check (path ^ ", evaluator") ~got:(show evaluated) ~wanted;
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
      List.iter (fun (input, wanted) -> check (name input ^ ", evaluator") ~got:(show (Eval.run_main program input)) ~wanted) cases;
      native (Lower.run program) (List.map fst cases) (fun outcomes ->
          if List.length outcomes <> List.length cases then check path ~got:(String.concat "\n" (List.map show outcomes)) ~wanted:"an answer for each input"
          else List.iter2 (fun (input, wanted) o -> check (name input ^ ", native") ~got:(show o) ~wanted) cases outcomes)

let table rows = String.concat "\n" ("bird    total   mean" :: rows) ^ "(code 0)"

let birds =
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

let read_list path =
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
  List.rev (Option.to_list (Option.map finish last) @ found)

let refused () =
  List.iter
    (fun (name, program, wanted) ->
      let got = match mistakes "p.tes" program with Ok _ -> "good" | Error found -> found in
      check ("refused: " ^ name) ~got ~wanted)
    (read_list "refused.txt")

let stops () =
  List.iter
    (fun (name, program, wanted) ->
      match mistakes "p.tes" program with
      | Error found -> check ("stops: " ^ name) ~got:found ~wanted
      | Ok program ->
          let said (o : Eval.outcome) =
            match o.code with 101 when o.out = "" -> String.trim o.err | 0 when o.err = "" -> o.out | _ -> show o
          in
          check ("stops: " ^ name ^ ", evaluator") ~got:(said (Eval.run_main program "")) ~wanted;
          native (Lower.run program) [ "" ] (fun outcomes ->
              check ("stops: " ^ name ^ ", native") ~got:(String.concat "\n" (List.map said outcomes)) ~wanted))
    (read_list "stops.txt")

let () =
  refused ();
  stops ();
  test_file "language.tes" ~wanted:"76 tests, 0 failed\n(code 0)";
  test_file "memory.tes" ~wanted:"22 tests, 0 failed\n(code 0)";
  test_file "../examples/birds.tes" ~wanted:"3 tests, 0 failed\n(code 0)";
  test_file "failing.tes" ~wanted:failing;
  run_file "../examples/birds.tes" birds;
  collect ();
  remove folder;
  Printf.printf "suite: %d checks passed, %d failed\n" !passed !failures;
  if !failures > 0 || not (Build.within_limit "suite" 5.0) then exit 1
