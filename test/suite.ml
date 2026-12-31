(* All tests of the compiler. Whatever runs, runs twice: as a native program and in the evaluator. *)

open Tessera

(* As in bin/main.ml, but nearly without collecting what is old: each part of the suite is a short process with a limit for its memory. All of them
   inherit it. *)
let () = Gc.set { (Gc.get ()) with minor_heap_size = 1024 * 1024; space_overhead = 10_000 }

(* As the compiler starts, so that all tests see the library as users do. *)
(* What stands between the quotes of a text that `%S` has written. Scanf would take 200 instructions for each of its million letters. *)
let unquoted text =
  let found = Buffer.create (String.length text) in
  let rec go i =
    match text.[i] with
    | '"' -> Buffer.contents found
    | '\\' -> (
        match text.[i + 1] with
        | '0' .. '9' -> Buffer.add_char found (Char.chr (int_of_string (String.sub text (i + 1) 3))); go (i + 4)
        | c -> Buffer.add_char found (match c with 'n' -> '\n' | 't' -> '\t' | 'r' -> '\r' | 'b' -> '\b' | c -> c); go (i + 2))
    | c -> Buffer.add_char found c; go (i + 1)
  in
  go (String.index text '"' + 1)

let snapshot = unquoted (Build.read_file "../bin/library_snapshot.ml")
let () = Check.use_snapshot snapshot

let failures = ref 0
let passed = ref 0
let complaints = Buffer.create 1000

(* ./check planted ends a run at the first failure, so it is said at once, with the part of the suite that found it. TESSERA_PLANTED can be the
   name of one part: then only that one runs. A mistake that it does not find gets a run of all parts. *)
let planted = Sys.getenv_opt "TESSERA_PLANTED"
let this_part = ref "start"

let check name ~got ~wanted =
  if got = wanted then incr passed
  else (
    incr failures;
    if planted <> None then (
      (* In front of FAILED, since nobody reads on behind it. In one piece, below the 4096 bytes that a pipe keeps together. *)
      let short text = if String.length text > 1200 then String.sub text 0 1200 ^ " …" else text in
      let said = String.concat "\n| " (String.split_on_char '\n' (Printf.sprintf "| --- wanted\n%s\n--- got\n%s" (short wanted) (short got))) in
      Printf.printf "%s\nPART %s\nFAILED %s\n%!" said !this_part name);
    Printf.bprintf complaints "FAILED %s\n--- wanted\n%s\n--- got\n%s\n" name wanted got)

(* A new folder, removed at the end. *)
let folder = Filename.temp_dir "tessera-suite" ""

let rec remove folder =
  Array.iter (fun name -> let path = Filename.concat folder name in if (Unix.lstat path).st_kind = S_DIR then remove path else Sys.remove path) (Sys.readdir folder);
  Sys.rmdir folder

(* The number of the last unknown type in the library. *)
let unknown_types = lazy (ignore (Lazy.force !Check.library_now); !Types.count)

let library_digest () = Digest.to_hex (Digest.string (Marshal.to_string (Lazy.force !Check.library_now) []))
let checked_library = lazy (library_digest ())

(* The first file has no name in a message. *)
let mistakes ?helpers ?package ?files ?(read = Build.try_read) file text =
  let show ((pos : Syntax.pos), message) =
    Printf.sprintf "%s%d:%d: %s" (if pos.file = file then "" else Filename.basename pos.file ^ ":") pos.line pos.col message
  in
  (* These numbers stay in the checked program, and so in Results.program_digest. They must not depend on the tests before this one. *)
  Types.count := Lazy.force unknown_types;
  match Files.program ?helpers ?package ?files ~read file text with
  | Ok program, _ -> Ok program
  | Error found, _ -> Error (String.concat "\n" (List.map show found))
  | exception Syntax.Mistake (pos, message) -> Error (show (pos, message))

let show (o : Eval.outcome) = Printf.sprintf "%s%s(code %d)" o.out o.err o.code

(* Everything runs in processes of its own, all at the same time, so one that does not end has a name and takes nobody along.
   The answer comes back in a file. *)
type answer = { outcomes : Eval.outcome list; keys : string list (* of a program that ran; that of a native one by its text comes first *); ran : bool }

(* For test/costs.txt: what a native program costs from here on it costs only if its machine code has changed. *)
let before_running = ref None
let running = ref (fun () -> ())
type job = { pid : int; part : string; name : string option (* of a native program *); file : string; compare : Eval.outcome list -> unit }

(* What is young when a process forks, both would move out of the way: here it is done once for all processes that follow. That was 3 % of the suite. *)
let empty_the_small_heap = Gc.minor

let jobs = ref []
let count = ref 0
let programs = ref 0
let unchanged = ref 0
let failure why = { outcomes = [ { Eval.out = ""; err = why; code = -1 } ]; keys = []; ran = true }

let job ?name ?(part = "") ?(about = Option.value name ~default:"") work compare =
  incr count;
  let base = Filename.concat folder (Printf.sprintf "%d-%d" (Unix.getpid ()) !count) in
  let file = base ^ ".answer" in
  flush_all ();
  empty_the_small_heap ();
  match Child.fork () with
  | 0 ->
      let cost = Cost.count ~children:true in
      before_running := None;
      running := (fun () -> before_running := cost ());
      let answer = try work base with Build.Failed why -> failure why | e -> failure (Printexc.to_string e) in
      Out_channel.with_open_bin file (fun out -> Marshal.to_channel out ((answer, cost (), !before_running) : answer * float option * float option) []);
      Unix._exit 0
  | pid -> jobs := { pid; part = !Cost.now ^ part ^ (if Sys.getenv_opt "TESSERA_TEST_PARTS" = Some "files" then " " ^ about else ""); name; file; compare } :: !jobs

let evaluated work = job (fun _ -> { outcomes = work (); keys = []; ran = true })

(* Read once, before the processes start. *)
let setup = Results.setup ()
let evaluator = Results.evaluator ()
let maker = Results.maker ~setup
let counted = Results.counted ~setup
let library = lazy (Results.library_for_keys (snd (Lazy.force !Check.library_now)))

(* The last one is remembered: most programs run both in the evaluator and as native ones. *)
let digest_of =
  let last = ref None in
  fun program ->
    match !last with
    | Some (known, digest) when known == program -> digest
    | _ ->
        let digest = Results.program_digest ~library:(Lazy.force library) program in
        last := Some (program, digest);
        digest

(* ./check costs writes down what an edit costs that changes the evaluator and the way to the machine code, up to the text for Cranelift. *)
let find_by_program ~setup key = if Sys.getenv_opt "TESSERA_COSTS" = None then Results.find ~setup key else None

(* What the evaluator says to a program, or said before. `inputs`: all that `work` depends on beside the program. *)
let in_evaluator program ~inputs work =
  let digest = digest_of program in
  job ~part:", evaluator" ~about:program.Typed.file (fun _ ->
      let key = Results.key_of_program ~setup:evaluator ~program:digest ~inputs in
      match find_by_program ~setup:evaluator key with
      | Some outcomes -> { outcomes; keys = []; ran = false }
      | None -> { outcomes = work program; keys = [ key ]; ran = true })

let tests_in_evaluator program = in_evaluator program ~inputs:[ "tests" ] (fun program -> [ Eval.run_tests program ])
let main_in_evaluator program inputs = in_evaluator program ~inputs:("main" :: inputs) (fun program -> List.map (Eval.run_main program) inputs)

let key_of_native digest ~made inputs = Results.key_of_program ~setup:maker ~program:digest ~inputs:(made :: inputs)

(* What a native program said before, if nothing has changed that it is made from; or if only its text for Cranelift is the same. Else `work` runs it. `made`: how
   `functions` makes them from the program. `inputs`: all that `work` depends on beside the program. *)
let native_job name program ~made functions ~inputs work compare =
  incr programs;
  let digest = digest_of program in
  let work base =
    let by_program = key_of_native digest ~made inputs in
    match find_by_program ~setup by_program with
    | Some outcomes -> { outcomes; keys = []; ran = false }
    | None -> (
        let lowered = functions program in
        let by_lowered = Results.key_of_lowered ~setup:counted ~lowered ~inputs in
        match find_by_program ~setup by_lowered with
        | Some outcomes ->
            Option.iter (fun time -> Results.passed ~time by_program outcomes) (Results.time by_lowered);
            { outcomes; keys = []; ran = false }
        | None -> (
            let text = Machine_text.of_lowered lowered in
            let key = Results.key ~setup ~text ~inputs in
            match Results.find ~setup key with
            | Some outcomes ->
                Option.iter (fun time -> List.iter (fun key -> Results.passed ~time key outcomes) [ by_program; by_lowered ]) (Results.time key);
                { outcomes; keys = []; ran = false }
            | None ->
                !running ();
                { outcomes = work text base; keys = Results.keys_to_keep key [ by_program; by_lowered ]; ran = true }))
  in
  job ~name ~part:", native" work compare

let tests = ("tests", Lower.tests_lowered)
let main = ("main", Lower.run_lowered)

let native name program (made, functions) inputs compare =
  native_job name program ~made functions ~inputs
    (fun text base ->
      let run input =
        let usual = Build.execute ~input base [] and checked = Build.execute ~check:true ~input base [] in
        if usual = checked || usual.code >= 1000 then usual else { checked with err = "memory: " ^ checked.err }
      in
      Build.link_text text base;
      List.map run inputs)
    compare

let collect () =
  List.iter
    (fun job ->
      let before = !failures in
      (match Unix.waitpid [] job.pid with
      | _, Unix.WEXITED 0 ->
          let ({ outcomes; keys; ran }, cost, making) : answer * float option * float option = In_channel.with_open_bin job.file Marshal.from_channel in
          (match (cost, making) with
          | Some all, Some making -> Cost.add_to job.part making; Cost.add_to (job.part ^ Cost.run) (all -. making)
          | _ -> Option.iter (Cost.add_to job.part) cost);
          job.compare outcomes;
          if job.name <> None && not ran then incr unchanged;
          if keys <> [] then (
            Option.iter (fun name -> ignore (Results.note_change name (List.hd keys) outcomes)) job.name;
            if !failures = before then List.iter (fun key -> Results.passed key outcomes) keys
            else if job.name <> None then Results.failed ~setup (Some (List.hd keys, outcomes)))
      | _ -> job.compare (failure "ended: too much memory or time").outcomes);
      if job.name <> None && !failures > before then Results.failed ~setup None)
    (List.rev !jobs);
  jobs := []

(* ---- several parts of the suite at the same time ---- *)

type side = { name : string; pid : int; file : string }
type found = { checks : int; wrong : int; said : string; native : int; same : int; costs : (string * float) list }

let sides = ref []

(* This part of the suite in a process of its own, with all jobs that it starts. The longest one decides how long an edit takes: if you add
   something slow, put it into a short one or into a new one. *)
let named = Hashtbl.create 32

(* "good files", "good files 2", ... *)
let label name =
  let n = 1 + Option.value ~default:0 (Hashtbl.find_opt named name) in
  Hashtbl.replace named name n;
  if n = 1 then name else Printf.sprintf "%s %d" name n

let rec side name work =
  let label = label name in
  match planted with Some only when only <> "all" && only <> label -> () | _ -> start_side name label work

and start_side name label work =
  let file = Filename.concat folder (Printf.sprintf "side-%d" (List.length !sides)) in
  flush_all ();
  empty_the_small_heap ();
  match Child.fork () with
  | 0 ->
      List.iter (fun n -> n := 0) [ passed; failures; programs; unchanged ];
      Buffer.clear complaints;
      this_part := label;
      let start = Unix.gettimeofday () in
      let work () =
        Cost.part name;
        (try work () with e -> check name ~got:(Printexc.to_string e) ~wanted:"no exception");
        Cost.part "collect";
        collect ();
        Cost.part "library again";
        check (name ^ ": no program changes the checked library") ~got:(library_digest ()) ~wanted:(Lazy.force checked_library)
      in
      let costs = Cost.parts_of work in
      if Sys.getenv_opt "TESSERA_TEST_PARTS" <> None then Printf.bprintf complaints "%8.2f s  %s\n" (Unix.gettimeofday () -. start) name;
      Out_channel.with_open_bin file (fun out ->
          Marshal.to_channel out { checks = !passed; wrong = !failures; said = Buffer.contents complaints; native = !programs; same = !unchanged; costs } []);
      Unix._exit 0
  | pid -> sides := { name; pid; file } :: !sides

let collect_sides () =
  List.iter
    (fun side ->
      match Unix.waitpid [] side.pid with
      | _, Unix.WEXITED 0 ->
          let found : found = In_channel.with_open_bin side.file Marshal.from_channel in
          passed := !passed + found.checks;
          failures := !failures + found.wrong;
          programs := !programs + found.native;
          unchanged := !unchanged + found.same;
          Buffer.add_string complaints found.said;
          List.iter (fun (name, n) -> Cost.add_to name n) found.costs
      | _ -> check side.name ~got:"ended: too much memory or time" ~wanted:"an answer")
    (List.rev !sides)

(* `n` lists of about the same work, if the longest files have the most. *)
let spread n paths =
  let sized = List.map (fun path -> (String.length (Build.read_file path), path)) paths in
  let sorted = List.map snd (List.sort (fun a b -> compare b a) sized) in
  List.init n (fun k -> List.filteri (fun i _ -> i mod n = k) sorted)

(* Checks in a process of their own. *)
let apart work =
  evaluated
    (fun () ->
      let found = ref [] in
      work (fun name ~got ~wanted -> found := (name, got, wanted) :: !found);
      [ { Eval.out = Marshal.to_string (List.rev !found) []; err = ""; code = 0 } ])
    (function
      | [ { Eval.out; code = 0; _ } ] -> List.iter (fun (name, got, wanted) -> check name ~got ~wanted) (Marshal.from_string out 0 : (string * string * string) list)
      | outcomes -> check "checks in a process of their own" ~got:(String.concat "" (List.map show outcomes)) ~wanted:"an answer")

let all show outcomes = String.concat "\n" (List.map show outcomes)

(* ---- programs with tests ---- *)

(* `slow`: not in the evaluator. *)
(* `checked`: what `mistakes` says of it, if somebody has asked already. *)
let test_file ?helpers ?checked ?(slow = false) path ~wanted =
  match match checked with Some known -> known | None -> mistakes ?helpers path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      if not slow then tests_in_evaluator program (fun o -> check (path ^ ", evaluator") ~got:(all show o) ~wanted);
      native path program tests [ "" ] (fun outcomes ->
          check (path ^ ", native") ~got:(String.concat "\n" (List.map show outcomes)) ~wanted)

(* How many tests a file has, counted without the parser, so that none gets lost unnoticed. *)
let tests_in text =
  let starts prefix line = String.starts_with ~prefix line in
  let count (n, rows) line =
    if starts "test \"" line || starts "property \"" line then (n + 1, false)
    else if starts "test " line then (n, true)
    else if rows && starts "  " line && not (starts "   " line || starts "  #" line || starts "  )" line || starts "  ]" line) then (n + 1, rows)
    else (n, rows && (line = "" || starts " " line || starts "#" line))
  in
  fst (List.fold_left count (0, false) (String.split_on_char '\n' text))

(* `others`: files that it uses, whose tests run too. *)
let all_good ?(others = []) path =
  let count file = tests_in (Build.read_file (Filename.concat (Filename.dirname path) file)) in
  Printf.sprintf "%d tests run, 0 failed\n(code 0)" (List.fold_left (fun n file -> n + count file) 0 (Filename.basename path :: others))

let good_file ?helpers ?checked ?slow ?others path =
  check (path ^ " has tests") ~got:(string_of_bool (tests_in (Build.read_file path) > 0)) ~wanted:"true";
  test_file ?helpers ?checked ?slow path ~wanted:(all_good ?others path)

let stock = "../programs/stock/src/main.tes"
let stock_others = [ "moves.tes"; "stock.tes"; "report.tes" ]

(* `small`: with the smaller values of smaller.ml, as the command shows them. *)
let failing ~small =
  let drawn = if small then fst else snd in
  "FAILED double \"bad\"\n  got 4, expected 5\nFAILED \"a block\"\n  line 11: this does not hold: 3 = 4\n\
   FAILED \"a condition\"\n  line 15: this does not hold\nFAILED \"never above 100\"\n  line 19: this does not hold\n\
  \  " ^ drawn ("with n = 101\n  with word = \"\"", "with n = 8392123148533390784\n  with word = \"b \"") ^ "\nFAILED \"a set\"\n  line 22: this does not hold: Set.from([2, 1]) = Set.from([1])\n\
   FAILED \"it stops\"\n  stopped: line 31: index 2 is out of bounds, the length is 1\n\
   FAILED \"a constant that stops\"\n  stopped: line 27: index 1 is out of bounds, the length is 1\n\
   FAILED \"the same constant\"\n  stopped: line 27: index 1 is out of bounds, the length is 1\n\
   FAILED \"it stops for some values\"\n  stopped: line 41: division by zero\n" ^ drawn ("  with word = \"\"\n  with zero = true\n", "") ^ "\
   FAILED double \"it stops\"\n  stopped: line 3: 4611686018427387904 × 2 does not fit into 64 bits\n\
   FAILED \"cases\"\n  line 54: this does not hold: (State.Held([Size.Small]), \"open\", [must(Date.parse(\"2024-02-29\"))]) = (State.Open, \"open\", [])\n\
   FAILED \"one of several errors, and a type with its only case\"\n  line 58: this does not hold: (Err(IOError.NotFound), Some(Price(3))) = (Ok(None), None)\n\
   FAILED double, line 64: 3\n  got 6, expected 7\nFAILED double, line 65: length(\"" ^ String.concat "" (List.init 72 (fun _ -> "é")) ^ "…\n  got 180, expected 0\n\
   FAILED nothing, line 68\n  got 4, expected 5\n\
   FAILED \"a tolerance\"\n  line 72: this does not hold: [1.0, 2.5] = [1.0, 2.0] ± 0.25\n\
   FAILED \"a tolerance below zero\"\n  stopped: line 76: tolerance requires 0.0 ≤ tolerance, but tolerance = -1.5\n\
   FAILED \"a tolerance for one number\"\n  line 79: this does not hold: 1.0 = 2.5 ± 0.25\n\
   FAILED \"a for\"\n  line 83: this does not hold\n  with wanted = 4\n\
   FAILED \"a for in a for\"\n  line 88: this does not hold: 1.0 = 2.0 ± 0.5\n  with start = 2.0\n  with i = 0\n  with x = 1.0\n\
   FAILED \"a for in a property\"\n  line 92: this does not hold: 1 = 0\n  with k = 1\n  with n = 0\n\
   23 tests run, 21 failed\n(code 1)"

let failing_rules =
  "FAILED \"a rule in a test\"\n  stopped: line 4: 9223372036854775806 + 9223372036854775806 does not fit into 64 bits\n\
   FAILED \"in a copy and a lambda\"\n  stopped: line 4: 9223372036854775807 + 2 does not fit into 64 bits\n\
   FAILED \"in requires\"\n  stopped: line 8: this cannot happen: 5 is large\n\
   FAILED \"in ensures\"\n  stopped: line 8: this cannot happen: 6 is large\n\
   FAILED \"in validates\"\n  stopped: line 8: this cannot happen: 7 is large\n\
   FAILED \"in the rule of another type\"\n  stopped: line 8: this cannot happen: 8 is large\n\
   FAILED \"in a record whose rule is asked, too\"\n  stopped: line 8: this cannot happen: 10 is large\n\
   FAILED \"with a constant\"\n  stopped: line 26: this cannot happen: no limit\n\
   FAILED \"in a constant, with a quotient of F64\"\n  stopped: line 31: division by zero\n\
   9 tests run, 9 failed\n(code 1)"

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
      main_in_evaluator program inputs (compare ", evaluator");
      native path program main inputs (compare ", native")

(* Two files with tests of the same names. *)
let failing_files =
  "FAILED double \"bad\" in wrong.tes\n  got 6, expected 5\nFAILED \"a block\" in wrong.tes\n  in wrong.tes, line 7: this does not hold: 2 = 3\n\
   FAILED \"never above 0\" in wrong.tes\n  in wrong.tes, line 11: this does not hold\n  with b = false\n\
   FAILED double \"bad\"\n  got 4, expected 5\nFAILED \"a block\"\n  line 7: this does not hold: 2 = 3\n\
   FAILED \"simple keeps the value\"\n  line 27: this does not hold: 175 = 0\n  with e = E.Mul(E.Add(E.Num(9), E.Num(-434)), E.Mul(E.Num(9), E.Num(0)))\n\
   FAILED \"never deep\"\n  line 41: this does not hold\n\
  \  with line = Line.If(Step.Not(Step.Not(Step.Not(Step.Both(Tree.Fork(Line.If(Step.Both(Tree.Leaf), None), Tree.Fork(Line.Block([]), Tree.Leaf)))))), Some(Line.Block([Line.If(Step.Not(Step.Both(Tree.Leaf)), Some(Line.Block([]))), Line.Block([Line.If(Step.Both(Tree.Leaf), None), Line.Block([])])])))\n  with x = -6.872325701946093e17\n\
   7 tests run, 7 failed\n(code 1)"

(* In the evaluator alone, with little to calculate. 0 stops too, but with other words. *)
let smaller =
  ( {|use std.date (Date)
type Line ← ⟨name: String, price: I64, count: Option I64, tags: Array String⟩

property "a stop"
  for n: I64
    assert [7, 7][if n = 0 then quotient(1, n) else n] = 7

property "together"
  for line: Line, other: Line, day: Date
    assert line.price < 500 ∨ line.tags = [] ∨ line.count = None ∨ length(other.tags) < 2 ∨ day.month < 3

property "the same"
  for a: Array I64, b: Array I64, x: F64
    assert length(a) ≠ length(b) ∨ length(a) < 2 ∨ x < 1.0

type E ← Num(I64) | Not(E) | Add(E, E)
most(e: E) → I64 ← match e
  Num(n) → n
  Not(a) → most(a)
  Add(a, b) → max(most(a), most(b))
nots(e: E) → I64 ← match e
  Num(_) → 0
  Not(a) → 1 + nots(a)
  Add(a, b) → max(nots(a), nots(b))

property "a part of a tree"
  for e: E
    assert most(e) < 500 ∨ nots(e) < 2

type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩
type Report [n] ← ⟨table: Table [n], twice: Array I64 [2 × n], at: Index [n]⟩
type Sale ← Sold(I64[10..]) | Both(I64[5..], Array I64 [2..=3])

property "columns get shorter together"
  for r: Report
    assert r.at < 1
property "a limit stays"
  for s: Sale
    assert match s
      Sold(_) → true
      Both(n, _) → n < 5
property "an array beside a table"
  for t: Table, more: Array I64
    assert length(more) ≠ length(t.ages) ∨ length(more) < 2

type Counted ← ⟨n: I64[0..], kids: Array Counted [n]⟩
type Large ← ⟨n: I64[0..=1000000], m: I64[n..], xs: Array Bool [m]⟩
property "a tree that counts"
  for c: Counted
    assert c.n < 8

property "a limit behind for"
  for days: Array I64[3..=7], k: I64[100..=200], o: Option (I64[3..=7])
    assert length(days) < 3 ∨ k < 120 ∨ isNone(o)
property "lengths that belong together"
  for a: Array I64 [n], b: Array I64 [n], c: Array I64 [2 × n], i: Index [n]
    assert length(a) < 3 ∨ i = 0 ∨ length(b) + length(c) < 7
property "rows that are equally long"
  for m: I64[1..=9], n: I64[m..], rows: Array (Array Bool [m]) [2 × m]
    assert m < 2 ∨ n < 9 ∨ isEmpty(rows)
property "no such value"
  for xs: Array I64 [0], i: I64[5..=4]
    assert length(xs) = i
property "all kinds"
  for a: I64[0..], o: Option (I64[3..=7]), r: Result (I64[1..=3]) (I64[4..=6]), s: Set (I64[a + 5..=a + 6]), d: Dict (I64[a..=a + 1]) (I64[100..=101]), t: (I64[a + 7..=a + 8], Bool)
    assert a < 3 ∨ o ≠ None ∨ r is Err(_) ∨ isEmpty(s) ∨ isEmpty(d) ∨ t.0 < 2
property "values that seldom fit"
  for n: I64, xs: Array Bool [n - 10], ys: Array Bool [m], k: I64[15..=m], budget: I64, price: I64[1001..=budget]
    assert isEmpty(xs) ∨ isEmpty(ys)
property "a length that could be large"
  for n: I64[0..=1000000], m: I64[n..=1000000], xs: Array Bool [m], r: Large
    assert m < 2 ∨ r.m < 2 ∨ r.m > 99
property "a length with limits of its own"
  for n: I64[1..=365], days: Array Bool [n], k: I64[12..=n], budget: I64[0..], price: I64[1001..=budget]
    assert n < 12
property "two items stay two"
  for a: I64[0..], b: Set (I64[a..=a + 5])
    assert a < 3 ∨ length(b) < 2
property "three levels"
  for c: Array (Array (Array Bool [n]) [n]) [n]
    assert length(c) < 2
type Long ← ⟨n: I64[20..], xs: Array Bool [n]⟩
property "a long one"
  for w: Long
    assert w.n < 22
|},
    {|FAILED "a stop"
  stopped: line 6: index 2 is out of bounds, the length is 2
  with n = 2
FAILED "together"
  line 10: this does not hold
  with line = ⟨name: "", price: 500, count: Some(0), tags: [""]⟩
  with other = ⟨name: "", price: 0, count: None, tags: ["", ""]⟩
  with day = must(Date.parse("2000-03-01"))
FAILED "the same"
  line 14: this does not hold
  with a = [0, 0]
  with b = [0, 0]
  with x = 1.0
FAILED "a part of a tree"
  line 28: this does not hold
  with e = E.Not(E.Add(E.Not(E.Num(0)), E.Num(500)))
FAILED "columns get shorter together"
  line 36: this does not hold
  with r = ⟨table: ⟨names: ["", ""], ages: [0, 0]⟩, twice: [0, 0, 0, 0], at: 1⟩
FAILED "a limit stays"
  line 39: this does not hold
  with s = Sale.Both(5, [0, 0])
FAILED "an array beside a table"
  line 44: this does not hold
  with t = ⟨names: ["", ""], ages: [0, 0]⟩
  with more = [0, 0]
FAILED "a tree that counts"
  line 50: this does not hold
  with c = ⟨n: 8, kids: [⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩]⟩
FAILED "a limit behind for"
  line 54: this does not hold
  with days = [3, 3, 3]
  with k = 120
  with o = Some(3)
FAILED "lengths that belong together"
  line 57: this does not hold
  with a = [0, 0, 0]
  with b = [0, 0, 0]
  with c = [0, 0, 0, 0, 0, 0]
  with i = 1
FAILED "rows that are equally long"
  line 60: this does not hold
  with m = 2
  with n = 9
  with rows = [[false, false], [false, false], [false, false], [false, false]]
FAILED "no such value"
  stopped: line 62: 1000 random draws, and none keeps all lengths and limits behind this for. In the last one i is not I64[5..=4]
FAILED "all kinds"
  line 66: this does not hold
  with a = 3
  with o = None
  with r = Ok(1)
  with s = Set.from([8])
  with d = Dict.from([(3, 100)])
  with t = (10, false)
FAILED "values that seldom fit"
  line 69: this does not hold
  with n = 11
  with xs = [false]
  with ys = [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
  with k = 15
  with budget = 1001
  with price = 1001
FAILED "a length that could be large"
  line 72: this does not hold
  with n = 0
  with m = 2
  with xs = [false, false]
  with r = ⟨n: 0, m: 2, xs: [false, false]⟩
FAILED "a length with limits of its own"
  line 75: this does not hold
  with n = 12
  with days = [false, false, false, false, false, false, false, false, false, false, false, false]
  with k = 12
  with budget = 1001
  with price = 1001
FAILED "two items stay two"
  line 78: this does not hold
  with a = 3
  with b = Set.from([3, 4])
FAILED "three levels"
  line 81: this does not hold
  with c = [[[false, false], [false, false]], [[false, false], [false, false]]]
FAILED "a long one"
  line 85: this does not hold
  with w = ⟨n: 22, xs: [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]⟩
19 tests run, 19 failed
|} )

let small_ones () =
  let text, wanted = smaller in
  match mistakes "p.tes" text with
  | Error found -> check "smaller values" ~got:found ~wanted:"a good program"
  | Ok program ->
      let better test ~round ~seed said = match Smaller.lines program ~round ~seed ~budget:Smaller.most_for_one test with Some (`Made_smaller all, _) -> all | _ -> said in
      check "smaller values" ~got:(Eval.run_tests ~better program).out ~wanted;
      let slow = match Smaller.lines ~first_run:1 program ~round:9 ~seed:1L ~budget:1 (List.hd program.tests) with Some (`Drawn all, _) -> String.concat ", " all | _ -> "" in
      check "a value that is not made smaller" ~got:slow ~wanted:"with n = 9, not made smaller: one run takes too long";
      (* Each value has a size of at most 19, so equal parts of it would leave nothing for any of the 20. *)
      let wide = "type W ← End | Many(" ^ String.concat ", " (List.init 20 (fun _ -> "W")) ^ ")\nproperty \"wide\"\n  for w: W\n    assert not contains(f\"{w}\", \", Many\")\n" in
      let found = match mistakes "p.tes" wide with Error found -> found | Ok program -> string_of_int (Eval.run_tests program).code in
      check "a value with twenty parts of its own type has some of them" ~got:found ~wanted:"1"

let stops_cases =
  [
    ("item", "stopped: in numbers.tes, line 4: index 2 is out of bounds, the length is 2\n(code 101)");
    ("here", "stopped: line 5: index 5 is out of bounds, the length is 2\n(code 101)");
    ("large", "stopped: in numbers.tes, line 1: 9223372036854775807 + 9223372036854775807 does not fit into 64 bits\n(code 101)");
    ("few", "stopped: line 7: few requires n < most, but n = 3, most = 3\n(code 101)");
    ("handed on", "stopped: line 8: few requires n < most, but n = 9, most = 3\n(code 101)");
    ("left", "stopped: in numbers.tes, line 11: left ensures it ≥ most, but it = -1, most = 3\n(code 101)");
    ("", "stopped: in numbers.tes, line 5: division by zero\n(code 101)");
  ]

(* The place is that of the caller for requires, and that of the condition for ensures. *)
let promises_cases =
  [
    ("caller", "stopped: line 79: average requires ¬isEmpty(scores), but scores = []" ^ "\n(code 101)");
    ("second condition", "stopped: line 81: several requires b > a, but b = 2, a = 3" ^ "\n(code 101)");
    ("before validates", "stopped: line 82: small requires n > 3, but n = 0" ^ "\n(code 101)");
    ("handed on", "stopped: line 86: half requires remainder(n, 2) = 0, but n = 3" ^ "\n(code 101)");
    ("library handed on", "stopped: line 88: take requires 0 ≤ n, but n = -1" ^ "\n(code 101)");
    ("behind an arrow", "stopped: line 91: take requires 0 ≤ n, but n = -1" ^ "\n(code 101)");
    ("arguments first", "stopped: line 93: division by zero" ^ "\n(code 101)");
    ("ensures", "stopped: line 25: rest ensures 0 ≤ left < stock, but left = -1, stock = 2" ^ "\n(code 101)");
    ("in Ok", "stopped: line 29: above ensures it > 5, but it = 0" ^ "\n(code 101)");
    ("in Err", "stopped: line 33: parsed ensures why ≠ NumberError.NotANumber, but why = NumberError.NotANumber" ^ "\n(code 101)");
    ("further in", "stopped: line 39: inside ensures index < end, but index = 4, end = 3" ^ "\n(code 101)");
    ("without a name", "stopped: line 44: unnamed ensures n < 0, but n = 0" ^ "\n(code 101)");
    ("itself", "stopped: line 48: itself ensures it ≥ n, but it = 0, n = 1" ^ "\n(code 101)");
    ("spelled", "stopped: line 100: spelled requires 1 ≤ n≤limit and share × 1.0 > 0.5 and not (f\"{n} \\\"{{\" = \"a\"), but n = 11, limit = 10, share = 0.5" ^ "\n(code 101)");
    ("several lines", "stopped: line 101: lines3 requires (a > b ∨ b > 3), but a = 0, b = 2" ^ "\n(code 101)");
    ("long", "stopped: line 102: long requires length(xs) = length(text) ∧ xs ≠ [] ∧ text ≠ \"\", but xs = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, … (1000 items), text = \"ééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééé… (200 characters)" ^ "\n(code 101)");
    ("long and pushed", "stopped: line 103: pushed requires sum(xs) < 9, but xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, … (200 items)" ^ "\n(code 101)");
    ("any type", "stopped: line 104: holding requires holds(x), but x = Some(\"a\")" ^ "\n(code 101)");
    ("stops by itself", "stopped: line 72: index 0 is out of bounds, the length is 0" ^ "\n(code 101)");
    ("case none", "stopped: line 121: place ensures None → x ∉ xs, but x = 6, xs = [5, 6]" ^ "\n(code 101)");
    ("case first", "stopped: line 118: place ensures Some(0) → xs[0] = x, but xs = [5, 6], x = 6" ^ "\n(code 101)");
    ("case second", "stopped: line 120: place ensures Some(i) → 0 < i ∧ xs[i] = x, but i = 2, xs = [5, 6, 7], x = 6" ^ "\n(code 101)");
    ("cases", "[Ok(Some(3)), Ok(Some(12)), Err((-1, \"\")), Err((1, \"\"))](code 0)");
    ("case of alternatives", "stopped: line 127: sorted ensures Ok(Some(_) | None) → n < 20, but n = 21" ^ "\n(code 101)");
    ("case in Err", "stopped: line 128: sorted ensures Err((1 | 2, _)) → n < 30, but n = 30" ^ "\n(code 101)");
    ("case of the rest", "stopped: line 129: sorted ensures _ → n < 40, but n = 40" ^ "\n(code 101)");
  ]

(* ---- words, files, printing and exit codes ---- *)

let most = 8 * 1024 * 1024

(* A word that is the name of one of these files stands for the file. *)
let words_files =
  [ ("two", "one\ntwo\n"); ("one", "x"); ("empty", ""); ("bad", "a\xff"); ("scores", "10\n20\n12\n"); ("wrong", "10\nabc\n"); ("locked", "a\nb"); ("largest", String.make (most - 1) 'a' ^ "\n"); ("over", String.make (most + 1) 'a') ]

(* The example of programs/stock/task.md, and what else it asks for. *)
let stock_files =
  [
    ("moves", "in bolt 40\nout bolt 38\n\n# second day\nin nut 7\nin axle 5\nout nut 2\nin bolt 1\n");
    ("no moves", "");
    ("unknown", "in a 1\nadd a 1\nin a\n");
    ("no count", "in a 1\n\n#\nin a 4x\n");
    ("two words", "out a 1\nin a\n");
    ("too much", "in nut 1\nin bolt 2\nout bolt 3\nout nut 5\n");
  ]

let stock_cases =
  let head = "item           in    out   left\n" in
  [
    ( [ "moves" ],
      head ^ "axle            5      0      5\nbolt           41     38      3 low\nnut             7      2      5\ntotal          53     40     13\n(code 0)" );
    ([ "no moves" ], head ^ "total           0      0      0\n(code 0)");
    ([ "unknown" ], "unknown: line 2: unknown move \"add\"\n(code 1)");
    ([ "no count" ], "no count: line 4: \"4x\" is no count from 1 to 10000\n(code 1)");
    ([ "two words" ], "two words: line 2: expected 3 words, got 2\n(code 1)");
    ([ "too much" ], "too much: line 3: only 2 of bolt left, not 3\n(code 1)");
    ([ "nothing" ], "reading nothing: NotFound\n(code 1)");
    ([], "usage: stock FILE\n(code 2)");
  ]

let words_cases =
  [
    ([], "usage: a FILE\n(code 2)");
    ([ "wrong code" ], "stopped: cli.exit takes a code from 1 to 125, not 200\n(code 101)");
    ([ "quiet" ], "(code 3)");
    ([ "two" ], "2 lines\n2 []\n(code 0)");
    ([ "two"; ""; "ä \"b\"" ], "2 lines\n2 [\"\", \"ä \\\"b\\\"\"]\n(code 0)");
    ([ "one" ], "1 lines\nTooFew\n(code 1)");
    ([ "empty" ], "0 lines\nTooFew\n(code 1)");
    ([ "read"; "largest" ], "empty: false\n(code 0)");
    ([ "over" ], "LimitExceeded: a line, or a file that is read or written whole, may have at most 8 MiB\n(code 1)");
    ([ "bad" ], "InvalidText\n(code 1)");
    ([ "locked" ], "Denied\n(code 1)");
    ([ "nothing there" ], "NotFound\n(code 1)");
    ([ "" ], "NotFound\n(code 1)");
    ([ "." ], "Failed(\"Is a directory\")\n(code 1)");
    ([ "two"; "\xfe" ], "stopped: word 2 behind the name of the program is not valid UTF-8\n(code 101)");
  ]

let scores_cases =
  [
    ([ "scores" ], "total 42\n(code 0)");
    ([ "wrong" ], "reading wrong: BadLine(2)\n(code 1)");
    ([ "nothing" ], "reading nothing: NotFound\n(code 1)");
    ([], "usage: scores FILE\n(code 2)");
  ]

(* The folder of the files has another name each time. *)
let without folder text =
  let n = String.length folder in
  let rec go i from =
    if i + n > String.length text then [ String.sub text from (String.length text - from) ]
    else if String.sub text i n = folder then String.sub text from (i - from) :: go (i + n) (i + n)
    else go (i + 1) from
  in
  String.concat "" (go 0 0)

(* `others`: more native runs, of this program and of a plain one, and what they give. *)
let everything = Sys.getenv_opt "TESSERA_TEST_ALL" <> None

(* Of files, for a key: each once, since some are large. *)
let contents =
  let known = ref [] in
  fun files ->
    match List.assq_opt files !known with
    | Some found -> found
    | None ->
        let found = List.concat_map (fun (name, text) -> [ name; Digest.string text ]) files in
        known := (files, found) :: !known;
        found

let plain_program = "main(input: String) → String ← input\n"

let plain_text =
  lazy
    (match mistakes "p.tes" plain_program with
    | Ok program -> Clif.program (Lower.run program)
    | Error why -> failwith why)

let this_file = lazy (Digest.string (Build.read_file "suite.ml"))

(* `judge`: what is wrong with the answers of `others`, if they are more than a text to compare. *)
let words where path ?checked ?(words_files = words_files) words_cases ?(others = fun _ _ -> []) ?(judge = all show) wanted_others =
  let real = List.map (fun word -> if List.mem_assoc word words_files then Filename.concat where word else word) in
  let tidy (o : Eval.outcome) = { o with out = without (where ^ "/") o.out; err = without (where ^ "/") o.err } in
  let compare how outcomes =
    if List.length outcomes <> List.length words_cases then check (path ^ how) ~got:(all show outcomes) ~wanted:"an answer for each case"
    else List.iter2 (fun (words, wanted) o -> check (Printf.sprintf "%s %s%s" path (String.concat " " (List.map String.escaped words)) how) ~got:(show o) ~wanted) words_cases outcomes
  in
  match match checked with Some known -> known | None -> mistakes path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      (* This file too: it makes the files, says who may read them, and takes the folder out of the answers. *)
      let contents = (Lazy.force this_file :: contents words_files) @ List.concat_map (fun (words, _) -> "" :: words) words_cases in
      in_evaluator program ~inputs:("words" :: contents) (fun program -> List.map (fun (words, _) -> tidy (Eval.run_main ~arguments:(real words) program "")) words_cases) (compare ", evaluator");
      (* The files are made here, so their contents belong to the inputs. *)
      let work text base =
        Build.link_text text base;
        let run (words, _) =
          let usual = Build.execute base (real words) and checked = Build.execute ~check:true base (real words) in
          tidy (if usual = checked then usual else { checked with err = "memory: " ^ checked.err })
        in
        let plain = base ^ ".plain" in
        Build.link_text (Lazy.force plain_text) plain;
        List.map run words_cases @ others base plain
      in
      native_job path program ~made:"main" Lower.run_lowered ~inputs:(Digest.string (Lazy.force plain_text) :: contents) work
        (fun outcomes ->
          let mine = List.filteri (fun i _ -> i < List.length words_cases) outcomes in
          compare ", native" mine;
          check (path ^ ", more runs") ~got:(judge (List.filteri (fun i _ -> i >= List.length words_cases) outcomes)) ~wanted:wanted_others)

(* The lexer in Tessera on small pieces, against the one in OCaml. `./check tokens` compares far more. *)
let compiler = "../programs/compiler/src/main.tes"

let token_files =
  List.mapi
    (fun i text -> (Printf.sprintf "piece %d" i, text))
    [
      "a ← 2*x\nf\"n {a}\"\n"; "# only a comment"; " \r\n\n  é"; "x_1 A if ..=..<..//==!=<=>=<-->=>|->|";
      "1 1_000 1.5 1..2 1.a 007 2e3 2.5E-3 1e400"; "9223372036854775808 9223372036854775807"; "9223372036854775809"; "1e+"; "999999999999990.25 -999999999999990.75 0.5 2.5 0.1 4.9e-324 1e16 123456789012345680.0 1e-5";
      "\"a\\n\\t\\r\\0\\\\\\\"\\'日\" 'a' '\\'' '\"' '\\\\'"; "\"a\n"; "\"\\x\""; "'ab'"; "'"; "'\\"; "'\n'"; "\"\000\""; "a \000"; "\tx";
      "f\"a {{b}} {f\"{x} \"} {{ {[{1}, {2}]}\" {}}"; "f\"}\""; "f\"{a"; "f\"{a\n}\""; "f\"a"; "a +- 1"; "a &"; "2²"; "€"; "f\"{\t}\"";
      "← → ⇒ ↦ ⟨ ⟩ ≠ ≤ ≥ × ÷ ∧ ∨ ¬ ∈ ∉ ( ) [ ] { } , : . + - * / = < > | ? if then else match for in is with and or not true false assert";
    ]

(* For the parser: a program with every kind of node, and the mistakes that the damaged pieces of `./check tree` hardly meet. *)
let tree_files =
  List.mapi
    (fun i text -> (Printf.sprintf "tree %d" i, text))
    [
      Build.read_file "files/every_node.txt"; "a ← match b\n  1..<-9223372036854775808 → 1"; "a ← match b\n  [..c, 1, ..d] → 1"; "property \"p\"\n  for a: I64\n    assert a\n  for b: I64\n    assert b";
      "test 1"; "f(a: I64) → I64\n  requires a +\n  b, c\n  ← a"; "a ← (b\n  c)"; "a ← ⟨b, ..c⟩"; "a ← ⟨.., b⟩"; "a ← ⟨..b, ..⟩"; "a ← ⟨..b, ..c⟩"; "a ← f\"{b c}\""; "a ← b is not Some(c)"; "a ← b is c";
      "type A ← B | C < D"; "type A ← B as \"\""; "type A ← B(I64) as \"b\""; "a ←\n  for b in c\n    d ← b\n  d"; "a ←\n  b ← 1"; "a ←\n  (b, c) ← 1"; "a ←\n  for b in c\n    b"; "a ← if b then c\nelse d\n e"; "x ← a.9223372036854775807";
      "type A ← ⟨\"\": I64⟩"; "a ← b.\"\""; "a ← ⟨\"b\"⟩"; "a ← match b\n  ⟨\"c\"⟩ → 1"; "a ← (b).fromJson"; "a ← (b.c).fromJson"; "a ← (B c, d).fromJson"; "a ← b → (C).fromJso()"; "a ← date.b";
      "f(a: I64) → I64 where toJson(a) → I64 ← 1"; "f(a: I64) → I64 where toJson(a) String ← 1"; "f(a: I64) → I64 where shown(a) → String ← 1"; "f(a: I64) → I64 where toJson ← 1";
      "a ← match b\n  [.., 1, ..] → 1"; "a ← match b\n  [..c, ..] → 1"; "a ← match b\n  [..1] → 1"; "a ← match b\n  1.50 → 1";
      "a ← b[]"; "a ← b[](c)"; "a ← b[][].c?.d"; "a ← b []"; "a ← b .c [0]"; "a ← b(.c [0])"; "a ← b → .c"; "a ← b[1, 2]"; "a ← .1.0"; "a ← ."; "a ← (b)\n- c"; "a ← (x ↦\n  y ↦\n    b, c)";
      "type A ← A (I64)"; "type A ← B (I64)\n  | C"; "type A ← B (I64) < C"; "type A ← B (I64) C";
      "a ←\n    b ← if c then d\n  else e\n    b"; "a ← match b\n  - c\n  1 → 2"; "a ← b → c(1, 2, _)";
      "f(a: I64) → I64\n  ensures\n    Some([b, ..]) → f(b → c)\n      → d\n    (_, 1) → a\n  requires a\n  ensures b → c\n  ← a"; "f(a: I64) → I64 ensures\n  Ok(b) → b\n  ← a";
      "f(a: I64) → I64\n  ensures Ok(b) → b\n  ← a"; "f(a: I64) → I64\n  ensures\n  None → b\n  ← a"; "f(a: I64) → I64\n  ensures\n    b → a\n    a\n  ← a";
      "f(a: I64) → I64\n  ensures\n    b if a → a\n  ← a"; "f(a: I64) → I64\n  ensures\n    b → a else c\n  ← a"; "f(a: I64) → I64\n  ensures\n    b → a, c\n  ← a";
      "f(a: I64) → I64\n  ensures\n    [b → c]\n  ← a"; "a ← - 1 - 1"; "a ← (b ↦\n  c ↦\n    d ← (1)\n    d, e)";
    ]

(* A mistake in there would hide all the rest of it, since both parsers would print the same message. *)
let () = if (Trees.of_text (snd (List.hd tree_files))).code <> 0 then failwith "files/every_node.txt has a mistake"

(* As a file of the library. *)
let library_files = [ ("library 0", "pub type date.Date ← ⟨day: I64⟩\npub date.Date.parse(text: String) → date.Date ← ?\nfs.read(a: I64) → I64 ← a\nArray.first(xs: Array a) → a ← xs[0]\n") ]

(* For the types: every kind of step, and a few files of `./check types`. *)
let step_files = List.map (fun name -> (name, Build.read_file ("files/" ^ name))) [ "steps_all.txt"; "steps_12.txt"; "steps_16.txt"; "steps_26.txt" ]

let compiler_cases =
  ([], "usage: compiler tokens FILE, compiler tree FILE, compiler library FILE or compiler types FILE\n(code 2)")
  :: ([ "tree"; "nothing" ], "reading nothing: NotFound\n(code 1)")
  :: List.map (fun (name, text) -> ([ "tokens"; name ], show (Tokens.of_text text))) token_files
  @ List.map (fun (name, text) -> ([ "tree"; name ], show (Trees.of_text text))) tree_files
  @ List.map (fun (name, text) -> ([ "library"; name ], show (Trees.of_text ~library:true text))) library_files
  @ List.filter_map
      (fun (name, text) ->
        let wanted = Steps.of_text text in
        if !Steps.new_from = None then Some ([ "types"; name ], show wanted) else (Printf.printf "%s: not compared, it has a form that is new in OCaml\n" name; None))
      step_files

(* The example of programs/tickets/task.md, with a new priority, with another state, and no JSON. *)
let tickets = "../programs/tickets/program.tes"

let tickets_files =
  let two priority state =
    Printf.sprintf
      "[\n  {\"id\": 7, \"title\": \"Login fails\", \"priority\": \"high\", \"state\": \"%s\",\n   \"labels\": [\"auth\", \"customer\"], \"opened\": \"2026-12-01\", \
       \"assignee\": \"ida\", \"url\": \"https://...\"},\n  {\"id\": 9, \"title\": \"Typo\", \"priority\": \"%s\", \"state\": \"open\",\n   \"labels\": [], \
       \"opened\": \"2026-12-20\", \"url\": {\"new\": [null, {}]}}\n]\n"
      state priority
  in
  [ ("tickets", two "low" "in-progress"); ("critical", two "critical" "open"); ("waiting", two "low" "waiting"); ("page", "<html>") ]

let tickets_cases =
  let usage = "\nusage: tickets FILE --today YYYY-MM-DD [--least PRIORITY] [--label LABEL] [--json]\n(code 2)" in
  let today = [ "--today"; "2026-12-27" ] in
  [
    ("tickets" :: today, "!#7 high, in-progress, 26 days, ida: Login fails\n(code 0)");
    ([ "tickets"; "--least"; "low" ] @ today, "!#7 high, in-progress, 26 days, ida: Login fails\n#9 low, open, 7 days, nobody: Typo\n(code 0)");
    ( [ "tickets"; "--json"; "--least"; "low" ] @ today,
      "[{\"id\":7,\"priority\":\"high\",\"state\":\"in-progress\",\"days\":26},{\"id\":9,\"priority\":\"low\",\"state\":\"open\",\"days\":7}]\n(code 0)" );
    ("critical" :: today, "critical: [1].priority: \"critical\" is none of low, normal, high, urgent\n(code 1)");
    ("waiting" :: today, "waiting: [0].state: \"waiting\" is none of open, in-progress, on-hold, closed\n(code 1)");
    ("page" :: today, "page: expected a list, found '<'\n(code 1)");
    ([ "tickets"; "--today"; "2026-02-30" ], "--today: there is no day 2026-02-30" ^ usage);
    ([ "tickets" ], "--today is missing" ^ usage);
  ]

(* The table of programs/sales/task.md, and tables with something broken. *)
let sales = "../programs/sales/program.tes"

let sales_files =
  let table rows = String.concat "\n" ("Order no,day,city,amount,currency,rep,returned,note" :: rows) ^ "\n" in
  let first = "1001,2026-03-02,Bergen,120.50,EUR,ida,," in
  [
    ( "orders.csv",
      table
        [
          first; "1002,2026-03-02,Oslo,80,EUR,tom,,\"late, twice\""; "1003,2026-03-03,Bergen,99.50,EUR,ida,,"; "1004,2026-04-01,Oslo,240.25,EUR,kim,,gift";
          "1005,2026-03-09,Voss,60,EUR,kim,2026-03-20,";
        ] );
    ("amount.csv", table [ first; "1002,2026-03-02,Oslo,8O,EUR,tom,," ]);
    ("day.csv", table [ "1001,2026-03-02,Bergen,120.50,EUR,ida,,\"two\r\nlines\""; ""; "1002,2026-02-30,Oslo,80,EUR,tom,," ]);
    ("halves.csv", table [ "1,2026-03-31,Oslo,2.67,EUR,tom,,"; "2,2026-03-01,Oslo,2.68,EUR,tom,," ]);
    ("old.csv", "\xEF\xBB\xBFday,city,amount,currency,rep,returned\r  \r2026-03-02,Oslo,80,NOK,tom,\r");
    ("currencies.csv", table [ first; "1002,2026-03-02,Oslo,80,EUR,tom,,"; "1003,2026-03-02,Oslo,80,NOK,tom,,"; "1004,2026-03-02,Oslo,80,SEK,tom,," ]);
    ("columns.csv", "day,city,amount,currency,rep\n2026-03-02,Oslo,80,EUR,tom\n");
  ]

let sales_cases =
  [
    ( [ "orders.csv"; "2026-03" ],
      "Bergen   2 orders   220.00   average 110.00   73.3%\nOslo     1 orders    80.00   average  80.00   26.7%\nmost orders: ida (2)\n(code 0)" );
    ([ "halves.csv"; "2026-03" ], "Oslo   2 orders   5.35   average 2.68   100.0%\nmost orders: tom (2)\n(code 0)");
    ([ "old.csv"; "2026-03" ], "Oslo   1 orders   80.00   average 80.00   100.0%\nmost orders: tom (1)\n(code 0)");
    ([ "currencies.csv"; "2026-03" ], "currencies.csv: line 4: currency: NOK, but EUR in line 2; amounts in two currencies cannot be added up\n(code 1)");
    ([ "orders.csv"; "2026-02" ], "no orders in 2026-02\n(code 0)");
    ([ "amount.csv"; "2026-03" ], "amount.csv: line 3: amount: \"8O\" is no amount with at most two decimals\n(code 1)");
    ([ "day.csv"; "2026-03" ], "day.csv: line 5: day: there is no day 2026-02-30\n(code 1)");
    ([ "columns.csv"; "2026-03" ], "columns.csv: line 1: there is no column returned, only day, city, amount, currency, rep\n(code 1)");
    ([ "orders.csv"; "2026-13" ], "\"2026-13\" is not a month such as 2026-03\n(code 2)");
    ([], "usage: sales TABLE MONTH, such as: sales orders.csv 2026-03\n(code 2)");
  ]

(* The files of programs/tstat/task.md, and what else it asks for. *)
let tstat = "../programs/tstat/src/main.tes"
let tstat_others = [ "arguments.tes"; "measurements.tes"; "report.tes"; "summary.tes" ]

let tstat_files =
  [
    ("before.csv", "bench,ms\nsort,3\nparse,1.5\nsort,1\n\"a, \"\"b\"\"\",7\nparse,2.5\n");
    ("after.csv", "ms,bench\n4,sort\n0,new\n1,parse\n");
    ("fast.csv", "bench,ms\n\"two\nlines\",4\nsort,fast\n");
    ("header.csv", "bench,ms\n");
  ]

let tstat_cases =
  let columns = [ "--by"; "bench"; "--value"; "ms" ] in
  let usage = "\nusage: tstat summary FILE --by COLUMN --value COLUMN\n       tstat compare BEFORE AFTER --by COLUMN --value COLUMN\n(code 2)" in
  [
    ( "summary" :: "before.csv" :: columns,
      "group,count,mean,median,deviation,least,most\n\"a, \"\"b\"\"\",1,7.0,7.0,0.0,7.0,7.0\nparse,2,2.0,2.0,0.5,1.5,2.5\nsort,2,2.0,2.0,1.0,1.0,3.0\n(code 0)" );
    ( [ "compare"; "--value"; "ms"; "before.csv"; "--by"; "bench"; "after.csv" ],
      "group,before,after,change,status\n\"a, \"\"b\"\"\",7.0,,,only before\nnew,,0.0,,only after\nparse,2.0,1.0,-50.0,both\nsort,2.0,4.0,100.0,both\n(code 0)" );
    ("summary" :: "fast.csv" :: columns, "fast.csv: line 4, ms: \"fast\" is not a number\n(code 1)");
    ("compare" :: "before.csv" :: "header.csv" :: columns, "header.csv: there are no rows below the header\n(code 1)");
    ([ "summary"; "before.csv"; "--by"; "case"; "--value"; "ms" ], "before.csv: line 1: there is no column case, only bench, ms\n(code 1)");
    ("summary" :: "missing.csv" :: columns, "reading missing.csv: NotFound\n(code 1)");
    ([ "summary"; "before.csv"; "--by" ], "--by needs the name of a column" ^ usage);
    ([], "the command is missing" ^ usage);
  ]

(* The numbers for seed 42 come from another program, which has the rules and std.random once more. *)
let dice = "../programs/dice/program.tes"

let dice_cases =
  [
    ([ "60"; "--seed"; "42" ], "games          60\nplayer one     63.3%\nturns          9.53 on average\nlongest        13 turns\nsums rolled    2: 2.7%  3: 6.3%  4: 8.9%  5: 9.9%  6: 12.6%  7: 16.7%  8: 15.2%  9: 11.4%  10: 8.1%  11: 6.0%  12: 2.1%\n(code 0)");
    ([ "10"; "--seed"; "-1" ], "\"-1\" is not a seed, a whole number of 0 or more\nusage: dice GAMES [--seed SEED]\n(code 2)");
    ([], "usage: dice GAMES [--seed SEED]\n(code 2)");
  ]

(* `work` with a folder that has these files. *)
let with_files files work =
  let where = Filename.temp_dir "tessera-words" "" in
  List.iter (fun (name, text) -> Build.write_file (Filename.concat where name) text) files;
  work where;
  collect ();
  remove where

let programs_with_words () =
  with_files words_files @@ fun where ->
  Unix.chmod (Filename.concat where "locked") 0;
  (* Words that nobody takes, a full disk, a closed pipe. *)
  let others base plain =
    let shell text = Build.execute "/bin/sh" [ "-c"; text; base; Filename.concat where "two" ] in
    [
      Build.execute plain [ "a \"b\"\n" ];
      shell "\"$0\" \"$1\" > /dev/full";
      shell "\"$0\" quiet 2>&-; echo $?; \"$0\" 2> /dev/full; echo $?";
      (* It starts when nobody reads any more, however long that takes. *)
      shell "{ while (echo) 2> /dev/null; do sleep 0.01; done; \"$0\" \"$1\"; echo \"code $?\" >&2; } | true";
    ]
  in
  words where "words.tes" words_cases ~others
    "this program takes no words, but got \"a \\\"b\\\"\\n\"\n(code 2)\nDiskFull\n(code 1)\n3\n2\n(code 0)\nClosed\ncode 1\n(code 0)";
  words where "loops.tes"
    [
      ([], "(code 0)");
      ([ "plain"; "tea"; "b" ], "tea\n  e\n  a\nb\n2 in plain\n(code 0)");
      ([ "loud"; "a"; "stop"; "b" ], "a!\n  a\nstopped at 1\n(code 1)");
      ([ "Loud"; "a" ], "\"Loud\" is none of plain, loud\n(code 2)");
    ] "";
  words where "never_fails.tes" [ ([], "a\n(code 0)") ] "";
  words where "../programs/scores/program.tes" scores_cases ""

(* Each run in a folder of its own that has what World says. The answer is what the program printed, and what it left there. *)
let outside_files () =
  let path = "outside.tes" in
  (* What does the same on the real disk and in tests. *)
  let on_both = Both_disks.of_text (Build.read_file "both_disks.txt") in
  match mistakes path (Both_disks.with_tests (Build.read_file path) on_both ^ Both_disks.not_the_real_one (Filename.concat (Sys.getcwd ()) "look")) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      World.set_variables ();
      let contents = Lazy.force this_file :: List.map (fun file -> Digest.string (Build.read_file file)) [ "world.ml"; "both_disks.ml"; "both_disks.txt" ] in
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

(* programs/linkcheck. Folders and all else stand in its own tests, with their files in memory; here is what only a real run shows. *)
let linkcheck = "../programs/linkcheck/src/main.tes"

let linkcheck_files =
  [
    ("links.md", "# One\nsee [the\nother](others.md#two) `src/no.ml:3` [x](https://a.b)\n[a](<none here.md>)\n");
    ("others.md", "## Two\n## Two\n[a](links.md#one) [b](others.md#two-1)\n");
    ("latin.md", "caf\xE9");
  ]

let linkcheck_cases =
  [
    ( [ "others.md"; "links.md" ],
      "links.md:3: #two is not clear: this heading stands 2 times in others.md\nlinks.md:3: src/no.ml is gone\nlinks.md:4: there is no file none here.md\n3 problems in 2 files\n(code 1)" );
    ([ "others.md" ], "no problems in 1 file\n(code 0)");
    ([ "nothing.md" ], "linkcheck: there is no file or folder nothing.md\n(code 2)");
    ([ "others.md"; "latin.md" ], "linkcheck: latin.md cannot be read: InvalidText\n(code 2)");
  ]

let more_programs_with_words () =
  with_files (stock_files @ tickets_files @ sales_files @ tstat_files @ linkcheck_files) @@ fun where ->
  if everything then words where linkcheck ~words_files:linkcheck_files linkcheck_cases "";
  (* What it does with tables is std.csv, and good/csv.tes tests that after each edit. *)
  if everything then words where tstat ~words_files:tstat_files tstat_cases "";
  words where sales ~words_files:sales_files sales_cases "";
  words where dice dice_cases "";
  words where stock ~words_files:stock_files stock_cases "";
  words where tickets ~words_files:tickets_files tickets_cases ""

(* A small history for programs/hotspots, as git takes it: a commit for each day with its files, each with its text. The last one is large. *)
let history =
  let many = List.init 51 (fun i -> (Printf.sprintf "many/%d" i, "x\n")) in
  let commits =
    [
      ("one", [ ("src/a.ml", "1\n2\n"); ("src/b.ml", "1\n") ]);
      ("a\ttab", [ ("src/a.ml", "1\n3\n"); ("src/b.ml", "1\n2\n"); ("café 1.md", "a") ]);
      ("a picture", [ ("cover.png", "\000\001") ]);
      ("only a", [ ("src/a.ml", "") ]);
      ("many", many);
    ]
  in
  let one i (subject, files) =
    let file (name, text) = Printf.sprintf "M 644 inline %s\ndata %d\n%s\n" name (String.length text) text in
    Printf.sprintf "commit refs/heads/main\ncommitter A <a@b> %d +0000\ndata %d\n%s\n%s" (1764590400 + (i * 86400)) (String.length subject) subject (String.concat "" (List.map file files))
  in
  String.concat "" (List.mapi one commits)

(* What it says of that agrees with another program, which has the rules once more. *)
let hotspots_cases =
  [
    ( [ "history" ],
      "5 commits, 55 files, 2025-12-01 to 2025-12-05\n\nfiles that change most often\n  commits    added    deleted  file\n        3        3          3  src/a.ml\n        2        2          0  src/b.ml\n        1        1          0  café 1.md\n        1        1          0  many/0\n        1        1          0  many/1\n        1        1          0  many/10\n        1        1          0  many/11\n        1        1          0  many/12\n        1        1          0  many/13\n        1        1          0  many/14\n\nfiles that change together\n  commits    share  files\n        2      67%  src/a.ml, src/b.ml\n\ncommits that touch the most files\n  files    lines  commit\n     51       51  c0ab8a7 2025-12-05 many\n      3        4  da07ceb 2025-12-02 a tab\n      2        3  e0529b4 2025-12-01 one\n      1        2  0f2e6c6 2025-12-04 only a\n      1        0  06a0d4f 2025-12-03 a picture\nleft out of the pairs: 1 commit with more than 50 files\n(code 0)" );
    ( [ "history"; "--json"; "--lines"; "2" ],
      "{\"commits\":5,\"files\":55,\"first\":\"2025-12-01\",\"last\":\"2025-12-05\",\"often\":[{\"name\":\"src/a.ml\",\"commits\":3,\"added\":3,\"deleted\":3},{\"name\":\"src/b.ml\",\"commits\":2,\"added\":2,\"deleted\":0}],\"pairs\":[{\"files\":[\"src/a.ml\",\"src/b.ml\"],\"together\":2,\"either\":3}],\"largest\":[{\"hash\":\"c0ab8a7\",\"day\":\"2025-12-05\",\"subject\":\"many\",\"files\":51,\"lines\":51},{\"hash\":\"da07ceb\",\"day\":\"2025-12-02\",\"subject\":\"a tab\",\"files\":3,\"lines\":4}],\"leftOut\":1}\n(code 0)" );
    ( [ "--since"; "2025-12-02"; "history"; "--until"; "2025-12-04"; "--folder"; "src" ],
      "2 commits, 2 files, 2025-12-02 to 2025-12-04\n\nfiles that change most often\n  commits    added    deleted  file\n        2        1          3  src/a.ml\n        1        1          0  src/b.ml\n\ncommits that touch the most files\n  files    lines  commit\n      2        3  da07ceb 2025-12-02 a tab\n      1        2  0f2e6c6 2025-12-04 only a\n(code 0)" );
    ( [ "history"; "--folder"; "nothing" ],
      "no commits\n(code 0)" );
    ([ "empty" ], "no commits\n(code 0)");
    ( [ "made" ],
      "git: exit code 128: fatal: cannot change to 'made': Not a directory\n(code 1)" );
    ( [ "--since"; "yesterday" ],
      "--since: \"yesterday\" is no date such as 2024-02-28\nusage: hotspots [REPOSITORY] [--since 2026-12-01] [--until 2026-12-31] [--folder src] [--lines 10] [--json]\n(code 2)" );
  ]

let other_programs () =
  List.iter (fun (name, value) -> Unix.putenv name value) [ ("TEA", "green"); ("COFFEE", "black"); ("TESSERA_JSON", "1"); ("TZ", "UTC") ];
  let wanted = Build.read_file "process.txt" in
  words "." "process.tes" ~words_files:[] (([], wanted) :: (if everything then [ ([ "dear" ], Build.read_file "process_dear.txt") ] else []))
    ~others:(fun base _ -> [ Build.execute "/bin/sh" [ "-c"; "trap '' CHLD; exec \"$0\""; base ] ]) (* else nobody would hear how a program ended *)
    wanted;
  if everything then
    with_files [ ("made", history) ] @@ fun where ->
    let git = Build.execute "/bin/sh" [ "-c"; "git init -q \"$0/empty\" && git init -q -b main \"$0/history\" && git -C \"$0/history\" config log.showRoot false && git -C \"$0/history\" fast-import --quiet < \"$0/made\""; where ] in
    check "a history for hotspots" ~got:(show git) ~wanted:"(code 0)";
    let hotspots = "../programs/hotspots/src/main.tes" in
    let checked = mistakes hotspots (Build.read_file hotspots) in
    check "the tests of hotspots" ~got:(match checked with Ok program -> show (Eval.run_tests program) | Error found -> found) ~wanted:"18 tests run, 0 failed\n(code 0)";
    words where hotspots ~checked ~words_files:[ ("history", history); ("made", ""); ("empty", "") ] hotspots_cases ""

let compiler_with_words () =
  let files = token_files @ tree_files @ library_files @ step_files in
  (* Its own tests as well, from the same checked program: to check these 3,400 lines costs 0.3 G. *)
  let checked = mistakes compiler (Build.read_file compiler) in
  good_file compiler ~checked ~others:[ "lexer.tes"; "syntax.tes"; "parser.tes"; "tree.tes"; "types.tes"; "fit.tes"; "steps.tes"; "scope.tes"; "typed.tes" ];
  with_files files @@ fun where -> words where compiler ~checked ~words_files:files compiler_cases ""

(* The type checker in Tessera: files/checked*.tes, with everything that it knows so far, and all programs of refused/, against OCaml. To build it and compare costs
   9 G, more than the suite has left. So here only its types are checked. ./check checker does the rest, with more programs. It reads the whole
   library, so only natively. *)
let checker = "../programs/compiler/src/checker.tes"

(* A form that is new in OCaml is no difference, and hides none beside it. *)
let new_forms () =
  let compare what ~whole ~each got wanted =
    let found = Checked_same.nothing () and text = "type A\n== 1:1 function f\n  1\n== 2:1 function g\n  2\n" in
    Checked_same.compare_one ~quiet:true found what ~kept:(fun _ -> "") { Checked.file = "main.tes"; text; whole; each } got;
    check what ~got:(Printf.sprintf "%d the same, %d not built, %d different" found.same found.missing found.differ) ~wanted
  in
  let f = "type A\n== 1:1 function f\n  3\n== 2:1 function g\n  2\n" and new_ = Some "sums" in
  compare "a new form in one definition" ~whole:None ~each:[ new_; None ] f "1 the same, 1 not built, 0 different";
  compare "a mistake beside a new form" ~whole:None ~each:[ None; new_ ] f "1 the same, 0 not built, 1 different";
  compare "a new form that Tessera refuses" ~whole:None ~each:[ new_; None ] "type A\n== 1:1 function f\n  1:9: + does not work\n== 2:1 function g\n  2\n" "1 the same, 0 not built, 1 different";
  compare "a new form that Tessera does not know" ~whole:None ~each:[ new_; None ] "type A\n== 1:1 function f\n  1:9: not built here yet: sums\n== 2:1 function g\n  2\n" "1 the same, 1 not built, 0 different";
  compare "a new form in all of the file" ~whole:new_ ~each:[ None; None ] f "1 the same, 1 not built, 0 different";
  compare "a new form that Tessera cannot read" ~whole:new_ ~each:[] "1:1: what is this" "0 the same, 0 not built, 1 different";
  compare "a new form that Tessera reads and does not know" ~whole:new_ ~each:[] "1:1: not built here yet: sums" "0 the same, 1 not built, 0 different"

let checker_with_words () =
  new_forms ();
  (* That checker learns nothing new until the language has settled (Bob, 2026-12-30), so nothing sets this at the moment. *)
  if Sys.getenv_opt "TESSERA_COMPARE_CHECKERS" = None then
    check checker ~got:(match mistakes checker (Build.read_file checker) with Ok _ -> "good" | Error found -> found) ~wanted:"good"
  else
    let own name = { Pieces.name; files = Option.value (Pieces.small_program name) ~default:[ (Pieces.main, Build.read_file name) ] } in
    let own = List.map own [ "files/checked.tes"; "files/checked_match.tes"; "files/checked_ways.tes"; "files/checked/src/checked_files.tes"; "files/checked_lambdas.tes"; "files/checked/src/checked_functions.tes"; "files/checked_short.tes"; "files/checked_promises.tes"; "files/checked_properties.tes" ] in
    let programs = own @ List.map (fun (name, text) -> { Pieces.name; files = Pieces.split text }) (Pieces.refused ()) in
    let folder i = Printf.sprintf "program %d" i in
    let files = [ ("broken", "f(a: Text) → I64 ← ?\n"); ("prelude", Prelude_text.text); ("limited", "a(xs: Array I64 [3]) → I64 ← xs[0]\n"); ("small", "half(n: I64) → I64\n  requires n > 0\n  ← n\nhalves(n: I64) → I64 ← half(n) + half(0)\n") ] in
    with_files files @@ fun where ->
    List.iteri (fun i program -> Pieces.write (Filename.concat where (folder i)) program) programs;
    let paths = List.mapi (fun i _ -> Filename.concat (folder i) Pieces.main) programs in
    (* `checker check` against the compiler: a few programs that show the order of the messages, the lines and the codes. *)
    let shown = List.filter (fun (name, _) -> String.starts_with ~prefix:"refused/messages.txt" name) (Pieces.refused ()) in
    let shown = List.mapi (fun i (_, text) -> (Printf.sprintf "shown %d" i, Pieces.split text)) shown in
    List.iter (fun (name, files) -> Pieces.write (Filename.concat where name) { Pieces.name; files }) shown;
    let places = "nowhere.tes" :: "" :: List.map (fun (name, _) -> Filename.concat name Pieces.main) shown in
    (* An outcome, since this runs in a process of its own. *)
    let outside base =
      let one path =
        match Checked_same.from_outside ~compiler:"../bin/main.exe" ~command:base ~library:(Filename.concat where "prelude") (Filename.concat where path) with
        | Checked_same.Same -> None
        | Not_built -> Some (path ^ " is not built")
        | Different text -> Some text
      in
      (* What the checker does not know, and what it says that nobody has looked for. *)
      let unknown = show (Build.execute base [ "check"; Filename.concat where "prelude"; Filename.concat where "limited" ]) in
      let is_said = String.starts_with ~prefix:"not asked: lengths and limits in types, hints\n" unknown && String.ends_with ~suffix:"(code 3)" unknown in
      let wrong = List.filter_map one places @ if is_said then [] else [ unknown ] in
      { Eval.out = String.concat "\n" wrong; err = ""; code = 0 }
    in
    let others base _ =
      outside base
      :: List.map (fun paths -> Build.execute base (List.map (Filename.concat where) paths)) [ "prelude" :: paths; [ "prelude" ]; [ "small" ] ]
    in
    let judge = function
      | [ (outside : Eval.outcome); o; library; small ] when o.code = 0 && library.code = 0 && small.code = 0 ->
          let found = Checked_same.nothing () in
          let answers = Checked_same.answers o.out in
          if List.length answers <> List.length programs then "not one answer for each program"
          else
            let missing = List.map2 (fun program got -> Checked_same.compare_program found program got; found.missing) programs answers in
            let is_whole i = snd (Checked_same.split_blocks [] (Checked_same.lines (List.nth answers i))) <> [] in
            (* So that it cannot say "not built here yet" to more and more of them. *)
            if found.differ > 0 then Printf.sprintf "%d different" found.differ
            else if outside.out <> "" then outside.out
            else if not (String.ends_with ~suffix:"== together\n  4:34: half requires n > 0, but n = 0\n" small.out) then "a broken promise inside of a library is not seen"
            else if (Checked_same.compare_library ~kept:(fun _ -> "the library") library.out).differ > 0 then "the library as a file is different"
            else if Checked_same.not_listed library.out <> ([], []) then "what waits in the library is not what waiting_in_library lists"
            else if Checked_same.new_forms found <> [] then "Tessera calls a form not built that waiting_forms does not list"
            else if Checked_same.wrongly_lacking library.out found <> [] then "a function of the library is not known, although its forms are"
            else if List.nth missing (List.length own - 1) > 0 then "one of files/checked*.tes is not handled completely"
            (* A mistake in the form of a file hides all the rest of it. *)
            else if not (List.for_all is_whole (List.mapi (fun i _ -> i) own)) then "one of files/checked*.tes cannot be read"
            else if found.whole < 870 then Printf.sprintf "only %d handled completely" found.whole
            else ""
      | outcomes -> all show outcomes
    in
    words where checker ~words_files:files
      [ ([], "usage: checker [mistakes] LIBRARY FILE ..., checker check LIBRARY FILE\n(code 2)"); ([ "nothing" ], "reading nothing: NotFound\n(code 1)"); ([ "broken" ], "the library: 1:6: there is no type Text\n(code 1)") ]
      ~others ~judge ""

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

(* All files of a folder: a new part of the language gets a file of its own there, so that agents do not meet in one. *)
let files folder ending =
  let names, others = List.partition (String.ends_with ~suffix:ending) (List.sort compare (Array.to_list (Sys.readdir folder))) in
  (* dune leaves an empty folder behind when the last file in it goes away. *)
  let others = List.filter (fun name -> let path = Filename.concat folder name in not (Sys.is_directory path && Sys.readdir path = [||])) others in
  check (folder ^ " has files") ~got:(string_of_bool (names <> [])) ~wanted:"true";
  check (folder ^ ", what nobody runs") ~got:(String.concat ", " others) ~wanted:"";
  List.map (Filename.concat folder) names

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
  let text = Build.read_file path in
  check (path ^ " begins with ==") ~got:(string_of_bool (starts "== " text)) ~wanted:"true";
  let found, last = List.fold_left step ([], None) (String.split_on_char '\n' text) in
  let all = List.rev (Option.to_list (Option.map finish last) @ found) in
  let silent = List.filter_map (fun (name, _, said) -> if said = "" then Some name else None) all in
  check (path ^ ", programs without -- and what is said") ~got:(String.concat ", " silent) ~wanted:"";
  all

let read_lists folder = List.concat_map read_list (files folder ".txt")

let split = Pieces.split

(* What `check` cannot prove at the calls of a program, and the new states that are dropped. *)
let hinted () =
  List.iter
    (fun (name, program, wanted) ->
      let files = split program in
      let read path = Option.to_result ~none:(Checked.no_such_file path) (List.assoc_opt path files) in
      let said () =
        let hints = ref [] in
        let on_call (c : Proven.call) =
          if not c.is_proven then hints := Printf.sprintf "%s%d:%d: %s" (if c.at.file = "main.tes" then "" else c.at.file ^ ":") c.at.line c.at.col c.words :: !hints
        in
        let on_dropped (one : Dropped.t) =
          hints := Printf.sprintf "%s%d:%d: %s drops %s, but %d:%d is %s" (if one.at.file = "main.tes" then "" else one.at.file ^ ":") one.at.line one.at.col one.callee one.ty one.used.line one.used.col one.old :: !hints
        in
        let on_unused (one : Effects.unused) = hints := Printf.sprintf "%s%d:%d: %s does not use %s" (if one.at.file = "main.tes" then "" else one.at.file ^ ":") one.at.line one.at.col one.who one.what :: !hints in
        match Files.program ~on_call ~on_dropped ~on_unused ~package:Manifest.somewhere ~read "main.tes" (snd (List.hd files)) with
        | Ok _, _ -> if !hints = [] then "proven" else String.concat "\n" (List.rev !hints)
        | Error ((pos, why) :: _), _ -> Printf.sprintf "%d:%d: %s" pos.line pos.col why
        | Error [], _ -> "refused"
      in
      evaluated (fun () -> [ { Eval.out = said (); err = ""; code = 0 } ]) (fun outcomes -> check ("hints: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted))
    (read_list "hinted.txt");
  apart (fun check ->
      List.iter
        (fun (name, found) -> check ("each value is what the prover takes it for: " ^ name) ~got:(String.concat "\n" (One_value.said found)) ~wanted:"")
        (One_value.examples ()));
  apart (fun check ->
      (* Few, since each costs 0.1 G. `./check proven SEED COUNT` takes as many as one likes. *)
      (* From 95 on: together with refused/ these 5 find each planted mistake that 8 of them found, and the values of the first are few: from 90 on it is 0.4 G more. *)
      let said, proven, stops, (of_types, bound), wrong = Proven_random.run ~watched:1 95 5 in
      (* If the evaluator did not look at lengths and limits any more, no wrong proof of one would be found. *)
      check ("random programs: " ^ said) ~got:(Printf.sprintf "%b %b %b %b %d" (proven > 100) (stops > 20) (of_types > 20) (bound > 5) wrong) ~wanted:"true true true true 0";
      (* `./check proven` compares the values of these too, but that costs 0.3 G for one. *)
      let said, proven, stops, _, wrong = Proven_random.run ~watched:0 ~items:Random_items.program 1 3 in
      check ("random programs with limits inside of types: " ^ said) ~got:(Printf.sprintf "%b %b %d" (proven > 0) (stops > 20) wrong) ~wanted:"true true 0";
      (* In the first of these `ways` in proven.ml took items at two places for the same one, in the second what an `if` had asked counted on its other side too. *)
      List.iter
        (fun seed ->
          let said, _, stops, _, wrong = Proven_random.run ~watched:0 ~items:Random_items.compared seed 1 in
          check ("random programs that compare items: " ^ said) ~got:(Printf.sprintf "%b %d" (stops > 5) wrong) ~wanted:"true 0")
        [ 5; 664 ];
      let said, proven, wrong = Steady.random 1 2 in
      check ("steady: " ^ said) ~got:(String.concat "\n" (Printf.sprintf "%b" (proven > 30) :: wrong)) ~wanted:"true";
      let got = match Steady.changes ~many:Steady.some (Build.read_file Steady.examples) with Error why -> why | Ok (n, proven, wrong) -> String.concat "\n" (Printf.sprintf "%d of %d" proven n :: wrong) in
      (let said, wrong = Odd_types.random 1 28 in
       check said ~got:(String.concat "\n" wrong) ~wanted:"");
      (let said, wrong = Odd_types.random ~sized:true 20 6 in
       check ("with lengths and limits: " ^ said) ~got:(String.concat "\n" wrong) ~wanted:"");
      check "steady: the examples of the note" ~got ~wanted:"20 of 26")

(* What it says about dropped states can be done, and the program is a good one then. *)
let advised () =
  List.iter
    (fun (name, program, wanted) ->
      evaluated (fun () -> [ { Eval.out = Advised.said program; err = ""; code = 0 } ]) (fun outcomes -> check ("advice: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted))
    (read_list "advised.txt")

let refused () =
  List.iter
    (fun (name, program, wanted) ->
      let files = split program in
      let read path = Option.to_result ~none:(Checked.no_such_file path) (List.assoc_opt path files) in
      let said () = match mistakes ~package:Manifest.somewhere ~files:(fun () -> List.map fst files) ~read "main.tes" (snd (List.hd files)) with Ok _ -> "good" | Error found -> found in
      evaluated
        (fun () -> [ { Eval.out = said (); err = ""; code = 0 } ])
        (fun outcomes -> check ("refused: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted))
    (read_lists "refused");
  (* These end without a line break, which no program in the list does. *)
  let ends text wanted = check (Printf.sprintf "the end of %S" text) ~got:(match mistakes "p.tes" text with Ok _ -> "good" | Error found -> found) ~wanted in
  ends "a ← '" "1:5: a character stands between two ', as in 'a'; a text between \"";
  ends "a ← '\\" "1:7: unknown escape, use \\n \\t \\r \\0 \\\\ \\\" or \\'";
  ends "a ← 'b" "1:5: a character stands between two ', as in 'a'; a text between \"";
  ends "a ← \"b" "1:5: this text has no closing \"";
  ends "pub" "1:4: expected a definition, found the end";
  ends "type A ←" "1:9: expected the name of a case, found the end"

(* What the checker lets pass, but no machine code can be made for. *)
let without_end () =
  let grows = "files/grows.tes" in
  (match mistakes grows (Build.read_file grows) with
  | Error found -> check grows ~got:found ~wanted:"a good program"
  | Ok program -> tests_in_evaluator program (fun o -> check (grows ^ ", evaluator") ~got:(all show o) ~wanted:(all_good grows)));
  let refused name text wanted =
    let got = match mistakes "p.tes" text with Error found -> found | Ok program -> ( match Lower.tests program with _ -> "good" | exception Syntax.Mistake (pos, why) -> Printf.sprintf "%d: %s" pos.line why) in
    check ("without an end: " ^ name) ~got ~wanted
  in
  let grow = "type Grow a ← Stop | On(a, Grow (a, a))\n" and words = "calls itself, or what leads back to it, with a larger type each time, and no code can be made for types without end" in
  refused "a function" (grow ^ "depth(x: Grow a) → I64 ← match x\n  Stop → 0\n  On(_, rest) → 1 + depth(rest)\ntest \"a\"\n  assert depth(Grow.On(1, Grow.Stop)) = 1\n") ("2: depth " ^ words);
  refused "an operator"
    (grow ^ "  (x: Grow a) + (y: Grow a) ← match (x, y)\n    (On(a, v), On(_, w)) → Grow.On(a, v + w)\n    _ → Grow.Stop\n  0 ← Grow.Stop\ntest \"a\"\n  assert Grow.On(1, Grow.Stop) + Grow.Stop is Stop\n")
    ("2: Grow.+ " ^ words);
  refused "an order"
    (grow ^ "  (x: Grow a) < (y: Grow a) where Ord a ← match (x, y)\n    (On(_, v), On(_, w)) → v < w\n    _ → false\ntest \"a\"\n  assert ¬(Grow.On(1, Grow.Stop) < Grow.Stop)\n")
    ("2: Grow.< " ^ words);
  (* A generic function can be called with everything, so only the build sees these. The place is the call that led there. *)
  refused "a text" (grow ^ "shown(x: a) → String ← f\"{x}\"\ntest \"a\"\n  assert shown(Grow.On(1, Grow.Stop)) = \"\"\n") "4: shown with Grow I64 leads to more and more types, and no code can be made for types without end; write the text yourself, below type Grow a: f\"{value}\" ← …";
  List.iter
    (fun (name, fields) ->
      let text = "type Node ← ⟨" ^ fields ^ "⟩\nproperty \"p\"\n  for x: Node\n    assert x = x\n" in
      let drawn = match mistakes "p.tes" text with Error found -> found | Ok program -> (Eval.run_tests program).out in
      check ("a record without a value is not drawn" ^ name) ~got:drawn ~wanted:"FAILED \"p\"\n  stopped: Node has no value: each one would have to contain another\n1 tests run, 1 failed\n")
    (* Where names decide it: what nobody needs to calculate for is refused before, see refused/no_value.txt. *)
    [ (", with one more than another has", "values: Array I64 [n], n: I64[0..], others: Array Node [n + 1]"); (", with a number that is never 0", "n: I64[1..], others: Array Node [n]") ];
  refused "one step at a time" "f(x: a, n: I64) → I64 ← if n = 0 then 0 else f([x], n - 1)\ntest \"a\"\n  assert f(1, 3) = 0\n" ("1: f " ^ words);
  refused "in two ways" "f(x: a, n: I64) → I64 ← if n = 0 then 0 else f([x], n - 1) + f(Some(x), n - 1)\ntest \"a\"\n  assert f(1, 3) = 0\n" ("1: f " ^ words);
  let ten x = "(" ^ String.concat ", " (List.init 10 (fun _ -> x)) ^ ")" in
  refused "a wide type does not grow" (Printf.sprintf "wide(x: a) → %s ← %s\none(_: a) → I64 ← 1\ntest \"a\"\n  assert one(wide(wide(wide(1)))) = 1\n" (ten "a") (ten "x")) "good";
  (* Right, but too large. *)
  let rec twice n = if n = 0 then "1" else "twice(" ^ twice (n - 1) ^ ")" in
  let pairs n = Printf.sprintf "twice(x: a) → (a, a) ← (x, x)\none(_: a) → I64 ← 1\ntest \"a\"\n  assert one(%s) = 1\n" (twice n) in
  let large parts deep = Printf.sprintf " is needed for a type of %s parts, nested %d deep, and no code is made for types that large; give an inner part a name of its own, as in type Part ← ⟨…⟩, which counts as one" parts deep in
  refused "pairs of pairs" (pairs 11) "good";
  refused "too many pairs of pairs" (pairs 12) ("4: one" ^ large "8,191" 12);
  (* That took all memory before it was deep enough. *)
  let usual = !Types.most_parts in
  Types.most_parts := 500;
  refused "a hundred times as large each time"
    (Printf.sprintf "f(x: a, n: I64) → I64 ← if n = 0 then 0 else f(1, 0) + f(true, 0) + f(\"\", 0) + f(%s, n - 1)\ntest \"a\"\n  assert f(1, 3) = 0\n" (ten (ten "x")))
    ("1: f " ^ words);
  Types.most_parts := usual

(* Types that grow for ever, and types that are only large: both are refused, and each is told what is true. *)
let growing () =
  let tuple n x = "(" ^ String.concat ", " (List.init n (fun _ -> x)) ^ ")" in
  let ten x = tuple 10 x in
  let f call = "f(x: a, n: I64) → I64 ← if n = 0 then 0 else " ^ call ^ "\n" in
  (* 8,191 parts, 12 deep. *)
  let twice = "twice(x: a) → (a, a) ← (x, x)\n" in
  let rec v n = if n = 0 then "1" else "twice(" ^ v (n - 1) ^ ")" in
  let v = v 12 in
  let last = "end(xs: Array a, i: I64) → a ← if i = length(xs) - 1 then xs[i] else end(xs, i + 1)\n" in
  let cases =
    [
      ("every second round", f "g(x, n - 1)" ^ "g(x: a, n: I64) → I64 ← if n = 0 then 1 else f([x], n - 1)\n", "f(1, 3)", "f: without end");
      ("every third round", f "g(x, n - 1)" ^ "g(x: a, n: I64) → I64 ← h(x, n)\nh(x: a, n: I64) → I64 ← if n = 0 then 1 else f((x, x), n - 1)\n", "f(1, 3)", "f: without end");
      ("in a lambda", f "sum(map([1], _ ↦ f([x], n - 1)))", "f(1, 3)", "f: without end");
      ("by a function", "f(g: I64 → a, n: I64) → I64 ← if n = 0 then 0 else f(y ↦ (g(y), g(y)), n - 1)\n", "f(y ↦ y, 3)", "f: without end");
      ("through a record", "type Box a ← ⟨it: a⟩\nf(x: Box a, n: I64) → I64 ← if n = 0 then 0 else f(⟨it: x⟩, n - 1)\n", "f(⟨it: 1⟩, 3)", "f: without end");
      ("through a function type", "f(g: a → I64, x: a, n: I64) → I64 ← if n = 0 then g(x) else f(p ↦ g(p.0), (x, x), n - 1)\n", "f(k ↦ k, 1, 3)", "f: without end");
      ("through a local function", "f(x: a, n: I64) → I64 ←\n  g(k: I64) → I64 ← f([x], k)\n  if n = 0 then 0 else g(n - 1)\n", "f(1, 3)", "f: without end");
      (* 4 GB, when a type could have a million parts. *)
      ("two by 30", f ("g(" ^ tuple 30 "x" ^ ", n - 1)") ^ "g(x: a, n: I64) → I64 ← if n = 0 then 1 else f(" ^ tuple 30 "x" ^ ", n - 1)\n", "f(1, 3)", "f: without end");
      ("large, calls itself, six types", last ^ twice, "length([end([1], 0)]) + length(end([[1.5]], 0)) + length([end([true], 0)]) + length(end([\"a\"], 0)) + length(end([[1]], 0)) + length([end([" ^ v ^ "], 0)])", "end: too large");
      (* What gets larger is not what comes back. *)
      ("large, wrapped and dropped", twice ^ "f(x: a, n: I64) → I64 ← if n = 0 then 0 else g([x], n - 1)\ng(y: b, n: I64) → I64 ← if n = 0 then 0 else f(n, n - 1)\n", "f(" ^ v ^ ", 3)", "f: too large");
      ("large, wrapped for the other parameter", twice ^ "f(x: a, y: b, n: I64) → I64 ← if n = 0 then 0 else f(x, [x], n - 1)\n", "f(" ^ v ^ ", 1, 3)", "f: too large");
      (* The function that is too large only gets what another one makes larger. *)
      ("met in another function", Printf.sprintf "h(x: a) → I64 ← 1\nf(x: a, n: I64) → I64 ← if n = 0 then 0 else h(%s) + f(%s, n - 1)\n" (ten "x") (ten "x"), "f(1, 3)", "f: without end");
      ("by an own + and sum", "type Own a ← ⟨it: a, n: I64⟩\n  (x: Own a) + (y: Own a) ← ⟨it: x.it, n: f(⟨it: [x.it], n: 1⟩)⟩\n  0 ← ⟨it: must(None), n: 0⟩\nf(x: Own a) → I64 ← sum([x, x]).n\n", "f(⟨it: 1, n: 1⟩)", "f: f with I64 leads to more and more types, and no code can be made for types without end");
      ("large, a tree of it", "type Tree a ← Leaf | Node(Tree a, a, Tree a)\n" ^ twice, "(if Tree.Node(Tree.Leaf, " ^ v ^ ", Tree.Leaf) = Tree.Leaf then 1 else 2)", "equal: too large");
    ]
  in
  let has what text = match Str.search_forward (Str.regexp_string what) text 0 with _ -> true | exception Not_found -> false in
  List.iter
    (fun (name, code, call, wanted) ->
      let text = code ^ "test \"a\"\n  assert " ^ call ^ " = 0\n" in
      let got =
        match mistakes "p.tes" text with
        | Error found -> found
        | Ok program -> (
            match Lower.tests program with
            | _ -> "good"
            | exception Syntax.Mistake (_, why) ->
                let kind = if has "calls itself" why then "without end" else if has "no code is made for types that large" why then "too large" else why in
                List.hd (String.split_on_char ' ' why) ^ ": " ^ kind)
      in
      check ("types that grow: " ^ name) ~got ~wanted)
    cases

(* first gives its array away in the last place, so second has to take it over, and then third as well: else second would have to drop it behind the call, and each round
   would leave something on the stack. *)
let handed_on () =
  let text =
    "first(n: I64) → I64 ← if n = 0 then 0 else second([n, 1], n)\n\
     second(xs: Array I64, n: I64) → I64 ← if n = 77 then third(xs, n) else third(xs, n + 0 × length(xs))\n\
     third(xs: Array I64, n: I64) → I64 ← if xs[0] < 0 then 0 else first(n - xs[1])\n\
     main(input: String) → String ← f\"{first(length(input))}\"\n"
  in
  match mistakes "p.tes" text with
  | Error found -> check "handed on" ~got:found ~wanted:"a good program"
  | Ok program ->
      let second = List.find (fun (f : Core.func) -> f.name = "second") (fst (Lower.run program)) in
      check "what is handed on in the last place is taken over by all" ~got:(string_of_bool (List.length (Str.split_delim (Str.regexp_string "drop") (Core.print second)) > 1)) ~wanted:"false"

(* minBy calls its function in two places. If that stood in both, each level would double the code. *)
let calls_in_two_places () =
  let rec nested n = if n = 0 then "x0" else Printf.sprintf "getOr(minBy(xs, x%d ↦ x%d + %s), 0)" n n (nested (n - 1)) in
  let size n =
    match mistakes "p.tes" (Printf.sprintf "f(xs: Array I64, x0: I64) → I64 ← %s\nmain(input: String) → String ← f\"{f([1, 2], length(input))}\"\n" (nested n)) with
    | Error found -> check "minBy in minBy" ~got:found ~wanted:"a good program"; 0
    | Ok program -> String.length (Clif.program (Lower.run program))
  in
  let small = size 2 and large = size 8 in
  check "minBy in minBy: the code does not double at each level" ~got:(string_of_bool (large < 5 * small)) ~wanted:"true"

(* An arm that reads one field must not say what becomes of all others: with 1,000 fields that was 60 MB of text for Cranelift (bn-s255). *)
let one_field_for_each_arm () =
  let size n =
    let all sep one = String.concat sep (List.init n one) in
    let text =
      Printf.sprintf "type R ← ⟨%s⟩\nget(r: R, name: String) → String ← match name\n%s  _ → name\nmain(input: String) → String ← get(⟨%s⟩, input)\n"
        (all ", " (Printf.sprintf "f%d: String")) (all "" (fun i -> Printf.sprintf "  \"f%d\" → r.f%d\n" i i)) (all ", " (fun i -> Printf.sprintf "f%d: f\"{input}%d\"" i i))
    in
    match mistakes "p.tes" text with
    | Error found -> check "a field for each arm" ~got:found ~wanted:"a good program"; 0
    | Ok program -> String.length (Clif.program (Lower.run program))
  in
  let small = size 50 and large = size 200 in
  check "a field for each arm: the code grows with the fields, not with their square" ~got:(string_of_bool (large < 5 * small)) ~wanted:"true"

(* What is proven costs nothing when the program runs: no check, and no array that has to stay for one. *)
let proven_lengths () =
  let text = Build.read_file "files/proven_lengths.tes" in
  let code text = match mistakes "p.tes" text with Ok program -> Clif.program (Lower.run program) | Error found -> failwith found in
  let without = Made.without_lengths text in
  check "a length or limit in a type does not change the code" ~got:(Printf.sprintf "%b %b" (without <> text) (code text = code without)) ~wanted:"true true"

let stops () =
  List.iter
    (fun (name, program, wanted) ->
      match mistakes "p.tes" program with
      | Error found -> check ("stops: " ^ name) ~got:found ~wanted
      | Ok program ->
          let said (o : Eval.outcome) =
            match o.code with 101 when o.out = "" -> String.trim o.err | 0 when o.err = "" -> o.out | _ -> show o
          in
          (* With a second line `joined: …` a program names another one of two mistakes than the evaluator, but not if its loops are not joined. *)
          let evaluated, joined = match Str.bounded_split_delim (Str.regexp_string "\njoined: ") wanted 2 with [ a; b ] -> (a, Some b) | _ -> (wanted, None) in
          let compare how wanted o = check ("stops: " ^ name ^ how) ~got:(all said o) ~wanted in
          main_in_evaluator program [ "" ] (compare ", evaluator" evaluated);
          native name program main [ "" ] (compare ", native" (Option.value joined ~default:evaluated));
          if joined <> None then (
            let apart program = Lower.joins := false; Fun.protect ~finally:(fun () -> Lower.joins := true) (fun () -> Lower.run_lowered program) in
            native (name ^ ", not joined") program ("not joined", apart) [ "" ] (compare ", not joined" evaluated)))
    (read_lists "stops")


(* ---- one's own functions with the names of the library ---- *)

(* From here on, no program of this process sees a function of the library by itself. *)
let forget_library () =
  let world, _ = Lazy.force !Check.library_now in
  Hashtbl.iter (fun id _ -> Hashtbl.replace world.library.hidden ("function " ^ id) ()) world.library.functions

(* A function NAME for each name of the library, and calls of it. Where it is not refused, they have to do the same as if the library had no functions. *)
let own_calls =
  [
    ( "a record type", "NAME(p: P) → I64 ← p.x + 1",
      [ "NAME(⟨x: 1⟩)"; "⟨x: 1⟩ → NAME"; "NAME(one)"; "NAME(many[0])"; "each(NAME, one)"; "NAME(if yes then ⟨x: 1⟩ else one)"; "NAME(if yes then one else ⟨x: 1⟩)";
        "each(p ↦ NAME(p), one)" ] );
    ("two of them", "NAME(a: P, b: P) → P ← if b.x < a.x then b else a", [ "NAME(⟨x: 1⟩, ⟨x: 2⟩)"; "NAME(NAME(NAME(one, ⟨x: 0⟩), one), one)" ]);
    ("I64", "NAME(n: I64) → I64 ← n × 3", [ "NAME(3)"; "NAME(NAME(1 + 2))"; "each(NAME, 5)"; "NAME(one.x)"; "NAME(-4)" ]);
    ("F64", "NAME(n: F64) → F64 ← n × 3", [ "NAME(3)"; "NAME(1 + 2)"; "NAME(NAME(3))"; "NAME(-3)"; "NAME(if yes then 1 else 2)"; "same(NAME(1 ÷ 2))"; "each(NAME, 5.0)" ]);
    ( "any type", "NAME(x: a) → a ← x",
      [ "NAME(3)"; "NAME(\"a\")"; "NAME([1])"; "NAME(Some(1))"; "NAME((1, 2))"; "NAME(one)"; "decimal(NAME(3))"; "decimal(NAME(NAME(3)))"; "each(NAME, 5)"; "NAME(x ↦ x + 1)(2)" ] );
    ( "arrays of any type", "NAME(xs: Array a, more: Array a) → Array a ← [..xs, ..more]",
      [ "decimals(NAME([1], [2]))"; "decimals(NAME([1, 2.5], []))"; "NAME([], [one])"; "NAME(many, [⟨x: 1⟩])"; "NAME([], [])" ] );
    ("arrays of one type", "NAME(xs: Array P) → I64 ← xs[0].x", [ "NAME([⟨x: 4⟩])"; "NAME(many)"; "NAME([one, ⟨x: 1⟩])"; "NAME([⟨x: 1⟩, one])" ]);
    ("arrays of F64", "NAME(xs: Array F64) → F64 ← xs[0]", [ "NAME([1, 2])"; "NAME([..[1], 2.5])" ]);
    ( "a Result", "NAME(r: Result F64 (P | Q), other: F64) → F64 ← match r\n  Ok(n) → n\n  _ → other",
      [ "NAME(Ok(1), 2)"; "NAME(Err(one), 2)"; "NAME(failed(one), 2)" ] );
    ("an Option", "NAME(o: Option F64, other: F64) → F64 ← match o\n  Some(n) → n\n  None → other", [ "NAME(Some(1), 2)"; "NAME(None, 2)"; "NAME(same(None), 2)" ]);
    ("a function", "NAME(f: I64 → I64, n: I64) → I64 ← f(n)", [ "NAME(n ↦ n + 1, 2)"; "NAME(same, 2)"; "NAME(if yes then same else double, 2)" ]);
    ("a tuple", "NAME((a, b): (P, F64)) → F64 ← if a.x = 1 then b else 0.5", [ "NAME((⟨x: 1⟩, 2))"; "NAME((one, 2))"; "NAME(same((one, 2.0)))" ]);
    ("a text", "NAME(t: String, n: F64) → String ← f\"{t} {n}\"", [ "NAME(\"a\", 1)"; "NAME(NAME(f\"{1}\", 2), 3)" ]);
    ("a type with the name of one of the library", "NAME(d: Dict) → I64 ← d.x", [ "NAME(⟨x: 1, own: true⟩)" ]);
  ]

let own_helpers =
  "type P ← ⟨x: I64⟩\ntype Q ← ⟨x: I64⟩\ntype Dict ← ⟨x: I64, own: Bool⟩\none: P ← ⟨x: 7⟩\nmany: Array P ← [one, ⟨x: 2⟩]\nyes ← true\n\
   same(x: a) → a ← x\neach(f: a → b, x: a) → b ← f(x)\ndouble(n: I64) → I64 ← n × 2\ndecimal(x: F64) → F64 ← x\n\
   decimals(xs: Array F64) → Array F64 ← xs\nfailed(p: P) → Result F64 P ← Err(p)\n"

(* What stands in the calls below as NAME, of the names in `some`. *)
let refused_of_some =
  let any = "compare descending min" in
  [ ("a record type", ""); ("two of them", ""); ("I64", "abs " ^ any); ("F64", "abs compare descending from min"); ("any type", "abs compare contains descending from getOr length map min sum");
    ("arrays of any type", "compare contains descending length map min sum"); ("arrays of one type", "compare contains descending length map min sum");
    ("arrays of F64", "compare contains descending length map min sum"); ("a Result", "compare descending getOr map min"); ("an Option", "compare descending getOr map min");
    ("a function", any); ("a tuple", any); ("a text", "compare contains descending from length min"); ("a type with the name of one of the library", "") ]

let own_names () =
  let replace name text = String.concat name (Str.split_delim (Str.regexp_string "NAME") text) in
  (* One of a kind is enough: sin, and stencil. *)
  let like_sin = [ "acos"; "asin"; "atan"; "cos"; "exp"; "ln"; "log10"; "log2"; "tan" ] in
  let like_stencil = [ "allPairs"; "cells"; "gridStencil"; "mapFold"; "partitionPoint"; "splitWhen"; "table"; "update"; "zipWith" ] in
  let every = List.filter (fun name -> not (List.mem name like_sin || List.mem name like_stencil)) (Own_functions.library_names ()) in
  (* There for one type, for several, for any type, and for both. `./check all` takes every name and every file. *)
  let some = [ "abs"; "compare"; "contains"; "descending"; "from"; "getOr"; "length"; "map"; "min"; "sum" ] in
  check "names that the library has" ~got:(string_of_bool (List.length every > 80 && List.for_all (fun name -> List.mem name every) some)) ~wanted:"true";
  let names = if everything then every else some in
  (* All calls for some names, a third of them for each of all names. *)
  let chosen name i = (not everything) || List.mem name some || (Hashtbl.hash name + i) mod 3 = 0 in
  let said ~free definition calls () =
    let each name = replace name definition ^ "\n" ^ String.concat "\n" (List.filteri (fun i _ -> chosen name i) (List.mapi (fun i call -> replace name (Printf.sprintf "NAMEcall%d() → String ← f\"{%s}\"" i call)) calls)) ^ "\n" in
    let all = List.concat_map (fun name -> List.filteri (fun i _ -> chosen name i) (List.mapi (fun i _ -> Printf.sprintf "{%scall%d()}" name i) calls)) free in
    let main = Printf.sprintf "main(input: String) → String ← f\"%s\"\n" (String.concat "\\n" all) in
    match mistakes "main.tes" (own_helpers ^ String.concat "" (List.map each free) ^ main) with Error found -> { Eval.out = found; err = ""; code = 1 } | Ok program -> Eval.run_main program ""
  in
  let one (what, definition, calls) =
    evaluated
      (fun () ->
        let refused = Own_functions.refused own_helpers (List.map (fun name -> (name, replace name definition)) names) in
        let free = List.filter (fun name -> not (List.mem name refused)) names in
        let full = said ~free definition calls () in
        forget_library ();
        [ { Eval.out = String.concat " " (List.filter (fun name -> List.mem name some) refused); err = ""; code = List.length (List.concat_map (fun name -> List.filteri (fun i _ -> chosen name i) calls) free) };
          full; said ~free definition calls () ])
      (function
        | [ refused; full; without ] ->
            check ("one's own functions for " ^ what ^ ", which of some are refused") ~got:refused.out ~wanted:(List.assoc what refused_of_some);
            check ("one's own functions for " ^ what ^ ", without a library") ~got:(Printf.sprintf "%d %d" without.code (if without.out = "" then 0 else List.length (String.split_on_char '\n' without.out)))
              ~wanted:(Printf.sprintf "0 %d" refused.code);
            check ("one's own functions for " ^ what) ~got:(show full) ~wanted:(show without)
        | found -> check ("one's own functions for " ^ what) ~got:(all show found) ~wanted:"three answers")
  in
  List.iter one own_calls;
  (* And the other way around: with such functions a program that was good is refused where they stand, or does the same as before. *)
  List.iteri
    (fun nth path ->
      let text = Build.read_file path in
      List.iter
        (fun shift ->
          let what = Printf.sprintf "%s with functions of one's own, %d" path shift in
          match mistakes path (Own_functions.behind text shift) with
          | Error found -> check what ~got:found ~wanted:"a good program"
          | Ok program -> tests_in_evaluator program (fun o -> check what ~got:(all show o) ~wanted:(all_good path)))
        (if everything then [ nth; nth + 6; nth + 12 ] else [ nth ]))
    ([ "good/library_arrays.tes"; "good/results.tes" ] @ if everything then [ "good/library_dicts.tes"; "good/library_texts.tes"; "good/library_values.tes" ] else [])

(* ---- the guide ---- *)

(* The guide shows the whole language, and what is not built of it stands in its table. This holds both to the truth. A good program is: each block, or the rest of it without
   what is not built; each form of the text about lengths and limits; each result in the text and in the lists of the library. Each form on the left of the table is
   refused, and each one on the right stands in a program that works. shown.ml reads the guide, guide.txt has the programs that it cannot make by itself. *)
let guide () =
  let text = Build.read_file "../guide/WRITING.md" in
  let shown = Shown.read text in
  let entries = List.map Shown.entry (read_list "guide.txt") in
  let missing name got = check ("guide/WRITING.md and guide.txt: " ^ name) ~got:(String.concat "\n" got) ~wanted:"" in
  let left = List.concat_map fst shown.table and right = List.concat_map snd shown.table in
  let first lines = List.hd lines in
  let has_block (entry : Shown.entry) = List.exists (fun lines -> Some (first lines) = entry.block) shown.blocks in
  let of_block lines = List.filter (fun (e : Shown.entry) -> e.block = Some (first lines)) entries in
  let run name program ~wanted =
    let said () =
      match mistakes "p.tes" program with
      | Error found -> found
      | Ok program -> let o = Eval.run_tests program in if o.code = 0 then "good" else o.out ^ o.err
    in
    evaluated (fun () -> [ { Eval.out = said (); err = ""; code = 0 } ]) (fun outcomes -> check ("guide: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted)
  in
  let not_there, there = List.partition (fun name -> List.mem ("std." ^ name) left) (Shown.modules text) in
  (* The program of an entry, with what the guide shows. *)
  let whole (entry : Shown.entry) =
    match List.find_opt (fun lines -> Some (first lines) = entry.block) shown.blocks with
    | Some lines when entry.rest ->
        let texts, single, entry = Shown.left_out entry in
        Shown.filled entry (Shown.program (Shown.without texts ~single lines))
    | Some lines -> Shown.filled entry (Shown.program lines)
    | None when entry.name = "the results in the text and in the lists" -> Shown.filled entry (String.concat "\n" (Shown.results shown ~modules:not_there))
    | None when entry.name = "the modules" -> Shown.filled entry (String.concat "\n" (List.map (fun name -> "use std." ^ name) there))
    | None -> entry.program
  in
  missing "a block of guide.txt that the guide no longer shows" (List.filter_map (fun (e : Shown.entry) -> if e.block <> None && not (has_block e) then Some e.name else None) entries);
  let entries = List.map (fun entry -> (entry, whole entry)) (List.filter (fun (e : Shown.entry) -> e.block = None || has_block e) entries) in
  List.iter (fun ((e : Shown.entry), program) -> run e.name program ~wanted:e.wanted) entries;
  List.iter
    (fun lines ->
      match of_block lines with
      | [] -> run (first lines) (Shown.program lines) ~wanted:"good"
      | of_it ->
          (* A program that is written out has all lines of its block. *)
          let written (e : Shown.entry) = if e.rest || List.mem "…" (String.split_on_char '\n' e.program) then None else Some e.program in
          let gone = List.concat_map (fun program -> List.filter (fun line -> not (Shown.contains program (String.trim line))) lines) (List.filter_map written of_it) in
          missing ("lines of block " ^ first lines) gone)
    shown.blocks;
  let stands ~where form = List.exists (fun (e, program) -> where e && Shown.stands_in program form) entries in
  let gone ~where forms = List.filter (fun form -> not (stands ~where form)) forms in
  missing "a form with a length or a limit that stands in no program of guide.txt" (gone ~where:(fun _ -> true) (Shown.forms shown));
  let items (e : Shown.entry) = e.not_built in
  let all_items = List.concat_map (fun (e, _) -> items e) entries in
  let is_module form = List.exists (fun name -> form = "std." ^ name) not_there in
  List.iter (fun name -> run ("the module " ^ name) (Printf.sprintf "use std.%s\n" name) ~wanted:(Printf.sprintf "1:1: there is no module std.%s, or it is not built yet" name)) not_there;
  missing "on the left of the table, but guide.txt has no program that is refused for it" (List.filter (fun form -> not (List.mem form all_items || is_module form)) left);
  missing "not built, but not on the left of the table" (List.filter (fun item -> not (List.mem item left)) all_items);
  missing "not built, but its program has not got it" (List.concat_map (fun (e, program) -> List.filter (fun item -> not (Shown.stands_in program item)) (items e)) entries);
  missing "said to be not built, but the program is refused for something else"
    (List.concat_map (fun ((e : Shown.entry), program) -> List.filter (fun item -> not (Shown.is_about item ~program e.wanted)) (items e)) entries);
  missing "said to be not built, and accepted" (List.filter_map (fun ((e : Shown.entry), _) -> if items e <> [] && e.wanted = "good" then Some e.name else None) entries);
  missing "refused as not built, but the table does not say so"
    (List.filter_map (fun ((e : Shown.entry), _) -> if items e = [] && Shown.contains e.wanted "not built yet" && not (Shown.contains e.wanted "there is no module") then Some e.name else None) entries);
  missing "on the right of the table, but in no program `until then`" (gone ~where:(fun (e : Shown.entry) -> e.until_then && e.wanted = "good") right);
  let blocks = List.map (fun lines -> String.concat "\n" lines ^ "\n") shown.blocks in
  let one name =
    let path = Printf.sprintf "../programs/%s/program.tes" name in
    let got = if List.mem (Build.read_file path) blocks then "in the guide" else "not in the guide" in
    check (path ^ " and guide/WRITING.md") ~got ~wanted:"in the guide"
  in
  List.iter one [ "birds"; "scores" ];
  (* What tessera explain memory says about the slow loop there, and that the advice helps. *)
  let explained text =
    match Files.program ~read:Build.try_read "slow.tes" text with
    | Ok program, _ -> Explain.show ~texts:[ ("slow.tes", text) ] (Explain.memory program "counts")
    | Error found, _ -> String.concat "\n" (List.map snd found)
  in
  let is_there = Shown.contains text in
  match List.find_opt (String.starts_with ~prefix:"counts(xs: Array I64") blocks with
  | None -> check "the slow loop in guide/WRITING.md" ~got:"not there" ~wanted:"there"
  | Some slow ->
      let said = explained slow in
      check "guide/WRITING.md shows what explain memory says" ~got:(if is_there ("```text\n" ^ said ^ "```\n") then "it does" else said) ~wanted:"it does";
      let better = "if seen[x] = 9 then seen else update(seen, x, k ↦ k + 1)" in
      let quick = List.hd (Str.split (Str.regexp_string "    more ←") slow) ^ "    " ^ better ^ ")\n" in
      let none = "copies: none" in
      let helps = is_there ("`" ^ better ^ "`") && is_there ("`" ^ none ^ "`") && List.mem ("  " ^ none) (String.split_on_char '\n' (explained quick)) in
      check "the advice about explain memory in guide/WRITING.md helps" ~got:(if helps then "yes" else explained quick) ~wanted:"yes"

(* 400 MB in large pieces, which nobody touches. *)
let ramp () =
  apart (fun check ->
      let collections limit =
        let count () = (Gc.quick_stat ()).major_collections in
        let before = count () in
        Ramp.up ~limit (fun () ->
            (* One collection is enough of an answer: each goes through the whole library. *)
            let rec go rounds =
              if rounds > 0 && count () = before then (
                ignore (Sys.opaque_identity (Bytes.create 40_000_000));
                Gc.minor ();
                go (rounds - 1))
            in
            go 10;
            count () - before)
      in
      Gc.set { (Gc.get ()) with space_overhead = 20 };
      check "a small heap is not collected" ~got:(string_of_int (collections max_int)) ~wanted:"0";
      check "a large heap is collected" ~got:(string_of_bool (collections 1 > 0)) ~wanted:"true")

(* ---- the tables of the compiler ---- *)

(* Only two keys with the same hash are compared, and there hardly are such in a program: so this asks directly. *)
let tables () =
  let lengths = [ 0; 1; 7; 8; 9; 15; 16; 17; 40 ] in
  let changed text i = String.mapi (fun k c -> if k = i then Char.chr (Char.code c lxor 1) else c) text in
  let around n = let text = String.make n 'a' in text :: String.make n '\000' :: List.filter_map (fun i -> if i >= 0 && i < n then Some (changed text i) else None) [ 0; n / 2; n - 1 ] in
  let texts = List.concat_map around lengths in
  let wrong keys = List.concat_map (fun a -> List.filter_map (fun b -> if Hashtbl.equal a b = (compare a b = 0) then None else Some (a, b)) keys) keys in
  (* Texts of their own, not the same ones: those are equal before anybody asks. *)
  let again = List.map (fun text -> Bytes.to_string (Bytes.of_string text)) texts in
  check "two texts as keys" ~got:(String.concat ", " (List.map (fun (a, b) -> Printf.sprintf "%S and %S" a b) (wrong (texts @ again)))) ~wanted:"";
  let mixed = [ `Text "a"; `Pair ("a", 1); `Pair (String.make 1 'a', 1); `Pair ("a", 2); `Pair ("b", 1); `None; `Real 1.0; `Real 2.0; `Many [ 1; 2 ]; `Many [ 1; 3 ]; `Many [] ] in
  check "other keys" ~got:(string_of_int (List.length (wrong mixed))) ~wanted:"0";
  check "a text and what is none" ~got:(string_of_bool (Hashtbl.equal (Obj.repr "a") (Obj.repr 1) || Hashtbl.equal (Obj.repr "a") (Obj.repr ("a", 1)))) ~wanted:"false";
  (* Tables of variables against those of the standard library: the same steps, by chance, with few keys, so that many meet. *)
  let steps seed =
    let random = Random.State.make [| seed |] in
    let ours = Numbered.create 16 and theirs = Stdlib.Hashtbl.create 16 in
    let keys = Array.init 60 (fun i -> match i mod 4 with 0 -> i | 1 -> 1024 * i | 2 -> -i | _ -> max_int - i) in
    let step n =
      let key = keys.(Random.State.int random 60) in
      (match Random.State.int random 5 with
      | 0 | 1 -> Numbered.add ours key n; Stdlib.Hashtbl.add theirs key n
      | 2 -> Numbered.replace ours key n; Stdlib.Hashtbl.replace theirs key n
      | 3 -> Numbered.remove ours key; Stdlib.Hashtbl.remove theirs key
      | _ -> if n mod 97 = 0 then (Numbered.reset ours; Stdlib.Hashtbl.reset theirs));
      let all = ref [] in
      Numbered.iter (fun key n -> all := (key, n) :: !all) ours;
      Numbered.find_all ours key = Stdlib.Hashtbl.find_all theirs key
      && Numbered.find_opt ours key = Stdlib.Hashtbl.find_opt theirs key
      && Numbered.mem ours key = Stdlib.Hashtbl.mem theirs key
      && Numbered.length ours = Stdlib.Hashtbl.length theirs
      && List.sort compare !all = List.sort compare (List.of_seq (Stdlib.Hashtbl.to_seq theirs))
    in
    List.for_all step (List.init 300 Fun.id)
  in
  check "tables of variables" ~got:(string_of_bool (List.for_all steps [ 1; 2; 3 ])) ~wanted:"true"

(* ---- when a program does not have to run again ---- *)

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
    ~wanted:"child common derived disk drawn eval hashtbl json letter_tables letters outside place process ranges rules spelling typed types";
  check "the files that make the machine code" ~got:(String.concat " " (List.filter (( <> ) "not_in_tessera") (Results.maker_files (Build.read_file "modules.txt"))))
    ~wanted:"below cases clif common core cover derived drawn flat hashtbl impossible joined json lower machine_text memory numbered out place ranges rules scope spelling syntax typed types";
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
  check "the files behind the lowered program" ~got:(String.concat " " (Results.counted_files (Build.read_file "modules.txt"))) ~wanted:"cases clif core flat hashtbl machine_text memory numbered out place";
  let counted ?(setup = "s") changed = Results.counted_setup ~setup ~read:(fun name -> if name = changed then "changed" else name) (Build.read_file "modules.txt") in
  check "another file behind the lowered program" ~got:(string_of_int (List.length (List.sort_uniq compare (counted ~setup:"r" "" :: List.map counted [ ""; "clif"; "memory"; "flat"; "types"; "hashtbl_stubs.c" ])))) ~wanted:"6";
  let lowered ?(setup = "s") ?(inputs = [ "i" ]) ?(last = 1) name = Results.key_of_lowered ~setup ~lowered:{ code = [ { name; params = []; results = []; body = Core.Int 0L } ]; last } ~inputs in
  check "another key for another lowered program" ~got:(string_of_int (List.length (List.sort_uniq compare [ lowered "f"; lowered "g"; lowered "f"; lowered ~last:2 "f"; lowered ~setup:"r" "f"; lowered ~inputs:[ "j" ] "f" ]))) ~wanted:"5";
  let program text = match mistakes "p.tes" text with Ok program -> program | Error why -> failwith why in
  let functions = snd (Lazy.force !Check.library_now) in
  let library = Results.library_for_keys functions in
  let key ?(setup = "s") ?(library = library) ?(inputs = [ "i" ]) text = Results.key_of_program ~setup ~program:(Results.program_digest ~library (program text)) ~inputs in
  let base = "type A ← B | C\nlimit ← 1\nlist ← map([1], n ↦ n)\nf(n: I64) → I64 ← n\ntest f\n  \"a\": 1 ⇒ 1\n" in
  let changed (old, new_) = key (Str.replace_first (Str.regexp_string old) new_ base) in
  let other = Hashtbl.copy functions in
  Hashtbl.remove other "Array.map";
  (* Only the digest: a function that is not in the table counts as one of the program, which would change the key as well. *)
  let other = (functions, snd (Results.library_for_keys other)) in
  (* The bodies of the library, which stand in a text of their own. *)
  let stored = !Typed.stored in
  Typed.stored := stored ^ " ";
  let bodies = Results.library_for_keys functions in
  Typed.stored := stored;
  let keys =
    [ key base; key ~library:bodies base; key ~setup:"r" base; key ~inputs:[] base; key ~inputs:[ "i"; "" ] base; key ~library:other base ]
    @ List.map changed [ ("| C", "| D"); ("limit ← 1", "limit ← 2"); ("← n\n", "← n + 0\n"); ("1 ⇒ 1", "1 ⇒ 2"); ("\"a\"", "\"b\""); ("limit", "\nlimit") ]
  in
  check "another key for whatever the evaluator could say otherwise" ~got:(string_of_int (List.length (List.sort_uniq compare keys))) ~wanted:"12";
  check "the same key for the same program" ~got:(key base) ~wanted:(List.hd keys);
  let native = [ key_of_native "p" ~made:"main" [ "i" ]; key_of_native "p" ~made:"not joined" [ "i" ]; key_of_native "p" ~made:"main" [ "j" ]; key_of_native "q" ~made:"main" [ "i" ] ] in
  check "another key for a program that is made in another way" ~got:(string_of_int (List.length (List.sort_uniq compare native))) ~wanted:"4";
  let outcomes = [ { Eval.out = "a\n1 2 3\n"; err = ""; code = 0 }; { out = ""; err = "é"; code = 101 } ] in
  let text = Results.to_text outcomes in
  let read text = match Results.of_text text with Some found when found = outcomes -> "the same" | Some _ -> "wrong" | None -> "damaged" in
  check "outcomes as text" ~got:(read text) ~wanted:"the same";
  let damaged = List.init (String.length text) (fun i -> [ String.sub text 0 i; String.mapi (fun k c -> if k = i then '~' else c) text ]) in
  check "damaged outcomes" ~got:(String.concat " " (List.sort_uniq compare (List.map read (List.concat damaged)))) ~wanted:"damaged";
  let real = !Results.folder in
  Results.folder := Filename.temp_dir "tessera-results" "";
  let setup = "setup" and one = "one" and two = "two" and other = [ { Eval.out = "b"; err = ""; code = 0 } ] in
  let found key = if Results.find ~setup key = None then "no" else "yes" in
  Results.passed one outcomes;
  check "what passed is used again" ~got:(found one) ~wanted:(if everything then "no" else "yes");
  Results.passed two outcomes;
  Results.failed ~setup (Some (one, other));
  check "the program that failed is kept only under its text" ~got:(String.concat " " (Results.keys_to_keep one [ "a"; "b" ] @ Results.keys_to_keep two [ "a"; "b" ])) ~wanted:"one two a b";
  check "after a failure nothing is" ~got:(found one ^ found two) ~wanted:"nono";
  Results.passed two outcomes;
  check "nor what started before the failure" ~got:(found two) ~wanted:"no";
  Results.write two ~time:(Unix.gettimeofday () +. 0.5) (Results.to_text outcomes);
  Results.write one ~time:(Unix.gettimeofday () +. 0.5) (Results.to_text outcomes);
  check "what started later is, but not the program that failed" ~got:(found two ^ found one) ~wanted:(if everything then "nono" else "yesno");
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

(* ---- the command itself ---- *)

let command () =
  let birds = "../programs/birds/program.tes" in
  let input, table = List.hd birds_cases in
  let file name = Filename.concat folder name in
  let tessera check ?input ?check:memory words ~wanted =
    check ("tessera " ^ String.concat " " words) ~got:(show (Build.execute ?input ?check:memory "../bin/main.exe" words)) ~wanted
  in
  (* All parts at the same time. One cache for them, in which the digests of the Rust parts stand already. *)
  let part work = apart (fun check -> work (check : Keys.check) (tessera check)) in
  (* Each command asks for the digests of these. After an edit, and in a new workspace, they are so new that the commands would not keep them: 3 G
     instructions for each kind. But dune is done with them. Outside of the new cache, so that the next run of the tests need not read them again. *)
  let of_rust name = Filename.concat (Lazy.force Build.backend) name in
  List.iter (fun path -> ignore (Build.file_digest ~settled:true path)) ("../bin/main.exe" :: List.map of_rust ("tessera-object" :: Build.for_the_linker));
  Keys.with_cache ~digests:true @@ fun _ ->
  ignore (Build.setup ());
  apart (fun check ->
      Types.count := 0;
      Scope.local_count := 0;
      Check.use_snapshot snapshot;
      ignore (Lazy.force !Check.library_now);
      let counts = (!Types.count, !Scope.local_count) in
      ignore (Check.snapshot ());
      check "and goes on counting where the library ends" ~got:(string_of_bool (counts = !Check.library_counts && fst counts > 0 && snd counts > 0)) ~wanted:"true";
      (* As Array.take(xs, -1) in the prelude: nobody else asks this of the library itself. *)
      check "no call inside of the library surely breaks a promise" ~got:(String.concat "; " (List.map snd (Checked.broken_in_library ()))) ~wanted:"";
      check "the compiler starts with the library as the checker leaves it" ~got:(Digest.to_hex (Digest.string snapshot)) ~wanted:(Digest.to_hex (Digest.string (Check.snapshot ()))));
  part (fun _ tessera ->
      let wrong = file "wrong.tes" in
      Build.write_file wrong "f(n: I64) → String ← n\n";
      tessera [ "check"; birds ] ~wanted:"(code 0)";
      tessera [ "check"; wrong ]
        ~wanted:(Printf.sprintf "%s:1:22: expected String, got I64\n  f(n: I64) → String ← n\n  %s^\n(code 1)" wrong (String.make 21 ' ')));
  part (fun _ tessera -> tessera ~input [ "run"; birds ] ~wanted:table);
  part (fun check _ -> Keys.run_ends check);
  part (fun check tessera ->
      Looks.command (fun words ~wanted -> tessera words ~wanted) check (Filename.temp_dir ~temp_dir:folder "look" "");
      Looks.example check);
  part (fun _ tessera -> tessera [ "test"; "failing.tes" ] ~wanted:(failing ~small:true));
  part (fun _ tessera ->
      let missing = file "missing" in
      tessera [ "check"; stock ] ~wanted:"(code 0)";
      tessera [ "run"; stock; "--"; missing ] ~wanted:(Printf.sprintf "reading %s: NotFound\n(code 1)" missing));
  part (fun _ tessera -> tessera [ "test"; stock ] ~wanted:(all_good stock ~others:stock_others));
  part (fun check tessera ->
      let target = file "stock" in
      tessera [ "build"; stock; "-o"; target ] ~wanted:"(code 0)";
      check "the program that tessera build made of several files" ~got:(show (Build.execute target [])) ~wanted:"usage: stock FILE\n(code 2)");
  part (fun _ tessera -> Packages.command (fun words ~wanted -> tessera words ~wanted) (file "alone"));
  part (fun check tessera ->
      (* A mistake in another file, with its line. *)
      let folder = Packages.into (file "package") in
      let one = Filename.concat folder "one.tes" and other = Filename.concat folder "other.tes" in
      Build.write_file one "use self.other\n";
      Build.write_file other "a ← 1\nb: String ← a\n";
      tessera [ "check"; one ] ~wanted:(Printf.sprintf "%s:2:13: expected String, got I64\n  b: String ← a\n              ^\n(code 1)" other);
      Sys.remove other;
      tessera [ "check"; one ]
        ~wanted:(Printf.sprintf "%s:1:1: cannot read the file of self.other: %s: No such file or directory\n  use self.other\n  ^\n(code 1)" one other);
      check "tessera without words" ~got:(string_of_int (Build.execute "../bin/main.exe" []).code) ~wanted:"2");
  List.iter
    (fun work -> part (fun check tessera -> Keys.with_cache ~digests:true (fun cache -> work (fun ?check words ~wanted -> tessera ?check words ~wanted) check cache)))
    [ Keys.command; Keys.command_stops; Take_notice.command_test; Take_notice.command_places; Compared.command; Promised.command; Hinting.command ];
  let before = !failures in
  collect ();
  if !failures > before then Results.failed ~setup None

(* Too much for the evaluator. If an append copied the list each time, the limit of time would end it. *)
let large () =
  let text =
    "grouped(n: I64, d: Dict String (Array String)) → Dict String (Array String) ←\n\
    \   if n = 0 then d else grouped(n - 1, insert(d, \"a\", [..getOr(get(d, \"a\"), []), \"x\"]))\n\
     main(input: String) → String ← f\"{length(getOr(grouped(100000, Dict.from([]))[\"a\"], []))}\"\n"
  in
  match mistakes "large.tes" text with
  | Error found -> check "an append to a list that a Dict still holds" ~got:found ~wanted:"a good program"
  | Ok program ->
      native "large.tes" program main [ "" ] (fun o ->
          check "an append to a list that a Dict still holds does not copy it" ~got:(all show o) ~wanted:"100000(code 0)")

(* A state that is handed along keeps no second holder of its arrays, so a step does not copy them (bn-2ya). The runtime counts the copies: exact on
   any machine, unlike instructions, which are an estimate for a program as short as this if several are counted at the same time. *)
let library_answers () =
  match mistakes "p.tes" "main(input: String) → String ← input\n" with
  | Error found -> check "library_answers" ~got:found ~wanted:"a good program"
  | Ok program -> check "each public function of the library for arrays, Dicts and Sets says what it writes again" ~got:(String.concat "\n" (Library_answers.missing program)) ~wanted:""

let holders () =
  let path = "holders.tes" in
  let text = Build.read_file path in
  match mistakes path text with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      let form line = match String.split_on_char '"' line with [ "    "; form; _ ] -> Some form | _ -> None in
      let forms = List.filter_map form (String.split_on_char '\n' text) in
      let wanted form = if String.ends_with ~suffix:"Copies" form then "copies" else "in place" in
      let few form = form ^ " 20" in
      let answers = List.map (fun form -> Eval.run_main program (few form)) forms in
      let work text base =
        Build.link_text text base;
        let count form =
          let o = Build.execute ~input:(form ^ " 200") "/usr/bin/env" [ "TESSERA_CHECK=copies"; base ] in
          match String.split_on_char ' ' o.err with
          | [ n; "arrays"; "copied\n" ] when o.code = 0 -> if int_of_string n < 20 then "in place" else if int_of_string n >= 200 then "copies" else n ^ " copies"
          | _ -> show o
        in
        List.concat_map
          (fun form ->
            let input = few form in
            [ Build.execute ~input base []; Build.execute ~check:true ~input base []; { Eval.out = count form; err = ""; code = 0 } ])
          forms
      in
      native_job path program ~made:"main" Lower.run_lowered ~inputs:(Lazy.force this_file :: List.map few forms) work
        (fun outcomes ->
          let all_wanted = List.concat (List.map2 (fun form answer -> [ show answer; show answer; wanted form ^ "(code 0)" ]) forms answers) in
          let names = List.concat_map (fun form -> [ form; form ^ ", checked"; form ^ ", counted" ]) forms in
          if List.length outcomes <> List.length names then check path ~got:(all show outcomes) ~wanted:"an answer for each form"
          else List.iteri (fun i o -> check (path ^ " " ^ List.nth names i) ~got:(show o) ~wanted:(List.nth all_wanted i)) outcomes)

(* The object writer looks at a function once, for what it gets. Without that, a mistake in clif.ml would become machine code. *)
let refused_text () =
  let head = "function local f#0\ncode\nfunction u0:0(i64) -> i64 tail {\nblock0(v0: i64):\n" in
  let said lines =
    match Build.link_text (head ^ lines) (Filename.concat folder "refused") with
    | () -> "it made a program"
    | exception Build.Failed why -> if Str.string_match (Str.regexp "the object writer failed:[^\000]*Verifier") why 0 then "refused" else why
  in
  check "a text with a wrong type is no machine code" ~got:(said "    v1 = bitcast.f64 v0\n    return v1\n}\n") ~wanted:"refused";
  (* clif.ml writes no imul, so reader.rs does not know it. Then Cranelift reads the function. *)
  let only_theirs = "    v2 = imul v0, v0\n    v1 = bitcast.f64 v2\n    return v1\n}\n" in
  let unknown = said only_theirs in
  check "the tests hear of what only Cranelift can read" ~got:(string_of_bool (Str.string_match (Str.regexp "the object writer failed:[^\000]*reader.rs does not know") unknown 0)) ~wanted:"true";
  Unix.putenv "TESSERA_OWN_READER" "0";
  check "nor one that only Cranelift can read" ~got:(said only_theirs) ~wanted:"refused";
  Unix.putenv "TESSERA_OWN_READER" "1";
  (* If this fails for a new instruction, everything still works, but slower: tell reader.rs of it. *)
  let program =
    "type Shape ← Dot | Circle(F64) | Box(F64, F64)\narea(s: Shape) → F64 ← match s\n  Dot → 0.0\n  Circle(r) → r × r × 3.0\n  Box(wide, high) → wide × high - 0.5\n\
     main(input: String) → String ←\n  n ← length(input)\n  shapes ← [Shape.Dot, Shape.Circle(F64.from(n)), Shape.Box(2.0, -sqrt(4.0) ÷ 3.0)]\n\
    \  f\"{sum(map(shapes, area))} {n × 3 - 7} {quotient(n, 3)} {floor(2.5)} {sort([n, 2])}\"\n"
  in
  match mistakes "forms.tes" program with
  | Error found -> check "a program with many forms" ~got:found ~wanted:"a good program"
  | Ok program ->
      let file = Filename.concat folder "forms.clif" in
      Build.write_file file (Clif.program (Lower.run program));
      let o = Build.execute (Filename.concat (Lazy.force Build.backend) "tessera-object") [ "--compare"; file ] in
      check "both readers of machine code find the same" ~got:(Str.global_replace (Str.regexp "^[0-9]+ functions") "N functions" (show o)) ~wanted:"N functions, 0 of them only for Cranelift's own reader\n(code 0)"

(* A function without an end whose frame has this size and which writes only to the lowest word of it. The stack has 4 MB in the checking mode and one page below
   it is guarded, so a frame that does not touch each page on its way down writes into other memory. The second call with 3 MB does so wherever the stack begins.
   Up to four pages are touched one by one, more of them in a loop. *)
let large_frames () =
  List.iter
    (fun size ->
      let base = Filename.concat folder (Printf.sprintf "frame%d" size) in
      Build.link_text
        (Printf.sprintf
           "function export tessera_entry\nfunction local deep#1\ncode\nfunction u0:0() -> i64 system_v {\n    sig0 = (i64) -> i64 tail\n    fn0 = colocated u0:1 sig0\n\
            block0:\n    v0 = iconst.i64 7\n    v1 = call fn0(v0)\n    return v1\n}\n\n\
            function u0:1(i64) -> i64 tail {\n    ss0 = explicit_slot %d, align = 8\n    sig0 = (i64) -> i64 tail\n    fn0 = colocated u0:1 sig0\n\
            block0(v0: i64):\n    v1 = stack_addr.i64 ss0\n    store notrap aligned v0, v1\n    v2 = call fn0(v0)\n    v3 = iadd v2, v0\n    return v3\n}\n"
           size)
        base;
      check (Printf.sprintf "too deep with a frame of %d bytes" size) ~got:(show (Build.execute ~check:true base [])) ~wanted:"stopped: calls are nested too deeply\n(code 101)")
    [ 16000; 30000; 3000000 ]

let costs () =
  let read text = match Cost.read_costs text with Ok all -> string_of_int (List.length all) | Error line -> line in
  check "costs.txt after a merge" ~got:(read "  12  a, b\n   3  c\n" ^ " " ^ read "  12  a, b\n=======\n   3  c\n") ~wanted:"2 =======";
  let judge parts = Option.value ~default:"fine" (Cost.above ~written:[ ("a", 1000.0); ("b", 200.0) ] parts) in
  let got =
    String.concat "\n"
      (List.map judge
         [
           [ ("a", 1290.0); ("b", 490.0) ];
           [ ("a", 1310.0); ("b", 600.0) ];
           [ ("b", 0.0); ("new", 310.0) ];
           (* That b had less to do is no room for the others. *)
           [ ("a", 1290.0); ("b", 0.0); ("c", 280.0); ("d", 280.0); ("e", 100.0) ];
         ])
  in
  check "which part costs more than costs.txt says" ~got
    ~wanted:"fine\nb: 600 M instructions, not 200\nnew: 310 M instructions, not 0\nall together: 950 M instructions more, most of them in a"

(* A table of 1024 places. By chance 1000 names would stand in 640 of them. *)
let names_apart () =
  let places name = List.length (List.sort_uniq compare (List.init 1000 (fun i -> Eval.hash_of_name (name i) land 1023))) in
  let forms = [ Printf.sprintf "step%04d"; Printf.sprintf "of_the_same_%04d"; Printf.sprintf "f%04d_of_the_same"; Printf.sprintf "f%d" ] in
  check "names that are alike have places of their own" ~got:(String.concat " " (List.map (fun form -> string_of_bool (places form > 400)) forms)) ~wanted:"true true true true"

let busy () =
  let busy after = if Build.is_busy ~before:(Some (100.0, 900.0)) ~after ~ours:10.0 then "busy" else "quiet" in
  check "when a machine is busy" ~wanted:"quiet quiet busy quiet"
    ~got:(String.concat " " (List.map busy [ Some (110.0, 990.0); Some (140.0, 960.0); Some (150.0, 950.0); None ]));
  check "the time of the cores is known" ~got:(string_of_bool (Build.cores () <> None)) ~wanted:"true"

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
  Cost.part "starting the parts";
  side "command" command;
  let good = files "good" ".tes" in
  let shares = spread 4 good in
  check "each good file is in one part" ~got:(String.concat " " (List.sort compare (List.concat shares))) ~wanted:(String.concat " " (List.sort compare good));
  List.iter (fun paths -> side "good files" (fun () -> List.iter good_file paths)) shares;
  side "refused" refused;
  side "hints" hinted;
  side "advice" advised;
  side "programs with words" programs_with_words;
  side "files, folders and variables" outside_files;
  side "more programs with words" more_programs_with_words;
  side "other programs" other_programs;
  side "compiler in Tessera, with words" compiler_with_words;
  side "checker in Tessera" checker_with_words;
  side "stops" (fun () -> stops (); proven_lengths (); calls_in_two_places (); handed_on (); one_field_for_each_arm (); without_end (); growing ());
  side "other files with tests" (fun () ->
      good_file ~helpers:true "library.tes";
      good_file ~slow:true "long.tes";
      good_file "../programs/birds/program.tes";
      test_file "failing.tes" ~wanted:(failing ~small:false);
      test_file "failing_rules.tes" ~wanted:failing_rules;
      good_file "files/numbers/src/main.tes" ~others:[ "left.tes"; "right.tes"; "numbers.tes" ];
      good_file "files/own/src/own.tes";
      good_file "files/inFull/src/main.tes";
      good_file "files/alone/src/main.tes";
      good_file "files/alone/src/lib.tes";
      good_file "files/json/src/json.tes";
      good_file "files/below/src/below.tes" ~others:[ "below_between.tes"; "below_money.tes" ];
      test_file "files/failing/src/failing.tes" ~wanted:failing_files;
      small_ones ();
      good_file stock ~others:stock_others;
      good_file tickets;
      (* Costs half a G, and what it does shows in its cases with words, which run after each edit. *)
      if everything then good_file sales;
      if everything then good_file tstat ~others:tstat_others;
      if everything then good_file linkcheck ~others:[ "markdown.tes"; "paths.tes" ];
      good_file "../programs/money/src/amounts.tes");
  side "programs with input" (fun () ->
      run_file "files/numbers/src/stops.tes" stops_cases;
      run_file "files/promises.tes" promises_cases;
      run_file "../programs/birds/program.tes" birds_cases);
  side "compared" (fun () ->
      List.iter (fun entry -> apart (fun check -> Compared.changes check entry)) (Compared.entries (Build.read_file "differences.txt"));
      apart Compared.others);
  side "promises" (fun () ->
      List.iter (fun entry -> apart (fun check -> Promised.changes check entry)) (Compared.entries (Build.read_file "tried.txt"));
      apart Promised.others);
  side "one's own names" own_names;
  side "packages" (fun () ->
      List.iter (fun (name, text, wanted) -> check ("tessera.toml: " ^ name) ~got:(Packages.read text) ~wanted) (read_list "packages.txt");
      apart (fun check -> Packages.edges check (Filename.concat folder "edges")));
  side "small ones" (fun () ->
      results ();
      tables ();
      ramp ();
      List.iter (fun entry -> apart (fun check -> Keys.changes check [ entry ])) (read_list "unchanged.txt");
      Keys.unknown check;
      apart (fun check -> Take_notice.changes check (Build.read_file "places.txt"));
      apart Take_notice.others;
      apart Keys.kept;
      apart Keys.hints;
      apart Keys.ended_together;
      apart Keys.left_behind;
      apart Keys.left_open;
      busy ();
      costs ();
      refused_text ();
      large_frames ();
      names_apart ();
      library_answers ();
      good_file ~slow:true "files/last_place.tes";
      large ();
      holders ();
      guide ());
  Cost.part "end";
  collect_sides ();
  remove folder;
  Results.forget_old ();
  print_string (Buffer.contents complaints);
  Cost.show ();
  Printf.printf "suite: %d checks passed, %d failed; %d of %d programs unchanged, not run again\n" !passed !failures !unchanged !programs;
  let by = lazy (Digest.to_hex (Digest.file Sys.executable_name)) in
  let most, why = Results.limit ~setup ~by ~programs:!programs ~unchanged:!unchanged in
  let cheap = Cost.within_limit ~why "suite" most in
  let as_written = Cost.as_written () in
  (* What the evaluator said is kept, and would cost nothing the next time: then the same tests would pass. *)
  if not as_written then Results.failed ~setup:evaluator None;
  if not (cheap && as_written) || !failures > 0 then exit 1

(* Nothing old is collected, here and in the processes that fork: each is over before that would pay. *)
let () = ignore (Gc.ramp_up suite)
