(* What the parts of the suite share (parts/*.ml): programs that run natively and in the evaluator, several at the same time, and what is kept of that. *)

open Tessera

(* As in bin/main.ml, but nearly without collecting what is old: each part of the suite is a short process with a limit for its memory. All of them
   inherit it. *)
(* Four times as large as the compiler has it: then less is copied, 0.8 G instructions and 5 % of the cycles of the suite. OCaml takes the addresses for as many of these as there may
   be domains, 128 if nobody says less, and that is more than `ulimit -v` allows here. So test/dune says d=4; the suite starts processes, not domains. *)
let () = Gc.set { (Gc.get ()) with minor_heap_size = 4 * 1024 * 1024; space_overhead = 10_000 }

(* As the compiler starts, so that all tests see the library as users do. *)
(* What stands between the quotes of a text that `%S` has written. Scanf would take 200 instructions for each of its million letters, and a Buffer still 30. *)
let unquoted text =
  let found = Bytes.create (String.length text) in
  let rec go i into =
    match String.unsafe_get text i with
    | '"' -> Bytes.sub_string found 0 into
    | '\\' -> (
        match text.[i + 1] with
        | '0' .. '9' ->
            let digit k = Char.code text.[i + k] - 48 in
            Bytes.set found into (Char.chr ((digit 1 * 100) + (digit 2 * 10) + digit 3));
            go (i + 4) (into + 1)
        | c ->
            Bytes.set found into (match c with 'n' -> '\n' | 't' -> '\t' | 'r' -> '\r' | 'b' -> '\b' | c -> c);
            go (i + 2) (into + 1))
    | c -> Bytes.unsafe_set found into c; go (i + 1) (into + 1)
  in
  go (String.index text '"' + 1) 0

let snapshot = unquoted (Build.read_file "../bin/library_snapshot.ml")

let () = Check.use_snapshot snapshot

(* ./check all. What only that does is said where it is left out. *)
let everything = Sys.getenv_opt "TESSERA_TEST_ALL" <> None

(* ./check all has no room for a look at each plan. Each landing asks for all of them beside it, each made in four ways: `ours` in once.py. *)
let () = if everything then Plan_check.on := false

(* The repositories of the tests live for a second: no maintenance behind each commit, which is a second process, and no examples of hooks in them. *)
let () =
  List.iter
    (fun (name, value) -> Unix.putenv name value)
    [ ("GIT_CONFIG_COUNT", "1"); ("GIT_CONFIG_KEY_0", "maintenance.auto"); ("GIT_CONFIG_VALUE_0", "false"); ("GIT_TEMPLATE_DIR", "") ]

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
let folder = Own_folder.make "suite"
let () = Own_folder.holds_all_temporary folder

let remove = Own_folder.remove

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
type answer = { outcomes : Eval.outcome list; keys : string list (* of a program that ran; that of a native one by its text comes first *); ran : bool; before : Results.cost (* if it did not run: what it cost when it did, without what this run did once more *) }

(* For test/costs/: what a native program costs from here on it costs only if its machine code has changed. *)
let before_running = ref None

let running = ref (fun () -> ())

(* How many functions get new machine code in `work`. The suite counts them all together (test/suite.ml), so they are told to it too. *)
let functions_made = ref 0

let counting_made base work =
  let shared = Option.value ~default:"" (Sys.getenv_opt Cost.made_file) and own = base ^ ".made" in
  Unix.putenv Cost.made_file own;
  let result = Fun.protect work ~finally:(fun () -> Unix.putenv Cost.made_file shared) in
  if Sys.file_exists own then (
    let text = Build.read_file own in
    functions_made := Cost.made_anew ~folder:(Build.cache_folder "code") text;
    if shared <> "" then Out_channel.with_open_gen [ Open_append; Open_creat; Open_binary ] 0o600 shared (fun out -> output_string out text));
  result

type job = { pid : int; owner : string (* the part that started it *); part : string; name : string option (* of a native program *); file : string; compare : Eval.outcome list -> unit }

(* What is young when a process forks, both would move out of the way: here it is done once for all processes that follow. That was 3 % of the suite. *)
let empty_the_small_heap = Gc.minor

let jobs = ref []

let count = ref 0

let programs = ref 0

let unchanged = ref 0

let failure why = { outcomes = [ { Eval.out = ""; err = why; code = -1 } ]; keys = []; ran = true; before = Results.no_cost }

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
      Out_channel.with_open_bin file (fun out -> Marshal.to_channel out ((answer, cost (), !before_running, !functions_made) : answer * float option * float option * int) []);
      Unix._exit 0
  | pid -> jobs := { pid; owner = !this_part; part = !Cost.now ^ part ^ (if Sys.getenv_opt "TESSERA_TEST_PARTS" = Some "files" then " " ^ about else ""); name; file; compare } :: !jobs

(* `about`: what TESSERA_TEST_PARTS=files calls it. *)
let evaluated ?about work = job ?about (fun _ -> { outcomes = work (); keys = []; ran = true; before = Results.no_cost })

(* Read once, before the processes start. *)
let () = ignore (Lazy.force Other_words.by_word); ignore (Lazy.force Library.by_plain_name)
let setup = Results.setup ()

let evaluator = Results.evaluator ()

let maker = Results.maker ~setup

let counted = Results.counted ~setup

let library = lazy (let world, functions = Lazy.force !Check.library_now in Results.library_for_keys ~types:world.table functions)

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
let find_by_program ~setup key = if Sys.getenv_opt "TESSERA_COSTS" = None then Results.find_with_cost ~setup key else None

(* What the evaluator says to a program, or said before. `inputs`: all that `work` depends on beside the program. *)
let in_evaluator program ~inputs work =
  let digest = digest_of program in
  job ~part:", evaluator" ~about:program.Typed.file (fun _ ->
      let key = Results.key_of_program ~setup:evaluator ~program:digest ~inputs in
      match find_by_program ~setup:evaluator key with
      | Some (outcomes, before) -> { outcomes; keys = []; ran = false; before }
      | None -> { outcomes = work program; keys = [ key ]; ran = true; before = Results.no_cost })

(* `every`: only so many rounds of each property. *)
let tests_in_evaluator ?(every = 1) program =
  in_evaluator program ~inputs:[ "tests"; string_of_int every ] (fun program -> Eval.every := every; Fun.protect ~finally:(fun () -> Eval.every := 1) (fun () -> [ Eval.run_tests program ]))

let main_in_evaluator program inputs = in_evaluator program ~inputs:("main" :: inputs) (fun program -> List.map (Eval.run_main program) inputs)

(* The words that stand behind the name of the program. *)
let main_in_evaluator_with program words = in_evaluator program ~inputs:("words" :: List.concat_map (fun words -> "" :: words) words) (fun program -> List.map (fun arguments -> Eval.run_main ~arguments program "") words)

let key_of_native digest ~made inputs = Results.key_of_program ~setup:maker ~program:digest ~inputs:(made :: inputs)

(* What a native program said before, if nothing has changed that it is made from; or if only its text for Cranelift is the same. Else `work` runs it. `made`: how
   `functions` makes them from the program. `inputs`: all that `work` depends on beside the program. `unknown`: without copies for known functions (src/known.ml). Those hide
   what the machine code of a call through a value does, and of what such a function gives back. *)
let native_job ?(unknown = false) name program ~made functions ~inputs work compare =
  incr programs;
  let made, inputs = if unknown then (made ^ ", no function known", "no function known" :: inputs) else (made, inputs) in
  let digest = digest_of program in
  let work base =
    if unknown then Known.on := false;
    let by_program = key_of_native digest ~made inputs in
    match find_by_program ~setup by_program with
    | Some (outcomes, before) -> { outcomes; keys = []; ran = false; before }
    | None -> (
        let lowered = functions program in
        let by_lowered = Results.key_of_lowered ~setup:counted ~lowered ~inputs in
        match find_by_program ~setup by_lowered with
        | Some (outcomes, before) ->
            Option.iter (fun time -> Results.passed ~time ~cost:before by_program outcomes) (Results.time by_lowered);
            { outcomes; keys = []; ran = false; before = Results.but_made before }
        | None -> (
            let text = Machine_text.of_lowered lowered in
            let key = Results.key ~setup ~text ~inputs in
            match Results.find_with_cost ~setup key with
            | Some (outcomes, before) ->
                Option.iter (fun time -> List.iter (fun key -> Results.passed ~time ~cost:before key outcomes) [ by_program; by_lowered ]) (Results.time key);
                { outcomes; keys = []; ran = false; before = Results.but_made before }
            | None ->
                !running ();
                { outcomes = counting_made base (fun () -> work text base); keys = Results.keys_to_keep key [ by_program; by_lowered ]; ran = true; before = Results.no_cost }))
  in
  job ~name ~part:", native" work compare

let tests = ("tests", Lower.tests_lowered)

let main = ("main", Lower.run_lowered)

let native ?unknown name program (made, functions) inputs compare =
  native_job ?unknown name program ~made functions ~inputs
    (fun text base ->
      let run input =
        let usual = Build.execute ~input base [] and checked = Build.execute ~check:true ~input base [] in
        if usual = checked || usual.code >= 1000 then usual else { checked with err = "memory: " ^ checked.err }
      in
      Build.link_text text base;
      List.map run inputs)
    compare

let collect () =
  let marks = ref [] in
  List.iter
    (fun job ->
      let before = !failures in
      this_part := job.owner;
      (match Unix.waitpid [] job.pid with
      | _, Unix.WEXITED 0 ->
          let ({ outcomes; keys; ran; before = then_ }, cost, making, made) : answer * float option * float option * int = In_channel.with_open_bin job.file Marshal.from_channel in
          (match (cost, making) with
          | Some all, Some making -> Cost.add_to job.part making; Cost.add_to (job.part ^ Cost.run) (all -. making)
          | _ -> Option.iter (Cost.add_to job.part) cost);
          Cost.add_kept job.part then_.making;
          Cost.add_kept (job.part ^ Cost.run) then_.running;
          (* If only this process could not count, its answer would be free for a day: then it is not kept. *)
          let is_counted = cost <> None || Cost.all () = None in
          let cost = match cost with Some all -> Results.cost_of ~all ~making ~made | None -> Results.no_cost in
          job.compare outcomes;
          if job.name <> None && not ran then incr unchanged;
          if keys <> [] then (
            Option.iter (fun name -> ignore (Results.note_change name (List.hd keys) outcomes)) job.name;
            if !failures = before then (if is_counted then List.iter (fun key -> Results.passed ~cost key outcomes) keys)
            else if job.name <> None then marks := (List.hd keys, outcomes) :: !marks)
      | _ -> job.compare (failure "ended: too much memory or time").outcomes);
      if job.name <> None && !failures > before then Results.failed ~setup None)
    (List.rev !jobs);
  if !marks <> [] then Results.failed_together ~setup !marks;
  jobs := []

type side = { name : string; pid : int; file : string }

type found = { checks : int; wrong : int; said : string; native : int; same : int; costs : (string * float) list; tested : string list }

let sides = ref []

(* The files whose tests ran, in all processes. *)
let tested = ref []

(* All files of a folder: a new part of the language gets a file of its own there, so that agents do not meet in one. *)
let files folder ending =
  let others_too = ending <> ".ml" in
  let names, others = List.partition (String.ends_with ~suffix:ending) (List.sort compare (Array.to_list (Sys.readdir folder))) in
  (* dune leaves an empty folder behind when the last file in it goes away. *)
  let others = List.filter (fun name -> let path = Filename.concat folder name in not (Sys.is_directory path && Sys.readdir path = [||])) others in
  check (folder ^ " has files") ~got:(string_of_bool (names <> [])) ~wanted:"true";
  if others_too then check (folder ^ ", what nobody runs") ~got:(String.concat ", " others) ~wanted:"";
  List.map (Filename.concat folder) names

(* This file and that of the part that runs: they make the files, say who may read them, and judge the answers. *)
let own_file = ref ""
let this_file () = Digest.string (Build.read_file "harness.ml" ^ Build.read_file !own_file)

(* What is left to do when all programs of this process have ended. *)
let behind = ref []

(* A part: a file in parts/, or one of several pieces of it. Those with the same `side` share a process, which checks the library again at its end. *)
type part = { name : string; cost : string; file : string; side : string; work : unit -> unit }

let parts = ref []

(* `file`: write __FILE__. Without `side` it has a process of its own. The longest one decides how long an edit takes: if you add something slow, put it into a
   short one or into one of its own. `nth`: this file has several parts, for several processes. *)
let part ?side ?nth file work =
  let cost = Filename.remove_extension (Filename.basename file) in
  let name = match nth with Some n -> Printf.sprintf "%s %d" cost n | None -> cost in
  parts := { name; cost; file = Filename.concat "parts" (Filename.basename file); side = Option.value side ~default:name; work } :: !parts

let start_side (name, parts) =
  let file = Filename.concat folder (Printf.sprintf "side-%d" (List.length !sides)) in
  flush_all ();
  empty_the_small_heap ();
  match Child.fork () with
  | 0 ->
      List.iter (fun n -> n := 0) [ passed; failures; programs; unchanged ];
      Buffer.clear complaints;
      tested := [];
      let start = Unix.gettimeofday () in
      let one part =
        this_part := part.name;
        own_file := part.file;
        Cost.part part.cost;
        try part.work () with e -> check part.name ~got:(Printexc.to_string e) ~wanted:"no exception"
      in
      let work () =
        List.iter one parts;
        Cost.part "collect";
        collect ();
        List.iter (fun work -> work ()) !behind;
        Cost.part "library again";
        check (name ^ ": no program changes the checked library") ~got:(library_digest ()) ~wanted:(Lazy.force checked_library)
      in
      let costs = Cost.parts_of work in
      if Sys.getenv_opt "TESSERA_TEST_PARTS" <> None then Printf.bprintf complaints "%8.2f s  %s\n" (Unix.gettimeofday () -. start) name;
      Out_channel.with_open_bin file (fun out ->
          Marshal.to_channel out { checks = !passed; wrong = !failures; said = Buffer.contents complaints; native = !programs; same = !unchanged; costs; tested = !tested } []);
      Unix._exit 0
  | pid -> sides := { name; pid; file } :: !sides

(* Every file in parts/ is a part: nobody writes a list of them, and dune links all (parts/dune). TESSERA_PLANTED can be the name of one: then only that runs. *)
let start_parts () =
  let all = List.sort (fun a b -> compare (a.side, a.name) (b.side, b.name)) !parts in
  let there = List.sort_uniq compare (List.map (fun part -> part.file) !parts) in
  check "each file in parts/ has a part" ~got:(String.concat " " there) ~wanted:(String.concat " " (files "parts" ".ml"));
  check "no two parts have the same name" ~got:(string_of_int (List.length (List.sort_uniq compare (List.map (fun part -> part.name) all)))) ~wanted:(string_of_int (List.length all));
  Cost.names := List.map (fun part -> part.cost) !parts;
  check "a number in costs/ whose part is gone" ~got:(String.concat " " (Cost.left_behind (Array.to_list (Sys.readdir "costs")))) ~wanted:"";
  let mine = List.filter (fun part -> match planted with Some only -> only = "all" || only = part.name | None -> true) all in
  List.iter (fun side -> start_side (side, List.filter (fun part -> part.side = side) mine)) (List.sort_uniq compare (List.map (fun part -> part.side) mine))

(* How many parts a file has. *)
let count_of file = List.length (List.filter (fun part -> part.cost = Filename.remove_extension (Filename.basename file)) !parts)

let collect_sides () =
  List.iter
    (fun side ->
      match Unix.waitpid [] side.pid with
      | _, Unix.WEXITED 0 when Sys.file_exists side.file ->
          let found : found = In_channel.with_open_bin side.file Marshal.from_channel in
          tested := found.tested @ !tested;
          passed := !passed + found.checks;
          failures := !failures + found.wrong;
          programs := !programs + found.native;
          unchanged := !unchanged + found.same;
          Buffer.add_string complaints found.said;
          List.iter (fun (name, n) -> Cost.add_to name n) found.costs
      | _ -> check side.name ~got:"ended: too much memory or time" ~wanted:"an answer")
    (List.rev !sides);
  if planted = None || planted = Some "all" then
    let missing = List.filter (fun path -> not (List.mem path !tested)) (files "good" ".tes") in
    check "files in good/ that no part has tested" ~got:(String.concat " " missing) ~wanted:""

(* `n` lists of about the same work, if the longest files have the most. *)
let spread n paths =
  let sized = List.map (fun path -> (String.length (Build.read_file path), path)) paths in
  let sorted = List.map snd (List.sort (fun a b -> compare b a) sized) in
  List.init n (fun k -> List.filteri (fun i _ -> i mod n = k) sorted)

(* Checks in a process of their own. *)
let apart ?about work =
  evaluated ?about
    (fun () ->
      let found = ref [] in
      work (fun name ~got ~wanted -> found := (name, got, wanted) :: !found);
      [ { Eval.out = Marshal.to_string (List.rev !found) []; err = ""; code = 0 } ])
    (function
      | [ { Eval.out; code = 0; _ } ] -> List.iter (fun (name, got, wanted) -> check name ~got ~wanted) (Marshal.from_string out 0 : (string * string * string) list)
      | outcomes -> check "checks in a process of their own" ~got:(String.concat "" (List.map show outcomes)) ~wanted:"an answer")

let all show outcomes = String.concat "\n" (List.map show outcomes)

(* With `slow_native` a program becomes machine code only in ./check all, which ./finish runs before a landing, and where mistakes are planted. After an edit the evaluator runs
   it all the same. A new program costs a third of what it did, and 19 of 2,006 planted mistakes are not seen after an edit: all in what only native programs use. Properties get 25
   rounds there instead of 100. *)
let natively_now ~slow_native = everything || planted <> None || not slow_native

(* `slow`: not in the evaluator. *)
(* `checked`: what `mistakes` says of it, if somebody has asked already. *)
let test_file ?helpers ?checked ?(slow = false) ?(slow_native = false) ?(also_unknown = false) ?every path ~wanted =
  tested := path :: !tested;
  match match checked with Some known -> known | None -> mistakes ?helpers path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      if not slow then tests_in_evaluator ?every program (fun o -> check (path ^ ", evaluator") ~got:(all show o) ~wanted);
      if natively_now ~slow_native then (
        let compare what outcomes = check (path ^ what) ~got:(String.concat "\n" (List.map show outcomes)) ~wanted in
        native path program tests [ "" ] (compare ", native");
        if also_unknown then native ~unknown:true (path ^ ", no function known") program tests [ "" ] (compare ", native, no function known"))

(* How many tests a file has, counted without the parser, so that none gets lost unnoticed. *)
let tests_in text =
  let starts prefix line = String.starts_with ~prefix line in
  let count (n, rows) line =
    if starts "test \"" line || starts "property \"" line then (n + 1, false)
    else if starts "test " line then (n, true)
    else if rows && starts "  " line && not (starts "   " line || starts "  #" line || starts "  )" line || starts "  ]" line || starts "  ⟩" line) then (n + 1, rows)
    else (n, rows && (line = "" || starts " " line || starts "#" line))
  in
  fst (List.fold_left count (0, false) (String.split_on_char '\n' text))

(* `others`: files that it uses, whose tests run too. *)
let all_good ?(others = []) path =
  let count file = tests_in (Build.read_file (Filename.concat (Filename.dirname path) file)) in
  Printf.sprintf "%d tests run, 0 failed\n(code 0)" (List.fold_left (fun n file -> n + count file) 0 (Filename.basename path :: others))

(* The evaluator tries only every fourth round of a property, of all sizes: they were most of its work, 2 G. Natively it is each of the hundred, in ./check all always.
   So a mistake that only the evaluator has, and only in the other 75 rounds, is found by the random programs or not at all. *)
let good_file ?helpers ?checked ?slow ?slow_native ?also_unknown ?others path =
  check (path ^ " has tests") ~got:(string_of_bool (tests_in (Build.read_file path) > 0)) ~wanted:"true";
  test_file ?helpers ?checked ?slow ?slow_native ?also_unknown ~every:4 path ~wanted:(all_good ?others path)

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

(* `judge`: what is wrong with the answers of `others`, if they are more than a text to compare. *)
(* `uses_web`: its native program needs the part for std.http, which is not built here, so ./check web starts it. `slow_words`: the evaluator says this only in ./check all. `slow_native`: no native program after an edit, see `natively_now`. `reads`: files beside the tests that `others` reads, else an answer from before a change in them would count. `evaluator_only`: never one, since a judge of its own runs it by hand. *)
let words where path ?checked ?(slow_native = false) ?(evaluator_only = false) ?(uses_web = false) ?(slow_words = fun _ -> false) ?(words_files = []) ?(reads = []) words_cases ?(others = fun _ _ -> []) ?(judge = all show) wanted_others =
  let real = List.map (fun word -> if List.mem_assoc word words_files then Filename.concat where word else word) in
  let tidy (o : Eval.outcome) = { o with out = without (where ^ "/") o.out; err = without (where ^ "/") o.err } in
  let compare ?(words_cases = words_cases) how outcomes =
    if List.length outcomes <> List.length words_cases then check (path ^ how) ~got:(all show outcomes) ~wanted:"an answer for each case"
    else List.iter2 (fun (words, wanted) o -> check (Printf.sprintf "%s %s%s" path (String.concat " " (List.map String.escaped words)) how) ~got:(show o) ~wanted) words_cases outcomes
  in
  match match checked with Some known -> known | None -> mistakes path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      let contents = (this_file () :: contents words_files) @ List.concat_map (fun name -> [ "reads"; name; Digest.string (Build.read_file name) ]) reads @ List.concat_map (fun (words, _) -> "" :: words) words_cases in
      let in_it = List.filter (fun (words, _) -> everything || not (slow_words words)) words_cases in
      let inputs = ("words" :: (if in_it = words_cases then "" else "not the slow ones") :: contents) in
      in_evaluator program ~inputs (fun program -> List.map (fun (words, _) -> tidy (Eval.run_main ~arguments:(real words) program "")) in_it) (compare ~words_cases:in_it ", evaluator");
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
      if natively_now ~slow_native && not (uses_web || evaluator_only) then native_job path program ~made:"main" Lower.run_lowered ~inputs:(Digest.string (Lazy.force plain_text) :: contents) work
        (fun outcomes ->
          let mine = List.filteri (fun i _ -> i < List.length words_cases) outcomes in
          compare ", native" mine;
          check (path ^ ", more runs") ~got:(judge (List.filteri (fun i _ -> i >= List.length words_cases) outcomes)) ~wanted:wanted_others)

(* `work` with a folder that has these files. *)
let with_files files work =
  let where = Own_folder.make "words" in
  let write (name, text) =
    let path = Filename.concat where name in
    Build.make_folder (Filename.dirname path);
    Build.write_file path text
  in
  List.iter write files;
  behind := (fun () -> remove where) :: !behind;
  work where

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

(* A program of programs/, checked once: its own tests, and what it says to words. `slow_tests`: its tests only in ./check all. *)
(* `folders`: words that stand for a folder of these files. *)
let program ?(slow_tests = false) ?uses_web ?(folders = []) ?tests_of path files cases =
  let checked = mistakes path (Build.read_file path) in
  if everything || not slow_tests then good_file path ~checked ?others:tests_of;
  with_files files @@ fun where -> words where path ~checked ?uses_web ~words_files:(files @ List.map (fun name -> (name, "")) folders) cases ""
