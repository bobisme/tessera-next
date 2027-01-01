(* tessera COMMAND FILE *)

open Tessera

let usage =
  "tessera check FILE [--all]    is it a good program? With hints where a call may break what a function requires,\n\
  \                              or a new state is dropped with _ and the old one is used, if that is new since the last commit.\n\
  \                              Of a large one, only what has changed is checked; --all: everything, and all hints\n\
   tessera check FILE --fix      makes the repairs that have only one way, writes the files and says what is left\n\
   tessera check FILE --json [--all]    the same as check, for programs: each message once with its places, and the edits that repair it\n\
   tessera run FILE [-- WORDS]   build it and start it, with this input and output\n\
   tessera build FILE -o NAME    make a command of it\n\
   tessera test FILE [--all]     run its tests and properties, also those of the files that it uses; without --all\n\
  \                              only those whose code has changed since they passed\n\
   tessera fmt FILE...           brings them into the one look that all programs have, and says which ones changed\n\
   tessera fmt --check FILE...   only says which ones would change; the exit code is 1 if there are any\n\
   tessera places FILE [COMMIT]  what is new since the last or this commit, and all places that take no notice of it\n\
   tessera compare FILE [COMMIT] do the functions that are not as in the last or this commit still give the same?\n\
   tessera show NAME... [FILE]   all to read, check and change this function, constant or type: its text, the signatures of what it calls, its types, who calls it,\n\
  \                              and its tests. In the package of FILE, or of this folder. pages.goal and State.demand are names too. --all, --json\n\
   tessera show std              the library in 30 lines; std.csv is all of one module, std.csv.rows or Array.map one name with an example\n\
   tessera explain memory FILE FUNCTION [--all] [--json]    which arrays it copies, which new memory it takes, in which line and why\n\
  \                              always: each time that line runs. How often it runs is not counted\n\
  \                              written again: the same items go into another array, as in sort; other values, as from map(xs, x ↦ x + 1), are new memory\n\
   tessera explain memory FILE [--all] [--json] [-o REPORT] -- [WORDS]    runs it, with this input and output and its own code, and says at the end\n\
  \                              on stderr or in REPORT, in which lines it copied and allocated how much. Also if it is stopped with Ctrl-C.\n\
  \                              Such a run is several times slower\n\
   tessera explain values FILE FUNCTION [-- ARGUMENTS]    how the function gets to its result: which arms and conditions, with their lines and values\n\
   tessera explain values FILE TEST    the same for a test, by its name or a part of it. The first test that fails shows the start of that by itself\n\
   tessera core FILE             show it in the small language between the program and the machine code\n\
   tessera clif FILE             show what Cranelift gets\n\
   tessera help                  this text\n\n\
   TESSERA_CACHE_LIMIT=10GB      how much check may keep in ~/.cache/tessera/checked, for all projects; 4GB without it\n\
  \ TESSERA_KEEP_CODE=0          make all machine code anew, and keep none, nor the programs of run (~/.cache/tessera/code and programs)\n"

let not_understood () = prerr_endline (Wrong_call.says (List.tl (Array.to_list Sys.argv))); exit 2

(* Of each mistake the line, and a mark below the place. The lines of a file are looked for once, however many mistakes it has. *)
let report texts mistakes =
  let known = Hashtbl.create 8 in
  let lines_of file =
    match Hashtbl.find_opt known file with
    | Some lines -> lines
    | None ->
        let lines = match List.assoc_opt file texts with Some text -> Array.of_list (String.split_on_char '\n' text) | None -> [||] in
        Hashtbl.replace known file lines;
        lines
  in
  let one ((pos : Syntax.pos), message) =
    Printf.eprintf "%s:%d:%d: %s\n" pos.file pos.line pos.col message;
    let lines = lines_of pos.file in
    if pos.line >= 1 && pos.line <= Array.length lines then Printf.eprintf "  %s\n  %s^\n" lines.(pos.line - 1) (String.make (pos.col - 1) ' ')
  in
  List.iter one mistakes

(* Below this size, nothing is kept: checking the library takes longer than the program. *)
let large = 100_000

let load_with_texts ?(all = false) ?(disk = Build.disk) ?wanted ?on_call ?on_dropped ?on_unused ?on_untried path =
  (match Kept.limit () with Ok _ -> () | Error why -> prerr_endline why; exit 2);
  let text = match Build.read_named disk path with Ok text -> text | Error why -> prerr_endline why; exit 2 in
  match Files.program ?keep:(if all then None else Some large) ?wanted ?on_call ?on_dropped ?on_unused ?on_untried ~disk ~read:disk.read path text with
  | Ok program, texts -> (program, texts)
  | Error mistakes, texts ->
      report texts mistakes;
      exit 1
  | exception Syntax.Mistake (pos, message) ->
      report [] [ (pos, message) ];
      exit 1

let load ?disk path = fst (load_with_texts ?disk ~wanted:Main path)

(* With hints. The program compiles all the same. *)
let check ~all path =
  let (_, texts), found = Hints.found (fun ~on_call ~on_dropped ~on_unused ~on_untried -> load_with_texts ~all ~wanted:(if all then Whole else Mistakes) ~on_call ~on_dropped ~on_unused ~on_untried path) in
  print_string (Hints.answer ~all ~keep:large ~file:path ~texts found)

(* What check says, for --fix and --json: the mistakes, or none and the hints. *)
let checker ~all path =
  (match Kept.limit () with Ok _ -> () | Error why -> prerr_endline why; exit 2);
  let hints = ref [] in
  let run (disk : Build.disk) =
    match Build.read_named disk path with
    | Error why -> prerr_endline why; exit 2
    | Ok text -> (
        let checked ~on_call ~on_dropped ~on_unused ~on_untried = Files.program ?keep:(if all then None else Some large) ~wanted:(if all then Whole else Mistakes) ~on_call ~on_dropped ~on_unused ~on_untried ~disk ~read:disk.read path text in
        match Hints.found checked with
        | (Ok _, texts), found -> hints := found; ([], texts)
        | (Error mistakes, texts), _ -> (mistakes, texts)
        | exception Syntax.Mistake (pos, message) -> ([ (pos, message) ], [ (path, text) ]))
  in
  let check, read = Fix.checker run Build.disk in
  (check, read, hints)

let check_json ~all path =
  let check, read, found = checker ~all path in
  let state = check [] in
  let hints, older = if state.mistakes = [] then Hints.listed ~all ~keep:large ~file:path ~texts:state.texts !found else ([], 0) in
  print_string (Fix.json ~all ~path ~read check state ~hints ~older);
  if state.mistakes <> [] then exit 1

let check_fix path =
  let check, read, _ = checker ~all:false path in
  let last, made, news = Fix.fixed ~path ~read check in
  let say text = print_string text; flush stdout in
  List.iter (fun ({ at; what; _ } : Fix.made) -> say (Printf.sprintf "%s:%d:%d: %s\n" at.file at.line at.col what)) made;
  if made = [] && last.mistakes <> [] then say "nothing to repair here that has only one way\n";
  (match Fix.write ~read ~disk:Build.disk ~say last with Ok () -> () | Error why -> prerr_endline why; exit 1);
  if last.mistakes = [] then say "a good program\n"
  else (
    let is_new one = List.mem one news in
    let texts = List.map (fun (file, text) -> (file, Option.value (List.assoc_opt file last.changed) ~default:text)) last.texts in
    report texts (List.filter (fun one -> not (is_new one)) last.mistakes);
    if news <> [] then (prerr_endline "seen only now, since the file could not be read before:"; report texts news);
    exit 1)

let need_main (program : Typed.program) path =
  if not (Hashtbl.mem program.functions "main") then (prerr_endline (path ^ ": there is no main"); exit 1);
  if not (Lower.can_run program) then (
    let is_good text =
      match Files.program ~wanted:Main ~disk:Build.disk ~read:Build.disk.read path text with
      | Ok program, _ -> Lower.can_run program
      | Error _, _ | (exception Syntax.Mistake _) -> false
    in
    let main = Hashtbl.find program.functions "main" in
    let text = Result.value (Build.disk.read path) ~default:"" in
    Printf.eprintf "%s:%d:%d: %s" path main.at.line main.at.col (Mains.advice ~is_good main text);
    exit 1)

(* Builds the tests into this folder and runs them. Gives their exit code. `read` gets what they print. *)
let start ~read folder words functions =
  let target = Filename.concat folder "program" in
  Build.link functions target;
  let from, into = Unix.pipe ~cloexec:true () in
  flush stdout;
  (* They end with this process. The runtime asks for that too, but only once it has started. *)
  let pid = Child.start target (Array.of_list (target :: words)) (Unix.environment ()) Unix.stdin into Unix.stderr in
  Unix.close into;
  read from;
  Unix.close from;
  let _, status = Unix.waitpid [] pid in
  Sys.remove target;
  match status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 134

(* As it was kept, if nothing has changed. *)
let run_program path words =
  let words program = Array.of_list (program :: words) in
  let build ~disk ~keep =
    let program = load ~disk path in
    need_main program path;
    let target = Filename.concat (Leftovers.folder "run") "program" in
    Build.link (Lower.run program) target;
    keep target;
    Child.become target (words target)
  in
  (* First the times of the tools and then their digests: if somebody builds them in between, the times are others at the end. None: a tool is missing. The build says
     so, behind the mistakes in the program. *)
  let tools () = try let versions = Build.versions () in Some (versions, Kept_program.setup ()) with Build.Failed _ | Unix.Unix_error _ | Sys_error _ -> None in
  match if Kept_program.is_on () && Kept_program.is_ordinary path then tools () else None with
  | None -> build ~disk:Build.disk ~keep:ignore
  | Some (_, setup) as before ->
      let key = Kept_program.key ~setup path and manifest = Kept_program.manifest path in
      Option.iter (fun file -> Child.go_on_as file (words path)) (Kept_program.find ~key);
      let seen = ref [] in
      build ~disk:(Kept_program.noted seen) ~keep:(fun target -> Kept_program.keep ~key ~manifest ~still:(fun () -> tools () = before) !seen target)

(* What stands in front of -- is for us, the rest for the program. *)
let explain_run path rest =
  let rec options all json report = function
    | "--" :: words -> (all, json, report, words)
    | "--all" :: rest -> options true json report rest
    | "--json" :: rest -> options all true report rest
    | "-o" :: file :: rest when file <> "--" -> options all json (Some file) rest
    | _ -> not_understood ()
  in
  let all, json, report, words = options false false None rest in
  let program, texts = load_with_texts ~all:true path in
  need_main program path;
  let found, ended = Counted.watched ~told:(Explain.told_of program) program words in
  let text =
    match found with
    | Some found -> if json then Explain.json_run found ended else Explain.show_run ~all ~texts found ended
    | None -> "no counts: the program was not able to write them when it ended\n"
  in
  (* The last line of the program may have no end. *)
  let on_stderr () = prerr_string ("\n" ^ text); flush stderr in
  (match report with
  | None -> on_stderr ()
  (* The run may have taken an hour, so its counts are not thrown away. *)
  | Some file -> ( try Build.write_file file text with Sys_error why -> prerr_string ("\n" ^ why ^ "; so the counts stand here:"); on_stderr ()));
  match ended with
  | Code code -> exit code
  (* As the program: who waits for us sees the same. *)
  | By_signal signal when signal = Sys.sigint || signal = Sys.sigterm -> Sys.set_signal signal Sys.Signal_default; Unix.kill (Unix.getpid ()) signal
  | By_signal signal -> exit (if signal = Sys.sigkill then 137 else if signal = Sys.sigsegv then 139 else 128 + abs signal)

(* `all`: also the tests that have not changed since they passed. *)
let show_places ?since (program, texts) = print_string (Places.show (Places.after_change ?since program ~texts))

(* It runs code that nobody has looked at yet. A list that doubles with each step takes all memory of the PC before anything here can count, so
   the system has to say no: 4 GB for each process. *)
let with_a_limit () =
  Unix.putenv "TESSERA_LIMITED" "1";
  let again = "ulimit -v 4194304 2>/dev/null; exec \"$0\" \"$@\"" in
  Unix.execv "/bin/sh" (Array.append [| "sh"; "-c"; again; Sys.executable_name |] (Array.sub Sys.argv 1 (Array.length Sys.argv - 1)))

(* The arguments stand there as in a program, so they are read as the last lines of the file. *)
let explain_values path name arguments =
  let fail why = prerr_endline why; exit 1 in
  let own = "tessera explain values" in
  let program, texts =
    match arguments with
    | None -> load_with_texts ~all:true path
    | Some arguments ->
        let more = Printf.sprintf "\n\ntest \"%s\"\n  _ ← %s(%s)\n" own name (String.concat ", " arguments) in
        let read file = match Build.disk.read file with Ok text when file = path -> Ok (text ^ more) | found -> found in
        load_with_texts ~all:true ~disk:{ Build.disk with read } path
  in
  match Way.page program ~texts (if arguments = None then name else own) with Ok text -> print_string text | Error why -> fail why

let show_compared ?since (program, texts) = print_string (Compare.after_change ?since ~step:(First_step.lines ()) ~keep:large program ~texts)

let run_tests ~all path =
  let versions = Build.versions () in
  let setup = Unchanged.setup () in
  let part = ref None in
  let passed keys = Unchanged.passed (List.map Option.some keys) in
  let program, texts = load_with_texts ~all ~wanted:(if all then Whole else Tests { setup = Unchanged.setup_of_files setup; passed; on_part = (fun one -> part := Some one) }) path in
  let left_out = Option.fold ~none:0 ~some:(fun (part : Reach.part) -> part.left_out) !part in
  let promising = Tried.functions program in
  let can_be, cannot_be = List.partition (fun f -> Tried.obstacle program f = None) promising in
  let count = List.length program.tests in
  (* Behind the tests stands one for each function with promises, which only gives a key. If one of them cannot be made, they have none. *)
  let ({ Lower.tests; functions; _ } as made) =
    if can_be = [] then Lower.all_tests program
    else try Lower.all_tests { program with tests = program.tests @ List.map (Tried.as_test program ~texts) can_be } with Syntax.Mistake _ -> Lower.all_tests program
  in
  let works = List.map (fun (test : Lower.test) -> test.work) tests in
  let keys = Unchanged.keys ~setup functions works in
  let tests = List.take count tests and own = List.drop count keys and keys = List.take count keys in
  let tried_keys = if own = [] then List.map (fun _ -> None) can_be else List.map2 (fun f own -> Tried.key program f own keys) can_be own in
  (* Says what it found, and whether everything is kept. *)
  let try_promises () =
    if promising = [] then true
    else (
      flush stdout;
      let words, kept = Tried.answer ~all program ~texts (List.combine can_be tried_keys @ List.map (fun f -> (f, None)) cannot_be) in
      print_string words;
      kept)
  in
  let times = if all then List.map (fun _ -> None) keys else Unchanged.times keys in
  let passed = List.map Option.is_some times in
  let chosen = List.filter_map (fun (one, passed) -> if passed then None else Some one) (List.combine (List.combine tests keys) passed) in
  let given = List.concat (List.map2 (fun test passed -> if passed then [] else [ test ]) program.tests passed) in
  let unchanged = left_out + List.length tests - List.length chosen in
  (* A file whose tests have all passed need not be looked at the next time. `times`: when each test here passed; the oldest one counts, so that each runs once a week. *)
  let note_files times =
    let rec go files times =
      match files with
      | [] -> []
      | (key, count) :: files ->
          let own = List.take count times in
          let rest = go files (List.drop count times) in
          if List.mem None own then rest else (key, List.fold_left min (Some infinity) own) :: rest
    in
    Option.iter (fun (part : Reach.part) -> Unchanged.note_at (go part.looked_at times)) !part
  in
  (* `good`: which of the chosen tests passed. More than ten lines nobody reads. *)
  let places good =
    let rec all passed good = match (passed, good) with true :: rest, _ -> true :: all rest good | false :: rest, one :: good -> one :: all rest good | _ -> [] in
    (* The results are out before git starts, and stay as they are if something goes wrong here. *)
    flush stdout;
    match Places.show ~most:10 (Places.after_change program ~passed:(all passed good) ?part:!part ~texts) with
    | list -> print_string list
    | exception why -> Printf.printf "no list of places, by a mistake in Tessera: %s\n" (Printexc.to_string why)
  in
  if chosen = [] then (
    print_string ("0 tests run, 0 failed" ^ Lower.unchanged_words unchanged);
    if Build.versions () = versions then note_files times;
    let kept = try_promises () in
    places [];
    if not kept then exit 1)
  else
    let tests = List.map fst chosen in
    let functions = Unchanged.needed functions (List.map (fun (test : Lower.test) -> test.work) tests) in
    let folder = Leftovers.folder "test" in
    let results = Filename.concat folder "results" in
    let code = start ~read:(Smaller.pass_on ~way:(Way.below_failed program ~texts) program given) folder [ results ] (Lower.test_program { made with tests; functions } ~unchanged) in
    let kept = try_promises () in
    (match Build.try_read results with
    | Ok found ->
        Sys.remove results;
        (* Not if somebody has built another runtime meanwhile: nobody knows which one these tests had. *)
        if String.length found = List.length chosen && String.for_all (( = ) '\001') found then places (List.map (( = ) '\001') (List.of_seq (String.to_seq found)));
        if String.length found = List.length chosen && Build.versions () = versions then (
          Unchanged.note (List.concat (List.mapi (fun i (_, key) -> List.map (fun key -> (key, found.[i] = '\001')) (Option.to_list key)) chosen));
          let now = Unix.gettimeofday () and next = ref (-1) in
          (* One without a key runs each time. *)
          let time key before = if before <> None then before else (incr next; if key <> None && found.[!next] = '\001' then Some now else None) in
          note_files (List.map2 time keys times))
    | Error _ -> ());
    Sys.rmdir folder;
    exit (if code = 0 && not kept then 1 else code)

(* All files, also behind one with a mistake. *)
let format ~writes paths =
  let one path =
    match Fmt.file ~writes path with
    | Same -> true
    | Other -> print_endline path; writes
    | Mistaken (at, why, text) -> report [ (path, text) ] [ (at, why) ]; false
    | Left_alone why -> prerr_endline why; false
  in
  match List.map one paths with
  | done_ -> if List.mem false done_ then exit 1
  | exception Sys_error why -> prerr_endline ("cannot write the names of the files: " ^ why); exit 1

let main () =
  try
    match List.tl (Array.to_list Sys.argv) with
    | words when Wrong_call.is_help words -> print_string usage
    | words when Wrong_call.has_odd_option words -> not_understood ()
    | [ "check"; path ] -> check ~all:false path
    | [ "check"; path; "--all" ] | [ "check"; "--all"; path ] -> check ~all:true path
    | "run" :: path :: (([] | "--" :: _) as rest) ->
        run_program path (match rest with [] -> [] | _ :: words -> words)
    | [ "check"; "--fix"; path ] when not (String.starts_with ~prefix:"--" path) -> check_fix path
    | [ "check"; path; "--fix" ] when not (String.starts_with ~prefix:"--" path) -> check_fix path
    | "check" :: words when List.mem "--json" words && List.for_all (fun word -> List.mem word [ "--json"; "--all" ] || word.[0] <> '-') (List.filter (( <> ) "") words) && List.length (List.filter (fun word -> not (String.starts_with ~prefix:"--" word)) words) = 1 ->
        check_json ~all:(List.mem "--all" words) (List.find (fun word -> not (String.starts_with ~prefix:"--" word)) words)
    | [ "build"; path; "-o"; target ] ->
        let program = load path in
        need_main program path;
        if target = "" || String.ends_with ~suffix:"/" target || (Sys.file_exists target && Sys.is_directory target) then (
          prerr_endline (Printf.sprintf "-o needs the name of a file, and \"%s\" is none" target); exit 1);
        let folder = Filename.dirname target in
        if not (Sys.file_exists folder && Sys.is_directory folder) then (prerr_endline (Printf.sprintf "cannot write %s: there is no folder %s" target folder); exit 1);
        Build.link (Lower.run program) target
    | [ "test"; path ] | [ "test"; "--all"; path ] | [ "test"; path; "--all" ] as words ->
        let all = List.mem "--all" words in
        run_tests ~all path
    | "fmt" :: (_ :: _ as words) when List.filter (String.starts_with ~prefix:"-") words = [] -> format ~writes:true words
    | "fmt" :: words when List.filter (String.starts_with ~prefix:"-") words = [ "--check" ] && List.length words > 1 ->
        format ~writes:false (List.filter (fun word -> word <> "--check") words)
    | [ "places"; path ] -> show_places (load_with_texts path)
    | [ "places"; path; since ] when not (String.starts_with ~prefix:"-" since) -> show_places ~since (load_with_texts path)
    | [ "compare"; _ ] | [ "compare"; _; _ ] when Sys.getenv_opt "TESSERA_LIMITED" = None && Sys.file_exists "/bin/sh" -> with_a_limit ()
    | [ "compare"; path ] -> show_compared (load_with_texts path)
    | [ "compare"; path; since ] when not (String.starts_with ~prefix:"-" since) -> show_compared ~since (load_with_texts path)
    | "explain" :: "memory" :: path :: rest when List.mem "--" rest -> explain_run path rest
    | "explain" :: "memory" :: path :: name :: options when List.for_all (fun one -> one = "--all" || one = "--json") options ->
        let program, texts = load_with_texts ~all:true path in
        let answer = Explain.memory program (Explain.wanted program name) in
        let callers = Explain.callers program answer in
        print_string (if List.mem "--json" options then Explain.json ~callers ~texts answer else Explain.show ~all:(List.mem "--all" options) ~callers ~texts answer)
    | "explain" :: "values" :: path :: name :: "--" :: arguments -> explain_values path name (Some arguments)
    | [ "explain"; "values"; path; name ] -> explain_values path name None
    | "show" :: words ->
        let options, words = List.partition (String.starts_with ~prefix:"-") words in
        let is_file word = Filename.check_suffix word Files.ending || String.contains word '/' in
        let files, names = List.partition is_file words in
        if names = [] || List.length files > 1 || List.exists (fun one -> one <> "--all" && one <> "--json") options then not_understood ();
        let good, text = Show.answers ~all:(List.mem "--all" options) ~json:(List.mem "--json" options) ~keep:large ~disk:Build.disk ~file:(List.nth_opt files 0) names in
        print_string text;
        if not good then exit 1
    | [ (("core" | "clif") as form); path ] ->
        let program = load path in
        need_main program path;
        let made = Lower.run program in
        if form = "core" then List.iter (fun f -> print_endline (Core.print f)) (fst made) else print_string (Clif.program made)
    | _ -> not_understood ()
  with
  | Build.Failed why | Plan_check.Wrong why ->
      prerr_endline why;
      exit 1
  | Explain.Not_there why | Show.Cannot why ->
      prerr_endline why;
      exit 1
  (* A full disk, or a folder in which we may not write. *)
  | Sys_error why ->
      prerr_endline why;
      exit 1
  (* What only shows when machine code is made: see Lower.func. *)
  | Syntax.Mistake (pos, message) ->
      report [ (pos.file, Result.value ~default:"" (Build.try_read pos.file)) ] [ (pos, message) ];
      exit 1

let () =
  (match if !Plan_check.on then Build.kept_code () else [] with
  | [] -> ()
  | _ -> Planned.passed := Some { file = Filename.concat (Build.cache_folder "plans") "passed"; version = lazy (Build.compiler ()); writes = Sys.getenv_opt "TESSERA_KEEP_CODE" <> Some "old" });
  (* A quarter less work for a large program and a third less for a small one, for 80 MB more and 8 MB more (notes/quick-check.md). With 1000 in place of 400
     it is another 3 %, and at most a seventh more memory: 1.0 GB to check 300,000 lines. *)
  Gc.set { (Gc.get ()) with minor_heap_size = 1024 * 1024; space_overhead = 1000 };
  Check.use_snapshot Library_snapshot.text;
  match Sys.argv with
  (* These are over before it would pay to collect what is old: 9 to 17 % less work. Only up to a heap of 256 MB (ramp.ml). The others try functions
     with many values, for as long as that takes. *)
  | words when Array.length words > 1 && List.mem words.(1) [ "check"; "run"; "build"; "core"; "clif"; "show" ] -> Ramp.up main
  | _ -> main ()
