(* Does the checker say the same with what it has kept as without? ./check kept SEED COUNT

   Goes from one version of a program to the next with random changes, as somebody who edits it: also through versions with mistakes, and
   back. Each version is checked twice, with what is kept from all versions before, and without anything. Both have to give the same
   mistakes at the same places, or the same finished code, with the lines in its messages. In between, files in the cache are
   damaged or deleted, and two processes check at the same time. *)

open Tessera
open Changes

let folder = ref ""
let cache = ref ""

(* Each of the processes that work at the same time has a cache of its own. *)
(* An empty cache, and behind it the one before. *)
let with_folder work =
  let before = !folder in
  let use path = folder := path; Unix.putenv "XDG_CACHE_HOME" path; cache := Build.cache_folder "checked" in
  use (Own_folder.make "kept");
  work ();
  Own_folder.remove !folder;
  if before <> "" then use before

let wrong = ref 0
let part = ref 0 (* of several at the same time; 0: the random changes *)
let endless = ref 0

(* ---- what a check says ---- *)

(* All that comes out behind the checker: the code of the program and of its tests, with the words of all messages. *)
let code program =
  let tests = Lower.all_tests program in
  let main = if Hashtbl.mem program.functions "main" then fst (Lower.run program) else [] in
  let work (test : Lower.test) = Core.print { name = "test"; params = []; results = [ Core.Raw ]; body = test.work } in
  String.concat "\n" (List.map Core.print (tests.functions @ main) @ List.map work tests.tests)

let said ?keep ?(only_check = false) source =
  let read path = Option.to_result ~none:"no such file" (List.assoc_opt path source.files) in
  (* The hints as well, but only for `check`, as in bin/main.ml. *)
  let calls = ref [] in
  let on_call = if only_check then Some (fun (c : Proven.call) -> calls := Printf.sprintf " %s:%d:%d %s %b %b" c.at.file c.at.line c.at.col c.words c.is_proven c.is_too_much :: !calls) else None in
  let on_dropped = Option.map (fun _ (one : Dropped.t) -> calls := Printf.sprintf " %s:%d:%d %s %s %d" one.at.file one.at.line one.at.col one.callee one.old one.used.line :: !calls) on_call in
  let on_unused = Option.map (fun _ (one : Effects.unused) -> calls := Printf.sprintf " %s:%d:%d %s %s" one.at.file one.at.line one.at.col one.who one.what :: !calls) on_call in
  match Files.program ?keep ~wanted:(if only_check then Mistakes else Whole) ?on_call ?on_dropped ?on_unused ~package:Manifest.somewhere ~files:(fun () -> List.map (fun (path, _) -> Filename.basename path) source.files) ~read source.main (List.assoc source.main source.files) with
  | Ok program, _ -> if only_check then "good" ^ String.concat "\n" (List.sort compare !calls) else "good " ^ code program
  | Error found, _ -> String.concat "\n" (List.map (fun ((pos : Syntax.pos), message) -> Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message) found)

(* `build` and `test` make the same of a program of which most files stay on the disk as of the whole one: the code behind main, and of each test the code, all that this
   reaches, and its key. *)
let file_names source () = List.map (fun (path, _) -> Filename.basename path) source.files

let made_of program =
  let ({ functions; tests; _ } : Lower.tests) = Lower.all_tests program in
  let works = List.map (fun (test : Lower.test) -> test.work) tests in
  let print body = Core.print { name = "test"; params = []; results = [ Core.Raw ]; body } in
  let numbers = Str.global_replace (Str.regexp "test [0-9]+") "test" in
  let own work = match Unchanged.needed functions [ work ] with _ :: _ as all -> String.concat "\n" (print work :: List.map Core.print all) | [] -> print work in
  List.map2 (fun work key -> (key, Unchanged.digest (List.length (String.split_on_char '\n' (numbers (own work)))))) works (Unchanged.keys ~setup:"" functions works)

let of_main program = if Hashtbl.mem program.Typed.functions "main" then String.concat "\n" (List.map Core.print (fst (Lower.run program))) else ""

(* The keys of files whose tests count as passed, over all rounds: with the keys of these tests, which must be the same whenever the key of the file is. *)
let passed_files : (string, string option list) Hashtbl.t = Hashtbl.create 256
let files_left_out = ref 0
let files_looked_at = ref 0

let parted source =
  let read path = Option.to_result ~none:"no such file" (List.assoc_opt path source.files) in
  let load ?keep wanted =
    match Files.program ?keep ~wanted ~package:Manifest.somewhere ~files:(file_names source) ~read source.main (List.assoc source.main source.files) with
    | Ok program, _ -> program
    | Error _, _ -> failwith "it has a mistake"
  in
  let whole = load Whole in
  let main = of_main whole and tests = made_of whole in
  if of_main (load ~keep:0 Main) <> main then failwith "build makes other code";
  let one ~passed =
    let part = ref None in
    let program = load ~keep:0 (Tests { setup = "setup"; passed; on_part = (fun found -> part := Some found) }) in
    (program, made_of program, Option.get !part)
  in
  (* All tests, with only the files that they get to. *)
  let _, all, (part : Reach.part) = one ~passed:(List.map (fun _ -> false)) in
  if all <> tests then failwith "test makes other code";
  (* Whose key has been there before must have the tests that it had then. *)
  let rec note files tests =
    match files with
    | [] -> ()
    | (key, count) :: files ->
        let own = List.map fst (List.take count tests) in
        (match Hashtbl.find_opt passed_files key with
        | Some before when before <> own -> failwith "a file has the same key, and its tests have not"
        | _ -> Hashtbl.replace passed_files key own);
        note files (List.drop count tests)
  in
  note part.looked_at tests;
  (* Half of the files have passed, at least one with tests: the tests of the others are as they were, and all together are the whole program. *)
  let half = List.filter (fun (key, _) -> Hashtbl.hash key mod 2 = 0) part.looked_at and has_tests (_, count) = count > 0 in
  let passed = if List.exists has_tests half then half else Option.to_list (List.find_opt has_tests part.looked_at) @ half in
  let some keys = List.map (fun key -> List.mem_assoc key passed) keys in
  let program, rest, part = one ~passed:some in
  files_left_out := !files_left_out + part.left_out;
  files_looked_at := !files_looked_at + List.length part.looked_at;
  let _, all = part.everything (List.map (fun _ -> false) program.tests) in
  if List.length all <> List.length tests || List.length (List.filter Fun.id all) <> part.left_out then failwith "tests got lost";
  if rest <> List.concat (List.map2 (fun left_out one -> if left_out then [] else [ one ]) all tests) then failwith "the tests that are left are others";
  let program, _ = part.everything (List.map (fun _ -> false) program.tests) in
  if of_main program <> main || made_of program <> tests then failwith "with everything it is another program"

exception Too_long

(* A change can make a function that needs itself for more and more types. That has no end, with or without what is kept. *)
let guarded work =
  let timer seconds = ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = seconds }) in
  timer 3.0;
  let said =
    try work () with
    | Too_long ->
        Types.trying := false;
        Types.undo := [];
        "too long"
    | Stack_overflow | Out_of_memory -> "too large"
    | e -> "the compiler fails: " ^ Printexc.to_string e
  in
  timer 0.0;
  said

let is_good text = String.starts_with ~prefix:"good" text

(* The first line that is not the same. *)
let difference one other =
  let rec go n = function
    | a :: xs, b :: ys -> if a = b then go (n + 1) (xs, ys) else Printf.sprintf "line %d\n%s\nand without\n%s" n a b
    | a :: _, [] -> Printf.sprintf "line %d\n%s\nand without nothing" n a
    | [], b :: _ -> Printf.sprintf "line %d\nnothing, and without\n%s" n b
    | [], [] -> "no difference"
  in
  go 1 (String.split_on_char '\n' one, String.split_on_char '\n' other)

let complain source name more =
  incr wrong;
  if !wrong <= 10 then (
    let kept = Filename.concat (Filename.dirname Sys.executable_name) (if !part = 0 then Printf.sprintf "kept-%d" !wrong else Printf.sprintf "kept-part%d-%d" !part !wrong) in
    List.iter (fun (path, text) -> if path <> "library" then Build.write_file (Printf.sprintf "%s-%s" kept (Filename.basename path)) text) source.files;
    Printf.printf "FAILED %s, %s: %s\n  the files are %s-*\n%!" source.main name more kept)

(* One of so many versions is also compared with only the files that a test needs, which costs three times as much. The edits written out below always are, and a long run does it
   more often. *)
let seldom = ref 15

(* First as `check` does it and then as `test`, or only as `test`. Gives what is right. *)
(* What the first look in `compare_one` with what is kept had to check anew. *)
let first_look : string list ref = ref []

let compare_one ?both name source =
  let is_written_out = both <> None and both = match both with Some both -> both | None -> chance 2 in
  let alone = guarded (fun () -> said source) in
  if both then (
    Check.last := [];
    let quick = guarded (fun () -> said ~keep:0 ~only_check:true source) in
    first_look := List.filter_map (fun ((s : Check.source), anew) -> if anew then Some (if s.name = "" then "main" else s.name) else None) !Check.last;
    let wanted = if is_good alone then guarded (fun () -> said ~only_check:true source) else alone in
    if wanted <> quick then complain source name (Printf.sprintf "check says\n%s\nand without what is kept\n%s" quick wanted));
  let kept = guarded (fun () -> said ~keep:0 source) in
  if alone <> kept then complain source name ("with what is kept: " ^ difference kept alone);
  if String.starts_with ~prefix:"the compiler fails" alone then complain source name alone;
  if is_good alone && (is_written_out || chance !seldom) then (
    let said = guarded (fun () -> parted source; "good") in
    if not (is_good said || said = "too long" || said = "too large") then complain source name ("with only the files that are needed: " ^ said));
  if alone = "too long" then (
    incr endless;
    if !endless = 1 && Sys.getenv_opt "SHOW" <> None then List.iter (fun (path, text) -> if path <> "library" then Printf.printf "---- %s\n%s\n%!" path text) source.files);
  alone

(* ---- changes that matter for what files see of each other ---- *)

let replaced old new_ text = match Str.search_forward (Str.regexp old) text 0 with _ -> Some (Str.replace_first (Str.regexp old) new_ text) | exception Not_found -> None

(* pub comes or goes *)
let pub text =
  change_definition text (fun block ->
      if String.starts_with ~prefix:"pub " block then Some (String.sub block 4 (String.length block - 4))
      else if block = "" || block.[0] = ' ' || block.[0] = '#' || String.starts_with ~prefix:"test" block || String.starts_with ~prefix:"property" block then None
      else Some ("pub " ^ block))

(* A constant or a default gets a type or loses it. *)
let annotation text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  try_some (fun () ->
      let i = Random.int (Array.length lines) in
      let new_ = if chance 2 then replaced "^\\(\\(pub \\)?[a-z0-9]+\\): [A-Za-z0-9.]+ ←" "\\1 ←" lines.(i) else replaced "^\\(\\(pub \\)?[a-z0-9]+\\) ←" "\\1: I64 ←" lines.(i) in
      Option.map (fun line -> lines.(i) <- line; String.concat "\n" (Array.to_list lines)) new_)

let new_line text =
  let lines = String.split_on_char '\n' text in
  let at = Random.int (List.length lines) in
  Some (String.concat "\n" (List.concat (List.mapi (fun i line -> if i = at then [ (if chance 2 then "" else "# more"); line ] else [ line ]) lines)))

(* A function without pub gets the name toJson, or another one with this name comes. *)
let to_json text =
  if chance 2 then replaced "asJson\\|markText" "toJson" text
  else below_type text

let effect_ text =
  if chance 2 then replaced "\n  uses fs.read" "" text
  else change_definition text (fun block -> if is_function block then replaced " ←" "\n  uses fs.read\n  ←" block else None)

(* What the body of a function says matters to Promises in other files. *)
let truth text = if chance 2 then replaced "false" "true" text else replaced "true" "false" text

(* The type of `none` follows from this function, which has no pub. *)
let result_type text = if chance 2 then replaced "→ Array I64 ← \\[\\]" "→ Array String ← []" text else replaced "→ Array String ← \\[\\]" "→ Array I64 ← []" text

let base path = Filename.remove_extension (Filename.basename path)

(* A file gets another name; those that use it follow, or not. *)
let renamed source =
  match List.filter (fun (path, _) -> path <> "library" && path <> source.main) source.files with
  | [] -> None
  | files ->
      let path, _ = pick files in
      let old = base path in
      let new_ = pick [ old ^ "2"; "moved"; "other" ] in
      let target = Filename.concat (Filename.dirname path) (new_ ^ ".tes") in
      if List.mem_assoc target source.files then None
      else
        let follow = not (chance 4) in
        let words text = if follow then Str.global_replace (Str.regexp ("\\bself\\." ^ old ^ "\\b")) ("self." ^ new_) text |> Str.global_replace (Str.regexp ("\\b" ^ old ^ "\\.")) (new_ ^ ".") else text in
        Some { source with files = List.map (fun (other, text) -> ((if other = path then target else other), words text)) source.files }

(* Two files change their contents. *)
let exchanged source =
  match List.filter (fun (path, _) -> path <> "library" && path <> source.main) source.files with
  | (_ :: _ :: _) as files ->
      let a, one = pick files and b, two = pick files in
      if a = b then None else Some { source with files = List.map (fun (path, text) -> (path, if path = a then two else if path = b then one else text)) source.files }
  | _ -> None

(* The same program from another folder: the places in messages are others. *)
let moved source =
  let to_ path = if path = "library" then path else if String.starts_with ~prefix:"else/" path then String.sub path 5 (String.length path - 5) else "else/" ^ path in
  Some { main = to_ source.main; files = List.map (fun (path, text) -> (to_ path, text)) source.files }

let changes =
  [
    ("one piece", 6, fun s -> in_file s change_piece);
    ("a type, a word, a default, a condition", 5, fun s -> in_file s (change_piece ~where:special));
    ("a constant", 3, fun s -> in_file s (fun text -> match constant_lines text with [] -> None | lines -> change_piece ~where:[ pick lines ] text));
    ("a signature", 5, fun s -> in_file s (change_piece ~where:[ ") → " ]));
    ("the order of two parts", 2, fun s -> in_file s swap_parts);
    ("a line less", 2, fun s -> in_file s drop_line);
    ("a line more", 4, fun s -> in_file s new_line);
    ("one more requires", 2, fun s -> in_file s add_condition);
    ("the order of definitions", 1, fun s -> in_file s definitions_swapped);
    ("something that nobody uses", 1, fun s -> in_file s unrelated);
    ("one's own function with a name of the library", 3, fun s -> in_file s (fun text -> Some (behind text ((if chance 2 then "pub " else "") ^ pick own))));
    ("a new import", 1, new_import);
    ("pub", 3, fun s -> in_file s pub);
    ("a constant with or without a type", 3, fun s -> in_file s annotation);
    ("toJson and fromJson", 5, fun s -> in_file s to_json);
    ("an effect", 2, fun s -> in_file s effect_);
    ("true and false", 2, fun s -> in_file s truth);
    ("the type of a constant", 3, fun s -> in_file ~only:(fun path -> base path = "base") s result_type);
    ("another name for a file", 2, renamed);
    ("two files exchanged", 1, exchanged);
    ("another folder", 1, moved);
  ]

(* ---- what can happen to the cache ---- *)

let damage () =
  match Sys.readdir !cache with
  | [||] | (exception Sys_error _) -> ()
  | all -> (
      let path = Filename.concat !cache all.(Random.int (Array.length all)) in
      let text = Build.read_file path in
      let n = String.length text in
      match Random.int 5 with
      | 0 -> Sys.remove path
      | 1 -> Build.write_file path (String.sub text 0 (Random.int (n + 1)))
      | 2 -> Build.write_file path ""
      | 3 when n > 0 ->
          let at = Random.int n in
          Build.write_file path (String.mapi (fun i c -> if i = at then Char.chr (Char.code c lxor (1 + Random.int 255)) else c) text)
      | _ ->
          (* Something that was good under another name. *)
          Build.write_file path (Build.read_file (Filename.concat !cache all.(Random.int (Array.length all)))))

(* The same work in several processes with one cache. *)
let at_once name sources =
  flush_all ();
  let seed = Random.bits () in
  let start i source =
    match Child.fork () with
    | 0 ->
        Random.init (seed + i);
        wrong := 0;
        ignore (compare_one name source);
        flush_all ();
        Unix._exit (min 1 !wrong)
    | pid -> pid
  in
  let ended pid = if snd (Unix.waitpid [] pid) <> Unix.WEXITED 0 then incr wrong in
  List.iter ended (List.mapi start sources)


(* One change each, the files that have to be checked anew, and whether the program is still good. *)
let one_change =
  [
    ("a line more", "base", "pub limit", "\n\npub limit", "base", true);
    ("a body", "base", "n × 2", "n + n", "base", true);
    ("one more function without pub", "side", "type Own", "more(n: I64) → I64 ← n\ntype Own", "side", true);
    ("one more function without pub, where a constant has no type", "base", "pub step", "more(n: I64) → I64 ← n\npub step", "base side middle far main", true);
    ("one more function with pub", "middle", "pub half", "pub more(n: I64) → I64 ← n\npub half", "middle far main", true);
    ("a mistake in a body", "side", "pair.one", "pair.three", "side", false);
    ("toJson without pub", "side", "markText", "toJson", "side main", true);
    ("toJson without pub, also through others", "base", "asJson", "toJson", "base side middle far main", true);
    ("fromJson without pub", "side", "markFrom", "fromJson", "side main", false);
    ("what a toJson says", "middle", "\"\\\\\"failed", "\"\\\\\"broken", "middle", true);
    ("a toJson less", "middle", "toJson(why", "asJson(why", "middle far main", true);
    ("a look in a text", "side", "  size(coin", "  f\"{coin}\" ← \"a coin\"\n  size(coin", "side main", true);
    ("what a look in a text says", "side", "\"mark {m.n}\"$", "\"{m.n}\"", "side", true);
    ("an operator", "side", "  size(coin", "  (a: Coin) + (b: Coin) ← a\n  size(coin", "side main", true);
    ("an operator that others use", "base", "  (a: Money) \\+ (b: Money) ← .*\n", "", "base side middle far main", false);
    ("what an operator does", "base", "a.cents \\+ b.cents", "b.cents + a.cents", "base", true);
    ("an order that others use", "side", "  (a: Mark) < (b: Mark) .*\n", "", "side main", false);
    ("one more below a type, without pub", "side", "  size(coin", "  more(coin: Coin) → I64 ← 1\n  size(coin", "side", true);
    ("one more below a type, with pub", "side", "  size(coin", "  pub more(coin: Coin) → I64 ← 1\n  size(coin", "side main", true);
    ("one less, also through others", "base", "pub euros(", "euros(", "base side middle far main", false);
    ("one less, that another file calls", "side", "  pub next(one: Mark) → Mark ← ⟨n: one.n .*\npub mark", "pub mark", "side main", false);
    ("a type becomes opaque", "side", "pub type Kind", "pub opaque type Kind", "side main", false);
    ("a signature that another file hands on", "base", "twice(n: I64) → I64 ← n × 2", "twice(n: F64) → F64 ← n × 2.0", "base side middle far main", false);
    ("the type of a constant", "base", "→ Array I64 ← \\[\\]", "→ Array String ← []", "base side middle far main", false);
    (* middle.never then calls first(xs, 0 - 1), although nothing has changed in middle. *)
    ("a promise by a body in another file", "base", "∧ false", "∨ true", "base", false);
    (* high in main then breaks `requires lowest ≤ n`: the constant says the same words, but they mean another function. *)
    ("a promise by a constant in another file", "side", "pub lowest", "min(a: I64, b: I64) → I64 ← a + b + 10\npub lowest", "side", false);
    ("a limit in a type", "base", "I64\\[1..=9\\]", "I64[1..=3]", "base side middle far main", false);
    (* far then calls `work` of a value in a look in a text, through middle.asked, although nothing has changed in both. *)
    ("what a function does with one that it gets, behind another file", "base", "(later: Later) → I64 ← 1", "(later: Later) → I64 ← later.work(1)", "base", false);
    (* side.floors then comes back to itself through this and the look of its type. *)
    ("a way back into a function with shrinks, through a body in another file", "base", "→ String ← \"one\"", "→ String ← f\"{one}\"", "base", false);
    ("a function that mentions one with an effect, in a file that is kept", "main", "f\"{self.side.sum2(pair)}\"", "f\"{self.base.isThere(\"a\")}\"", "main", false);
    ("a test that mentions one with an effect that no test can have", "far", "pub far", "pub say() → Result Unit IOError\n  uses stdout\n  ← std.io.print(\"a\")\ntest \"say\"\n  assert isOk(say())\npub far", "far main", false);
    ("an effect in a signature", "base", "← n > limit", "\n  uses fs.read\n  ← n > limit", "base side middle far main", false);
    ("an effect that nobody needs any more", "base", "  ← std.fs.readText(path)", "  ← Ok(path)", "base", true);
    (* late.wide then breaks the rule of middle.Wide, and late does not use base itself. *)
    ("a value that breaks a rule by a body behind another file", "base", "n ≥ 40", "n ≥ 80", "base", false);
    ("another value for a rule that looks behind another file", "late", "n: 60", "n: 70", "main", true);
    (* code in main then breaks the rule of side.Code, although nothing has changed in main and side. *)
    ("a value that breaks a rule by a body in another file", "base", "n ≥ 100", "n ≥ 300", "base", false);
    ("a call that breaks a limit of a file that is kept", "middle", "ranked(xs, 4)", "ranked(xs, length(xs))", "middle", false);
    ("the limits of a constant", "base", "ranks: Array Rank", "ranks: Array I64", "base side middle far main", false);
    ("a constant that breaks its limits", "base", "filter(\\[limit, 7, 12\\].*", "[limit, 12]", "base side middle far main", false);
    ("the value of a constant with limits", "base", "7, 12", "7, 13", "base side middle far main", true);
    ("a length in a result", "base", "I64 \\[n \\+ 1\\]", "I64 [_]", "base side middle far main", false);
    ("the body below a length", "base", "\\[..xs, rank\\]", "[rank, ..xs]", "base", true);
    ("a body that breaks its length", "base", "\\[..xs, rank\\]", "[rank]", "base", false);
    ("the type of an error", "base", "| Missing", "| Missing | Lost", "base side middle far main", true);
  ]

(* The same for files/hangs, where most files ask only few of the others for something. Here all that are checked anew are listed. *)
let hanging =
  [
    ("what a function does", "low", "Grade ← ⟨n⟩", "Grade ← ⟨n: n + 0⟩", "low", true);
    ("a name that some files have asked for, and others hang on it through a type", "low", "three: I64 ← 3", "three: I64 ← 1 + 2", "both hands low main mid names sum texts user worth", true);
    ("one more name below a type", "low", "pub ofText", "pub more(grade: Grade) → I64 ← 1\n  pub ofText", "both hands low main mid names sum texts user worth", true);
    ("a name below a type that another file has, which has not asked for this one", "low", "pub ofText", "pub echo(grade: Grade) → Grade ← grade\n  pub ofText", "both hands low main mid names sum texts top user worth", false);
    ("the same without pub", "low", "pub ofText", "echo(grade: Grade) → Grade ← grade\n  pub ofText", "low", true);
    ("one more type with a name that has been looked for", "side", "Size ← ⟨n: I64⟩", "Size ← ⟨n: I64⟩\n  pub ofText(size: Size) → Size ← size", "mid names side", false);
    ("the same, and it does not take its type first", "side", "Size ← ⟨n: I64⟩", "Size ← ⟨n: I64⟩\n  pub ofText(n: I64) → Size ← ⟨n⟩", "mid side", true);
    ("the same, and only its signature says so", "side", "Size ← ⟨n: I64⟩", "Size ← ⟨n: I64⟩\n  pub ofText(size: Extent) → Size ← size\npub type Extent ← Size", "mid names side", false);
    ("one more line for a sum, which can say what stands on the right of another one", "side", "Size ← ⟨n: I64⟩", "Size ← ⟨n: I64⟩\n  (k: I64) + (size: Size) ← ⟨n: k + size.n⟩", "mid side sum", false);
    ("another name of a type is that of the owner now, two files further", "coins", "Alike ← Paper", "Alike ← Coin", "coins paint purse", false);
    ("one more name that nobody hands on", "side", "pub size", "pub two: I64 ← 2\npub size", "mid side", true);
    ("a limit that proves a call two files further", "low", "0..=100", "0..=200", "both hands low main mid names sum texts user worth", true);
    ("a look in a text that a body behind another file makes", "low", "pub ofText", "f\"{grade}\" ← \"a\"\n  pub ofText", "both hands low main mid names sum texts user worth", false);
  ]

let changed_once ?names source (name, file, old, new_, wanted, good) =
  ignore (guarded (fun () -> said ~keep:0 source));
  let edit (path, text) = (path, if base path = file then Option.get (replaced old new_ text) else text) in
  let after = { source with files = List.map edit source.files } in
  let is_good_now = is_good (compare_one ~both:true name after) in
  let anew = String.concat " " (match names with Some names -> List.filter (fun name -> List.mem name !first_look) names | None -> List.sort compare !first_look) in
  if anew <> wanted then complain after name ("these are checked anew: " ^ anew ^ ", but it should be: " ^ wanted);
  if is_good_now <> good then complain after name (if good then "this has no mistake" else "this has a mistake");
  (* Else the next check works it out again, each time. *)
  let is_open (s : Check.source) = match Option.bind s.key Kept.read_facts with Some facts -> facts.signed = None || facts.promises = None | None -> true in
  if good then List.iter (fun (s : Check.source) -> if is_open s then complain after name ("what is known of " ^ s.path ^ " is not kept")) (List.map fst !Check.last)

let hangs source =
  List.iter (changed_once source) hanging;
  let in_empty_cache title work = with_folder (fun () -> work (complain source title)) in
  (* Main is read before anybody knows that the program is large. *)
  in_empty_cache "the first file is read before the program is large" (fun complain ->
      let keep = String.length (List.assoc source.main source.files) + 1 in
      let look () = ignore (guarded (fun () -> said ~keep source)); List.length (List.filter snd !Check.last) in
      let first = look () in
      let second = look () in
      if first <> List.length !Check.last || second <> 0 then complain (Printf.sprintf "%d files are checked anew, and then %d" first second));
  (* Then the check does not begin, and the others need not be read by the parser again. *)
  in_empty_cache "one file cannot be read by the parser" (fun complain ->
      let broken = { source with files = List.map (fun (path, text) -> (path, if base path = "low" then text ^ "pub four: I64 ← (\n" else text)) source.files } in
      ignore (guarded (fun () -> said ~keep:0 broken));
      let headers = List.length (List.filter (fun name -> Filename.check_suffix name ".header") (Array.to_list (Sys.readdir !cache))) in
      if headers <> List.length source.files - 2 then complain (Printf.sprintf "%d headers are kept" headers))

(* A name that nobody uses is a mistake that does not end the check, and the file is not kept: the second time says it again. *)
let said_again source =
  let edit (path, text) = (path, if base path = "base" then Option.get (replaced "n × 2" "map([n], x ↦ n × 2)[0]" text) else text) in
  let after = { source with files = List.map edit source.files } in
  ignore (guarded (fun () -> said ~keep:0 after));
  if is_good (compare_one "a name that nobody uses, twice" after) then complain after "a name that nobody uses, twice" "this has a mistake"

(* What is said about a file has to name this file, and not the one where the same text stood before. *)
let swapped one two source =
  let text name = List.find_map (fun (path, text) -> if base path = name then Some text else None) source.files in
  match (text one, text two) with
  | Some first, Some second -> Some { source with files = List.map (fun (path, text) -> (path, if base path = one then second else if base path = two then first else text)) source.files }
  | _ -> None

(* The same texts at another place, each time and not only when the random changes come to it. *)
let placed_otherwise source =
  let one (name, change) =
    ignore (guarded (fun () -> said ~keep:0 source));
    match change source with Some other -> ignore (compare_one name other) | None -> complain source name "this program has nothing to change"
  in
  List.iter one [ ("another folder, once", moved); ("another name for a file, once", renamed); ("two files exchanged, once", swapped "base" "middle") ]

(* A type that stands alone moves to another file, becomes private, or gets a second one of its name in a file that nobody uses. *)
let types_moved source =
  let name file = Filename.concat (Filename.dirname source.main) (file ^ ".tes") in
  let cents = "pub type Cents ← Cents(I64)\n  Cents(a) < Cents(b) ← a < b\n  pub size(cents: Cents) → I64 ← 7\n" and shapes = List.assoc (name "shapes") source.files in
  let without = Option.get (replaced cents "" shapes) in
  let with_ files = { source with files = files @ List.filter (fun (path, _) -> not (List.mem_assoc path files)) source.files } in
  let one (title, files, good) =
    ignore (guarded (fun () -> said ~keep:0 source));
    let after = with_ (List.map (fun (file, text) -> (name file, text)) files) in
    if is_good (compare_one title after) <> good then complain after title (if good then "this has no mistake" else "this has a mistake")
  in
  List.iter one
    [
      ("a type moves to a new file", [ ("shapes", without); ("coins", cents) ], true);
      ("a type moves, and is not the same any more", [ ("shapes", without); ("coins", "pub type Cents ← Cents(String)\n") ], false);
      ("a type becomes private", [ ("shapes", Option.get (replaced "pub type Cents" "type Cents" shapes)) ], false);
      ("a second type of a name", [ ("coins", cents) ], false);
    ]

(* Only main changes, and asks for something in files that are the same as before: mid, and deep, which only mid names. Their names are made when somebody asks for the
   first of them, and each of these comes to them by another way. What `shown` gives, and whether it is good. *)
let asked source =
  let one (body, good) =
    let title = "main asks for " ^ body in
    ignore (guarded (fun () -> said ~keep:0 source));
    let changed text = let old = {|f"{length(input)}"|} in let at = Str.search_forward (Str.regexp_string old) text 0 in String.sub text 0 at ^ body ^ Str.string_after text (at + String.length old) in
    let after = { source with files = List.map (fun (path, text) -> (path, if path = source.main then changed text else text)) source.files } in
    if is_good (compare_one ~both:true title after) <> good then complain after title (if good then "this has no mistake" else "this has a mistake")
  in
  List.iter one
    [
      ({|f"{weight(self.mid.boxOf(3))} {held}"|}, true);
      ({|f"{map([1, 2], n ↦ weight(heavier(self.mid.boxOf(n), 2)))}"|}, true);
      ({|f"{self.mid.both(⟨size: 1, ..⟩, ⟨size: 2, ..⟩).marks}"|}, true);
      ({|f"{self.mid.boxOf(1) + self.mid.boxOf(2)}"|}, true);
      ({|f"{code(held.key)} {held.key}"|}, true);
      ({|f"{Box.make(⟨size: length(input), name: input, marks: []⟩)}"|}, true);
      ({|f"{Pass.make(⟨word: input⟩)}"|}, false);
      ({|f"{self.mid.cell(4)} {self.names.twice(1)} {self.deep.emptyBox} {self.deep.depth(-3)}"|}, true);
      ({|f"{self.deep.found(length(input))}"|}, true);
      ({|f"{map([Box⟨size: 1, ..⟩], weight)}"|}, true);
      ({|f"{shown(self.deep.note)}"|}, true);
      ({|f"{told(self.deep.memo)}"|}, true);
      ({|f"{self.deep.speedy(3) × self.deep.speedy(4)}"|}, true);
      ({|f"{self.deep.speedy(3) × (if input = "" then Vec⟨x: 1⟩ else Vec⟨x: 2⟩)}"|}, true);
      ({|f"{self.deep.speedy(3) + (if input = "" then Vec⟨x: 1⟩ else Vec⟨x: 2⟩)}"|}, true);
      (* Slope has a line with + for a value of it on the right, so nothing says that this is a Vec and no Point. *)
      ({|f"{self.deep.speedy(3) + (if input = "" then ⟨x: 1⟩ else ⟨x: 2⟩)}"|}, false);
      ({|f"{map(self.mid.cells, n ↦ n + 1)}"|}, true);
      ({|f"{secret(self.mid.boxOf(3))}"|}, false);
      ({|f"{Box.secret(self.mid.boxOf(3))}"|}, false);
      ({|f"{held.key.code}"|}, false);
      ({|f"{Key⟨code: 3⟩}"|}, false);
      ({|f"{Inner⟨depth: 3⟩}"|}, false);
      ({|f"{Inner.make(⟨depth: 3⟩)}"|}, false);
      ({|f"{⟨depth: 3⟩}"|}, false);
      ({|f"{⟨size: 3, name: "a", marks: []⟩}"|}, false);
      ({|f"{map([Inner⟨depth: 3⟩], weight)}"|}, false);
      ({|f"{self.mid.deep(3)} {self.deep.emptyBoxes}"|}, false);
      ({|f"{self.mid.cell(9)}"|}, false);
    ]

(* Each kept file gets the content of another one of its kind. *)
let misplaced source =
  ignore (guarded (fun () -> said ~keep:0 source));
  let all = List.map (Filename.concat !cache) (List.sort compare (Array.to_list (Sys.readdir !cache))) in
  let one kind =
    match List.filter (fun path -> Filename.check_suffix path kind) all with
    | first :: _ as paths -> let text = Build.read_file first in List.iter (fun path -> Build.write_file path text) paths
    | [] -> ()
  in
  List.iter one [ ".header"; ".facts"; ".effects"; ".rest" ];
  ignore (compare_one "kept files under other names" source)

(* Old files go once an hour; if all together is too much, the oldest ones. *)
let cleaned () =
  let folder = Filename.concat !folder "clean" in
  Sys.mkdir folder 0o755;
  let now = Unix.gettimeofday () in
  let file name days = let path = Filename.concat folder name in Build.write_file path (String.make 100 'x'); Unix.utimes path (now -. (days *. 86400.0)) (now -. (days *. 86400.0)) in
  (* Names as Kept.save makes them, d of a file that is not finished; and some that somebody else has put there. *)
  let named digit kind = String.make 32 digit ^ kind in
  let a = named 'a' ".header" and b = named 'b' ".facts" and c = named 'c' ".rest" and d = named 'd' ".rest.4711" and e = named 'e' ".effects" in
  let foreign = [ "notes.txt"; "a.header"; named 'a' ""; named 'a' ".txt"; named 'g' ".rest"; named 'a' ".rest.old"; named 'a' ".rest.1.2" ] in
  let wanted what names =
    let names = List.sort compare (names @ foreign) in
    let there = List.filter (( <> ) "cleaned") (List.sort compare (Array.to_list (Sys.readdir folder))) in
    if there <> names then (
      incr wrong;
      Printf.printf "FAILED cleaning, %s: there is %s\n" what (String.concat " " there))
  in
  List.iter (fun (name, days) -> file name days) ([ (a, 8.0); (e, 7.5); (b, 6.0); (c, 3.0); (d, 0.0) ] @ List.map (fun name -> (name, 30.0)) foreign);
  Kept.written := 0;
  List.iter
    (fun (text, wanted) ->
      if Kept.bytes_of text <> wanted then failwith ("Kept.bytes_of " ^ text))
    [ ("500MB", Some 500_000_000); (" 10 gb ", Some 10_000_000_000); ("1KB", Some 1_000); ("2TB", Some 2_000_000_000_000); ("9223372TB", None); ("0GB", None); ("-1GB", None);
      ("1.5GB", None); ("1_0GB", None); ("0x1GB", None); ("GB", None); ("500", None); ("", None); ("5GBB", None) ];
  (* The environment decides, and nothing else is asked. *)
  let limit value = Unix.putenv "TESSERA_CACHE_LIMIT" value; Kept.limit () in
  if limit "3MB" <> Ok 3_000_000 || Result.is_ok (limit "much") || Result.is_ok (limit "") then failwith "Kept.limit";
  Unix.putenv "TESSERA_CACHE_LIMIT" "4GB";
  Kept.clean folder;
  wanted "a week" [ b; c; d ];
  Kept.clean ~most_bytes:250 folder;
  wanted "not twice in an hour" [ b; c; d ];
  Kept.written := 20_000_000;
  Kept.clean ~most_bytes:250 folder;
  wanted "too much" [ d ];
  Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  Sys.rmdir folder

(* Another compiler must find nothing. *)
let other_compiler source =
  ignore (guarded (fun () -> said ~keep:0 source));
  let before = Array.length (Sys.readdir !cache) in
  let compiler = !Kept.compiler in
  Kept.compiler := lazy "another one";
  let anew () = ignore (guarded (fun () -> said ~keep:0 source)); List.map snd !Check.last in
  if List.mem false (anew ()) then complain source "another compiler" "it uses what is kept";
  if List.mem true (anew ()) || Array.length (Sys.readdir !cache) <= before then complain source "another compiler" "nothing is kept";
  Kept.compiler := compiler

(* What a check goes through, and what it keeps, for a few files and for four times as many. *)
let walks () = List.iter (fun found -> incr wrong; Printf.printf "FAILED %s\n" found) (Walks.files () @ Walks.below ())

(* ---- all rounds ---- *)

let load main =
  match Files.program ~read:Build.try_read main (Build.read_file main) with
  | Ok _, texts -> { main; files = ("library", "") :: texts }
  | Error ((pos, message) :: _), _ -> failwith (Printf.sprintf "%s:%d: %s" pos.file pos.line message)
  | Error [], _ -> assert false

let () =
  let seed = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  let programs = Array.of_list (List.map load [ "kept/src/main.tes"; "kept/src/main.tes"; "files/numbers/src/main.tes"; "files/own/src/own.tes"; "files/json/src/json.tes"; "files/hangs/src/main.tes"; "../programs/stock/src/main.tes"; "../programs/compiler/src/main.tes" ]) in
  Sys.set_signal Sys.sigvtalrm (Sys.Signal_handle (fun _ -> raise Too_long));
  (* What is the same each time runs beside the random changes. Each part gives the number of mistakes that it found. *)
  let beside i work =
    flush_all ();
    match Child.fork () with
    | 0 ->
        part := i;
        Random.init (seed + i);
        with_folder work;
        flush_all ();
        Unix._exit (min 100 !wrong)
    | pid -> pid
  in
  let changed_once k () = List.iteri (fun i change -> if i mod 2 = k then changed_once ~names:[ "base"; "side"; "middle"; "far"; "main" ] programs.(0) change) one_change in
  let others () = other_compiler programs.(0); placed_otherwise programs.(0); misplaced programs.(0); said_again programs.(0); types_moved (load "files/alone/src/main.tes"); asked (load "files/asked/src/main.tes"); hangs (load "files/hangs/src/main.tes"); cleaned (); walks () in
  let fixed = List.mapi (fun i work -> beside (i + 1) work) [ changed_once 0; changed_once 1; others ] in
  let all = List.concat_map (fun ((_, n, _) as change) -> List.init n (fun _ -> change)) changes in
  (* The large programs have less that others can see, and a version of the compiler costs 30 times as much as one of a small program. So chance decides neither
     whether they come nor how often: in each 260 versions both get 4, and in a long run 20 of each 1300, since some mistakes need many changes on top of each
     other. A quick run has none. Else a run with an unlucky seed costs three times as much as another one (bn-1u9f). They have a process of their own:
     each process may use 5 s of CPU, and on a busy PC one took more than that for all versions together (bn-3er9). *)
  let is_long = count >= 1300 in
  let large_versions, among = if is_long then (20, 1300) else (4, 260) in
  let large_chains = 2 * ((count + among - 101) / among) in
  let count_large = min count (large_chains * large_versions) in
  (* `count` versions, of the large programs or of the others: how many of each change and how many good ones, how many in all, and how many without an end. *)
  let versions ~is_large count =
    let rounds = Hashtbl.create 32 and good = ref 0 in
    let number = ref 0 in
    if count >= 1000 then seldom := 3;
    let larges = ref 0 in
    while !number < count do
      let large = if is_large then (incr larges; Some (6 + (!larges mod 2))) else None in
      let first = programs.(Option.value large ~default:(Random.int 6)) in
      let last_good = ref first and now = ref first in
      let steps = 1 + Random.int 25 and began = !number in
      let step = ref 0 in
      (* A change that does not fit is no version. Some always fit, so this ends. *)
      while (if large = None then !step < steps else !number - began < large_versions) && !number < count do
        incr step;
        let name, _, change = pick all in
        match change !now with
        | None | (exception (Not_found | Invalid_argument _)) -> ()
        | Some source ->
            incr number;
            if chance 10 then damage ();
            let answer = compare_one name source in
            let row = Option.value ~default:(0, 0) (Hashtbl.find_opt rounds name) in
            Hashtbl.replace rounds name (fst row + 1, snd row + Bool.to_int (is_good answer));
            if is_good answer then (incr good; last_good := source);
            (* That is three rounds more. *)
            if chance 30 && (large = None || is_long) then at_once "two at once" [ !now; source; !last_good ];
            (* With a mistake: often the change is taken back, as somebody would do it; else the next one comes on top. *)
            now := if is_good answer || not (chance 2) then source else !last_good;
            if (not (is_good answer)) && chance 2 then now := !last_good
      done
    done;
    (List.of_seq (Hashtbl.to_seq rounds), !good, !number, !endless)
  in
  let answer, tell = Unix.pipe () in
  let of_large () =
    (* It has tests in many files. By chance none of its versions may be compared with only the files that are needed. *)
    if count_large > 0 then (let said = guarded (fun () -> parted programs.(6); "good") in if said <> "good" then complain programs.(6) "a program as it is" said);
    versions ~is_large:true count_large
  in
  let large = beside 4 (fun () -> let said = of_large () in let out = Unix.out_channel_of_descr tell in Marshal.to_channel out (said, !files_left_out, !files_looked_at) []; close_out out) in
  Unix.close tell;
  Random.init seed;
  with_folder @@ fun () ->
  let rounds, good, number, endless = versions ~is_large:false (count - count_large) in
  let (more, good_large, number_large, endless_large), left_out, looked_at = try Marshal.from_channel (Unix.in_channel_of_descr answer) with End_of_file -> (([], 0, 0, 0), 0, 0) in
  (* Of the small programs only few have tests in more than one file. *)
  files_left_out := !files_left_out + left_out;
  files_looked_at := !files_looked_at + looked_at;
  let fixed = large :: fixed and good = good + good_large and number = number + number_large and endless = endless + endless_large in
  let of_change name = List.fold_left (fun (all, fine) (other, (a, b)) -> if other = name then (all + a, fine + b) else (all, fine)) (0, 0) (rounds @ more) in
  if count >= 1000 then List.iter (fun (name, _, _) -> let all, good = of_change name in Printf.printf "%-48s %6d, %6d good\n" name all good) changes;
  List.iter (fun pid -> match Unix.waitpid [] pid with _, Unix.WEXITED n -> wrong := !wrong + n | _ -> incr wrong; print_endline "FAILED a part ended: too much memory or time") fixed;
  Printf.printf "kept: %d versions of programs, %d good ones, %d without an end; %d wrong\n" number good endless !wrong;
  if count >= 100 && !files_left_out = 0 then (incr wrong; print_endline "FAILED no file was ever left out with its tests");
  if count >= 1000 then Printf.printf "%d tests were left out with their file, %d files were looked at\n" !files_left_out !files_looked_at;
  if not (Cost.within_limit "kept" 4.0) && count < 1000 then exit 1;
  if !wrong > 0 then exit 1
