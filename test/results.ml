(* What test programs said, so that a program that has not changed does not run again. First the native ones: the compiler still makes the text
   for Cranelift; if that is the same, and so is everything behind it, Cranelift, the linker and the program are left out.

   The evaluator is left out if nothing that it sees has changed: the checked program, the library, its own source files. That is
   more than what counts, so sometimes it runs for nothing. The same goes for the way from the checked program to the text for Cranelift, which took
   more than checking the programs and running them in the evaluator together.

   Kept in ~/.cache/tessera/tests, for all workspaces, for a day at most. TESSERA_TEST_ALL=1 (./check all) runs everything.

   Only what passed is used again. When a native program fails, nothing counts any more that ran before with the same setup,
   since the mistake may show only now and then. The program that failed runs every time for a day (after an edit only if it is native there: `natively_now` in harness.ml), and if it answers differently
   then, the tests say so. They do not fail for it: the tests themselves may have been repaired. *)

open Tessera

(* Count this up if a test does something else with a program. *)
let version = "3"

let digest = Build.digest
let setup_of ~commands ~files = Build.setup_of ~commands ~files:(version :: files)

(* TESSERA_JOINS=0, TESSERA_FLAT=0 and TESSERA_KNOWN=0 change the machine code, but neither the checked program nor a source file. And what was kept without a look at the memory
   plan says nothing to a run that asks for one. *)
let switches () = Printf.sprintf "joins %b, flat %b, known %b, plans %b" !Lower.joins !Flat.on !Known.on !Plan_check.on

(* What starts a native program and takes its answer. build.ml uses clif.ml too, but only to make what the keys know anyway: the text. *)
let runner_files = [ "build.ml"; "child.ml"; "child_stubs.c"; "dune" ]
let runner ~read = digest (List.concat_map (fun name -> [ name; read name ]) runner_files)
let setup () = digest [ version; Build.setup (); switches (); runner ~read:(fun name -> Build.read_file ("../src/" ^ name)) ]

(* ---- the evaluator ---- *)

(* The files of src/ that these consist of, from the output of ocamldep. *)
let files_of names modules =
  let uses = Hashtbl.create 64 in
  let line text =
    match String.index_opt text ':' with
    | Some i ->
        let name = Filename.remove_extension (Filename.basename (String.sub text 0 i)) in
        Hashtbl.replace uses name (List.map String.uncapitalize_ascii (String.split_on_char ' ' (String.sub text (i + 1) (String.length text - i - 1))))
    | None -> ()
  in
  List.iter line (String.split_on_char '\n' modules);
  let rec go found = function
    | [] -> List.sort compare found
    | name :: rest when List.mem name found || not (Hashtbl.mem uses name) -> go found rest
    | name :: rest -> go (name :: found) (Hashtbl.find uses name @ rest)
  in
  go [] names

(* Nothing in eval.ml or lower.ml names json.ml: it puts its functions into Derived.makers when the program starts. *)
let evaluator_files = files_of [ "eval"; "json"; "csv" ]
let maker_files = files_of [ "lower"; "machine_text"; "json"; "csv" ]

(* What makes the machine code from what Lower.run_lowered gives. No types there: so if an edit of the checker or of lower.ml leaves that as it is, the rest does too. *)
let counted_files = files_of [ "machine_text" ]

(* What stands in C belongs to the file that calls it; ocamldep does not know of it. *)
let stubs = [ ("hashtbl", "hashtbl_stubs.c"); ("outside", "rights_stubs.c"); ("child", "child_stubs.c"); ("ramp", "ramp_stubs.c") ]
let with_stubs files = files @ List.filter_map (fun name -> List.assoc_opt name stubs) files

let setup_with ~read what files = digest (version :: what :: Sys.ocaml_version :: List.concat_map (fun name -> [ name; read name ]) (with_stubs files))
let evaluator_setup ~read modules = setup_with ~read "evaluator" (evaluator_files modules)

(* `setup`: of everything behind the text for Cranelift. *)
let maker_setup ~read ~setup modules = digest [ setup; setup_with ~read "machine code" (maker_files modules) ]

let counted_setup ~read ~setup modules = digest [ setup; setup_with ~read "counted" (counted_files modules) ]
let key_of_lowered ~setup ~lowered ~inputs = digest (setup :: Marshal.to_string (lowered : Lower.lowered) [] :: inputs)

type library = { functions : (string, Typed.func) Hashtbl.t; types : Types.table; digest : string (* of both *) }

(* Everything that the checker knows of a program, with all of the library, used or not. That is the same for all programs, so its
   digest is made once. *)
let program_digest ~library:{ functions; types; digest = of_library } (program : Typed.program) =
  let own known all =
    let own = Hashtbl.fold (fun id one found -> if (match Hashtbl.find_opt known id with Some other -> other == one | None -> false) then found else (id, one) :: found) all [] in
    List.sort (fun (a, _) (b, _) -> compare a b) own
  in
  let text = Marshal.to_string (own functions program.functions, own types program.types, own (Hashtbl.create 1) program.constants, program.tests, program.file) [] in
  digest [ of_library; text ]

(* `inputs`: what the evaluator or the native program does with it. *)
let key_of_program ~setup ~program ~inputs = digest (setup :: program :: inputs)

(* With the files as they stand beside the tests. *)
let source name = Build.read_file (if name = "machine_text" then "machine_text.ml" else if Filename.check_suffix name ".c" then "../src/" ^ name else Printf.sprintf "../src/%s.ml" name)
let evaluator () = evaluator_setup ~read:source (Build.read_file "modules.txt")
let maker ~setup = maker_setup ~read:source ~setup (Build.read_file "modules.txt")
let counted ~setup = counted_setup ~read:source ~setup (Build.read_file "modules.txt")

(* Some bodies stand in a text of their own. *)
let library_for_keys ~types functions = { functions; types; digest = digest [ Marshal.to_string (functions, types) []; !Typed.stored ] }

let started = Unix.gettimeofday ()

let key ~setup ~text ~inputs = digest (setup :: text :: inputs)

(* ---- files ---- *)

let folder =
  ref @@
  let home = try Sys.getenv "HOME" with Not_found -> Filename.get_temp_dir_name () in
  let cache = match Sys.getenv_opt "XDG_CACHE_HOME" with Some folder when folder <> "" -> folder | _ -> Filename.concat home ".cache" in
  List.fold_left Filename.concat cache [ "tessera"; "tests" ]

let rec make_folder path =
  if not (Sys.file_exists path) then (
    make_folder (Filename.dirname path);
    try Unix.mkdir path 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ())

let day = 86400.0
let file name = Filename.concat !folder name

(* When it was written, if that is not too long ago. *)
let time name =
  match Unix.stat (file name) with
  | exception Unix.Unix_error _ -> None
  | found ->
      let age = Unix.gettimeofday () -. found.st_mtime in
      if age > day || age < -1.0 then None else Some found.st_mtime

(* Under another name first, since tests of several workspaces can run at the same time. *)
let write name ~time text =
  try
    make_folder !folder;
    let unfinished = Printf.sprintf "%s.%d" (file name) (Unix.getpid ()) in
    Build.write_file unfinished text;
    Unix.utimes unfinished time time;
    Sys.rename unfinished (file name)
  with Sys_error _ | Unix.Unix_error _ -> ()

(* What it cost to get an answer, in instructions: up to the start of a native program, and from there on. It is kept with the answer and counts each time that this is used. Else a
   test that is too costly passes for as long as its answer is kept, and the one who changes the compiler next pays for it: so main could not be pushed for an hour (2026-12-31). *)
type cost = { making : float; running : float }

let no_cost = { making = 0.0; running = 0.0 }

(* `all`: what the process cost, `making`: up to the start of its native program, `made`: how many functions got new machine code. Those are kept, so the next run does not
   pay for them: 8,110 took 13.5 G (2026-12-31). Else ./check all kept would count them all day. *)
let for_one_function = 1.65e6

let cost_of ~all ~making ~made =
  match making with
  | None -> { making = all; running = 0.0 }
  | Some making -> { making; running = Float.max 0.0 (all -. making -. (for_one_function *. float_of_int made)) }

(* For an answer that is found only after its program was made once more: this run has paid for that. *)
let but_made (before : cost) = { before with making = 0.0 }

(* A text with its digest in front, so that a damaged file is noticed. *)
let to_text ?(cost = no_cost) (outcomes : Eval.outcome list) =
  let one (o : Eval.outcome) = Printf.sprintf "%d %d %d\n%s%s" o.code (String.length o.out) (String.length o.err) o.out o.err in
  let body = Printf.sprintf "%.0f %.0f\n%s" cost.making cost.running (String.concat "" (List.map one outcomes)) in
  Digest.to_hex (Digest.string body) ^ body

let of_text text : (Eval.outcome list * cost) option =
  let rec go i found =
    if i = String.length text then List.rev found
    else
      let line = String.index_from text i '\n' in
      match List.map int_of_string (String.split_on_char ' ' (String.sub text i (line - i))) with
      | [ code; out; err ] ->
          let next = line + 1 + out + err in
          go next ({ Eval.code; out = String.sub text (line + 1) out; err = String.sub text (line + 1 + out) err } :: found)
      | _ -> failwith "damaged"
  in
  try
    let body = String.sub text 32 (String.length text - 32) in
    if Digest.to_hex (Digest.string body) <> String.sub text 0 32 then None
    else
      let line = String.index body '\n' in
      let cost = Scanf.sscanf (String.sub body 0 line) "%f %f%!" (fun making running -> { making; running }) in
      Some (go (32 + line + 1) [], cost)
  with Invalid_argument _ | Not_found | Failure _ | End_of_file | Scanf.Scan_failure _ -> None

let read name = if time name = None then None else try of_text (Build.read_file (file name)) with Sys_error _ | End_of_file -> None

(* ---- what the tests use ---- *)

let has_failed key = time (key ^ ".answer") <> None

(* TESSERA_TEST_KEPT: all tests, also those that are left out after an edit, but with what is kept. ./check all kept, for landings that change neither the compiler nor the tests. *)
let runs_all () = Sys.getenv_opt "TESSERA_TEST_ALL" <> None && Sys.getenv_opt "TESSERA_TEST_KEPT" = None

let find_with_cost ~setup key =
  if runs_all () || has_failed key then None
  else
    match (time key, time (setup ^ ".failed")) with
    | None, _ -> None
    | Some passed, Some failed when passed <= failed -> None
    | _ -> read key

let find ~setup key = Option.map fst (find_with_cost ~setup key)

(* Under which keys an answer is kept that has just been given. A program that failed within the last day runs each time, and only its text says which one that is:
   under the others it would count again after it passed once. *)
let keys_to_keep key others = if has_failed key then [ key ] else key :: others

(* It counts from the start of these tests: what fails meanwhile makes it worthless. *)
let passed ?(time = started) ?cost key outcomes = write key ~time (to_text ?cost outcomes)

(* `answer`: of the program that failed, if it gave one. *)
let failed ~setup answer =
  let now = Unix.gettimeofday () in
  write (setup ^ ".failed") ~time:now "";
  Option.iter (fun (key, outcomes) -> write (key ^ ".answer") ~time:now (to_text outcomes)) answer

(* The programs that failed in one process. More than ten say that the compiler is broken, or this run, and not that one of them answers differently now and then. On
   2026-12-30 such a run marked 104 good ones, and for a day they ran each time, in all workspaces (bn-3lq4). *)
let failed_together ~setup answers =
  failed ~setup None;
  if List.length answers <= 10 then List.iter (fun answer -> failed ~setup (Some answer)) answers

(* For a program that failed within the last day: does it answer differently now? Says it once for each change. *)
let note_change name key outcomes =
  let answer = key ^ ".answer" in
  match (read answer, time answer) with
  | Some (before, _), Some at when before <> outcomes ->
      write answer ~time:at (to_text outcomes);
      Printf.printf
        "note: %s failed before, and now the same machine code gives another answer. If neither the tests nor the machine were the reason, \
         look for a mistake that shows only now and then.\n%!"
        name;
      true
  | _ -> false

(* ---- how much the suite may cost ---- *)

(* Bob on 2026-12-28 and 2026-12-29: 4 s of CPU, and 8 s if every program has to run again. That is so for ./check all, and where nothing
   that is kept fits: the first run of all, or the first one with another compiler. Bob, the same day: where only a part has to run again it is that part of
   the 4 s more, in whole seconds: most changes of the compiler leave a few programs as they were.

   Each compiler gets the 8 s once. `by` stands for everything that decides what the programs do: the tests with the compiler in them, and
   the setup. A run of all programs is noted under it. If the same tests come again and still find nothing, then the keys are wrong or
   nothing can be kept, and that is no reason for more time. After a failure what ran before does not count, so then it is one. *)
let limit ~setup ~by ~programs ~unchanged =
  if Sys.getenv_opt "TESSERA_TEST_ALL" <> None then (8.0, "everything was asked for")
  else
    let again = programs - unchanged in
    let more = if programs = 0 then 0.0 else Float.round (4.0 *. float_of_int again /. float_of_int programs) in
    if more = 0.0 then (4.0, "few programs had to run again")
    else
      (* Only here: to read the tests with the compiler in them costs 98 M instructions. *)
      let note = digest [ "everything ran"; setup; Lazy.force by ] in
      let before = match (time note, float_of_string_opt (Build.read_file (file note))) with
        | Some ended, Some began when ended < started -> Some began
        | _ -> None
        | exception (Sys_error _ | End_of_file) -> None
      in
      match (before, time (setup ^ ".failed")) with
      | Some began, failed when Option.value failed ~default:0.0 < began -> (4.0, Printf.sprintf "%d of %d programs ran again, but the same tests have run them before: why was nothing kept?" again programs)
      | _ ->
          write note ~time:(Unix.gettimeofday ()) (Printf.sprintf "%.6f" started);
          (4.0 +. more, Printf.sprintf "the first run with this compiler, and %d of %d programs had to run again" again programs)

(* At most once an hour, since after a day of work there are 60,000 files, and each run would look at all of them. *)
let forget_old () =
  let last = "forgotten" in
  if Option.fold ~none:true ~some:(fun at -> Unix.gettimeofday () -. at > 3600.0) (time last) then (
    let names = try Sys.readdir !folder with Sys_error _ -> [||] in
    Array.iter (fun name -> if time name = None then try Sys.remove (file name) with Sys_error _ -> ()) names;
    write last ~time:(Unix.gettimeofday ()) "")
