(* Which tests of a program tessera test leaves out: src/unchanged.ml. test/affected.ml tries it with thousands of random changes. *)

open Tessera

type check = string -> got:string -> wanted:string -> unit

let program text =
  match Files.program ~read:Build.try_read "p.tes" text with
  | Ok program, _ -> program
  | Error ((pos, message) :: _), _ | (exception Syntax.Mistake (pos, message)) -> failwith (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
  | Error [], _ -> assert false

let keys text =
  let { Lower.tests; functions; _ } = Lower.all_tests (program text) in
  Unchanged.keys ~setup:"" functions (List.map (fun (test : Lower.test) -> test.work) tests)

(* unchanged.txt: a program, and below it changes: -- OLD >> NEW: for each test whether it has to run. \n is a new line. *)
let after_a_change text line =
  let cut separator text =
    match Str.bounded_split_delim (Str.regexp_string separator) text 2 with [ a; b ] -> (a, b) | _ -> failwith ("no " ^ separator ^ " in " ^ line)
  in
  let lines text = Str.global_replace (Str.regexp_string "\\n") "\n" text in
  let old, rest = cut " >> " line in
  let at = Str.search_backward (Str.regexp ": [-run ]+$") rest (String.length rest) in
  let new_ = String.sub rest 0 at and wanted = String.sub rest (at + 2) (String.length rest - at - 2) in
  let before, behind = cut (lines old) text in
  let changed = before ^ lines new_ ^ behind in
  let said = List.map2 (fun a b -> if a <> None && a = b then "-" else "run") (keys text) (keys changed) in
  (String.concat " " said, wanted)

let changes (check : check) entries =
  List.iter
    (fun (name, text, lines) ->
      List.iter
        (fun line ->
          let got, wanted = try after_a_change text line with Failure why -> (why, "") | Not_found -> ("no answer behind it", "") in
          check (Printf.sprintf "%s: %s" name line) ~got ~wanted)
        (String.split_on_char '\n' lines))
    entries

(* What nobody knows always runs. *)
let unknown (check : check) =
  let open Core in
  let f body = { name = "f"; params = []; results = [ Raw ]; body } in
  let has work functions = if Unchanged.keys ~setup:"" functions [ work ] = [ None ] then "runs" else "has a key" in
  check "a test that reads a file of its own disk" ~got:(has (Runtime ("fs_load", [ Str "a" ], nowhere)) []) ~wanted:"has a key";
  check "a test that reads a variable" ~got:(has (Runtime ("env_values", [ Str "a" ], nowhere)) []) ~wanted:"runs";
  check "a test that reaches a function that reads a variable" ~got:(has (Call ("f", [], nowhere.pos)) [ f (Runtime ("env_values", [ Str "a" ], nowhere)) ]) ~wanted:"runs";
  check "a test that hands such a function on" ~got:(has (Closure ("f", [], nowhere)) [ f (Let (1, Runtime ("env_values", [], nowhere), Int 1L)) ]) ~wanted:"runs";
  check "something new in the runtime" ~got:(has (Runtime ("invented", [], nowhere)) []) ~wanted:"runs";
  check "a test that reads nothing" ~got:(has (Call ("f", [], nowhere.pos)) [ f (Int 1L) ]) ~wanted:"has a key";
  let key setup = Unchanged.keys ~setup [] [ Int 1L ] in
  check "another compiler" ~got:(string_of_bool (key "a" = key "b")) ~wanted:"false";
  (* Whoever gives the runtime something new says here or in Unchanged.only_arguments what it is. *)
  let _, functions = Lazy.force !Check.library_now in
  let others (id, (f : Typed.func)) = if f.body = None && not (Unchanged.only_arguments (String.map (fun c -> if c = '.' then '_' else c) id)) then Some id else None in
  let compiler = [ ".compare"; ".hash"; ".impossible"; ".randomBelow"; ".randomOf"; ".failed"; ".shown"; ".randomOfLength"; ".stop"; "Array.at"; "Array.hasMadeOrder"; "Array.isPlain"; "Array.takeOut"; "Array.length"; "Array.product"; "Array.sum"; "F64.bits"; "F64.exp"; "F64.from"; "F64.ofBits"; "F64.pow"; "F64.root"; "F64.whole"; "I64.bitAnd"; "I64.pow"; "I64.quotient"; "I64.remainder"; "I64.shiftRight"; "Rune.codePoint"; "Rune.of"; "Stream.hide"; "Stream.open"; "String.byteLength" ] in
  let from_types = [ "Json.read"; "Json.write"; "csv.cellsOf"; "csv.columnsOf"; "csv.readRow"; "csv.wrongCells" ] in
  let outside = [ "cli.args"; "env.values"; "io.write"; "random.system"; "time.look"; "time.rest"; "process.open"; "process.shown"; "process.all"; "process.code"; "process.errors"; "process.heldBack" ] in
  let known = compiler @ from_types @ outside in
  check "functions of the library without a body, neither here nor in Unchanged.only_arguments"
    ~got:(String.concat " " (List.sort compare (List.filter (fun id -> not (List.mem id known)) (List.filter_map others (List.of_seq (Hashtbl.to_seq functions))))))
    ~wanted:""

(* ---- what is kept ---- *)

let remove = Own_folder.remove

(* Each command asks for the digests of these. After an edit, and in a new workspace, they are so new that the commands would not keep them: 3 G instructions for each
   kind of command. But dune is done with them. The tests ask for that of their own program. *)
let digested () =
  let of_rust name = Filename.concat (Lazy.force Build.backend) name in
  let one path = ignore (Build.file_digest ~settled:true path); Build.read_file (Build.digest_file (Unix.stat path)) in
  List.map (fun path -> (path, one path)) ("/proc/self/exe" :: "../bin/main.exe" :: List.map of_rust ("tessera-object" :: Build.for_the_linker))

(* `work` with a cache of its own, but with these digests, so that no command reads the Rust parts again. *)
let with_cache work =
  let digests = digested () in
  let before = Option.value ~default:"" (Sys.getenv_opt "XDG_CACHE_HOME") in
  let folder = Own_folder.make "cache" in
  Unix.putenv "XDG_CACHE_HOME" folder;
  Build.make_folder (Build.cache_folder "digests");
  List.iter (fun (path, text) -> Build.write_file (Build.digest_file (Unix.stat path)) text) digests;
  Fun.protect ~finally:(fun () -> Unix.putenv "XDG_CACHE_HOME" before; remove folder) (fun () -> work (Filename.concat folder "tessera/passed"))

let old_digests (check : check) =
  with_cache @@ fun cache ->
  let folder = Build.cache_folder "digests" in
  let before = Array.length (Sys.readdir folder) in
  let put name days = let path = Filename.concat folder name and time = Unix.gettimeofday () -. (days *. 86400.0) in Build.write_file path "x"; Unix.utimes path time time in
  let a = String.make 32 'a' and b = String.make 32 'b' in
  List.iter (fun (name, days) -> put name days) [ (a, 1.5); (a ^ ".4711", 3.0); (b, 0.5); ("notes.txt", 9.0); (a ^ ".old", 9.0) ];
  let file = Filename.concat (Filename.dirname cache) "large" in
  Build.write_file file "some text";
  ignore (Build.file_digest ~settled:true file);
  let is_there name = Sys.file_exists (Filename.concat folder name) in
  check "digests of files: those of yesterday go, and nothing else"
    ~got:(Printf.sprintf "%b %b, %b %b %b, %d" (is_there a) (is_there (a ^ ".4711")) (is_there b) (is_there "notes.txt") (is_there (a ^ ".old")) (Array.length (Sys.readdir folder) - before))
    ~wanted:"false false, true true true, 4"

let kept (check : check) =
  with_cache @@ fun folder ->
  (* A test that passed with the compiler set in one way has said nothing of the others. *)
  let set switch = let before = !switch in Fun.protect ~finally:(fun () -> switch := before) (fun () -> switch := not before; Unchanged.setup ()) in
  check "the setup of the tests knows how the compiler is set" ~wanted:"4"
    ~got:(string_of_int (List.length (List.sort_uniq compare (Unchanged.setup () :: List.map set [ Flat.on; Known.on; Plan_check.on ]))));
  let key i = Digest.string (string_of_int i) in
  let known all = String.concat "" (List.map (fun passed -> if passed then "+" else "-") (Unchanged.passed (List.map Option.some all))) in
  let one = key 1 and two = key 2 in
  check "nothing is known at first" ~got:(known [ one; two ]) ~wanted:"--";
  Unchanged.note [ (one, true); (two, false) ];
  check "what passed is known, what failed is not" ~got:(known [ one; two ]) ~wanted:"+-";
  check "a test without a key" ~got:(string_of_bool (Unchanged.passed [ None ] = [ false ])) ~wanted:"true";
  Unchanged.note [ (one, false) ];
  check "nor what failed later" ~got:(known [ one ]) ~wanted:"-";
  (* The keys of files, for whose tests nobody asks one by one. *)
  let of_files () = Unchanged.setup_of_files "" in
  let after results = let before = of_files () in Unchanged.note results; if of_files () = before then "the same" else "others" in
  let passes = after [ (one, true) ] in
  let fails = after [ (one, false) ] in
  let again = after [ (one, false); (two, true) ] in
  check "a test that passed before and fails: then no file counts as passed" ~got:(String.concat ", " [ passes; fails; again ]) ~wanted:"the same, others, the same";
  Unchanged.note [ (one, true); (one, false); (one, true) ];
  check "nor what passed and failed" ~got:(known [ one ]) ~wanted:"-";
  Unchanged.note [ (one, true) ];
  let file = Unchanged.file folder one.[0] in
  let text = Build.read_file file in
  let damaged = List.concat (List.init (String.length text) (fun i -> [ String.sub text 0 i; String.mapi (fun k c -> if k = i then Char.chr (Char.code c lxor 1) else c) text ])) in
  let after text = Build.write_file file text; known [ one ] in
  check "a damaged file" ~got:(String.concat "" (List.sort_uniq compare (List.map after damaged))) ~wanted:"-";
  check "the same file, whole" ~got:(after text) ~wanted:"+";
  let at time = Unchanged.write file (Hashtbl.of_seq (List.to_seq [ (one, time) ])); known [ one ] in
  let now = Unix.gettimeofday () in
  check "from yesterday, from last week, from tomorrow" ~got:(at (now -. Unchanged.day) ^ at (now -. (7.1 *. Unchanged.day)) ^ at (now +. Unchanged.day)) ~wanted:"+--";
  let many = Hashtbl.of_seq (Seq.init 3000 (fun i -> (key i, now -. float_of_int i))) in
  Unchanged.write file many;
  check "the newest stay" ~got:(string_of_int (Hashtbl.length (Unchanged.read file)) ^ known [ one ]) ~wanted:"2000+";
  (* Eight at once, each with keys of its own for the same files. *)
  let start i = match Child.fork () with 0 -> Unchanged.note (List.init 100 (fun k -> (key ((1000 * i) + k), true))); Unix._exit 0 | pid -> pid in
  List.iter (fun pid -> ignore (Unix.waitpid [] pid)) (List.init 8 start);
  let all = List.concat (List.init 8 (fun i -> List.init 100 (fun k -> key ((1000 * i) + k)))) in
  check "several at once lose nothing" ~got:(known all) ~wanted:(String.make 800 '+');
  Build.write_file (Filename.concat folder "aa.123") "left behind";
  Unix.chmod folder 0o500;
  let new_ = key 9999 in
  Unchanged.note [ (new_, true) ];
  check "a folder that cannot be written" ~got:(known [ new_ ]) ~wanted:"-";
  Unix.chmod folder 0o700;
  Unchanged.note [ (new_, true) ];
  check "what an ended process left behind" ~got:(string_of_bool (Sys.file_exists (Filename.concat folder "aa.123"))) ~wanted:"false"

(* ---- the hints of check ---- *)

(* They are kept with the files, which look into each other. *)
let hints (check : check) =
  with_cache @@ fun _ ->
  let third = "pub third(n: I64) → Array I64 ← take([1], n)\n" in
  (* `least` has no pub, so what others can see of this file is the same after a change in it. *)
  let other limit =
    Printf.sprintf "pub other(n: I64) → I64\n  requires n > 3\n  ← n\npub more(n: I64) → (m: I64)\n  ensures m > least(n)\n  ← least(n) + 1\nleast(n: I64) → (l: I64)\n  ensures l ≥ %d\n  ← max(n, 9)\n" limit
  in
  let look ?(asked = true) ~main limit =
    let found = ref [] in
    let on_call (c : Proven.call) = if not c.is_proven then found := Printf.sprintf "%s:%d" c.at.file c.at.line :: !found in
    let read = function "third.tes" -> Ok third | "other.tes" -> Ok (other limit) | _ -> Error "no such file" in
    match Files.program ~keep:0 ~wanted:Mistakes ?on_call:(if asked then Some on_call else None) ~package:Manifest.somewhere ~read "main.tes" main with
    | Ok _, _ -> String.concat " " (List.rev !found)
    | Error _, _ -> "refused"
  in
  let good = "third.tes:1" and both = "third.tes:1 main.tes:3" in
  let main_of text = "\n\n" ^ text in
  let main = main_of "f(n: I64) → I64 ← length(self.third.third(n)) + self.other.other(self.other.more(n))\n" in
  check "hints" ~got:(look ~main 3) ~wanted:good;
  check "hints that were kept" ~got:(look ~main 3) ~wanted:good;
  check "hints after a change in another file" ~got:(look ~main 2) ~wanted:both;
  check "and back" ~got:(look ~main 3) ~wanted:good;
  (* Nobody has asked for the hints of this one yet, only for those of third.tes. Then half of what is kept of other.tes is gone. *)
  let main = main_of "f(n: I64) → I64 ← length(self.third.third(n)) + self.other.other(1 + self.other.more(n))\n" in
  ignore (look ~asked:false ~main 0);
  let folder = Build.cache_folder "checked" in
  Array.iter (fun name -> if Filename.check_suffix name ".rest" then Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  check "each hint once, though something is lost" ~got:(look ~main 0) ~wanted:both;
  (* Lengths and limits in types hang on the signatures of other files, also on those without pub, and not on their bodies. *)
  let limits ?(least = 3) ?(body = "n") () =
    let other =
      Printf.sprintf "pub need(n: I64[4..]) → I64 ← %s\npub more(n: I64) → (m: I64)\n  ensures m > least(n)\n  ← least(n) + 1\nleast(n: I64) → (l: I64)\n  ensures l ≥ %d\n  ← max(n, 9)\n" body least
    in
    Proven.limits_asked := 0;
    match Files.program ~keep:0 ~wanted:Mistakes ~package:Manifest.somewhere ~read:(function "other.tes" -> Ok other | _ -> Error "no such file") "main.tes" "f(n: I64) → I64 ← self.other.need(self.other.more(n))\n" with
    | Ok _, _ -> Printf.sprintf "%d asked" !Proven.limits_asked
    | Error _, _ -> "refused"
  in
  let first = limits () in
  let again = limits () in
  let body = limits ~body:"n + n" () in
  let least = limits ~least:2 () in
  check "limits: new, kept, a body in the other file, a signature there, and back" ~got:(String.concat "; " [ first; again; body; least; limits () ]) ~wanted:"1 asked; 0 asked; 0 asked; refused; 0 asked";
  (* The new states that are dropped: not asked for, then new, then kept. *)
  let state = "pub type State ← ⟨at: I64⟩\npub next(s: State) → (I64, State) ← (s.at, ⟨at: s.at + 1⟩)\npub f(s: State) → I64 ←\n  (n, _) ← next(s)\n  n + s.at\n" in
  let drops ?(asked = true) main =
    let found = ref [] in
    let on_dropped (one : Dropped.t) = found := Printf.sprintf "%s:%d %d" one.at.file one.at.line one.used.line :: !found in
    ignore (Files.program ~keep:0 ~wanted:Mistakes ?on_dropped:(if asked then Some on_dropped else None) ~package:Manifest.somewhere ~files:(fun () -> [ "state.tes" ]) ~read:(function "state.tes" -> Ok state | _ -> Error "no such file") "main.tes" main);
    String.concat ", " (List.rev !found)
  in
  let main = "\ng(s: State) → I64 ←\n  (n, _) ← self.state.next(s)\n  n + s.at\n" in
  let not_asked = drops ~asked:false main in
  let all = "state.tes:4 5, main.tes:3 4" in
  check "dropped states: not asked, new, kept" ~got:(String.concat "; " [ not_asked; drops main; drops main ]) ~wanted:(String.concat "; " [ ""; all; all ]);
  let main = main ^ "h(n: I64) → I64 ← n\n" in
  ignore (drops ~asked:false main);
  Array.iter (fun name -> if Filename.check_suffix name ".effects" then Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  check "each dropped state once, though something is lost" ~got:(drops main) ~wanted:all

(* ---- the command ---- *)

type tessera = ?check:bool -> string list -> wanted:string -> unit

(* Both get a cache of their own, and put their files beside it. *)
let command (tessera : tessera) (check : check) cache =
  let folder = Filename.dirname cache in
  let folder = Packages.into folder in
  let main = Filename.concat folder "main.tes" and other = Filename.concat folder "steps.tes" in
  let write ?(double = "n × 2") ?(more = "") () =
    Build.write_file other (Printf.sprintf "pub double(n: I64) → I64 ← %s\npub half(n: I64) → I64 ← quotient(n, 2)\n%s\ntest half\n  \"a\": 4 ⇒ 2\n" double more);
    Build.write_file main "\n\ntest \"double\"\n  assert self.steps.double(2) = 4\n\ntest \"both\"\n  assert self.steps.half(self.steps.double(3)) = 3\n"
  in
  write ();
  tessera [ "test"; main ] ~wanted:"3 tests run, 0 failed\n(code 0)";
  tessera [ "test"; main ] ~wanted:"0 tests run, 0 failed; 3 unchanged since they passed\n(code 0)";
  tessera [ "test"; main; "--all" ] ~wanted:"3 tests run, 0 failed\n(code 0)";
  write ~double:"n × 3" ();
  let wrong =
    "FAILED \"double\"\n  line 4: this does not hold: 6 = 4\nFAILED \"both\"\n  line 7: this does not hold: 4 = 3\n2 tests run, 2 failed; 1 unchanged since they passed\n(code 1)"
  in
  tessera [ "test"; main ] ~wanted:wrong;
  tessera [ "test"; main ] ~wanted:wrong;
  (* Back to what passed before, and lines that move. *)
  write ~more:"# more\n\n" ();
  tessera [ "test"; main ] ~wanted:"0 tests run, 0 failed; 3 unchanged since they passed\n(code 0)";
  check "one cache" ~got:(string_of_bool (Sys.file_exists (Filename.concat cache "lock"))) ~wanted:"true"

(* A process starts another one, and that a program; the first one is killed. Then all are gone, within a second. *)
let ended_together (check : check) =
  with_cache @@ fun cache ->
  let said = Filename.concat (Filename.dirname (Filename.dirname cache)) "pid" in
  let first =
    match Unix.fork () with
    | 0 ->
        (match Child.fork () with
        | 0 -> ignore (Build.execute "/bin/sh" [ "-c"; "echo $PPID $$ > " ^ Filename.quote (said ^ ".new") ^ "; mv " ^ Filename.quote (said ^ ".new") ^ " " ^ Filename.quote said ^ "; exec sleep 20" ])
        | second -> ignore (Unix.waitpid [] second));
        Unix._exit 0
    | pid -> pid
  in
  let rec within seconds test = test () || (seconds > 0.0 && (Unix.sleepf 0.002; within (seconds -. 0.002) test)) in
  if not (within 10.0 (fun () -> Sys.file_exists said)) then check "a program starts" ~got:"no" ~wanted:"yes"
  else
    let pids = List.map int_of_string (String.split_on_char ' ' (String.trim (Build.read_file said))) in
    (* Nobody may have asked yet how a process ended that is only waiting for that. *)
    let runs pid =
      match Build.try_read (Printf.sprintf "/proc/%d/stat" pid) with
      | Ok text -> String.length text > 0 && text.[String.rindex text ')' + 2] <> 'Z'
      | Error _ -> false
    in
    let before = List.filter runs pids in
    Unix.kill first Sys.sigkill;
    ignore (Unix.waitpid [] first);
    (* On a busy PC a second was not always enough. *)
    let gone = within 5.0 (fun () -> not (List.exists runs pids)) in
    let left = List.filter runs pids in
    (* One of them can end right now. *)
    List.iter (fun pid -> try Unix.kill pid Sys.sigkill with Unix.Unix_error (Unix.ESRCH, _, _) -> ()) left;
    check "what a killed process has started ends with it" ~got:(Printf.sprintf "%d ran, %d go on" (List.length before) (if gone then 0 else List.length left)) ~wanted:"2 ran, 0 go on";
    let limit seconds = String.trim (Build.execute ~seconds "/bin/sh" [ "-c"; "ulimit -t" ]).out in
    (* The suite has a lower limit than 60 itself. *)
    check "and it has a limit of CPU time, never a higher one than before" ~got:(limit 2 ^ if limit 1000000 = limit 0 then ", the same" else ", higher") ~wanted:"2, the same"

(* Agents run programs under a limit of time that ends only `tessera run`. A program without an end, and one that waits for input. *)
let run_ends (check : check) =
  let folder = Own_folder.make "ends" in
  Fun.protect ~finally:(fun () -> remove folder) @@ fun () ->
  let main = Filename.concat folder "main.tes" and temporary = Filename.concat folder "temporary" in
  Sys.mkdir temporary 0o700;
  (* As if one had been killed while it was building. *)
  let own = Filename.concat temporary (Printf.sprintf "tessera-%d" (Unix.getuid ())) in
  Sys.mkdir own 0o700;
  let left = Filename.concat own "run-123abc" in
  Sys.mkdir left 0o700;
  Build.write_file (Filename.concat left "program") "";
  Build.write_file main
    "loop(n: I64) → I64 ← if n < 0 then n else loop(if n > 1000 then 0 else n + 1)\n\nmain() → Result Unit IOError\n  uses args, fs.read, stdout\n  ←\n\
    \  std.io.print(\"started\")?\n  text ← if length(std.cli.args()) = 1 then std.fs.readText(\"/dev/stdin\")? else f\"{loop(1)}\"\n  std.io.print(text)\n";
  let start (name, words, signal, whole_group) =
    let from, input = Unix.pipe ~cloexec:true () and output, into = Unix.pipe ~cloexec:true () in
    match Child.fork () with
    | 0 ->
        (* As a shell does, so that Ctrl-C can be sent to all that belongs to this command. *)
        ignore (Unix.setsid ());
        (* A shell lets what it starts with & ignore this, and that is inherited. *)
        Sys.set_signal Sys.sigint Sys.Signal_default;
        Unix.putenv "TMPDIR" temporary;
        Unix.dup2 ~cloexec:false from Unix.stdin;
        Unix.dup2 ~cloexec:false into Unix.stdout;
        Unix.execv "../bin/main.exe" (Array.of_list ("tessera" :: "run" :: main :: words))
    | pid ->
        Unix.close from;
        Unix.close into;
        (name, signal, whole_group, pid, input, Unix.in_channel_of_descr output)
  in
  let finish (name, signal, whole_group, pid, input, output) =
    let first = Option.value ~default:"nothing" (In_channel.input_line output) in
    (* Who has no processes of its own passes nothing on: the signal reaches the program once. *)
    let others = match Build.try_read (Printf.sprintf "/proc/%d/task/%d/children" pid pid) with Ok "" -> "alone" | Ok _ -> "with others" | Error why -> why in
    Unix.kill (if whole_group then -pid else pid) signal;
    let _, status = Unix.waitpid [] pid in
    let rec is_gone tries =
      match Unix.kill (-pid) 0 with
      | exception Unix.Unix_error (Unix.ESRCH, _, _) -> true
      | () -> tries > 0 && (Unix.sleepf 0.01; is_gone (tries - 1))
    in
    let gone = is_gone 100 in
    if not gone then Unix.kill (-pid) Sys.sigkill;
    let rest = In_channel.input_all output in
    close_in output;
    Unix.close input;
    let ended = match status with Unix.WSIGNALED n when n = signal -> "by this signal" | Unix.WSIGNALED n -> Printf.sprintf "by signal %d" n | Unix.WEXITED n | Unix.WSTOPPED n -> Printf.sprintf "code %d" n in
    check ("tessera run ends with its program: " ^ name) ~got:(String.concat ", " [ first ^ rest; others; ended; (if gone then "gone" else "goes on") ]) ~wanted:"started, alone, by this signal, gone"
  in
  (* One after the other: those without an end count in what the tests cost, for as long as they run. *)
  List.iter
    (fun one -> finish (start one))
    [
      ("TERM", [], Sys.sigterm, false);
      ("INT, waiting for input", [ "--"; "input" ], Sys.sigint, false);
      ("KILL, waiting for input", [ "--"; "input" ], Sys.sigkill, false);
      ("Ctrl-C", [], Sys.sigint, true);
    ];
  check "tessera run leaves no files behind" ~got:(String.concat " " (List.concat_map (fun folder -> Array.to_list (Sys.readdir folder)) [ temporary; own ])) ~wanted:(Filename.basename own)

(* std.fs.writeText where the system has files without a name: whoever is killed while it writes a new file leaves nothing. Nearly all of the time of this
   program goes into writing. If all of these kills hit the rest of it, the test sees nothing, but it does not fail without a reason. *)
let killed_while_it_writes (check : check) =
  let folder = Own_folder.make "killed" in
  Fun.protect ~finally:(fun () -> remove folder) @@ fun () ->
  let main = Filename.concat folder "main.tes" and program = Filename.concat folder "program" and inside = Filename.concat folder "inside" in
  Sys.mkdir inside 0o700;
  Build.write_file main
    "again(text: String, n: I64) → Result Unit IOError\n  uses fs, stdout\n  ←\n  std.fs.writeText(\"new\", text)?\n  std.fs.remove(\"new\")?\n\
    \  if n = 1 then std.io.print(\"started\")? else ()\n  again(text, n + 1)\n\ndoubled(text: String, n: I64) → String ← if n = 0 then text else doubled(f\"{text}{text}\", n - 1)\n\n\
    main() → Result Unit IOError\n  uses fs, stdout\n  ← again(doubled(\"01234567\", 20), 0)\n";
  let made = Build.execute ~seconds:60 "../bin/main.exe" [ "build"; main; "-o"; program ] in
  if made.code <> 0 then failwith (made.out ^ made.err);
  (* AS=no_unnamed: a disk that has no files without a name. AS=no_proc: there is no /proc. AS=bad_close: a disk that says only when a file is closed that it
     is full. AS=ask: code 7 if the disk of these tests has no files without a name. *)
  let source = Filename.concat folder "disk.c" and other_disk = Filename.concat folder "disk.so" in
  Build.write_file source
    "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <errno.h>\n#include <fcntl.h>\n#include <stdarg.h>\n#include <stdlib.h>\n#include <string.h>\n#include <unistd.h>\n\
     static int as(const char *what) { const char *is = getenv(\"AS\"); return is && !strcmp(is, what); }\n\
     int open(const char *path, int flags, ...) {\n  va_list rest; va_start(rest, flags); int rights = va_arg(rest, int); va_end(rest);\n\
    \  int unnamed = (flags & O_TMPFILE) == O_TMPFILE;\n  if (unnamed && as(\"no_unnamed\")) { errno = EOPNOTSUPP; return -1; }\n\
    \  int file = openat(AT_FDCWD, path, flags, rights);\n  if (unnamed && file < 0 && as(\"ask\")) _exit(7);\n  return file;\n}\n\
     int linkat(int a, const char *b, int c, const char *d, int e) {\n  static int (*real)(int, const char *, int, const char *, int);\n\
    \  if (as(\"no_proc\")) { errno = ENOENT; return -1; }\n  if (!real) real = dlsym(RTLD_NEXT, \"linkat\");\n  return real(a, b, c, d, e);\n}\n\
     int close(int file) {\n  static int (*real)(int);\n  if (!real) real = dlsym(RTLD_NEXT, \"close\");\n  int code = real(file);\n\
    \  if (as(\"bad_close\")) { errno = ENOSPC; return -1; }\n  return code;\n}\n";
  let ran = Build.execute "cc" [ "-shared"; "-fPIC"; "-o"; other_disk; source ] in
  if ran.code <> 0 then failwith ran.err;
  let once ?(limit = "") disk =
    let ran = Build.execute "/bin/sh" [ "-c"; Printf.sprintf "cd %s && %s AS=%s LD_PRELOAD=%s %s" (Filename.quote inside) limit disk (Filename.quote other_disk) (Filename.quote program) ] in
    String.concat " " (String.trim ran.err :: Printf.sprintf "(code %d)" ran.code :: Array.to_list (Sys.readdir inside))
  in
  let too_large = once ~limit:"ulimit -f 64 &&" in
  let asked = too_large "ask" in
  let has_unnamed = not (String.starts_with ~prefix:" (code 7)" asked) in
  if has_unnamed then check "a file that is half written goes" ~got:asked ~wanted:"Failed(\"File too large\") (code 1)";
  check "a file that is half written goes, on a disk where it has a name" ~got:(too_large "no_unnamed") ~wanted:"Failed(\"File too large\") (code 1)";
  check "a file that is not whole when it is closed gets no name" ~got:(once "bad_close") ~wanted:"DiskFull (code 1)";
  let kill ?disk wait =
    let input, into = Unix.pipe ~cloexec:true () in
    match Child.fork () with
    | 0 ->
        Unix.dup2 ~cloexec:false into Unix.stdout;
        Unix.chdir (if disk = None then inside else folder);
        Option.iter (fun disk -> Unix.putenv "AS" disk; Unix.putenv "LD_PRELOAD" other_disk) disk;
        Unix.execv program [| program |]
    | pid ->
        Unix.close into;
        let output = Unix.in_channel_of_descr input in
        let first = Option.value ~default:"nothing" (In_channel.input_line output) in
        Unix.sleepf wait;
        Unix.kill pid Sys.sigkill;
        ignore (Unix.waitpid [] pid);
        close_in output;
        first
  in
  if has_unnamed then (
    let said = List.map (fun wait -> kill wait) [ 0.0; 0.001; 0.002; 0.003; 0.005; 0.007 ] in
    let left = List.filter (fun name -> name <> "new") (Array.to_list (Sys.readdir inside)) in
    check "a program that is killed while it writes a file leaves nothing beside it" ~got:(String.concat " " (List.sort_uniq compare said @ left)) ~wanted:"started");
  (* The first text replaces a file, the second makes a new one. *)
  let there_already disk = Build.write_file (Filename.concat folder "new") "old"; kill ~disk 0.0 in
  check "writeText where files cannot be without a name" ~got:(there_already "no_unnamed") ~wanted:"started";
  check "writeText where there is no /proc" ~got:(there_already "no_proc") ~wanted:"started"

(* The folders of the tests themselves, one of a process that lives and one of a process that was killed, with folders and links in it. *)
let own_folders (check : check) =
  let around = Own_folder.make "around" in
  let ( / ) = Filename.concat in
  let elsewhere = around / "elsewhere" in
  Build.make_folder (elsewhere / "precious");
  Build.write_file (elsewhere / "precious" / "file") "";
  let untouched () = Sys.file_exists (elsewhere / "precious" / "file") in
  (* With a folder that may not be read, in front of others. *)
  let fill folder =
    Build.make_folder (folder / "a" / "shut" / "b");
    Build.write_file (folder / "a" / "shut" / "file") "";
    Build.write_file (folder / "z") "";
    Unix.symlink elsewhere (folder / "a" / "link");
    Unix.chmod (folder / "a" / "shut") 0
  in
  (* As dune does it. *)
  let of_dune = around / "dune_123_actions" in
  Sys.mkdir of_dune 0o700;
  let before = !Own_folder.place in
  Own_folder.place := Own_folder.beside of_dune;
  Fun.protect ~finally:(fun () -> Own_folder.place := before; remove around) @@ fun () ->
  let start name =
    let from, into = Unix.pipe ~cloexec:true () in
    match Child.fork () with
    | 0 ->
        fill (Own_folder.make name);
        ignore (Unix.write_substring into "." 0 1);
        Unix.sleep 20;
        Unix._exit 0
    | pid -> Unix.close into; ignore (Unix.read from (Bytes.create 1) 0 1); Unix.close from; pid
  in
  let stop pid = Unix.kill pid Sys.sigkill; ignore (Unix.waitpid [] pid) in
  let killed = start "killed" in
  let lives = start "lives" in
  stop killed;
  let all = Own_folder.all () in
  (* What is no folder stays: a pipe, which must not be waited for, and a link. *)
  Unix.mkfifo (all / "pipe") 0o600;
  Unix.symlink elsewhere (all / "link");
  let third = start "third" in
  let names () = String.concat " " (List.sort compare (List.map (fun name -> List.hd (String.split_on_char '-' name)) (Array.to_list (Sys.readdir all)))) in
  let found = names () in
  List.iter stop [ lives; third ];
  Own_folder.clean all;
  check "folders of tests: only those of killed ones go away, with all that is in them"
    ~got:(Printf.sprintf "%s; %s; %b; %d in the folder of dune" found (names ()) (untouched ()) (Array.length (Sys.readdir of_dune)))
    ~wanted:"link lives pipe third; link pipe; true; 0 in the folder of dune";
  (* A link in place of the folder of all of them. *)
  let linked = around / "linked" in
  Sys.mkdir linked 0o700;
  Unix.symlink elsewhere (linked / Filename.basename all);
  Own_folder.place := linked;
  let refused = match Own_folder.make "x" with _ -> "made" | exception Failure _ -> "refused" in
  (* own_folder.py does the same, below the HOME that it gets. *)
  let python home = Build.execute "/usr/bin/env" [ "HOME=" ^ home; "python3"; "-B"; "own_folder.py" ] in
  let cache home = Build.make_folder (home / ".cache"); home / ".cache" / "tessera-tests" in
  let old = cache (around / "home") in
  Sys.mkdir old 0o700;
  Sys.mkdir (old / "killed-1") 0o700;
  fill (old / "killed-1");
  Unix.symlink elsewhere (old / "link");
  let cleaned = python (around / "home") in
  Unix.symlink elsewhere (cache (around / "bad"));
  let bad = python (around / "bad") and relative = python "bad" in
  check "folders of tests: a link in their place is refused, and what it leads to stays"
    ~got:(Printf.sprintf "%s; %s%d %d; %b" refused cleaned.out bad.code relative.code (untouched ())) ~wanted:"refused; probe link probe\n1 1; true"

(* Two processes have a folder, and one of them is killed. *)
let left_behind (check : check) =
  let all = Own_folder.make "left" in
  Fun.protect ~finally:(fun () -> remove all) @@ fun () ->
  Filename.set_temp_dir_name all;
  let own = Filename.concat all (Printf.sprintf "tessera-%d" (Unix.getuid ())) in
  (* Whose folders are there. Not their names: processes forked from one choose the same. *)
  let owners () = List.sort compare (List.map (fun name -> Build.read_file (Filename.concat (Filename.concat own name) "owner")) (Array.to_list (Sys.readdir own))) in
  let start name =
    let from, into = Unix.pipe ~cloexec:true () in
    match Child.fork () with
    | 0 ->
        Build.write_file (Filename.concat (Leftovers.folder "some") "owner") name;
        ignore (Unix.write_substring into "." 0 1);
        Unix.sleep 20;
        Unix._exit 0
    | pid ->
        Unix.close into;
        ignore (Unix.read from (Bytes.create 1) 0 1);
        Unix.close from;
        (pid, String.concat " " (owners ()))
  in
  let stop pid = Unix.kill pid Sys.sigkill; ignore (Unix.waitpid [] pid) in
  let first, one = start "first" in
  let second, both = start "second" in
  stop first;
  let third, after = start "third" in
  List.iter stop [ second; third ];
  check "folders of killed processes go away, others stay" ~got:(String.concat "; " [ one; both; after ]) ~wanted:"first; first second; second third";
  check "our own folder is only ours" ~got:(Printf.sprintf "%o" (Unix.lstat own).st_perm) ~wanted:"700";
  (* Where the new folder is, and how many others are left in our own. *)
  let place name =
    let folder = Leftovers.folder name in
    let where = if Filename.dirname folder = own then "inside" else if Filename.dirname folder = all then "outside" else folder in
    Unix.rmdir folder;
    Printf.sprintf "%s, %d left" where (Array.length (Sys.readdir own))
  in
  remove own;
  let asked = ref 0 in
  let with_lock lock name =
    Leftovers.try_lock := (fun _ -> incr asked; if !asked > 100 then failwith "a loop without an end"; lock);
    Fun.protect ~finally:(fun () -> Leftovers.try_lock := Leftovers.system_lock) (fun () -> try place name with Failure why -> why)
  in
  let free = Filename.concat all "free" in
  Sys.mkdir free 0o700;
  let one = Leftovers.opened free and two = Leftovers.opened free in
  let first = Leftovers.system_lock one in
  let second = Leftovers.system_lock two in
  List.iter Unix.close [ one; two ];
  Sys.rmdir free;
  check "locks: a free one, one that is taken, and a file that cannot be locked" ~got:(string_of_bool ((first, second, Leftovers.system_lock two) = Leftovers.(Ours, Taken, Impossible))) ~wanted:"true";
  let usual = place "usual" in
  let impossible = with_lock Leftovers.Impossible "impossible" in
  check "folders: a lock, where nothing can be locked, and where somebody else is always faster"
    ~got:(String.concat "; " [ usual; impossible; with_lock Leftovers.Taken "taken" ]) ~wanted:"inside, 0 left; outside, 0 left; outside, 5 left";
  remove own;
  (* What others may have put there. The leftover in it must stay. *)
  let leftover folder = Sys.mkdir (Filename.concat folder "open-123abc") 0o700 in
  Sys.mkdir own 0o700;
  leftover own;
  let with_mode mode = Unix.chmod own mode; place "open" in
  let of_group = with_mode 0o720 in
  let of_all = with_mode 0o702 in
  let elsewhere = Filename.concat all "elsewhere" in
  Unix.chmod own 0o700;
  Sys.rename own elsewhere;
  Unix.symlink elsewhere own;
  let link = place "open" in
  Sys.remove own;
  Build.write_file own "";
  let file = let folder = Leftovers.folder "open" in if Filename.dirname folder = all then "outside" else folder in
  check "our own folder: open to the group, open to all, a link, a file" ~got:(String.concat "; " [ of_group; of_all; link; file ])
    ~wanted:"outside, 1 left; outside, 1 left; outside, 1 left; outside"

(* Files of streams that nobody finishes: the evaluator has no counts, so it closes them when their memory is freed. *)
let left_open (check : check) =
  Disk.with_real @@ fun () ->
  let opened () = Array.length (Sys.readdir "/proc/self/fd") in
  let before = opened () in
  let hold () = ignore (Sys.opaque_identity (List.init 20 (fun _ -> Outside.open_lines "/dev/null"))) in
  hold ();
  let between = opened () in
  Gc.full_major ();
  check "files of streams that nobody finishes" ~got:(Printf.sprintf "%d, then %d more" (between - before) (opened () - before)) ~wanted:"20, then 0 more"

let command_stops (tessera : tessera) (_ : check) cache =
  let folder = Filename.dirname cache in
  Unchanged.make_folder folder;
  let main = Filename.concat folder "deep.tes" in
  (* Too deep, and what a test before it had bound is still right behind it. In the checking mode, since the stack is small there: a
     large one takes a second to fill. *)
  Build.write_file main
    "names ← map([\"a\", \"b\"], upper)\ndeep(n: I64) → I64 ← 1 + deep(n + 1)\n\ntest \"before\"\n  assert names = [\"A\", \"B\"]\n\ntest \"too deep\"\n  assert deep(1) = 0\n\n\
     test \"behind\"\n  assert names[1] = \"B\"\n";
  tessera ~check:true [ "test"; main ] ~wanted:"FAILED \"too deep\"\n  stopped: calls are nested too deeply\n3 tests run, 1 failed\n(code 1)";
  tessera ~check:true [ "test"; main ] ~wanted:"FAILED \"too deep\"\n  stopped: calls are nested too deeply\n1 tests run, 1 failed; 2 unchanged since they passed\n(code 1)"
