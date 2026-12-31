(* The places that take no notice of what is new: src/places.ml. *)

open Tessera

let lines text = Str.global_replace (Str.regexp_string "\\n") "\n" text

let cut separator text =
  match Str.bounded_split_delim (Str.regexp_string separator) text 2 with [ a; b ] -> (a, b) | _ -> failwith ("no " ^ separator ^ " in " ^ text)

(* places.txt: a program, and below it changes: -- OLD @@ OLD >> NEW @@ NEW, or several OLD >> NEW with @@ between, with the list that is wanted.
   There, "5 one" is p.tes:5 one. All tests count as passed. *)
let changed text line =
  let parts = Str.split_delim (Str.regexp_string " @@ ") in
  let replace text (old, new_) =
    let before, behind = cut (lines old) text in
    before ^ lines new_ ^ behind
  in
  let old, new_ = cut " >> " line in
  let edits =
    if List.length (Str.split_delim (Str.regexp_string " >> ") line) > 2 then List.map (cut " >> ") (parts line) else List.combine (parts old) (parts new_)
  in
  List.fold_left replace text edits

let list ?(passed = true) ~old now =
  let program = Keys.program now in
  let found = Places.find program ~passed:(List.map (fun _ -> passed) program.tests) ~old:[ ("", old) ] ~now:[ ("", now) ] in
  Str.global_replace (Str.regexp "p\\.tes:") "" (Places.show found)

let changes ?(list = list ?passed:None) check text =
  let entry block =
    let rec split before = function
      | line :: rest when String.starts_with ~prefix:"-- " line -> (List.rev before, line :: rest)
      | line :: rest -> split (line :: before) rest
      | [] -> (List.rev before, [])
    in
    let own, rest = split [] (String.split_on_char '\n' block) in
    let name = List.hd own and text = String.concat "\n" (List.tl own) ^ "\n" in
    let rec each = function
      | line :: rest ->
          let wanted, others = split [] rest in
          let change = String.sub line 3 (String.length line - 3) in
          let wanted = String.concat "" (List.filter_map (fun line -> if line = "" then None else Some (line ^ "\n")) wanted) in
          let got = try list ~old:text (changed text change) with Failure why -> why | Syntax.Mistake (pos, why) -> Printf.sprintf "%d: %s" pos.line why in
          check (Printf.sprintf "%s: %s" name change) ~got ~wanted;
          each others
      | [] -> ()
    in
    each rest
  in
  List.iter entry (Str.split (Str.regexp "^== ") text)

let others check =
  let old = "type A ← B | C\nf(a: A) → Bool ← a = A.B\ntest f\n  \"a\": A.B ⇒ true\n" in
  let now = "type A ← B | C | D\nf(a: A) → Bool ← a = A.B\ntest f\n  \"a\": A.D ⇒ false\n" in
  check "a test that passed" ~got:(list ~old now) ~wanted:"";
  check "a test that failed says nothing" ~got:(list ~passed:false ~old now) ~wanted:"D is new in A. These places compile, but do not name it:\n  `= A.B` is false for it: 2 f\n";
  check "old text that is no program" ~got:(list ~old:("type A ← B | \n" ^ now) now) ~wanted:"";
  check "old text that does not compile" ~got:(list ~old:(old ^ "g(n: I64) → String ← nothing(n)\n") now) ~wanted:"";
  (* Limits. *)
  let many = "type A ← B | C\n" ^ String.concat "" (List.init 9 (fun i -> Printf.sprintf "f%d(a: A) → Bool ← a = A.B\n" i)) ^ "g(a: A) → Bool ← a ≠ A.B\nh(a: A) → Bool ← a ≠ A.C\n" in
  let now = changed many "B | C >> B | C | D" in
  let program = Keys.program now in
  let found = Places.find program ~passed:[] ~old:[ ("", many) ] ~now:[ ("", now) ] in
  let code = "base(n: I64) → I64 ← n + n\nuser(n: I64) → I64 ← base(n)\n" in
  let users = Places.find (Keys.program code) ~old:[ ("", changed code "n + n >> n × 2") ] ~now:[ ("", code) ] in
  check "without tests" ~got:(Places.show users) ~wanted:"base has other code. These use it:\n  p.tes:2 user\n";
  (* Operators are chosen by the type: through sort and a function of the program, but not where the order is that of a number. *)
  let code =
    "type M ← M(I64)\n  M(a) < M(b) ← a < b\ntop(ms: Array M) → Array M ← sort(ms)\nless(a: a, b: a) → Bool\n  where Ord a\n  ← a < b\nm(n: I64) → Bool ← less((n, M(n)), (1, M(1)))\n\
     no(n: I64) → Bool ← less(n, 1)\nlevel(m: M) → Bool ← Some(m) = None ∨ m ≥ M(1)\n"
  in
  let users = Places.find (Keys.program code) ~old:[ ("", changed code "a < b\ntop >> b < a\ntop") ] ~now:[ ("", code) ] in
  check "who uses an operator" ~got:(Places.show users) ~wanted:"M.< has other code. These use it:\n  p.tes:3 top, p.tes:7 m, p.tes:9 level\n";
  check "a short list" ~got:(Places.show ~most:1 found)
    ~wanted:
      "D is new in A. These places compile, but do not name it:\n  `= A.B` is false for it: p.tes:2 f0, p.tes:3 f1, p.tes:4 f2, p.tes:5 f3, p.tes:6 f4, p.tes:7 f5 and 3 more\n\
      \  2 more places of other kinds; tessera places FILE shows all\n"

(* ---- with git, in several files: two stories, which run at the same time ---- *)

let main_text = "use self.kinds (Kind)\nisIn(k: Kind) → Bool ← k = Kind.In\n\ntest isIn\n  \"in\": Kind.In ⇒ true\n"
let list of_file = Printf.sprintf "Lost is new in Kind. These places compile, but do not name it:\n  `= Kind.In` is false for it: %s isIn\n(code 0)" of_file

(* A folder with these two files. *)
let start cache =
  let folder = Filename.concat (Filename.dirname cache) "a program" in
  let root = folder in
  let folder = Packages.into root in
  let file name = Filename.concat folder name in
  let write name text = Build.write_file (file name) text in
  let git words = ignore (Build.must "git" "git" ([ "-C"; root; "-c"; "user.name=a"; "-c"; "user.email=a"; "-c"; "commit.gpgsign=false" ] @ words)) in
  write "kinds.tes" "pub type Kind ← In | Out\n";
  write "main.tes" main_text;
  (file, write, git, file "main.tes")

type tessera = ?check:bool -> string list -> wanted:string -> unit

(* The list behind the tests, also behind those that passed before. *)
let command_test (tessera : tessera) _ cache =
  let file, write, git, main = start cache in
  tessera [ "test"; main ] ~wanted:"1 tests run, 0 failed\n(code 0)";
  git [ "init"; "-q" ];
  tessera [ "test"; main ] ~wanted:"0 tests run, 0 failed; 1 unchanged since they passed\n(code 0)";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "a" ];
  write "kinds.tes" "# more\npub type Kind ← In | Out | Lost\n";
  tessera [ "test"; main ] ~wanted:("0 tests run, 0 failed; 1 unchanged since they passed\n" ^ list "main.tes:2");
  tessera [ "test"; main; "--all" ] ~wanted:("1 tests run, 0 failed\n" ^ list "main.tes:2");
  (* What git says makes no sense: the tests count all the same. *)
  let path = Sys.getenv "PATH" and fake = file "fake" in
  Build.make_folder fake;
  Build.write_file (Filename.concat fake "git") "#!/bin/sh\ncase \"$*\" in *diff*) printf 'kinds.tes\\0';; *) printf 'a blob 500\\nx\\n';; esac\n";
  Unix.chmod (Filename.concat fake "git") 0o755;
  Unix.putenv "PATH" (fake ^ ":" ^ path);
  tessera [ "test"; main ] ~wanted:"0 tests run, 0 failed; 1 unchanged since they passed\nno list of places, by a mistake in Tessera: Invalid_argument(\"String.sub / Bytes.sub\")\n(code 0)";
  Unix.putenv "PATH" path;
  (* First the test has to be right. *)
  write "main.tes" (Str.global_replace (Str.regexp_string "⇒ true") "⇒ false" main_text);
  tessera [ "test"; main ] ~wanted:"FAILED isIn \"in\"\n  got true, expected false\n1 tests run, 1 failed\n(code 1)"

(* Since the last commit, and since others. *)
let command_places (tessera : tessera) _ cache =
  let file, write, git, main = start cache in
  git [ "init"; "-q" ];
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "a" ];
  write "kinds.tes" "# more\npub type Kind ← In | Out | Lost\n";
  tessera [ "places"; main ] ~wanted:(list "main.tes:2");
  (* The type goes to another file, which git does not know. *)
  Sys.remove (file "kinds.tes");
  write "parts.tes" "pub type Kind ← In | Out | Lost\n";
  write "main.tes" (Str.replace_first (Str.regexp_string "kinds") "parts" main_text);
  tessera [ "places"; main ] ~wanted:(list "main.tes:2");
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "b" ];
  tessera [ "places"; main ] ~wanted:"(code 0)";
  tessera [ "places"; main; "HEAD~1" ] ~wanted:(list "main.tes:2");
  tessera [ "places"; main; "nowhere" ] ~wanted:"git cannot compare with nowhere: fatal: bad revision 'nowhere'\n(code 1)";
  (* Another program in this folder has a type with the same name. *)
  write "alone.tes" "type Kind ← In | Out | Lost | Found\nisIn(k: Kind) → Bool ← k = Kind.In\n";
  write "parts.tes" "pub type Kind ← In | Out | Lost | Gone\n";
  tessera [ "places"; file "alone.tes" ] ~wanted:"(code 0)"
