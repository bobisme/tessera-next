(* What `tessera check` prints of its hints, with and without git. *)

open Tessera

type tessera = ?check:bool -> string list -> wanted:string -> unit

let head = "a good program. But check cannot tell whether these calls keep what the function requires; if not, the program stops there:\n"
let repair = "Add an if, or an ensures to the function that the value comes from.\n"

let command (tessera : tessera) (check : Keys.check) cache =
  let folder = Filename.concat (Filename.dirname cache) "hints" in
  Build.make_folder folder;
  let file name = Filename.concat folder name in
  let main = file "main.tes" and other = file "other.tes" in
  let git words = ignore (Build.must "git" "git" ([ "-C"; folder; "-c"; "user.name=a"; "-c"; "user.email=a"; "-c"; "commit.gpgsign=false" ] @ words)) in
  let hints ?(all = false) wanted = tessera ([ "check"; main ] @ if all then [ "--all" ] else []) ~wanted:(wanted ^ "(code 0)") in
  let need = "need(n: I64) → I64\n  requires n > 0\n  ← n\n" in
  let count ?(only = false) n = Printf.sprintf "%s%d older hint%s: tessera check %s --all\n" (if only then "a good program; " else "") n (if n = 1 then "" else "s") main in
  (* ---- without git ---- *)
  Build.write_file main (need ^ "f(n: I64) → I64 ← if n > 0 then need(n) else 1\n");
  hints "";
  let many = String.concat "" (List.init 8 (fun i -> Printf.sprintf "f%d(n: I64) → I64 ← need(n)\n" i)) in
  let all_places = String.concat ", " (List.init 8 (fun i -> Printf.sprintf "%d:20" (i + 4))) in
  Build.write_file main (need ^ many);
  hints (Printf.sprintf "%s  need requires n > 0: %s:4:20, 5:20, 6:20, 7:20, 8:20, 9:20 and 2 more\n%s" head main repair);
  hints ~all:true (Printf.sprintf "%s  need requires n > 0: %s:%s\n%s" head main all_places repair);
  let several = String.concat "" (List.init 12 (fun i -> Printf.sprintf "n%d(n: I64) → I64\n  requires n > %d\n  ← n\ng%d(n: I64) → I64 ← n%d(n)\n" i i i i)) in
  let line i = Printf.sprintf "  n%d requires n > %d: %s:%d:%d\n" i i main ((4 * i) + 4) (if i < 10 then 20 else 21) in
  Build.write_file main several;
  hints (head ^ String.concat "" (List.init 10 line) ^ Printf.sprintf "  and 2 more conditions: tessera check %s --all\n" main ^ repair);
  hints ~all:true (head ^ String.concat "" (List.init 12 line) ^ repair);
  (* ---- with git ---- *)
  git [ "init"; "-q" ];
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\n");
  let first = Printf.sprintf "%s  need requires n > 0: %s:4:19\n%s" head main repair in
  hints first (* no commit *);
  Build.write_file other "a ← 1\n";
  git [ "add"; "other.tes" ];
  git [ "commit"; "-qm"; "a" ];
  hints first (* a file that git does not know is no old one *);
  let start = "use self.other (safe)\n" ^ need ^ "f(n: I64) → I64 ← need(n)\n" in
  let safe body = Build.write_file other ("pub safe(n: I64) → (m: I64)\n" ^ body) in
  safe "  ensures m > 0\n  ← max(n, 1)\n";
  Build.write_file main (start ^ "g(n: I64) → I64 ← need(safe(n))\n");
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "b" ];
  hints (count ~only:true 1);
  hints ~all:true (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s" head main repair);
  (* Another definition above it: the old hint has other lines now. *)
  Build.write_file main (start ^ "h(n: I64) → I64 ← need(n - 1)\ng(n: I64) → I64 ← need(safe(n))\n");
  hints (Printf.sprintf "%s  need requires n > 0: %s:6:19\n%s%s" head main repair (count 1));
  Build.write_file main ("# more\n\nk ← 3\n" ^ start ^ "g(n: I64) → I64 ← need(safe(n)) + k\n");
  hints (count ~only:true 1);
  (* The definition itself has changed. *)
  Build.write_file main (Str.global_replace (Str.regexp_string "← need(n)") "← need(n) + 1" start ^ "g(n: I64) → I64 ← need(safe(n))\n");
  hints (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s" head main repair);
  (* Nothing in main.tes has changed, but what it calls promises less. *)
  Build.write_file main (start ^ "g(n: I64) → I64 ← need(safe(n))\n");
  safe "  ensures m ≥ 0\n  ← max(n, 1)\n";
  hints (Printf.sprintf "%s  need requires n > 0: %s:6:19\n%s%s" head main repair (count 1));
  (* The old program used a file that is gone. *)
  Sys.remove other;
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\ng(n: I64) → I64 ← need(n - 2)\n");
  hints (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s%s" head main repair (count 1));
  (* The old program does not compile: nobody knows what is new. *)
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\ng(n: I64) → I64 ← need(\"\")\n");
  git [ "commit"; "-qam"; "c" ];
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\n");
  hints first;
  (* What git says makes no sense. *)
  let path = Sys.getenv "PATH" and fake = file "fake" in
  Build.make_folder fake;
  Build.write_file (Filename.concat fake "git") "#!/bin/sh\nprintf 'a blob 500\\nx\\n'\n";
  Unix.chmod (Filename.concat fake "git") 0o755;
  Unix.putenv "PATH" (fake ^ ":" ^ path);
  hints first;
  Unix.putenv "PATH" path;
  check "the program is still there" ~got:(string_of_bool (Sys.file_exists main)) ~wanted:"true"
