(* Does a changed function still give the same: src/compare.ml. *)

open Tessera

(* A loop without an end costs all steps that it may take, and 20 of them are tried. So fewer here; `others` tries the real limit once. *)
let answer ?(rounds = 200) ?(steps = 10_000) ?step ~old now =
  let one text =
    match Files.program ~read:Build.try_read "p.tes" text with
    | Ok program, _ -> (program, [ (program.file, text) ])
    | Error ((pos, message) :: _), _ -> failwith (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
    | Error [], _ -> assert false
  in
  Compare.rounds := rounds;
  Compare.most_steps := steps;
  let old = one old and now = one now in
  let step = match step with Some step -> step ~old_texts:(snd old) ~texts:(snd now) | None -> fun _ _ _ _ -> [] in
  Compare.answer_with ~step ~old ~now

(* differences.txt is written like places.txt. *)
let entries text = List.map (( ^ ) "== ") (Str.split (Str.regexp "^== ") text)

let changes check entry = Take_notice.changes ~list:(answer ?rounds:None ?steps:None ?step:None) check entry

(* first_steps.txt: the same with the first step that differs. *)
let first_steps check entry = Take_notice.changes ~list:(fun ~old now -> answer ~rounds:40 ~step:(First_step.lines ~apart:(fun work -> Some (work ())) ()) ~old now) check entry

let others check =
  let steps = !Compare.most_steps in
  (* What the two runs give now is not what was found: then no step of them is shown. *)
  let step ~old_texts ~texts old now id (d : Compare.difference) = First_step.lines ~apart:(fun work -> Some (work ())) () ~old_texts ~texts old now id { d with is = d.was } in
  let price n = Printf.sprintf "price(n: I64) → I64 ←\n  more ← n + %d\n  more\n" n in
  check "no steps of another result" ~got:(answer ~rounds:1 ~step ~old:(price 1) (price 2)) ~wanted:"price gives something else for 1 of 1 inputs:\n  price(0) was 1, is 2\n";
  let apart work = match Compare.apart 5 work with Some n -> string_of_int n | None -> "nothing" in
  let long = "down(n: I64) → I64 ← if n ≤ 0 then 0 else down(n - 1)\nlong(n: I64) → I64 ← down(NUMBER) × n + 1\n" in
  let long number = Str.global_replace (Str.regexp_string "NUMBER") number long in
  (* The two seconds for all steps begin with the first one, however long the comparison took before it. *)
  let now = ref 0.0 in
  let step = First_step.lines ~apart:(fun work -> Some (work ())) ~clock:(fun () -> !now) () in
  let has_step texts = List.length (String.split_on_char '\n' texts) > 3 in
  now := 100.0;
  let one = has_step (answer ~rounds:1 ~step ~old:(price 1) (price 2)) in
  now := 103.0;
  let other = "cost(n: I64) → I64 ←\n\n\n  more ← n + 1\n  more\n" in
  let late = has_step (answer ~rounds:1 ~step ~old:other "cost(n: I64) → I64 ←\n\n\n  more ← n + 2\n  more\n") in
  check "two seconds from the first step on" ~got:(Printf.sprintf "%b %b" one late) ~wanted:"true false";
  check "a loop of 90,000 steps is not too long" ~got:(answer ~rounds:1 ~steps ~old:(long "10000") (long "10001")) ~wanted:"long: the same for 1 inputs\n";
  check "a loop of 108,000 steps is" ~got:(answer ~rounds:1 ~steps ~old:(long "12000") (long "12001")) ~wanted:"long: not compared, it takes too much for all inputs that were tried\n";
  check "work in a process of its own" ~got:(apart (fun () -> 7)) ~wanted:"7";
  check "that process ends" ~got:(apart (fun () -> Unix.kill (Unix.getpid ()) Sys.sigkill; 7)) ~wanted:"nothing"

(* With git, in two files. *)
let command (tessera : ?check:bool -> string list -> wanted:string -> unit) _ cache =
  let folder = Filename.concat (Filename.dirname cache) "compared" in
  let root = folder in
  let folder = Packages.into root in
  let file name = Filename.concat folder name in
  let write name text = Build.write_file (file name) text in
  let git words = ignore (Build.must "git" "git" ([ "-C"; root; "-c"; "user.name=a"; "-c"; "user.email=a"; "-c"; "commit.gpgsign=false" ] @ words)) in
  let main = file "main.tes" in
  let compare ?(since = []) wanted = tessera ([ "compare"; main ] @ since) ~wanted in
  let price n = Printf.sprintf "pub price(n: I64) → I64 ← if n > %d then n else 0\n" n in
  write "main.tes" "main(n: I64) → String ← f\"{self.prices.price(n)}\"\n";
  write "prices.tes" (price 5);
  git [ "init"; "-q" ];
  compare "git cannot compare with @: fatal: bad revision '@'\n(code 1)";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "a" ];
  compare "no function differs that was there before\n(code 0)";
  write "prices.tes" (price 6);
  let differs = "self.prices.price gives something else for 1 of 158 inputs:\n  self.prices.price(6) was 6, is 0\n  so do its callers: main\n(code 0)" in
  compare differs;
  git [ "commit"; "-qam"; "b" ];
  compare "no function differs that was there before\n(code 0)";
  compare ~since:[ "HEAD~1" ] differs;
  (* An opaque type shows no more in the file of a function than an f-string there would. *)
  let about n = write "main.tes" (Printf.sprintf "main(n: I64) → String ← f\"{about(self.prices.of(n))}\"\nabout(m: Money) → Bool ← m = self.prices.of(%d)\n" n) in
  write "prices.tes" "pub opaque type Money ← Cents(I64)\npub of(n: I64) → Money ← Money.Cents(n)\n";
  about 5;
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "opaque" ];
  about 6;
  compare "about gives something else for 2 of 192 inputs:\n  about(Money(…)) was true, is false\n  so do its callers: main\n(code 0)";
  if Fully.now then (
  write "main.tes" "main(n: I64) → String ← f\"{self.prices.price(n)}\"\n";
  write "prices.tes" "pub price(n: I64) → I64 ← n +\n";
  git [ "commit"; "-qam"; "c" ];
  write "prices.tes" (price 6);
  compare "nothing is compared, since the old program does not compile: prices.tes:2: expected a value, found the end of the line\n(code 0)";
  (* The type stands alone in main.tes, and only the last commit says where it was. *)
  let worth n = write "main.tes" (Printf.sprintf "main(n: I64) → String ← f\"{worth(⟨n⟩)}\"\nworth(p: Price) → I64 ← if p.n > %d then p.n else 0\n" n) in
  write "prices.tes" "pub type Price ← ⟨n: I64⟩\n";
  worth 5;
  git [ "commit"; "-qam"; "alone" ];
  write "prices.tes" (price 6);
  write "coins.tes" "pub type Price ← ⟨n: I64⟩\n";
  worth 6;
  compare "main gives something else for 1 of 158 inputs:\n  main(6) was \"6\", is \"0\"\n(code 0)";
  Sys.remove (file "coins.tes");
  (* The old program had two files, the new one is a single file and needs no package. *)
  write "main.tes" "main(n: I64) → String ← f\"{one(n)}\"\none(n: I64) → I64 ← self.prices.price(n)\n";
  git [ "commit"; "-qam"; "d" ];
  write "main.tes" "main(n: I64) → String ← f\"{one(n)}\"\none(n: I64) → I64 ← if n > 7 then n else 0\n";
  Sys.remove (Filename.concat root Manifest.file);
  compare "one gives something else for 1 of 158 inputs:\n  one(7) was 7, is 0\n  so do its callers: main\n(code 0)";
  (* ---- only a package is another one ---- *)
  let rates = Filename.concat root "rates" in
  let package folder text = Build.make_folder (Filename.concat folder "src"); Build.write_file (Filename.concat folder Manifest.file) "[package]\nname = \"rates\"\n"; Build.write_file (Filename.concat folder "src/lib.tes") text in
  let needs folder = Build.write_file (Filename.concat root Manifest.file) (Printf.sprintf "[package]\nname = \"tested\"\n[dependencies]\nrates = { path = \"%s\" }\n" folder) in
  let rate n = Printf.sprintf "pub rate(n: I64) → I64 ← if n > %d then n else 0\n" n in
  let same = "no function differs that was there before\n(code 0)" in
  write "main.tes" "main(n: I64) → String ← f\"{rates.rate(n)}\"\n";
  package rates (rate 5);
  needs "rates";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "a package" ];
  package rates (rate 6);
  compare "rates.rate gives something else for 1 of 158 inputs:\n  rates.rate(6) was 6, is 0\n  so do its callers: main\n(code 0)";
  (* It has moved, and git does not know its new folder. *)
  let tariffs = Filename.concat root "tariffs" in
  Sys.rename rates tariffs;
  package tariffs (rate 5);
  needs "tariffs";
  compare same;
  (* The commit wants another folder, and nothing else is new. *)
  package rates (rate 6);
  needs "rates";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "two" ];
  needs "tariffs";
  compare "rates.rate gives something else for 1 of 158 inputs:\n  rates.rate(6) was 0, is 6\n  so do its callers: main\n(code 0)";
  (* What git does not have is on both sides as it is now, and that is said. *)
  git [ "rm"; "-rq"; "--cached"; "tariffs" ];
  git [ "add"; "tessera.toml" ];
  git [ "commit"; "-qm"; "without" ];
  package tariffs (rate 6);
  compare (Printf.sprintf "no function differs that was there before\nnot in this commit, so taken as they are now: %s\n(code 0)" tariffs);
  (* A type moves to a new file of the package, and does something else there. A file that git ignores is named. And the function of the program comes first. *)
  let typed name limit = Build.write_file (Filename.concat rates ("src/" ^ name)) (Printf.sprintf "pub type T ← ⟨n: I64⟩\n  pub get(t: T) → I64 ← if t.n > %d then 1 else t.n\n" limit) in
  let own n = write "main.tes" (Printf.sprintf "main(n: I64) → String ← f\"{rates.rate(n) + zoll(n)}\"\nzoll(n: I64) → I64 ← n * 0 + %d\ntest \"seen\"\n  assert rates.seen(1) = %d\n" n (n + 1)) in
  let ignored = Filename.concat rates "src/ignored.tes" in
  own 0;
  needs "rates";
  package rates "pub rate(n: I64) → I64 ← T.get(⟨n⟩) + self.ignored.none\npub other(n: I64) → I64 ← n\npub seen(n: I64) → I64 ← n\n";
  Build.write_file ignored "pub none ← 0\n";
  Build.write_file (Filename.concat root ".gitignore") "ignored.tes\n";
  typed "b.tes" 9;
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "typed" ];
  Sys.remove (Filename.concat rates "src/b.tes");
  typed "c.tes" 7;
  let named = Printf.sprintf "not in this commit, so taken as they are now: %s\n(code 0)" ignored in
  let get = "rates.rate gives something else for 2 of 158 inputs:\n  rates.rate(8) was 8, is 1\n  so do its callers: main\n" in
  compare (get ^ named);
  own 1;
  package rates "pub rate(n: I64) → I64 ← T.get(⟨n⟩) + self.ignored.none\npub other(n: I64) → I64 ← n + 1\npub seen(n: I64) → I64 ← n + n\n";
  compare ("zoll gives something else for 158 of 158 inputs:\n  zoll(0) was 0, is 1\n  so do its callers: main\n" ^ get ^ "rates.seen gives something else for 162 of 163 inputs:\n  rates.seen(1) was 1, is 2\nnot compared, since this program does not use them: rates.other\n" ^ named);
  (* The package is a link, and it leads somewhere else now. *)
  write "main.tes" "main(n: I64) → String ← f\"{rates.rate(n)}\"\n";
  let link target = (try Sys.remove rates with Sys_error _ -> ()); Unix.symlink target rates in
  Sys.rename rates (Filename.concat root "v0");
  package (Filename.concat root "v1") (rate 5);
  package (Filename.concat root "v2") (rate 6);
  link "v1";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "link" ];
  link "v2";
  compare "rates.rate gives something else for 1 of 158 inputs:\n  rates.rate(6) was 6, is 0\n  so do its callers: main\n(code 0)")
