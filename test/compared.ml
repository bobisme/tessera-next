(* Does a changed function still give the same: src/compare.ml. *)

open Tessera

(* A loop without an end costs all steps that it may take, and 20 of them are tried. So fewer here; `others` tries the real limit once. *)
let answer ?(rounds = 200) ?(steps = 10_000) ~old now =
  let one text =
    match Files.program ~read:Build.try_read "p.tes" text with
    | Ok program, _ -> (program, [ (program.file, text) ])
    | Error ((pos, message) :: _), _ -> failwith (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
    | Error [], _ -> assert false
  in
  Compare.rounds := rounds;
  Compare.most_steps := steps;
  Compare.answer ~old:(one old) ~now:(one now)

(* differences.txt is written like places.txt. *)
let entries text = List.map (( ^ ) "== ") (Str.split (Str.regexp "^== ") text)

(* ./check all tries twice as many inputs. The numbers in differences.txt are those of 200 rounds, so there it compares all but them. *)
let changes check entry =
  if Sys.getenv_opt "TESSERA_TEST_ALL" = None then Take_notice.changes ~list:(answer ?rounds:None ?steps:None) check entry
  else
    let plain = Str.global_replace (Str.regexp "\\([0-9]+ of \\)?[0-9]+ \\(inputs\\|of them\\|more\\)") "\\2" in
    Take_notice.changes ~list:(answer ~rounds:400 ?steps:None) (fun name ~got ~wanted -> check name ~got:(plain got) ~wanted:(plain wanted)) entry

let others check =
  let steps = !Compare.most_steps in
  let apart work = match Compare.apart 5 work with Some n -> string_of_int n | None -> "nothing" in
  let long = "down(n: I64) → I64 ← if n ≤ 0 then 0 else down(n - 1)\nlong(n: I64) → I64 ← down(NUMBER) × n + 1\n" in
  let long number = Str.global_replace (Str.regexp_string "NUMBER") number long in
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
  write "main.tes" "use self.prices\nmain(n: I64) → String ← f\"{prices.price(n)}\"\n";
  write "prices.tes" (price 5);
  git [ "init"; "-q" ];
  compare "git cannot compare with @: fatal: bad revision '@'\n(code 1)";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "a" ];
  compare "no function differs that was there before\n(code 0)";
  write "prices.tes" (price 6);
  let differs = "prices.price gives something else for 1 of 158 inputs:\n  prices.price(6) was 6, is 0\n  so do its callers: main\n(code 0)" in
  compare differs;
  git [ "commit"; "-qam"; "b" ];
  compare "no function differs that was there before\n(code 0)";
  compare ~since:[ "HEAD~1" ] differs;
  (* An opaque type shows no more in the file of a function than an f-string there would. *)
  let about n = write "main.tes" (Printf.sprintf "use self.prices\nmain(n: I64) → String ← f\"{about(prices.of(n))}\"\nabout(m: prices.Money) → Bool ← m = prices.of(%d)\n" n) in
  write "prices.tes" "pub opaque type Money ← Cents(I64)\npub of(n: I64) → Money ← Money.Cents(n)\n";
  about 5;
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "opaque" ];
  about 6;
  compare "about gives something else for 2 of 192 inputs:\n  about(Money(…)) was true, is false\n  so do its callers: main\n(code 0)";
  write "main.tes" "use self.prices\nmain(n: I64) → String ← f\"{prices.price(n)}\"\n";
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
  write "main.tes" "use self.prices\nmain(n: I64) → String ← f\"{one(n)}\"\none(n: I64) → I64 ← prices.price(n)\n";
  git [ "commit"; "-qam"; "d" ];
  write "main.tes" "main(n: I64) → String ← f\"{one(n)}\"\none(n: I64) → I64 ← if n > 7 then n else 0\n";
  Sys.remove (Filename.concat root Manifest.file);
  compare "one gives something else for 1 of 158 inputs:\n  one(7) was 7, is 0\n  so do its callers: main\n(code 0)"
