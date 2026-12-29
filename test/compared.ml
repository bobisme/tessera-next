(* Does a changed function still give the same: src/compare.ml. *)

open Tessera

let answer ~old now =
  let one text =
    match Files.program ~read:Build.try_read "p.tes" text with
    | Ok program, _ -> (program, [ (program.file, text) ])
    | Error ((pos, message) :: _), _ -> failwith (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
    | Error [], _ -> assert false
  in
  Compare.rounds := 400;
  Compare.answer ~old:(one old) ~now:(one now)

(* differences.txt is written like places.txt. *)
let entries text = List.map (( ^ ) "== ") (Str.split (Str.regexp "^== ") text)
let changes check entry = Take_notice.changes ~list:answer check entry

let others check =
  let apart work = match Compare.apart 5 work with Some n -> string_of_int n | None -> "nothing" in
  check "work in a process of its own" ~got:(apart (fun () -> 7)) ~wanted:"7";
  check "that process ends" ~got:(apart (fun () -> Unix.kill (Unix.getpid ()) Sys.sigkill; 7)) ~wanted:"nothing"

(* With git, in two files. *)
let command (tessera : ?check:bool -> string list -> wanted:string -> unit) _ cache =
  let folder = Filename.concat (Filename.dirname cache) "compared" in
  Build.make_folder folder;
  let file name = Filename.concat folder name in
  let write name text = Build.write_file (file name) text in
  let git words = ignore (Build.must "git" "git" ([ "-C"; folder; "-c"; "user.name=a"; "-c"; "user.email=a"; "-c"; "commit.gpgsign=false" ] @ words)) in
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
  write "prices.tes" "pub price(n: I64) → I64 ← n +\n";
  git [ "commit"; "-qam"; "c" ];
  write "prices.tes" (price 6);
  compare "nothing is compared, since the old program does not compile: prices.tes:2: expected a value, found the end of the line\n(code 0)"
