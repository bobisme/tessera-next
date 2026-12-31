(* tessera test of a program of which it leaves files on the disk: src/reach.ml, Check.of_tests. That the code is the same says ./check kept; here is what the command does with
   it: tests, promises, places, and what it keeps. The program is large only by a comment. *)

open Tessera
open Harness

let work () =
  Keys.with_cache @@ fun _ ->
  let package = Filename.concat folder "parted" in
  let src = Filename.concat package "src" in
  let path name = Filename.concat src (name ^ ".tes") in
  Build.make_folder src;
  let write name lines = Build.write_file (path name) (String.concat "\n" lines ^ "\n") in
  let prices more = [ "pub other(n: I64) → Price ← Price(self.far.small(n))"; "pub opaque type Price ← Price(I64)"; "pub type Kind ← New | Used" ^ more; "pub price(n: I64) → Price ← Price(min(modulo(n, 1000), 900))"; "pub cents(p: Price) → I64 ←"; "  Price(n) ← p"; "  n" ] in
  let paid most = [ "pub paid(p: Price, n: I64) → (total: I64)"; "  requires 0 ≤ n ≤ 10"; "  ensures total ≤ " ^ most; "  ← self.prices.cents(p) × n"; "test paid"; "  self.prices.price(5), 2 ⇒ 10" ] in
  let shop n = [ "test \"in the shop\""; "  assert self.paid.paid(self.prices.price(" ^ n ^ "), 3) = " ^ n ^ " × 3" ] in
  let names wanted = [ "pub name(k: Kind) → String ← match k"; "  New → \"new\""; "  _ → \"used\""; "test name"; "  Kind.New ⇒ " ^ wanted; "  Kind.Used ⇒ \"used\"" ] in
  let alone n = [ "pub twice(n: I64) → I64 ← n × 2"; "test \"alone\""; "  assert sum(map([0, 1], x ↦ x × 2)) = " ^ n ] in
  let main = [ "# " ^ String.make 100_000 '-'; "use(n: I64) → I64 ← self.alone.twice(n) + length(self.names.name(Kind.New)) + self.paid.paid(self.prices.price(n), 1) + self.shop.nothing"; "main(input: String) → String ← f\"{use(1)}\"" ] in
  Build.write_file (Filename.concat package "tessera.toml") "[package]\nname = \"parted\"\n";
  write "prices" (prices ""); write "paid" (paid "9000"); write "shop" ("pub nothing: I64 ← 0" :: shop "7"); write "names" (names "\"new\""); write "alone" (alone "2"); write "far" [ "pub small(n: I64) → I64 ← modulo(n, 7)" ]; write "main" main;
  let git words = ignore (Build.execute "git" ([ "-C"; package; "-c"; "user.name=a"; "-c"; "user.email=a@b.c" ] @ words)) in
  git [ "init"; "-q" ]; git [ "add"; "-A" ]; git [ "commit"; "-qm"; "a" ];
  let test ?(command = "test") () = show (Build.execute "../bin/main.exe" [ command; path "main" ]) in
  let check name ~got ~wanted = check ("tests of some files: " ^ name) ~got ~wanted in
  let kept = "0 promises tried; 1 unchanged since they were kept\n(code 0)" and tried = "promises of self.paid.paid tried with 200 inputs, 0 broken\n(code 0)" in
  check "all" ~got:(test ()) ~wanted:("5 tests run, 0 failed\n" ^ tried);
  check "nothing has changed" ~got:(test ()) ~wanted:("0 tests run, 0 failed; 5 unchanged since they passed\n" ^ kept);
  (* What a file itself says, though its test names only the library. *)
  write "alone" (alone "3");
  let failing = test () in
  check "a test that fails" ~got:(String.concat " | " (List.filter (fun line -> String.ends_with ~suffix:"passed" line || line = "(code 1)") (String.split_on_char '\n' failing))) ~wanted:"1 tests run, 1 failed; 4 unchanged since they passed | (code 1)";
  check "it fails again" ~got:(test ()) ~wanted:failing;
  write "alone" (alone "1 + 1");
  (* It passes again, and a test in another file hands something else to the function with the promise. *)
  write "shop" ("pub nothing: I64 ← 0" :: shop "8");
  check "what a test hands to a promise" ~got:(test ()) ~wanted:("2 tests run, 0 failed; 3 unchanged since they passed\n" ^ tried);
  (* The values of an opaque type come from its file. *)
  write "prices" (List.map (fun line -> if String.starts_with ~prefix:"pub price(" line then "pub price(n: I64) → Price ← Price(min(modulo(n, 1000), 999))" else line) (prices ""));
  let broken = test () in
  check "a promise that another file breaks" ~got:(String.concat " " (List.filter (fun line -> String.starts_with ~prefix:"FAILED" line || line = "(code 1)") (String.split_on_char '\n' broken))) ~wanted:"FAILED what self.paid.paid promises (code 1)";
  (* A new case, and a place in a file that has not changed. *)
  write "prices" (prices " | Lost");
  let places = test () in
  let from = match Str.search_forward (Str.regexp_string "Lost") places 0 with at -> String.sub places at (String.length places - at) | exception Not_found -> places in
  check "a place in a file that has not changed" ~got:from ~wanted:(test ~command:"places" ());
  check "there is one" ~got:(string_of_bool (String.starts_with ~prefix:"Lost" from && Str.string_match (Str.regexp "\\(.\\|\n\\)*names.tes:3") from 0)) ~wanted:"true";
  (* What only Core is made with. *)
  Unix.putenv "TESSERA_JOINS" "0";
  check "another setting" ~got:(List.hd (String.split_on_char '\n' (test ()))) ~wanted:"1 tests run, 0 failed; 4 unchanged since they passed";
  Unix.putenv "TESSERA_JOINS" "";
  (* build and run. *)
  let target = Filename.concat folder "parted-program" in
  let built = show (Build.execute "../bin/main.exe" [ "build"; path "main"; "-o"; target ]) in
  check "build" ~got:(built ^ show (Build.execute target [])) ~wanted:"(code 0)6(code 0)"

(* What is kept of files that nobody gets to: it can be gone, and it must not grow old. Without promises, for which `test` reads more. *)
let gone () =
  Keys.with_cache @@ fun _ ->
  let package = Filename.concat folder "gone" in
  let src = Filename.concat package "src" in
  Build.make_folder src;
  let write name text = Build.write_file (Filename.concat src (name ^ ".tes")) text in
  let kinds more = write "kinds" ("pub type Kind ← New | Used" ^ more ^ "\npub first: Kind ← Kind.New\n") in
  Build.write_file (Filename.concat package "tessera.toml") "[package]\nname = \"gone\"\n";
  kinds "";
  write "names" "pub name(k: Kind) → String ← match k\n  New → \"new\"\n  _ → \"used\"\n";
  write "alone" "pub twice(n: I64) → I64 ← n × 2\ntest twice\n  1 ⇒ 2\n";
  write "main" ("# " ^ String.make 100_000 '-' ^ "\nmain(input: String) → String ← f\"{self.alone.twice(1)}{self.names.name(self.kinds.first)}\"\n");
  let git words = ignore (Build.execute "git" ([ "-C"; package; "-c"; "user.name=a"; "-c"; "user.email=a@b.c" ] @ words)) in
  git [ "init"; "-q" ]; git [ "add"; "-A" ]; git [ "commit"; "-qm"; "a" ];
  let test () = show (Build.execute "../bin/main.exe" [ "test"; Filename.concat src "main.tes" ]) in
  let checked = Build.cache_folder "checked" in
  let kept ending = List.map (Filename.concat checked) (List.filter (fun name -> Filename.check_suffix name ending) (Array.to_list (Sys.readdir checked))) in
  let check name ~got ~wanted = check ("what is kept of files that nobody reads: " ^ name) ~got ~wanted in
  ignore (test ());
  let before = kept ".rest" in
  let old = Unix.gettimeofday () -. (3.0 *. 86400.0) in
  let all () = List.concat_map kept [ ".facts"; ".effects"; ".rest" ] in
  (* Not the facts: they are also written anew without the others. *)
  List.iter (fun path -> Unix.utimes path old old) (List.concat_map kept [ ".effects"; ".rest" ]);
  ignore (test ());
  let still_old = List.filter (fun path -> (Unix.stat path).st_mtime < old +. 86400.0) (all ()) in
  check "it stays as young as its facts" ~got:(Printf.sprintf "%d files, %d old" (List.length (all ())) (List.length still_old)) ~wanted:"12 files, 0 old";
  kinds " | Lost";
  let list = test () in
  check "the list of places" ~got:(string_of_bool (Str.string_match (Str.regexp "0 tests run, 0 failed; 1 unchanged since they passed\nLost is new in Kind\\(.\\|\n\\)*names.tes:3") list 0)) ~wanted:"true";
  (* All of it, and then only what has not changed. Between them a run that finds out again what the tests reach. *)
  List.iter Sys.remove (kept ".rest");
  check "without any" ~got:(test ()) ~wanted:list;
  check "once more" ~got:(test ()) ~wanted:list;
  List.iter Sys.remove (List.filter Sys.file_exists before);
  check "without the others" ~got:(test ()) ~wanted:list;
  check "and it is there again" ~got:(string_of_bool (List.length (kept ".rest") >= 4)) ~wanted:"true"

let () = part __FILE__ (fun () -> work (); gone ())
