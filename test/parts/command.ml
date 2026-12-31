(* The command itself: bin/main.ml. *)

open Tessera
open Harness

let command () =
  let birds = "../programs/birds/program.tes" in
  let input, table = List.hd Birds.cases in
  let file name = Filename.concat folder name in
  let tessera check ?input ?check:memory words ~wanted =
    check ("tessera " ^ String.concat " " words) ~got:(show (Build.execute ?input ?check:memory "../bin/main.exe" words)) ~wanted
  in
  (* All parts at the same time. One cache for them, in which the digests of the Rust parts stand already. *)
  let part about work = apart ~about (fun check -> work (check : Keys.check) (tessera check)) in
  Keys.with_cache @@ fun _ ->
  ignore (Build.setup ());
  apart (fun check ->
      Types.count := 0;
      Scope.local_count := 0;
      Check.use_snapshot snapshot;
      ignore (Lazy.force !Check.library_now);
      let counts = (!Types.count, !Scope.local_count) in
      ignore (Check.snapshot ());
      check "and goes on counting where the library ends" ~got:(string_of_bool (counts = !Check.library_counts && fst counts > 0 && snd counts > 0)) ~wanted:"true";
      (* As Array.take(xs, -1) in the prelude: nobody else asks this of the library itself. *)
      check "no call inside of the library surely breaks a promise" ~got:(String.concat "; " (List.map snd (Checked.broken_in_library ()))) ~wanted:"";
      check "the compiler starts with the library as the checker leaves it" ~got:(Digest.to_hex (Digest.string snapshot)) ~wanted:(Digest.to_hex (Digest.string (Check.snapshot ()))));
  part "check" (fun _ tessera ->
      let wrong = file "wrong.tes" in
      Build.write_file wrong "f(n: I64) → String ← n\n";
      tessera [ "check"; birds ] ~wanted:"(code 0)";
      tessera [ "check"; "--fix"; birds ] ~wanted:"a good program\n(code 0)";
      let broken = file "broken.tes" in
      Build.write_file broken "f(a: Bool, b: Bool) → Bool ← a && b\ng(n: I64) → I64 ← missing(n)\n";
      tessera [ "check"; broken; "--json" ]
        ~wanted:(Printf.sprintf
          "{\"good\": false,\n \"mistakes\": [\n  {\"message\": \"unexpected &, write ∧ or and\", \"places\": [{\"file\": \"%s\", \"line\": 1, \"col\": 32, \"repair\": {\"fix\": true, \"edits\": [{\"line\": 1, \"col\": 32, \"endLine\": 1, \"endCol\": 34, \"text\": \"∧\"}]}}], \"morePlaces\": 0}], \"moreMistakes\": 0,\n \"hints\": [], \"moreHints\": 0, \"olderHints\": 0}\n(code 1)" broken);
      tessera [ "check"; broken; "--fix" ]
        ~wanted:(Printf.sprintf
          "%s:1:32: && → ∧\n%s: written\nseen only now, since the file could not be read before:\n%s:2:19: there is no function missing\n  g(n: I64) → I64 ← missing(n)\n  %s^\n(code 1)" broken broken broken (String.make 18 ' '));
      let no_main = file "no_main.tes" in
      Build.write_file no_main "f() → I64 ← 1\n";
      List.iter (fun form -> tessera [ form; no_main ] ~wanted:(no_main ^ ": there is no main\n(code 1)")) [ "core"; "clif" ];
      tessera [ "check"; wrong ]
        ~wanted:(Printf.sprintf "%s:1:22: expected String, got I64\n  f(n: I64) → String ← n\n  %s^\n(code 1)" wrong (String.make 21 ' ')));
  part "mains" (fun check tessera -> Mains_pasted.command check (fun words ~wanted -> tessera words ~wanted) (file "other_main.tes"));
  part "run" (fun _ tessera -> tessera ~input [ "run"; birds ] ~wanted:table);
  part "run ends" (fun check _ -> Keys.run_ends check);
  part "killed while it writes" (fun check _ -> Keys.killed_while_it_writes check);
  part "look" (fun check tessera ->
      Looks.command (fun words ~wanted -> tessera words ~wanted) check (Filename.temp_dir ~temp_dir:folder "look" "");
      Looks.example check);
  part "test" (fun _ tessera -> tessera [ "test"; "failing.tes" ] ~wanted:(Failing.failing ~small:true));
  part "stock: check and run" (fun _ tessera ->
      let missing = file "missing" in
      tessera [ "check"; Stock.path ] ~wanted:"(code 0)";
      tessera [ "run"; Stock.path; "--"; missing ] ~wanted:(Printf.sprintf "reading %s: NotFound\n(code 1)" missing));
  part "stock: test" (fun _ tessera -> tessera [ "test"; Stock.path ] ~wanted:(all_good Stock.path ~others:Stock.others));
  part "stock: build" (fun check tessera ->
      let target = file "stock" in
      tessera [ "build"; Stock.path; "-o"; target ] ~wanted:"(code 0)";
      tessera [ "build"; Stock.path; "-o"; "nowhere/" ] ~wanted:"-o needs the name of a file, and \"nowhere/\" is none\n(code 1)";
      tessera [ "build"; Stock.path; "-o"; file "nowhere/stock" ] ~wanted:(Printf.sprintf "cannot write %s: there is no folder %s\n(code 1)" (file "nowhere/stock") (file "nowhere"));
      check "the program that tessera build made of several files" ~got:(show (Build.execute target [])) ~wanted:"usage: stock FILE\n(code 2)");
  part "packages" (fun _ tessera -> Packages.command (fun words ~wanted -> tessera words ~wanted) (file "alone"));
  part "kept packages" (fun _ tessera -> Packages.kept_command (fun words ~wanted -> tessera words ~wanted) (file "alone_too"));
  part "several files" (fun check tessera ->
      (* A mistake in another file, with its line. *)
      let folder = Packages.into (file "package") in
      let one = Filename.concat folder "one.tes" and other = Filename.concat folder "other.tes" in
      Build.write_file one "c ← self.other.a\n";
      Build.write_file other "pub a ← 1\nb: String ← a\n";
      tessera [ "check"; one ] ~wanted:(Printf.sprintf "%s:2:13: expected String, got I64\n  b: String ← a\n              ^\n(code 1)" other);
      Sys.remove other;
      tessera [ "check"; one ]
        ~wanted:(Printf.sprintf "%s:1:5: cannot read the file of self.other: %s: No such file or directory\n  c ← self.other.a\n      ^\n(code 1)" one other);
      check "tessera without words" ~got:(string_of_int (Build.execute "../bin/main.exe" []).code) ~wanted:"2");
  List.iter
    (fun (about, work) -> part about (fun check tessera -> Keys.with_cache (fun cache -> work (fun ?check words ~wanted -> tessera ?check words ~wanted) check cache)))
    [
      ("keys", Keys.command); ("keys: stops", Keys.command_stops); ("notice: test", Take_notice.command_test); ("notice: places", Take_notice.command_places);
      ("compare", Compared.command); ("promises", Promised.command); ("hints", Hinting.command);
    ];
  let before = !failures in
  collect ();
  if !failures > before then Results.failed ~setup None

let () = part __FILE__ command
