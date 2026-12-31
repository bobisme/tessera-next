(* What functions promise, tried on random values: src/tried.ml. *)

open Tessera

(* tried.txt is written like places.txt. Fewer inputs than usual, since each costs something. *)
let answer ~old:_ text =
  match Files.program ~read:Build.try_read "p.tes" text with
  | Error ((pos, message) :: _), _ -> failwith (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
  | Error [], _ -> assert false
  | Ok program, texts ->
      Tried.wanted := 60;
      Tried.most_rounds := 1000;
      let functions = Tried.functions program in
      fst (Tried.answer ~all:true program ~texts (List.map (fun f -> (f, None)) functions))

let changes check entry = Take_notice.changes ~list:answer check entry

(* What is kept, and how the command ends. There are no tests, so nothing has to be linked. *)
let command (tessera : ?check:bool -> string list -> wanted:string -> unit) _ cache =
  (* What is tried must not hang on the clock. `others` has the end of the time. *)
  Unix.putenv "TESSERA_TRY_SECONDS" "1000";
  let folder = Filename.concat (Filename.dirname cache) "promised" in
  let folder = Packages.into folder in
  let file name = Filename.concat folder name in
  let main = file "main.tes" in
  let write ?(cent = "n") ?(from = "n ≥ 0") ?(twice = "2 × prices.Price.cents(p)") () =
    Build.write_file (file "prices.tes")
      (Printf.sprintf "pub opaque type Price ← Cents(I64)\n  pub cents(Cents(n): Price) → I64 ← %s\npub of(n: I64) → Option Price ← if %s ∧ n < 100000 then Some(Price.Cents(n)) else None\n" cent from);
    Build.write_file main
      (Printf.sprintf "use self.prices\ntwice(p: prices.Price) → (n: I64)\n  ensures n ≥ 0\n  ← %s\nother(n: I64) → (it: I64)\n  requires n < 10\n  ensures it < 10\n  ← n\n" twice)
  in
  let test ?(words = []) wanted = tessera ([ "test"; main ] @ words) ~wanted:("0 tests run, 0 failed\n" ^ wanted) in
  let good = "promises of twice, other tried with 38 to 200 inputs, 0 broken\n(code 0)" in
  write ();
  test good;
  test "0 promises tried; 2 unchanged since they were kept\n(code 0)";
  test ~words:[ "--all" ] good;
  (* What it calls. *)
  write ~cent:"n + 0" ();
  test "promises of twice tried with 200 inputs, 0 broken; 1 unchanged since they were kept\n(code 0)";
  (* What makes its values. A broken promise is tried again each time. *)
  write ~from:"n ≥ -1" ();
  let broken = "FAILED what twice promises\n  twice(Price(…)) gives -2\n  with p = prices.of(-1)\n  line 3: twice ensures n ≥ 0, but n = -2\npromises of twice tried, 1 broken; 1 unchanged since they were kept\n(code 1)" in
  test broken;
  test broken;
  (* A stop is one, too, each time. *)
  Build.write_file main "middle(xs: Array I64) → (m: I64)\n  ensures m ∈ xs\n  ← sort(xs)[length(xs) // 2]\n";
  let stopped =
    "FAILED middle stops for an input that its signature allows\n  middle([])\n  line 3: index 0 is out of bounds, the length is 0\n  requires length(xs) > 0 would refuse it, and no other. For input from outside write validates … else …; or give a result here.\npromises of middle tried, 0 broken, 1 stopped\n(code 1)"
  in
  test stopped;
  test stopped

(* The time ends after the first function: which one is that, and does the next run go on? *)
let others (check : Keys.check) =
  Tried.wanted := 20;
  let program text = match Files.program ~read:Build.try_read "p.tes" text with Ok program, _ -> program | Error _, _ -> failwith "a good program" in
  (* A function that has run in a test before, where nobody counted its steps. *)
  let down = program "down(n: I64) → (r: I64)\n  ensures r = 0\n  ← if n = 0 then 0 else down(n - 2)\ntest down\n  \"even\": 4 ⇒ 0\n" in
  let passed = (Eval.run_tests down).code = 0 and steps = !Tried.most_steps in
  Tried.most_steps := 1000;
  let found = Fun.protect ~finally:(fun () -> Tried.most_steps := steps) (fun () -> Tried.try_one down ~texts:[] "down") in
  check "steps are counted, whoever ran the function before" ~got:(Printf.sprintf "%b %b" passed (found.endless > 0)) ~wanted:"true true";
  let grown x = Compare.side (program (Printf.sprintf "f(x: a, n: I64) → I64 ← if n = 0 then 0 else 1 + f(%s, n - 1)\nmain(input: String) → String ← f\"{f(1, length(input))}\"\n" x)) in
  let got side = match Compare.outcome side "f" [ Types.i64 ] [ I 1L; I 50L ] with Gave (I n) -> Int64.to_string n | _ -> "nothing" in
  check "a type that is twice as large at each call" ~got:(got (grown "(x, x)")) ~wanted:"50";
  let longer = grown "[x]" in
  let got = got longer in
  check "a type that is longer at each call is written out only at first" ~got:(Printf.sprintf "%s %b" got (Eval.Known.length longer.known.ready < 40)) ~wanted:"50 true";
  let many = Compare.side (program "f(n: I64) → Array I64 ← fold([..0..<n], [], (all, i) ↦ [..all, i])\nmain(input: String) → String ← f\"{f(length(input))}\"\n") in
  let got = match Compare.outcome many "f" [] [ I 20L ] with Gave (A items) -> Array.length items | _ -> -1 in
  check "compare gets an array as it is, and not one that can still grow" ~got:(string_of_int got) ~wanted:"20";
  let times = ref 0 in
  let made = Eval.once (fun () -> incr times; if !times = 1 then raise Stack_overflow else !times) in
  let ask () = try string_of_int (Eval.get made) with Stack_overflow -> "full" in
  let first = ask () in
  let second = ask () in
  check "what could not be prepared is tried again, and then kept" ~got:(String.concat " " [ first; second; ask () ]) ~wanted:"full 2 2";
  let code ?(b = "n + 1") () =
    Printf.sprintf "a(n: I64) → (out: I64)\n  ensures out > n\n  ← b(n) + 1\nb(n: I64) → (out: I64)\n  ensures out > n\n  ← %s\nc(n: I64) → (out: I64)\n  ensures out > n\n  ← n + 3\n" b
  in
  let run ?(seconds = 0.0) text =
    match Files.program ~read:Build.try_read "p.tes" text with
    | Error _, _ -> failwith "a good program"
    | Ok program, texts ->
        (* As in bin/main.ml. *)
        let functions = Tried.functions program in
        let made = Lower.all_tests { program with tests = List.map (Tried.as_test program ~texts) functions } in
        let keys = Unchanged.keys ~setup:"" made.functions (List.map (fun (test : Lower.test) -> test.work) made.tests) in
        fst (Tried.answer ~seconds ~cores:1 ~all:false program ~texts (List.map2 (fun f key -> (f, Tried.key program f key [])) functions keys))
  in
  let one ?(unchanged = 0) ?(later = 0) name =
    Printf.sprintf "promises of %s tried with 20 inputs, 0 broken%s\n%s" name
      (if unchanged = 0 then "" else Printf.sprintf "; %d unchanged since they were kept" unchanged)
      (if later = 0 then "" else Printf.sprintf "promises of %d more functions not tried yet, to keep this short: the next tessera test goes on with them, --all tries all\n" later)
  in
  Keys.with_cache @@ fun _ ->
  let at_once name ~got ~wanted = check ("when the time ends: " ^ name) ~got ~wanted in
  at_once "the first" ~got:(run (code ())) ~wanted:(one "a" ~later:2);
  at_once "it goes on" ~got:(run (code ())) ~wanted:(one "b" ~unchanged:1 ~later:1);
  at_once "to the end" ~got:(run (code ())) ~wanted:(one "c" ~unchanged:2);
  at_once "nothing is left" ~got:(run (code ())) ~wanted:"0 promises tried; 3 unchanged since they were kept\n";
  at_once "what was changed itself comes before its callers" ~got:(run (code ~b:"n + 2" ())) ~wanted:(one "b" ~unchanged:1 ~later:1);
  at_once "then these" ~got:(run (code ~b:"n + 2" ())) ~wanted:(one "a" ~unchanged:2);
  (* It is never good, but must not stand in the way of the others. *)
  let never = "a(n: I64) → I64\n  requires n < n\n  ← n\n" and rest = "b(n: I64) → (out: I64)\n  ensures out > n\n  ← n + 4\n" in
  let first = run (never ^ rest) in
  check "a function without inputs is tried" ~got:(string_of_bool (String.starts_with ~prefix:"a is not tested by this: none of " first)) ~wanted:"true";
  at_once "one without inputs comes last the next time" ~got:(run (never ^ rest)) ~wanted:(one "b" ~later:1);
  (* Now b is the same itself, but not what it calls. *)
  let calls n = never ^ Printf.sprintf "b(n: I64) → (out: I64)\n  ensures out > n\n  ← more(n)\nmore(n: I64) → I64 ← n + %d\n" n in
  ignore (run ~seconds:9.0 (calls 1));
  at_once "nor does it take the time of a function that calls what has changed" ~got:(run (calls 2)) ~wanted:(one "b" ~later:1);
  let most = !Tried.most_work in
  Tried.most_work := 20_000;
  let slow = "slow(n: I64) → (out: I64)\n  ensures out = 0\n  ← down(300)\ndown(n: I64) → I64 ← if n = 0 then 0 else down(n - 1)\nquick(n: I64) → (out: I64)\n  ensures out = n\n  ← n\n" in
  check "a slow function has fewer inputs" ~got:(run ~seconds:9.0 slow) ~wanted:"promises of slow, quick tried with 8 to 20 inputs (1 of them with fewer than 20, since they take long), 0 broken\n";
  Tried.most_work := most;
  let many = String.concat "" (List.init 20 (fun i -> Printf.sprintf "f%d(n: I64) → (out: I64)\n  ensures out > n\n  ← n + %d\n" i (i + 5))) in
  let answer = match Files.program ~read:Build.try_read "p.tes" many with Ok program, texts -> fst (Tried.answer ~all:true program ~texts (List.map (fun f -> (f, None)) (Tried.functions program))) | _ -> "" in
  check "twenty, several at once" ~got:answer ~wanted:"promises of f0, f1, f2, f3, f4, f5, f6, f7 and 12 more tried with 20 inputs, 0 broken\n"
