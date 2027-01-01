(* What the machine code of a program must not have: the same twice, or what is proven. *)

open Tessera
open Harness

(* first gives its array away in the last place, so second has to take it over, and then third as well: else second would have to drop it behind the call, and each round
   would leave something on the stack. *)
let handed_on () =
  let text =
    "first(n: I64) → I64 ← if n = 0 then 0 else second([n, 1], n)\n\
     second(xs: Array I64, n: I64) → I64 ← if n = 77 then third(xs, n) else third(xs, n + 0 × length(xs))\n\
     third(xs: Array I64, n: I64) → I64 ← if xs[0] < 0 then 0 else first(n - xs[1])\n\
     main(input: String) → String ← f\"{first(length(input))}\"\n"
  in
  match mistakes "p.tes" text with
  | Error found -> check "handed on" ~got:found ~wanted:"a good program"
  | Ok program ->
      let second = List.find (fun (f : Core.func) -> f.name = "second") (fst (Lower.run program)) in
      check "what is handed on in the last place is taken over by all" ~got:(string_of_bool (List.length (Str.split_delim (Str.regexp_string "drop") (Core.print second)) > 1)) ~wanted:"false"

(* A value that nobody makes anew is not taken apart for a call: there would only be more words to hand on. *)
let only_objects () =
  let takes ms =
    let text =
      "type Mark ← Low(I64) | High(String)\n\
       size(m: Mark, n: I64) → I64 ← if n > 90 then size(m, n - 1) else match m\n  Low(k) → k + n\n  High(text) → length(text) + n\n\
       main(input: String) → String ←\n  ms ← [Mark.Low(length(input)), Mark.High(input)]\n  f\"{size(ms[length(input)], 1) + size(" ^ ms ^ ", 2)}\"\n"
    in
    match mistakes "p.tes" text with
    | Error found -> found
    | Ok program -> string_of_int (List.length (List.find (fun (f : Core.func) -> f.name = "size") (fst (Lower.run program))).params)
  in
  check "words of a parameter: only objects are handed over, and one that is made" ~got:(takes "ms[1]" ^ " " ^ takes "if length(input) > 3 then Low(3) else High(input)") ~wanted:"2 4"

(* Whoever has an object hands over its words behind the test of its case, so the call stands there for each, but not for six. A record that is there already stays one word.
   And what is found out late makes src/flat.ml begin again. If that happened for each value, a program that is twice as large would take eight times as long: 50 s with 800 loops. *)
let opened_for_a_call () =
  let all n sep form = String.concat sep (List.init n form) in
  (* For each type a function that gets one from an array and one that is new. *)
  let one name form value made =
    Printf.sprintf "type %s ← %s\nsize%s(m: %s, n: I64) → I64 ← if n > 90 then size%s(m, n - 1) else %s\n\
                    go%s(ms: Array %s, n: I64) → I64 ← if n > 90 then go%s(ms, n - 1) else size%s(ms[n], 1)\n" name form name name name value name name name name,
    Printf.sprintf "go%s([%s], k) + size%s(%s, 2)" name made name made
  in
  let cases name n =
    one name (all n " | " (Printf.sprintf "%s%d(I64)" name)) ("match m\n" ^ all n "\n" (fun i -> Printf.sprintf "  %s%d(k) → k + n + %d" name i i)) (Printf.sprintf "(if k > 3 then %s.%s0(k) else %s.%s1(k))" name name name name)
  in
  (* Loops that give up the same part of their state, since size is one function for all. *)
  let loops =
    ( "type Mark ← Low(I64) | High(String)\ntype S ← ⟨a: Mark, b: Mark, c: Mark, d: I64, e: I64⟩\n\
       size(m: Mark, n: I64) → I64 ← if n > 90 then size(m, n - 1) else match m\n  Low(k) → k + n\n  High(t) → length(t) + n\n"
      ^ all 6 "" (fun i ->
            Printf.sprintf "loop%d(s: S, n: I64) → S ← if n = 0 then s else loop%d(⟨..s, a: s.b, b: if size(s.a, n) > 5 then Low(n) else High(\"q\"), c: s.a, d: s.d + size(s.c, n)⟩, n - 1)\n\
                            u%d(k: I64) → I64 ← if k > 90 then u%d(k - 1) else\n  s ← loop%d(S⟨a: Low(k), b: High(\"z\"), c: Low(2), d: 1, e: 2⟩, 5)\n  s.d + size(s.a, 1)\n" i i i i i),
      all 6 " + " (Printf.sprintf "u%d(k)") )
  in
  (* Functions that hand on to the next one what is always an object. *)
  let handed_on =
    ( "type Item ← Few(I64) | Many(String)\n"
      ^ all 6 "" (fun i ->
            Printf.sprintf "on%d(m: Item, n: I64) → I64 ← if n > 90 then on%d(m, n - 1) else (match m\n    Few(k) → k\n    Many(t) → length(t))%s\n" i i
              (if i = 0 then "" else Printf.sprintf " + on%d(m, n)" (i - 1))),
      "on5([Item.Few(k), Item.Many(input)][k], 1)" )
  in
  let parts = [ cases "Three" 3; cases "Six" 6; one "Row" "⟨a: I64, b: I64⟩" "m.a + m.b + n" "Row⟨a: k, b: 2⟩"; loops; handed_on ] in
  let text = String.concat "" (List.map fst parts) ^ "main(input: String) → String ←\n  k ← length(input)\n  f\"{" ^ String.concat " + " (List.map snd parts) ^ "}\"\n" in
  match mistakes "p.tes" text with
  | Error found -> check "calls that get an object" ~got:found ~wanted:"a good program"
  | Ok program ->
      let found most =
        let before = !Flat.most_rounds in
        Flat.most_rounds := most;
        let plan = Fun.protect ~finally:(fun () -> Flat.most_rounds := before) (fun () -> fst (Lower.run program)) in
        let named name = List.find (fun (f : Core.func) -> f.name = name) plan in
        let one name =
          let calls = List.length (Str.split_delim (Str.regexp_string ("size" ^ name ^ "(")) (Core.print (named ("go" ^ name)))) - 1 in
          Printf.sprintf "%s %d words, %d calls" name (List.length (named ("size" ^ name)).params - 1) calls
        in
        String.concat "; " (List.map one [ "Three"; "Six"; "Row" ])
      in
      check "the words of an object: a call for each of three cases, one for all of six, and none of a record" ~got:(found !Flat.most_rounds) ~wanted:"Three 2 words, 3 calls; Six 2 words, 1 calls; Row 1 words, 1 calls";
      check "loops that give up the same part, and functions that hand on what is an object: few rounds" ~got:(if !Flat.rounds <= 5 then "few" else string_of_int !Flat.rounds) ~wanted:"few";
      check "in the last round both sides of a call are the same: an object" ~got:(found 0) ~wanted:"Three 1 words, 1 calls; Six 1 words, 1 calls; Row 1 words, 1 calls";
      check "and it is the last one" ~got:(string_of_int !Flat.rounds) ~wanted:"1"

(* minBy calls its function in two places. If that stood in both, each level would double the code. *)
let calls_in_two_places () =
  let rec nested n = if n = 0 then "x0" else Printf.sprintf "getOr(minBy(xs, x%d ↦ x%d + %s), 0)" n n (nested (n - 1)) in
  let size n =
    match mistakes "p.tes" (Printf.sprintf "f(xs: Array I64, x0: I64) → I64 ← %s\nmain(input: String) → String ← f\"{f([1, 2], length(input))}\"\n" (nested n)) with
    | Error found -> check "minBy in minBy" ~got:found ~wanted:"a good program"; 0
    | Ok program -> String.length (Clif.program (Lower.run program))
  in
  let small = size 2 and large = size 8 in
  check "minBy in minBy: the code does not double at each level" ~got:(string_of_bool (large < 5 * small)) ~wanted:"true"

(* An arm that reads one field must not say what becomes of all others: with 1,000 fields that was 60 MB of text for Cranelift (bn-s255). *)
let one_field_for_each_arm () =
  let size n =
    let all sep one = String.concat sep (List.init n one) in
    let text =
      Printf.sprintf "type R ← ⟨%s⟩\nget(r: R, name: String) → String ← match name\n%s  _ → name\nmain(input: String) → String ← get(⟨%s⟩, input)\n"
        (all ", " (Printf.sprintf "f%d: String")) (all "" (fun i -> Printf.sprintf "  \"f%d\" → r.f%d\n" i i)) (all ", " (fun i -> Printf.sprintf "f%d: f\"{input}%d\"" i i))
    in
    match mistakes "p.tes" text with
    | Error found -> check "a field for each arm" ~got:found ~wanted:"a good program"; 0
    | Ok program -> String.length (Clif.program (Lower.run program))
  in
  let small = size 50 and large = size 200 in
  check "a field for each arm: the code grows with the fields, not with their square" ~got:(string_of_bool (large < 5 * small)) ~wanted:"true"

(* With more fields than registers all of them become objects. One after the other, with all words counted anew for each, that took 1.6 s for 1,000 fields. The words that OCaml
   allocates are the same number each time, and they grow with the work. *)
let many_cases_in_a_record () =
  let work n =
    let all sep one = String.concat sep (List.init n one) in
    let look i = Printf.sprintf "look%d(r: R) → I64 ← match r.f%d\n  Some(Some(k)) → k\n  Some(None) → 2\n  None → 1\n" i i in
    let text =
      Printf.sprintf "type R ← ⟨%s⟩\nstep(r: R, n: I64) → R ← if n = 0 then r else step(⟨..r, f0: Some(Some(n))⟩, n - 1)\n%smain(input: String) → String ←\n  r ← step(⟨%s⟩, length(input))\n  f\"{sum([%s])}\"\n"
        (all ", " (Printf.sprintf "f%d: Option (Option I64)")) (all "" look) (all ", " (Printf.sprintf "f%d: None")) (all ", " (Printf.sprintf "look%d(r)"))
    in
    match mistakes "p.tes" text with
    | Error found -> check "many cases in a record" ~got:found ~wanted:"a good program"; 0.0
    | Ok program ->
        let before = Gc.minor_words () in
        ignore (Lower.run program);
        Gc.minor_words () -. before
  in
  let small = work 40 and large = work 160 in
  check "many cases in a record: the work grows with them, not with their square" ~got:(string_of_bool (large < 5.0 *. small)) ~wanted:"true"

(* A record that holds the same one twice, and that one too. One caller has an object, so somebody asks whether all of that can be taken apart: once for each part, and not for each
   way to it. With 24 types that was 32 G instructions instead of 0.02. *)
let twice_the_same_inside () =
  let work n =
    let all from one = String.concat "" (List.init (n + 1 - from) (fun i -> one (i + from))) in
    let text =
      Printf.sprintf
        "type T0 ← ⟨a: I64, b: I64⟩\n%sread(o: Option T%d, k: I64) → I64 ← if k > 9 then read(o, k - 1) else match o\n  Some(t) → t%s + k\n  None → k\nkept(xs: Array (Option T%d), sum: I64) → I64 ← match xs\n  [] → sum\n  [first, ..rest] → kept(rest, sum + read(first, sum))\nmade(n: I64) → I64 ←\n  t0 ← T0⟨a: n, b: n⟩\n%s  if n > 9 then made(n - 1) else read(if n < 0 then None else Some(t%d), n)\nmain(input: String) → String ← f\"{kept([None], length(input)) + made(length(input))}\"\n"
        (all 1 (fun i -> Printf.sprintf "type T%d ← ⟨a: T%d, b: T%d⟩\n" i (i - 1) (i - 1)))
        n (all 0 (fun _ -> ".a")) n
        (all 1 (fun i -> Printf.sprintf "  t%d ← T%d⟨a: t%d, b: t%d⟩\n" i i (i - 1) (i - 1)))
        n
    in
    match mistakes "p.tes" text with
    | Error found -> check "twice the same inside" ~got:found ~wanted:"a good program"; 0.0
    | Ok program ->
        let before = Gc.minor_words () in
        ignore (Lower.run program);
        Gc.minor_words () -. before
  in
  let small = work 7 and large = work 14 in
  check "a record that holds the same one twice, 14 deep: the work grows with the types" ~got:(string_of_bool (large < 5.0 *. small)) ~wanted:"true"

(* The same where an arm changes one field: 400 of them were 30 MB. A record of few words is made anew, which takes less time than the call; so is one that gets a new array,
   since the old one goes first then. *)
let one_change_for_each_arm () =
  let code ?(more = "") n lines =
    let all sep one = String.concat sep (List.init n one) in
    let text =
      Printf.sprintf "type R ← ⟨%s, n: I64, xs: Array I64⟩\nset(r: R, name: String) → R ← match name\n%s%s  _ → r\nmain(input: String) → String ← set(⟨%s, n: 1, xs: [1]⟩, input).f0\n"
        (all ", " (Printf.sprintf "f%d: String")) (String.concat "" (List.init lines (fun i -> Printf.sprintf "  \"f%d\" → ⟨..r, f%d: name⟩\n" i i))) more (all ", " (fun i -> Printf.sprintf "f%d: f\"{input}%d\"" i i))
    in
    match mistakes "p.tes" text with
    | Error found -> check "a change for each arm" ~got:found ~wanted:"a good program"; ""
    | Ok program -> Clif.program (Lower.run program)
  in
  let each = (String.length (code 30 12) - String.length (code 30 1)) / 11 in
  if each > 700 then check "a change for each arm of a record with 32 words: letters for each" ~got:(string_of_int each) ~wanted:"at most 700";
  let is_changed text = string_of_bool (Shown.contains text "tes_change") in
  check "who is changed by the runtime: 12 words, 32 words, 32 words that get an array as long as they say"
    ~got:(String.concat " " (List.map is_changed [ code 10 1; code 30 1; code 30 0 ~more:"  \"xs\" → ⟨..r, xs: map(0..<r.n, x ↦ x + 1)⟩\n" ]))
    ~wanted:"false true false"

(* What is proven costs nothing when the program runs: no check, and no array that has to stay for one. *)
let proven_lengths () =
  let text = Build.read_file "files/proven_lengths.tes" in
  let code text = match mistakes "p.tes" text with Ok program -> Clif.program (Lower.run program) | Error found -> failwith found in
  let without = Made.without_lengths text in
  check "a length or limit in a type does not change the code" ~got:(Printf.sprintf "%b %b" (without <> text) (code text = code without)) ~wanted:"true true"

(* A function that is called with a function has a copy for it. *)
let known_functions () =
  let made ?(others = 0) text =
    let more = String.concat "" (List.init others (fun i -> Printf.sprintf "g%d(n: I64) → I64 ← if n < %d then n else g%d(n - 1) + remainder(n × n, 7) - remainder(n, 5)\n" i i i)) in
    let sum = String.concat " + " ("0" :: List.init others (Printf.sprintf "g%d(k)")) in
    match mistakes "p.tes" (text ^ more ^ Printf.sprintf "main(input: String) → String ←\n  k ← length(input)\n  f\"{%s} {run(k)}\"\n" sum) with
    | Error found -> failwith found
    | Ok program -> program
  in
  let over = "over(n: I64, x: I64, f: I64 → I64) → I64 ← if n = 0 then x else over(n - 1, f(x) + remainder(x, 7) × remainder(x, 9), f)\nplus(k: I64) → (I64 → I64) ← x ↦ x + k\n" in
  let copies ?others ?(of_ = "over") text =
    let functions = List.map (fun (f : Core.func) -> f.name) (fst (Lower.run (made ?others (over ^ text)))) in
    List.length (List.filter (fun name -> Core.original name = of_ && name <> of_) functions)
  in
  let one = "run(k: I64) → I64 ← over(3, 1, plus(k)) + over(k, 1, plus(10)) + over(4, 1, plus(k + 1))\n" in
  let two = "run(k: I64) → I64 ← over(3, 1, plus(k)) + over(k, 1, plus(10)) + over(4, 1, x ↦ x × k) + over(k, 1, x ↦ x × 3)\n" in
  let outer = "outer(n: I64, f: I64 → I64) → I64 ← if n = 0 then 0 else outer(n - 1, f) + over(n, 1, f)\nrun(k: I64) → I64 ← outer(k, x ↦ x + k) + over(k, 2, x ↦ x + k)\n" in
  check "one copy for the same function with other values" ~got:(Printf.sprintf "%d %d" (copies one) (copies two)) ~wanted:"1 3";
  check "a function that only hands it on has a copy too" ~got:(Printf.sprintf "%d %d" (copies ~of_:"outer" outer) (copies outer)) ~wanted:"1 2";
  (* With a new function in each round there is a new copy for it, but not without end. *)
  let deeper = "deeper(n: I64, f: I64 → I64) → I64 ← if n = 0 then f(0) + remainder(f(1), 7) × remainder(f(2), 9) else deeper(n - 1, x ↦ 2 × f(x) + n)\nrun(k: I64) → I64 ← deeper(k, x ↦ x + 1)\n" in
  ignore (Lower.run (made ~others:100 deeper));
  check "with a new function in each round: a few copies" ~got:(string_of_bool (!Known.tried < 16)) ~wanted:"true";
  (* Nor any, if each one hands a new one to the next: three lambdas in any order would be hundreds of copies, and nothing would be left for `over`. *)
  let only next = Printf.sprintf "twice(f: I64 → I64) → (I64 → I64) ← x ↦ f(f(x))\nboth(f: I64 → I64) → (I64 → I64, I64) ← (x ↦ f(f(x)), 1)\nturn(n: I64, f: I64 → I64) → I64 ← if n = 0 then f(0) + remainder(f(1), 7) × remainder(f(2), 9) else turn(n - 1, %s)\nrun(k: I64) → I64 ← turn(k, x ↦ x - k) + over(3, 1, plus(k))\n" next in
  let turns next = Printf.sprintf "twice(f: I64 → I64) → (I64 → I64) ← x ↦ f(f(x))\nturn(n: I64, f: I64 → I64) → I64 ←\n  if n = 0 then f(0) + remainder(f(1), 7) × remainder(f(2), 9)\n  else if n < 9 then turn(n - 1, x ↦ f(x) + n)\n  else if n < 99 then turn(n - 1, x ↦ f(x) × n)\n  else turn(n - 1, %s)\nrun(k: I64) → I64 ← turn(k, x ↦ x - k) + over(3, 1, plus(k))\n" next in
  check "a function in a new one for the same place has no copy" ~wanted:"0 1, 1 tried, 0 1, 1 tried, 0 1, 1 tried"
    ~got:(String.concat ", " (List.map (fun text -> let turn = copies ~of_:"turn" text in Printf.sprintf "%d %d, %d tried" turn (copies text) !Known.tried) [ turns "x ↦ f(x) - n"; only "twice(f)"; only "both(f).0" ]));
  (* But one does if only the record around it is new. *)
  let state = "type Env ← ⟨step: I64 → I64, total: I64, name: String⟩\nloop(env: Env, n: I64) → I64 ← if n ≤ 0 then env.total + remainder(n, 7) × remainder(n, 9) else loop(⟨..env, total: env.step(env.total)⟩, n - 1)\nrun(k: I64) → I64 ← loop(⟨step: x ↦ x + k, total: k, name: \"\"⟩, k)\n" in
  check "a record that is made anew around the same function has a copy" ~got:(string_of_int (copies ~of_:"loop" state)) ~wanted:"1";
  (* All copies together are at most as large as the program: here each of 60 functions would get four large ones. *)
  let step i = Printf.sprintf "s%d(n: I64, x: I64, f: I64 → I64) → I64 ← if n = 0 then %sf(x) else s%d(n - 1, f(x)%s, f)\n" i (if i = 0 then "" else Printf.sprintf "s%d(3, x, f) + " (i - 1)) i (String.concat "" (List.init 12 (Printf.sprintf " + remainder(x + n, %d)" |> fun f k -> f (k + 5)))) in
  let run = "run(k: I64) → I64 ← " ^ String.concat " + " (List.init 60 (Printf.sprintf "s3(k, 1, x ↦ x × %d - k)")) ^ "\n" in
  ignore (Lower.run (made (String.concat "" (List.init 4 step) ^ run)));
  check "many functions for large ones: not all 240 have copies" ~got:(string_of_bool (!Known.tried > 3 && !Known.tried < 40)) ~wanted:"true";
  (* Functions that each take along the two before them, or one twice: as many ways through them as leaves of a tree. *)
  let chain next =
    let one i = Printf.sprintf "  f%d: I64 → I64 ← %s\n" i (next i) in
    "after(f: I64 → I64, g: I64 → I64) → (I64 → I64) ← x ↦ g(f(x) + 1)\nrun(k: I64) → I64 ←\n  f0 ← (x: I64) ↦ x + k\n  f1 ← (x: I64) ↦ x × 2 + k\n" ^ String.concat "" (List.init 58 (fun i -> one (i + 2))) ^ "  if k > 100 then f59(k) + f0(k) + f1(k) else k\n"
  in
  let ends text =
    let time seconds = ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = seconds }) in
    let before = Sys.signal Sys.sigvtalrm (Signal_handle (fun _ -> raise Exit)) in
    time 1.0;
    Fun.protect ~finally:(fun () -> time 0.0; Sys.set_signal Sys.sigvtalrm before) (fun () -> match Lower.run (made text) with _ -> "ends" | exception Exit -> "does not end")
  in
  check "functions that take along two others each" ~wanted:"ends, ends"
    ~got:(ends (chain (fun i -> Printf.sprintf "x ↦ if x > %d then f%d(x - 1) else f%d(x + 1)" i (i - 1) (i - 2))) ^ ", " ^ ends (chain (fun i -> Printf.sprintf "after(f%d, f%d)" (i - 1) (i - 1))));
  (* The other limits, right below and right above. A function that is larger than 1000 pieces, more than 40 known values in a call, more than 24 that they take along, *)
  let many n form = String.concat " + " (List.init n form) in
  let large n = Printf.sprintf "large(n: I64, x: I64, f: I64 → I64) → I64 ← if n = 0 then x else large(n - 1, f(x) + %s, f)\nrun(k: I64) → I64 ← large(k, 1, x ↦ x + k)\n" (many n (Printf.sprintf "remainder(x, %d)")) in
  let taken n = Printf.sprintf "run(k: I64) → I64 ←\n%s  over(k, 1, x ↦ x + %s)\n" (String.concat "" (List.init n (fun i -> Printf.sprintf "  a%d ← remainder(k, %d)\n" i (i + 7)))) (many n (Printf.sprintf "a%d")) in
  let nested n = Printf.sprintf "run(k: I64) → I64 ←\n  f0 ← (x: I64) ↦ x + k\n%s  over(k, 1, f%d)\n" (String.concat "" (List.init n (fun i -> Printf.sprintf "  f%d ← (x: I64) ↦ f%d(x) × %d + 1\n" (i + 1) i (i + 2)))) n in
  check "the limits for one copy" ~wanted:"1 0, 1 0, 1 0"
    ~got:(Printf.sprintf "%d %d, %d %d, %d %d" (copies ~of_:"large" (large 40)) (copies ~others:130 ~of_:"large" (large 340)) (copies (taken 20)) (copies (taken 30)) (copies ~others:40 (nested 30)) (copies ~others:40 (nested 45)));
  check "the name of the original" ~got:(String.concat ", " (List.map Core.original [ "over ~12"; "over ~12, the body of over"; "a ~ b"; "~7"; "over ~3 ~45" ])) ~wanted:"over, over, the body of over, a ~ b, ~7, over"

(* A function that does little and gives a case stands where that is looked at. Not one with three calls, and not if an arm would stand there many times. *)
let small_functions () =
  let called text =
    match mistakes "p.tes" (text ^ "main(input: String) → String ← f\"{run([4, 5], length(input))}\"\n") with
    | Error found -> found
    | Ok program ->
        let run = List.find (fun (f : Core.func) -> f.name = "run") (fst (Lower.run program)) in
        String.concat " " (List.filter (fun name -> name <> "run") (List.rev (Cases.look run).calls))
  in
  check "get, map and getOr stand in the place of their calls" ~got:(called "run(xs: Array I64, k: I64) → I64 ← getOr(map(get(xs, k), x ↦ x × 3), 7)\n") ~wanted:"";
  let steps = "step(n: I64) → I64 ← if n < 9 then n else step(n - 7) + step(n - 8)\n" in
  let calls n =
    called
      (Printf.sprintf "%sfound(k: I64) → Option I64 ← if k > 3 then Some(%s) else None\nrun(xs: Array I64, k: I64) → I64 ← getOr(found(k), xs[0])\n" steps
         (String.concat " + " (List.init n (Printf.sprintf "step(k + %d)"))))
  in
  check "with two calls, and with three" ~got:(calls 2 ^ ", " ^ calls 3) ~wanted:"step, found Option.getOr<I64>";
  let arms n =
    called
      (Printf.sprintf "found(k: I64) → Option I64 ← if k > 9 then Some(1) else if k > 7 then Some(k) else if k > 5 then Some(3) else None\n\
                       run(xs: Array I64, k: I64) → I64 ← match found(k)\n  Some(x) → %s\n  None → 0\n"
         (String.concat " + " (List.init n (Printf.sprintf "x × k × %d"))))
  in
  check "a small arm, and a large one that would stand there three times" ~got:(arms 1 ^ ", " ^ arms 30) ~wanted:", found";
  (* Without a limit, 800 cases that are made first and looked at later took 51 s. *)
  let between n =
    called
      (Printf.sprintf "%sfound(k: I64) → Option I64 ← if k > 3 then Some(k) else None\nrun(xs: Array I64, k: I64) → I64 ←\n  one ← found(k)\n%s  getOr(one, xs[0])%s\n" steps
         (String.concat "" (List.init n (fun i -> Printf.sprintf "  y%d ← step(k + %d)\n" i i)))
         (String.concat "" (List.init n (Printf.sprintf " + y%d"))))
  in
  check "looked at behind 5 other names, and behind 101" ~got:(between 5 ^ ", " ^ between 101) ~wanted:"step, found step Option.getOr<I64>"

let () = part __FILE__ ~side:"stops" (fun () -> small_functions (); known_functions (); only_objects (); opened_for_a_call (); proven_lengths (); calls_in_two_places (); handed_on (); one_field_for_each_arm (); one_change_for_each_arm (); many_cases_in_a_record (); twice_the_same_inside ())
