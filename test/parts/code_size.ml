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

let () = part __FILE__ ~side:"stops" (fun () -> known_functions (); proven_lengths (); calls_in_two_places (); handed_on (); one_field_for_each_arm (); one_change_for_each_arm (); many_cases_in_a_record ())
