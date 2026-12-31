(* Types without an end: files/grows.tes, and what no code can be made for. *)

open Tessera
open Harness

(* What the checker lets pass, but no machine code can be made for. *)
let without_end () =
  let grows = "files/grows.tes" in
  (match mistakes grows (Build.read_file grows) with
  | Error found -> check grows ~got:found ~wanted:"a good program"
  | Ok program -> tests_in_evaluator program (fun o -> check (grows ^ ", evaluator") ~got:(all show o) ~wanted:(all_good grows)));
  let refused name text wanted =
    let got = match mistakes "p.tes" text with Error found -> found | Ok program -> ( match Lower.tests program with _ -> "good" | exception Syntax.Mistake (pos, why) -> Printf.sprintf "%d: %s" pos.line why) in
    check ("without an end: " ^ name) ~got ~wanted
  in
  let grow = "type Grow a ← Stop | On(a, Grow (a, a))\n" and words = "calls itself, or what leads back to it, with a larger type each time, and no code can be made for types without end" in
  refused "a function" (grow ^ "depth(x: Grow a) → I64 ← match x\n  Stop → 0\n  On(_, rest) → 1 + depth(rest)\ntest \"a\"\n  assert depth(Grow.On(1, Grow.Stop)) = 1\n") ("2: depth " ^ words);
  refused "an operator"
    (grow ^ "  (x: Grow a) + (y: Grow a) ← match (x, y)\n    (On(a, v), On(_, w)) → Grow.On(a, v + w)\n    _ → Grow.Stop\n  0 ← Grow.Stop\ntest \"a\"\n  assert Grow.On(1, Grow.Stop) + Grow.Stop is Stop\n")
    ("2: Grow.+ " ^ words);
  refused "an order"
    (grow ^ "  (x: Grow a) < (y: Grow a) where Ord a ← match (x, y)\n    (On(_, v), On(_, w)) → v < w\n    _ → false\ntest \"a\"\n  assert ¬(Grow.On(1, Grow.Stop) < Grow.Stop)\n")
    ("2: Grow.< " ^ words);
  (* A generic function can be called with everything, so only the build sees these. The place is the call that led there. *)
  refused "a text" (grow ^ "shown(x: a) → String ← f\"{x}\"\ntest \"a\"\n  assert shown(Grow.On(1, Grow.Stop)) = \"\"\n") "4: shown with Grow I64 leads to more and more types, and no code can be made for types without end; write the text yourself, below type Grow a: f\"{value}\" ← …";
  List.iter
    (fun (name, fields) ->
      let text = "type Node ← ⟨" ^ fields ^ "⟩\nproperty \"p\"\n  for x: Node\n    assert x = x\n" in
      let drawn = match mistakes "p.tes" text with Error found -> found | Ok program -> (Eval.run_tests program).out in
      check ("a record without a value is not drawn" ^ name) ~got:drawn ~wanted:"FAILED \"p\"\n  stopped: Node has no value: each one would have to contain another\n1 tests run, 1 failed\n")
    (* Where names decide it: what nobody needs to calculate for is refused before, see refused/no_value.txt. *)
    [ (", with one more than another has", "values: Array I64 [n], n: I64[0..], others: Array Node [n + 1]"); (", with a number that is never 0", "n: I64[1..], others: Array Node [n]") ];
  (* All has a Row of each of n types, and a Row one Two with each of them: n × n types with parameters. How many types there are beside them does not matter. *)
  let squared n others =
    let each make = String.concat "" (List.init n make) in
    let text =
      each (fun i -> Printf.sprintf "type T%d ← A%d | B\n" i i)
      ^ String.concat "" (List.init others (fun i -> Printf.sprintf "type Other%d ← C%d | D\n" i i))
      ^ Printf.sprintf "type Two a b ← ⟨one: Option a, two: Option b⟩\ntype Row a ← ⟨n: I64%s⟩\ntype All ← ⟨n: I64%s⟩\nsame(all: All) → Bool ← all = all\n"
          (each (fun i -> Printf.sprintf ", p%d: Option (Two a T%d)" i i))
          (each (fun i -> Printf.sprintf ", p%d: Option (Row T%d)" i i))
    in
    match mistakes "p.tes" text with Error found -> String.concat " " (List.take 5 (List.tl (String.split_on_char ' ' found))) | Ok _ -> "good"
  in
  check "too many types, whatever else is there" ~got:(String.concat ", " [ squared 35 0; squared 40 0; squared 40 300 ]) ~wanted:"good, = does not work for, = does not work for";
  refused "one step at a time" "f(x: a, n: I64) → I64 ← if n = 0 then 0 else f([x], n - 1)\ntest \"a\"\n  assert f(1, 3) = 0\n" ("1: f " ^ words);
  refused "in two ways" "f(x: a, n: I64) → I64 ← if n = 0 then 0 else f([x], n - 1) + f(Some(x), n - 1)\ntest \"a\"\n  assert f(1, 3) = 0\n" ("1: f " ^ words);
  let ten x = "(" ^ String.concat ", " (List.init 10 (fun _ -> x)) ^ ")" in
  refused "a wide type does not grow" (Printf.sprintf "wide(x: a) → %s ← %s\none(_: a) → I64 ← 1\ntest \"a\"\n  assert one(wide(wide(wide(1)))) = 1\n" (ten "a") (ten "x")) "good";
  (* Right, but too large. *)
  let rec twice n = if n = 0 then "1" else "twice(" ^ twice (n - 1) ^ ")" in
  let pairs n = Printf.sprintf "twice(x: a) → (a, a) ← (x, x)\none(_: a) → I64 ← 1\ntest \"a\"\n  assert one(%s) = 1\n" (twice n) in
  let large parts deep = Printf.sprintf " is needed for a type of %s parts, nested %d deep, and no code is made for types that large; give an inner part a name of its own, as in type Part ← ⟨…⟩, which counts as one" parts deep in
  refused "pairs of pairs" (pairs 11) "good";
  refused "too many pairs of pairs" (pairs 12) ("4: one" ^ large "8,191" 12);
  (* That took all memory before it was deep enough. *)
  let usual = !Types.most_parts in
  Types.most_parts := 500;
  refused "a hundred times as large each time"
    (Printf.sprintf "f(x: a, n: I64) → I64 ← if n = 0 then 0 else f(1, 0) + f(true, 0) + f(\"\", 0) + f(%s, n - 1)\ntest \"a\"\n  assert f(1, 3) = 0\n" (ten (ten "x")))
    ("1: f " ^ words);
  Types.most_parts := usual

(* Types that grow for ever, and types that are only large: both are refused, and each is told what is true. *)
let growing () =
  let tuple n x = "(" ^ String.concat ", " (List.init n (fun _ -> x)) ^ ")" in
  let ten x = tuple 10 x in
  let f call = "f(x: a, n: I64) → I64 ← if n = 0 then 0 else " ^ call ^ "\n" in
  (* 511 parts, 8 deep. With as many as usual, these cases cost sixteen times as much; `without_end` has two with the usual limit. *)
  let twice = "twice(x: a) → (a, a) ← (x, x)\n" in
  let rec v n = if n = 0 then "1" else "twice(" ^ v (n - 1) ^ ")" in
  let v = v 8 in
  let usual = !Types.most_parts in
  let last = "end(xs: Array a, i: I64) → a ← if i = length(xs) - 1 then xs[i] else end(xs, i + 1)\n" in
  let cases =
    [
      ("every second round", f "g(x, n - 1)" ^ "g(x: a, n: I64) → I64 ← if n = 0 then 1 else f([x], n - 1)\n", "f(1, 3)", "f: without end");
      ("every third round", f "g(x, n - 1)" ^ "g(x: a, n: I64) → I64 ← h(x, n)\nh(x: a, n: I64) → I64 ← if n = 0 then 1 else f((x, x), n - 1)\n", "f(1, 3)", "f: without end");
      ("in a lambda", f "sum(map([1], _ ↦ f([x], n - 1)))", "f(1, 3)", "f: without end");
      ("by a function", "f(g: I64 → a, n: I64) → I64 ← if n = 0 then 0 else f(y ↦ (g(y), g(y)), n - 1)\n", "f(y ↦ y, 3)", "f: without end");
      ("through a record", "type Box a ← ⟨it: a⟩\nf(x: Box a, n: I64) → I64 ← if n = 0 then 0 else f(⟨it: x⟩, n - 1)\n", "f(⟨it: 1⟩, 3)", "f: without end");
      ("through a function type", "f(g: a → I64, x: a, n: I64) → I64 ← if n = 0 then g(x) else f(p ↦ g(p.0), (x, x), n - 1)\n", "f(k ↦ k, 1, 3)", "f: without end");
      ("through a local function", "f(x: a, n: I64) → I64 ←\n  g(k: I64) → I64 ← f([x], k)\n  if n = 0 then 0 else g(n - 1)\n", "f(1, 3)", "f: without end");
      (* 4 GB, when a type could have a million parts. *)
      ("two by 23", f ("g(" ^ tuple 23 "x" ^ ", n - 1)") ^ "g(x: a, n: I64) → I64 ← if n = 0 then 1 else f(" ^ tuple 23 "x" ^ ", n - 1)\n", "f(1, 3)", "f: without end");
      ("large, calls itself, six types", last ^ twice, "length([end([1], 0)]) + length(end([[1.5]], 0)) + length([end([true], 0)]) + length(end([\"a\"], 0)) + length(end([[1]], 0)) + length([end([" ^ v ^ "], 0)])", "end: too large");
      (* What gets larger is not what comes back. *)
      ("large, wrapped and dropped", twice ^ "f(x: a, n: I64) → I64 ← if n = 0 then 0 else g([x], n - 1)\ng(y: b, n: I64) → I64 ← if n = 0 then 0 else f(n, n - 1)\n", "f(" ^ v ^ ", 3)", "f: too large");
      ("large, wrapped for the other parameter", twice ^ "f(x: a, y: b, n: I64) → I64 ← if n = 0 then 0 else f(x, [x], n - 1)\n", "f(" ^ v ^ ", 1, 3)", "f: too large");
      (* The function that is too large only gets what another one makes larger. *)
      ("met in another function", Printf.sprintf "h(x: a) → I64 ← 1\nf(x: a, n: I64) → I64 ← if n = 0 then 0 else h(%s) + f(%s, n - 1)\n" (ten "x") (ten "x"), "f(1, 3)", "f: without end");
      ("by an own + and sum", "type Own a ← ⟨it: a, n: I64⟩\n  (x: Own a) + (y: Own a) ← ⟨it: x.it, n: f(⟨it: [x.it], n: 1⟩)⟩\n  0 ← ⟨it: must(None), n: 0⟩\nf(x: Own a) → I64 ← sum([x, x]).n\n", "f(⟨it: 1, n: 1⟩)", "f: f with I64 leads to more and more types, and no code can be made for types without end");
      ("large, a tree of it", "type Tree a ← Leaf | Node(Tree a, a, Tree a)\n" ^ twice, "(if Tree.Node(Tree.Leaf, " ^ v ^ ", Tree.Leaf) = Tree.Leaf then 1 else 2)", "equal: too large");
    ]
  in
  let has what text = match Str.search_forward (Str.regexp_string what) text 0 with _ -> true | exception Not_found -> false in
  List.iter
    (fun (name, code, call, wanted) ->
      Types.most_parts := if String.starts_with ~prefix:"large" name then 500 else usual;
      let text = code ^ "test \"a\"\n  assert " ^ call ^ " = 0\n" in
      let got =
        match mistakes "p.tes" text with
        | Error found -> found
        | Ok program -> (
            match Lower.tests program with
            | _ -> "good"
            | exception Syntax.Mistake (_, why) ->
                let kind = if has "calls itself" why then "without end" else if has "no code is made for types that large" why then "too large" else why in
                List.hd (String.split_on_char ' ' why) ^ ": " ^ kind)
      in
      check ("types that grow: " ^ name) ~got ~wanted)
    cases;
  Types.most_parts := usual

let () = part __FILE__ ~side:"stops" (fun () -> without_end (); if Fully.now then growing ())
