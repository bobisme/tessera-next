(* A property that fails names small values. *)

open Tessera
open Harness

(* In the evaluator alone, with little to calculate. 0 stops too, but with other words. *)
let smaller =
  ( {|use std.date (Date)
type Line ← ⟨name: String, price: I64, count: Option I64, tags: Array String⟩

property "a stop"
  for n: I64
    assert [7, 7][if n = 0 then quotient(1, n) else n] = 7

property "together"
  for line: Line, other: Line, day: Date
    assert line.price < 500 ∨ line.tags = [] ∨ line.count = None ∨ length(other.tags) < 2 ∨ day.month < 3

property "the same"
  for a: Array I64, b: Array I64, x: F64
    assert length(a) ≠ length(b) ∨ length(a) < 2 ∨ x < 1.0

type E ← Num(I64) | Not(E) | Add(E, E)
most(e: E) → I64 ← match e
  Num(n) → n
  Not(a) → most(a)
  Add(a, b) → max(most(a), most(b))
nots(e: E) → I64 ← match e
  Num(_) → 0
  Not(a) → 1 + nots(a)
  Add(a, b) → max(nots(a), nots(b))

property "a part of a tree"
  for e: E
    assert most(e) < 500 ∨ nots(e) < 2

type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩
type Report [n] ← ⟨table: Table [n], twice: Array I64 [2 × n], at: Index [n]⟩
type Sale ← Sold(I64[10..]) | Both(I64[5..], Array I64 [2..=3])

property "columns get shorter together"
  for r: Report
    assert r.at < 1
property "a limit stays"
  for s: Sale
    assert match s
      Sold(_) → true
      Both(n, _) → n < 5
property "an array beside a table"
  for t: Table, more: Array I64
    assert length(more) ≠ length(t.ages) ∨ length(more) < 2

type Counted ← ⟨n: I64[0..], kids: Array Counted [n]⟩
type Large ← ⟨n: I64[0..=1000000], m: I64[n..], xs: Array Bool [m]⟩
property "a tree that counts"
  for c: Counted
    assert c.n < 8

property "a limit behind for"
  for days: Array I64[3..=7], k: I64[100..=200], o: Option (I64[3..=7])
    assert length(days) < 3 ∨ k < 120 ∨ isNone(o)
property "lengths that belong together"
  for a: Array I64 [n], b: Array I64 [n], c: Array I64 [2 × n], i: Index [n]
    assert length(a) < 3 ∨ i = 0 ∨ length(b) + length(c) < 7
property "rows that are equally long"
  for m: I64[1..=9], n: I64[m..], rows: Array (Array Bool [m]) [2 × m]
    assert m < 2 ∨ n < 9 ∨ isEmpty(rows)
property "no such value"
  for xs: Array I64 [0], i: I64[5..=4]
    assert length(xs) = i
property "all kinds"
  for a: I64[0..], o: Option (I64[3..=7]), r: Result (I64[1..=3]) (I64[4..=6]), s: Set (I64[a + 5..=a + 6]), d: Dict (I64[a..=a + 1]) (I64[100..=101]), t: (I64[a + 7..=a + 8], Bool)
    assert a < 3 ∨ o ≠ None ∨ r is Err(_) ∨ isEmpty(s) ∨ isEmpty(d) ∨ t.0 < 2
property "values that seldom fit"
  for n: I64, xs: Array Bool [n - 10], ys: Array Bool [m], k: I64[15..=m], budget: I64, price: I64[1001..=budget]
    assert isEmpty(xs) ∨ isEmpty(ys)
property "a length that could be large"
  for n: I64[0..=1000000], m: I64[n..=1000000], xs: Array Bool [m], r: Large
    assert m < 2 ∨ r.m < 2 ∨ r.m > 99
property "a length with limits of its own"
  for n: I64[1..=365], days: Array Bool [n], k: I64[12..=n], budget: I64[0..], price: I64[1001..=budget]
    assert n < 12
property "two items stay two"
  for a: I64[0..], b: Set (I64[a..=a + 5])
    assert a < 3 ∨ length(b) < 2
property "three levels"
  for c: Array (Array (Array Bool [n]) [n]) [n]
    assert length(c) < 2
type Long ← ⟨n: I64[20..], xs: Array Bool [n]⟩
property "a long one"
  for w: Long
    assert w.n < 22
|},
    {|FAILED "a stop"
  stopped: line 6: index 2 is out of bounds, the length is 2
  with n = 2
FAILED "together"
  line 10: this does not hold
  with line = ⟨name: "", price: 500, count: Some(0), tags: [""]⟩
  with other = ⟨name: "", price: 0, count: None, tags: ["", ""]⟩
  with day = must(Date.parse("2000-03-01"))
FAILED "the same"
  line 14: this does not hold
  with a = [0, 0]
  with b = [0, 0]
  with x = 1.0
FAILED "a part of a tree"
  line 28: this does not hold
  with e = E.Not(E.Add(E.Not(E.Num(0)), E.Num(500)))
FAILED "columns get shorter together"
  line 36: this does not hold
  with r = ⟨table: ⟨names: ["", ""], ages: [0, 0]⟩, twice: [0, 0, 0, 0], at: 1⟩
FAILED "a limit stays"
  line 39: this does not hold
  with s = Sale.Both(5, [0, 0])
FAILED "an array beside a table"
  line 44: this does not hold
  with t = ⟨names: ["", ""], ages: [0, 0]⟩
  with more = [0, 0]
FAILED "a tree that counts"
  line 50: this does not hold
  with c = ⟨n: 8, kids: [⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩, ⟨n: 0, kids: []⟩]⟩
FAILED "a limit behind for"
  line 54: this does not hold
  with days = [3, 3, 3]
  with k = 120
  with o = Some(3)
FAILED "lengths that belong together"
  line 57: this does not hold
  with a = [0, 0, 0]
  with b = [0, 0, 0]
  with c = [0, 0, 0, 0, 0, 0]
  with i = 1
FAILED "rows that are equally long"
  line 60: this does not hold
  with m = 2
  with n = 9
  with rows = [[false, false], [false, false], [false, false], [false, false]]
FAILED "no such value"
  stopped: line 62: 1000 random draws, and none keeps all lengths and limits behind this for. In the last one i is not I64[5..=4]
FAILED "all kinds"
  line 66: this does not hold
  with a = 3
  with o = None
  with r = Ok(1)
  with s = Set.from([8])
  with d = Dict.from([(3, 100)])
  with t = (10, false)
FAILED "values that seldom fit"
  line 69: this does not hold
  with n = 11
  with xs = [false]
  with ys = [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
  with k = 15
  with budget = 1001
  with price = 1001
FAILED "a length that could be large"
  line 72: this does not hold
  with n = 0
  with m = 2
  with xs = [false, false]
  with r = ⟨n: 0, m: 2, xs: [false, false]⟩
FAILED "a length with limits of its own"
  line 75: this does not hold
  with n = 12
  with days = [false, false, false, false, false, false, false, false, false, false, false, false]
  with k = 12
  with budget = 1001
  with price = 1001
FAILED "two items stay two"
  line 78: this does not hold
  with a = 3
  with b = Set.from([3, 4])
FAILED "three levels"
  line 81: this does not hold
  with c = [[[false, false], [false, false]], [[false, false], [false, false]]]
FAILED "a long one"
  line 85: this does not hold
  with w = ⟨n: 22, xs: [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]⟩
19 tests run, 19 failed
|} )

let small_ones () =
  let text, wanted = smaller in
  match mistakes "p.tes" text with
  | Error found -> check "smaller values" ~got:found ~wanted:"a good program"
  | Ok program ->
      let better test ~round ~seed said = match Smaller.lines program ~round ~seed ~budget:Smaller.most_for_one test with Some (`Made_smaller all, _) -> all | _ -> said in
      check "smaller values" ~got:(Eval.run_tests ~better program).out ~wanted;
      let slow = match Smaller.lines ~first_run:1 program ~round:9 ~seed:1L ~budget:1 (List.hd program.tests) with Some (`Drawn all, _) -> String.concat ", " all | _ -> "" in
      check "a value that is not made smaller" ~got:slow ~wanted:"with n = 9, not made smaller: one run takes too long";
      (* Each value has a size of at most 19, so equal parts of it would leave nothing for any of the 20. *)
      let wide = "type W ← End | Many(" ^ String.concat ", " (List.init 20 (fun _ -> "W")) ^ ")\nproperty \"wide\"\n  for w: W\n    assert not contains(f\"{w}\", \", Many\")\n" in
      let found = match mistakes "p.tes" wide with Error found -> found | Ok program -> string_of_int (Eval.run_tests program).code in
      check "a value with twenty parts of its own type has some of them" ~got:found ~wanted:"1"

let () = part __FILE__ ~side:"other files with tests" small_ones
