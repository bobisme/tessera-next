(* Tests that fail: what they say. *)

open Harness

(* `small`: with the smaller values of smaller.ml, as the command shows them. *)
let failing ~small =
  let drawn = if small then fst else snd in
  "FAILED double \"bad\"\n  got 4, expected 5\nFAILED \"a block\"\n  line 11: this does not hold: 3 = 4\n\
   FAILED \"a condition\"\n  line 15: this does not hold\nFAILED \"never above 100\"\n  line 19: this does not hold\n\
  \  " ^ drawn ("with n = 101\n  with word = \"\"", "with n = 8392123148533390784\n  with word = \"b \"") ^ "\nFAILED \"a set\"\n  line 22: this does not hold: Set.from([2, 1]) = Set.from([1])\n\
   FAILED \"it stops\"\n  stopped: line 31: index 2 is out of bounds, the length is 1\n\
   FAILED \"a constant that stops\"\n  stopped: line 27: index 1 is out of bounds, the length is 1\n\
   FAILED \"the same constant\"\n  stopped: line 27: index 1 is out of bounds, the length is 1\n\
   FAILED \"it stops for some values\"\n  stopped: line 41: division by zero\n" ^ drawn ("  with word = \"\"\n  with zero = true\n", "") ^ "\
   FAILED double \"it stops\"\n  stopped: line 3: 4611686018427387904 × 2 does not fit into 64 bits\n\
   FAILED \"cases\"\n  line 54: this does not hold: (State.Held([Size.Small]), \"open\", [must(std.date.Date.parse(\"2024-02-29\"))]) = (State.Open, \"open\", [])\n\
   FAILED \"one of several errors, and a type with its only case\"\n  line 58: this does not hold: (Err(IOError.NotFound), Some(Price(3))) = (Ok(None), None)\n\
   FAILED double, line 64: 3\n  got 6, expected 7\nFAILED double, line 65: length(\"" ^ String.concat "" (List.init 72 (fun _ -> "é")) ^ "…\n  got 180, expected 0\n\
   FAILED nothing, line 68\n  got 4, expected 5\n\
   FAILED \"a tolerance\"\n  line 72: this does not hold: [1.0, 2.5] = [1.0, 2.0] ± 0.25\n\
   FAILED \"a tolerance below zero\"\n  stopped: line 76: tolerance requires 0.0 ≤ tolerance, but tolerance = -1.5\n\
   FAILED \"a tolerance for one number\"\n  line 79: this does not hold: 1.0 = 2.5 ± 0.25\n\
   FAILED \"a for\"\n  line 83: this does not hold\n  with wanted = 4\n\
   FAILED \"a for in a for\"\n  line 88: this does not hold: 1.0 = 2.0 ± 0.5\n  with start = 2.0\n  with i = 0\n  with x = 1.0\n\
   FAILED \"a for in a property\"\n  line 92: this does not hold: 1 = 0\n  with k = 1\n  with n = 0\n\
   FAILED \"only long ones fail\"\n  line 100: this does not hold\n  with c = Chain.Link(Chain.Link(Chain.Link(Chain.Link(Chain.End))))\n\
   24 tests run, 22 failed\n(code 1)"

let failing_rules =
  "FAILED \"a rule in a test\"\n  stopped: line 4: 9223372036854775806 + 9223372036854775806 does not fit into 64 bits\n\
   FAILED \"in a copy and a lambda\"\n  stopped: line 4: 9223372036854775807 + 2 does not fit into 64 bits\n\
   FAILED \"in requires\"\n  stopped: line 8: this cannot happen: 5 is large\n\
   FAILED \"in ensures\"\n  stopped: line 8: this cannot happen: 6 is large\n\
   FAILED \"in validates\"\n  stopped: line 8: this cannot happen: 7 is large\n\
   FAILED \"in the rule of another type\"\n  stopped: line 8: this cannot happen: 8 is large\n\
   FAILED \"in a record whose rule is asked, too\"\n  stopped: line 8: this cannot happen: 10 is large\n\
   FAILED \"with a constant\"\n  stopped: line 26: this cannot happen: no limit\n\
   FAILED \"in a constant, with a quotient of F64\"\n  stopped: line 31: division by zero\n\
   9 tests run, 9 failed\n(code 1)"

(* Two files with tests of the same names. *)
let failing_files =
  "FAILED double \"bad\" in wrong.tes\n  got 6, expected 5\nFAILED \"a block\" in wrong.tes\n  in wrong.tes, line 7: this does not hold: 2 = 3\n\
   FAILED \"never above 0\" in wrong.tes\n  in wrong.tes, line 11: this does not hold\n  with b = false\n\
   FAILED double \"bad\"\n  got 4, expected 5\nFAILED \"a block\"\n  line 7: this does not hold: 2 = 3\n\
   FAILED \"simple keeps the value\"\n  line 27: this does not hold: 175 = 0\n  with e = E.Mul(E.Add(E.Num(9), E.Num(-434)), E.Mul(E.Num(9), E.Num(0)))\n\
   FAILED \"never deep\"\n  line 41: this does not hold\n\
  \  with line = Line.If(Move.Not(Move.Not(Move.Not(Move.Both(Tree.Fork(Line.If(Move.Both(Tree.Leaf), None), Tree.Fork(Line.Block([]), Tree.Leaf)))))), Some(Line.Block([Line.If(Move.Not(Move.Both(Tree.Leaf)), Some(Line.Block([]))), Line.Block([Line.If(Move.Both(Tree.Leaf), None), Line.Block([])])])))\n  with x = -6.872325701946093e17\n\
   7 tests run, 7 failed\n(code 1)"

let () = part __FILE__ ~side:"other files with tests" (fun () ->
  test_file "failing.tes" ~wanted:(failing ~small:false);
  test_file "failing_rules.tes" ~wanted:failing_rules;
  test_file "files/failing/src/failing.tes" ~wanted:failing_files)
