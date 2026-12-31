(* programs/stock. *)

open Harness

let path = "../programs/stock/src/main.tes"

let others = [ "moves.tes"; "stock.tes"; "report.tes" ]

(* The example of programs/stock/task.md, and what else it asks for. *)
let files =
  [
    ("moves", "in bolt 40\nout bolt 38\n\n# second day\nin nut 7\nin axle 5\nout nut 2\nin bolt 1\n");
    ("no moves", "");
    ("unknown", "in a 1\nadd a 1\nin a\n");
    ("no count", "in a 1\n\n#\nin a 4x\n");
    ("two words", "out a 1\nin a\n");
    ("too much", "in nut 1\nin bolt 2\nout bolt 3\nout nut 5\n");
  ]

let cases =
  let head = "item           in    out   left\n" in
  [
    ( [ "moves" ],
      head ^ "axle            5      0      5\nbolt           41     38      3 low\nnut             7      2      5\ntotal          53     40     13\n(code 0)" );
    ([ "no moves" ], head ^ "total           0      0      0\n(code 0)");
    ([ "unknown" ], "unknown: line 2: unknown move \"add\"\n(code 1)");
    ([ "no count" ], "no count: line 4: \"4x\" is no count from 1 to 10000\n(code 1)");
    ([ "two words" ], "two words: line 2: expected 3 words, got 2\n(code 1)");
    ([ "too much" ], "too much: line 3: only 2 of bolt left, not 3\n(code 1)");
    ([ "nothing" ], "reading nothing: NotFound\n(code 1)");
    ([], "usage: stock FILE\n(code 2)");
  ]

let () = part __FILE__ ~side:"programs" (fun () -> program ~tests_of:others path files cases)
