(* files/numbers: a program of several files, its tests and where it stops. *)

open Harness

let cases =
  [
    ("item", "stopped: in numbers.tes, line 4: index 2 is out of bounds, the length is 2\n(code 101)");
    ("here", "stopped: line 3: index 5 is out of bounds, the length is 2\n(code 101)");
    ("large", "stopped: in numbers.tes, line 1: 9223372036854775807 + 9223372036854775807 does not fit into 64 bits\n(code 101)");
    ("few", "stopped: line 5: few requires n < most, but n = 3, most = 3\n(code 101)");
    ("handed on", "stopped: line 6: few requires n < most, but n = 9, most = 3\n(code 101)");
    ("left", "stopped: in numbers.tes, line 11: left ensures it ≥ most, but it = -1, most = 3\n(code 101)");
    ("", "stopped: in numbers.tes, line 5: division by zero\n(code 101)");
  ]

let () = part __FILE__ ~side:"programs with input" (fun () ->
  good_file "files/numbers/src/main.tes" ~others:[ "left.tes"; "right.tes"; "numbers.tes" ];
  run_file "files/numbers/src/stops.tes" cases)
