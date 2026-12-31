(* programs/dice. *)

open Harness

(* The numbers for seed 42 come from another program, which has the rules and std.random once more. *)
let path = "../programs/dice/program.tes"

let cases =
  [
    ([ "60"; "--seed"; "42" ], "games          60\nplayer one     63.3%\nturns          9.53 on average\nlongest        13 turns\nsums rolled    2: 2.7%  3: 6.3%  4: 8.9%  5: 9.9%  6: 12.6%  7: 16.7%  8: 15.2%  9: 11.4%  10: 8.1%  11: 6.0%  12: 2.1%\n(code 0)");
    ([ "10"; "--seed"; "-1" ], "\"-1\" is not a seed, a whole number of 0 or more\nusage: dice GAMES [--seed SEED]\n(code 2)");
    ([], "usage: dice GAMES [--seed SEED]\n(code 2)");
  ]

let () = part __FILE__ ~side:"programs" (fun () -> with_files [] @@ fun where -> words where path cases "")
