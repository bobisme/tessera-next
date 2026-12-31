(* programs/scores. *)

open Harness

let files = [ ("scores", "10\n20\n12\n"); ("wrong", "10\nabc\n") ]

let cases =
  [
    ([ "scores" ], "total 42\n(code 0)");
    ([ "wrong" ], "reading wrong: BadLine(2)\n(code 1)");
    ([ "nothing" ], "reading nothing: NotFound\n(code 1)");
    ([], "usage: scores FILE\n(code 2)");
  ]

let () = part __FILE__ ~side:"programs with words" (fun () -> with_files files @@ fun where -> words where "../programs/scores/program.tes" ~words_files:files cases "")
