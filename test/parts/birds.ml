(* programs/birds. *)

open Harness

let table rows = String.concat "\n" ("bird    total   mean" :: rows) ^ "(code 0)"

let cases =
  [
    (* The example of the guide. *)
    ( "owl forest 2\nheron marsh 4\nheron lake 11\nowl desert 1\n",
      table [ "heron      15    7.5"; "owl         2    2.0"; "line 4: unknown place desert" ] );
    ("", table []);
    ("\n  \n\t\n", table []);
    ("a lake 500\nb lake 501\nc lake 0\nd lake 1", table [ "a         500  500.0"; "d           1    1.0"; "line 2: 501 is not in 1 to 500"; "line 3: 0 is not in 1 to 500" ]);
    ("a lake x\na lake\na lake 1 2\n", table [ "line 1: \"x\" is not a number"; "line 2: expected 3 words, got 2"; "line 3: expected 3 words, got 4" ]);
    ("b lake 1\na lake 1\nc lake 1\nc lake 2\n", table [ "c           3    1.5"; "a           1    1.0"; "b           1    1.0" ]);
    ("kåkå lake 3\r\n鳥 marsh 1\n", table [ "kåkå        3    3.0"; "鳥           1    1.0" ]);
    ("x lake 1\nx lake 1\nx lake 2\nx lake 1\n", table [ "x           5    1.2" ]);
  ]

let path = "../programs/birds/program.tes"

let () = part __FILE__ ~side:"programs with input" (fun () -> good_file path; run_file path cases)
