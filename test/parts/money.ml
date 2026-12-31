(* programs/money: the package, a program that uses it, and one that still has only the calls of its last version. *)

open Tessera
open Harness

(* The two programs run only in the evaluator: what is native in them stands in the package, and machine code for it once more costs ten times as much as all else here. *)
let in_program name ~tests cases =
  let path = "../programs/money/example/src/" ^ name in
  match mistakes path (Build.read_file path) with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      check (path ^ ", tests") ~got:(show (Eval.run_tests program)) ~wanted:(Printf.sprintf "%d tests run, 0 failed\n(code 0)" tests);
      List.iter (fun (words, wanted) -> check (String.concat " " (path :: words)) ~got:(show (Eval.run_main ~arguments:words program "")) ~wanted) cases

let money () =
  good_file ~others:[ "amounts.tes"; "rates.tes"; "server.tes" ] "../programs/money/src/lib.tes";
  in_program "before.tes" ~tests:1 [];
  (* What it does before it asks a server. *)
  in_program "main.tes" ~tests:2
    [ ([], "usage: convert \"12.50 EUR\" USD\n(code 2)"); ([ "12.5 EUR"; "USD" ], "\"12.5 EUR\" is not an amount such as 12.50 EUR\n(code 1)") ]

let () = part __FILE__ ~side:"other files with tests" money
