(* advised.txt: the advice behind a dropped state works. *)

open Tessera
open Harness

(* What it says about dropped states can be done, and the program is a good one then. *)
let advised () =
  List.iter
    (fun (name, program, wanted) ->
      evaluated (fun () -> [ { Eval.out = Advised.said program; err = ""; code = 0 } ]) (fun outcomes -> check ("advice: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted))
    (read_list "advised.txt")

let () = part __FILE__ advised
