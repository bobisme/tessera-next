(* Every list in stops/: programs that stop, and where they say so. *)

open Tessera
open Harness

let stops () =
  List.iter
    (fun (name, program, wanted) ->
      match mistakes "p.tes" program with
      | Error found -> check ("stops: " ^ name) ~got:found ~wanted
      | Ok program ->
          let said (o : Eval.outcome) =
            match o.code with 101 when o.out = "" -> String.trim o.err | 0 when o.err = "" -> o.out | _ -> show o
          in
          (* With a second line `joined: …` a program names another one of two mistakes than the evaluator, but not if its loops are not joined. *)
          let evaluated, joined = match Str.bounded_split_delim (Str.regexp_string "\njoined: ") wanted 2 with [ a; b ] -> (a, Some b) | _ -> (wanted, None) in
          let compare how wanted o = check ("stops: " ^ name ^ how) ~got:(all said o) ~wanted in
          main_in_evaluator program [ "" ] (compare ", evaluator" evaluated);
          native name program main [ "" ] (compare ", native" (Option.value joined ~default:evaluated));
          if joined <> None then (
            let apart program = Lower.joins := false; Fun.protect ~finally:(fun () -> Lower.joins := true) (fun () -> Lower.run_lowered program) in
            native (name ^ ", not joined") program ("not joined", apart) [ "" ] (compare ", not joined" evaluated)))
    (read_lists "stops")

let () = part __FILE__ stops
