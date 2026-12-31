(* hinted.txt and hinted/: what check cannot prove at the calls of a program, and the new states that are dropped. *)

open Tessera
open Harness

(* What `check` cannot prove at the calls of a program, and the new states that are dropped. *)
let hinted () =
  List.iter
    (fun (name, program, wanted) ->
      let files = split program in
      let read path = Option.to_result ~none:(Checked.no_such_file path) (List.assoc_opt path files) in
      let said () =
        let hints = ref [] in
        let on_call (c : Proven.call) =
          if not c.is_proven then hints := Printf.sprintf "%s%d:%d: %s" (if c.at.file = "main.tes" then "" else c.at.file ^ ":") c.at.line c.at.col c.words :: !hints
        in
        let on_dropped (one : Dropped.t) =
          hints := Printf.sprintf "%s%d:%d: %s drops %s, but %d:%d is %s" (if one.at.file = "main.tes" then "" else one.at.file ^ ":") one.at.line one.at.col one.callee one.ty one.used.line one.used.col one.old :: !hints
        in
        let on_unused (one : Effects.unused) = hints := Printf.sprintf "%s%d:%d: %s does not use %s" (if one.at.file = "main.tes" then "" else one.at.file ^ ":") one.at.line one.at.col one.who one.what :: !hints in
        match Files.program ~on_call ~on_dropped ~on_unused ~package:Manifest.somewhere ~read "main.tes" (snd (List.hd files)) with
        | Ok _, _ -> if !hints = [] then "proven" else String.concat "\n" (List.rev !hints)
        | Error ((pos, why) :: _), _ -> Printf.sprintf "%d:%d: %s" pos.line pos.col why
        | Error [], _ -> "refused"
      in
      evaluated ~about:name (fun () -> [ { Eval.out = said (); err = ""; code = 0 } ]) (fun outcomes -> check ("hints: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted))
    (read_list "hinted.txt");
  apart ~about:"values" (fun check ->
      List.iter
        (fun (name, found) -> check ("each value is what the prover takes it for: " ^ name) ~got:(String.concat "\n" (One_value.said found)) ~wanted:"")
        (One_value.examples ()));
  (* A tenth of what the suite costs after an edit. Of these ./check all takes the steady ones and the odd types. *)
  if Fully.now then apart ~about:"random" (fun check ->
      (* Few, since each costs 0.1 G. `./check proven SEED COUNT` takes as many as one likes. *)
      (* From 150 on: these have enough of each kind and cost less than others (2026-12-31), and with refused/ they find each planted mistake. ./check all took five of them until 2026-12-31, and two steady ones. *)
      (* These are 1.2 G. A landing that changes src/, lib/ or programs/compiler asks ./check proven for 200 of them, so ./check all takes none. *)
      if planted <> None then (
      let said, proven, stops, (of_types, bound), wrong = Proven_random.run ~watched:1 150 3 in
      (* If the evaluator did not look at lengths and limits any more, no wrong proof of one would be found. *)
      check ("random programs: " ^ said) ~got:(Printf.sprintf "%b %b %b %b %d" (proven > 60) (stops > 20) (of_types > 10) (bound > 5) wrong) ~wanted:"true true true true 0";
      (* `./check proven` compares the values of these too, but that costs 0.3 G for one. *)
      let said, proven, stops, _, wrong = Proven_random.run ~watched:0 ~items:Random_items.program 1 3 in
      check ("random programs with limits inside of types: " ^ said) ~got:(Printf.sprintf "%b %b %d" (proven > 0) (stops > 20) wrong) ~wanted:"true true 0";
      (* In the first of these `ways` in proven.ml took items at two places for the same one, in the second what an `if` had asked counted on its other side too. *)
      List.iter
        (fun seed ->
          let said, _, stops, _, wrong = Proven_random.run ~watched:0 ~items:Random_items.compared seed 1 in
          check ("random programs that compare items: " ^ said) ~got:(Printf.sprintf "%b %d" (stops > 5) wrong) ~wanted:"true 0")
        [ 5; 664 ]);
      let said, proven, wrong = Steady.random 1 1 in
      check ("steady: " ^ said) ~got:(String.concat "\n" (Printf.sprintf "%b" (proven > 10) :: wrong)) ~wanted:"true";
      let got = match Steady.changes ~many:Steady.some (Build.read_file Steady.examples) with Error why -> why | Ok (n, proven, wrong) -> String.concat "\n" (Printf.sprintf "%d of %d" proven n :: wrong) in
      (let said, wrong = Odd_types.random 1 14 in
       check said ~got:(String.concat "\n" wrong) ~wanted:"");
      (let said, wrong = Odd_types.random ~sized:true 20 6 in
       check ("with lengths and limits: " ^ said) ~got:(String.concat "\n" wrong) ~wanted:"");
      check "steady: the examples of the note" ~got ~wanted:"20 of 26")

let () = part __FILE__ hinted
