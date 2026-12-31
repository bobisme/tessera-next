(* Every list in refused/: what the checker says to a wrong program. *)

open Tessera
open Harness

let refused () =
  List.iter
    (fun (name, program, wanted) ->
      let files = split program in
      let read path = Option.to_result ~none:(Checked.no_such_file path) (List.assoc_opt path files) in
      let said () =
        (* Those with several files as if thousands of types had a function of each name. *)
        Scope.many_types := if List.length files > 1 then 0 else 64;
        match mistakes ~package:Manifest.somewhere ~files:(fun () -> List.map fst files) ~read "main.tes" (snd (List.hd files)) with Ok _ -> "good" | Error found -> found
      in
      evaluated ~about:name
        (fun () -> [ { Eval.out = said (); err = ""; code = 0 } ])
        (fun outcomes -> check ("refused: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted))
    (read_lists "refused");
  (* These end without a line break, which no program in the list does. *)
  let ends text wanted = check (Printf.sprintf "the end of %S" text) ~got:(match mistakes "p.tes" text with Ok _ -> "good" | Error found -> found) ~wanted in
  ends "a ← '" "1:5: a character stands between two ', as in 'a'; a text between \"";
  ends "a ← '\\" "1:7: unknown escape, use \\n \\t \\r \\0 \\\\ \\\" or \\'";
  ends "a ← 'b" "1:5: a character stands between two ', as in 'a'; a text between \"";
  ends "a ← \"b" "1:5: this text has no closing \" on its line; one of several lines is join([\"first\", \"second\"], \"\\n\")";
  ends "pub" "1:4: expected a definition, found the end";
  ends "type A ←" "1:9: expected the name of a case, found the end"

let () = part __FILE__ refused
