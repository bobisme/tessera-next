(* ./check steady SEED COUNT: see steady.ml. The examples there with 320 lines in each. *)
let () =
  let said, proven, wrong = Steady.random ~alone:true (int_of_string Sys.argv.(1)) (int_of_string Sys.argv.(2)) in
  let examples = match Steady.changes ~alone:true ~many:(fun _ -> 320) (Tessera.Build.read_file ("test/" ^ Steady.examples)) with Ok (_, _, found) -> found | Error why -> [ why ] in
  List.iter print_endline (examples @ wrong);
  Printf.printf "%s; %d not steady\n" said (List.length (examples @ wrong));
  if examples <> [] || wrong <> [] || proven = 0 then exit 1
