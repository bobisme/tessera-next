(* ./check proven SEED COUNT: see proven_random.ml *)
let () =
  let said, proven, stops, _, wrong = Proven_random.run ~show:(Array.length Sys.argv > 3) (int_of_string Sys.argv.(1)) (int_of_string Sys.argv.(2)) in
  print_endline said;
  if wrong > 0 || proven = 0 || stops = 0 then exit 1
