(* ./check ends SEED COUNT: see odd_types.ml. *)
let () =
  let seed = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  let said, wrong = Odd_types.random seed count and sized, also = Odd_types.random ~sized:true seed count in
  let said = Printf.sprintf "%s\nwith lengths and limits: %s" said sized and wrong = wrong @ also in
  (* No type in it is deep, and there are 40,320 of them. Too dear for the suite. *)
  let many =
    "type P a b c d e f g h ← E | N(P b a c d e f g h, P b c d e f g h a)\nshown(x: a) → String ← f\"{x}\"\n"
    ^ "s(x: P I64 () Bool String Rune (Option I64) (Option Bool) (Option Rune)) → String ← shown([x])\nmain(input: String) → String ← s(P.E)\n"
  in
  let wrong = match Odd_types.look 2.0 many with Refused_by_build _ -> wrong | Wrong why -> why :: wrong | _ -> "a type with thousands of others in it is not refused" :: wrong in
  List.iter print_endline (List.take 10 wrong);
  Printf.printf "%s\n%d wrong\n" said (List.length wrong);
  if wrong <> [] then exit 1
