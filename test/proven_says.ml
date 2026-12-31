(* ./check proven SEED COUNT: see proven_random.ml, and random_items.ml for two of three programs. A last word shows them: `items` or `compared`, for these alone. *)
let () =
  let show = Array.length Sys.argv > 3 and seed = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  let one name ?items count =
    let said, proven, stops, (of_types, bound), wrong = Proven_random.run ~show ~native:((count + 2) / 3) ?items seed count in
    Printf.printf "%s: %s\n%!" name said;
    wrong > 0 || (count > 0 && (proven = 0 || stops = 0))
    (* With fewer of them it can be chance. *)
    || (name = "calls" && count >= 50 && (of_types = 0 || bound = 0) && (print_endline "calls: no limit of a type is met"; true))
  in
  let asked name = (not show) || Sys.argv.(3) = name || not (List.mem Sys.argv.(3) [ "items"; "compared" ]) in
  let calls = asked "calls" && one "calls" (count - (2 * (count / 3))) in
  let items = asked "items" && one "items" ~items:Random_items.program (count / 3) in
  let compared = asked "compared" && one "compared" ~items:Random_items.compared (count / 3) in
  if calls || items || compared then exit 1
