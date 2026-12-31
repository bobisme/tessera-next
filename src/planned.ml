(* The memory plan, and the second opinion on it if somebody wants one. In a file of its own, since the keys of the tests hang on the files behind it (test/results.ml), and
   plan_check.ml is to know nothing of memory.ml. *)

let placed ?keep functions fresh =
  let plan = Memory.placed ?keep functions fresh in
  if !Plan_check.on then Plan_check.check plan;
  plan

let counted ({ code; last } : Memory.lowered) =
  if !Plan_check.on then
    let next = ref last in
    let functions, kinds, _ = placed code (fun () -> incr next; !next) in
    (functions, kinds)
  else Memory.counted { code; last }
