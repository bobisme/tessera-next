(* The memory plan, and the second opinion on it if somebody wants one. In a file of its own, since the keys of the tests hang on the files behind it (test/results.ml), and
   plan_check.ml is to know nothing of memory.ml. *)

(* For Flat to fill in. *)
let no_shapes () = { Core.of_params = Hashtbl.create 64; of_results = Hashtbl.create 64; of_many = Hashtbl.create 64 }

(* Asks both, and gives the plan as clif.ml is to have it. *)
let approved ~before ~shapes ((marked, kinds, modes) as plan) =
  Lost.check ~before marked;
  Plan_check.check ~shapes plan;
  (List.map (fun (f : Core.func) -> { f with body = Core.without_marks f.body }) marked, kinds, modes)

let placed ?keep functions fresh =
  if not !Plan_check.on then Memory.placed ?keep functions fresh
  else
    let shapes = no_shapes () in
    let before = ref [] in
    let plan = Memory.placed ?keep ~before:(fun functions -> before := functions) ~shapes functions fresh in
    approved ~before:!before ~shapes plan

let counted ({ code; last } : Memory.lowered) =
  if !Plan_check.on then
    let next = ref last in
    let functions, kinds, _ = placed code (fun () -> incr next; !next) in
    (functions, kinds)
  else Memory.counted { code; last }
