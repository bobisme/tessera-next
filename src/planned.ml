(* The memory plan, and the second opinion on it if somebody wants one. In a file of its own, since the keys of the tests hang on the files behind it (test/results.ml), and
   plan_check.ml is to know nothing of memory.ml. *)

(* For Flat to fill in. *)
let no_shapes () = { Core.of_params = Hashtbl.create 64; of_results = Hashtbl.create 64; of_many = Hashtbl.create 64 }

(* Asks both, and gives the plan as clif.ml is to have it. *)
let approved ~before ~shapes ((marked, kinds, modes) as plan) =
  Lost.check ~before marked;
  Plan_check.check ~shapes plan;
  (List.map (fun (f : Core.func) -> { f with body = Core.without_marks f.body }) marked, kinds, modes)

let placed ?keep ?(shapes = no_shapes ()) functions fresh =
  if not !Plan_check.on then Memory.placed ?keep functions fresh
  else
    let before = ref [] in
    let plan = Memory.placed ?keep ~before:(fun functions -> before := functions) ~shapes functions fresh in
    approved ~before:!before ~shapes plan

(* In_loops makes other functions out of some of this plan. So these are looked at too: what came into a loop has to fit in there. *)
let with_loops_filled fresh ~shapes (functions, kinds, modes) =
  let filled = In_loops.program fresh ~shapes (functions, kinds) in
  (if !Plan_check.on && filled != functions then
     let before = Hashtbl.create 256 in
     List.iter (fun (f : Core.func) -> Hashtbl.replace before f.name f) functions;
     Plan_check.check ~shapes ~asked:(fun (f : Core.func) -> Hashtbl.find before f.name != f) (filled, kinds, modes));
  filled

let counted ({ code; last } : Memory.lowered) =
  let next = ref last in
  let fresh () = incr next; !next in
  let shapes = no_shapes () in
  let ((_, kinds, _) as plan) = placed ~shapes code fresh in
  (with_loops_filled fresh ~shapes plan, kinds)
