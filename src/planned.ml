(* The memory plan, and the second opinion on it if somebody wants one. In a file of its own, since the keys of the tests hang on the files behind it (test/results.ml), and
   plan_check.ml is to know nothing of memory.ml. *)

(* For Flat to fill in. *)
let no_shapes () = { Core.of_params = Hashtbl.create 64; of_results = Hashtbl.create 64; of_many = Hashtbl.create 64 }

(* Where the functions stand that have passed both before (passed_plans.ml). Only the compiler itself has such a place, bin/main.ml, and with TESSERA_KEEP_CODE=0 not even that.
   So the suite, ./check plans, the random programs and the planted mistakes look at everything. *)
let passed : Passed_plans.where option ref = ref None

(* Read once for the two looks. *)
let store () = Option.map (fun (where : Passed_plans.where) -> (where, Passed_plans.read where.file)) !passed

(* `look` gets those that are left: all of them if there is no such place. A refusal ends it, so behind that all have passed. *)
let but_for_passed store ?before ?(asked = fun _ -> true) ~shapes ((_, kinds, _) as plan) look =
  match Lazy.force store with
  | None -> look ?passed:None ?known:None ()
  | Some ((where : Passed_plans.where), kept) ->
      let signatures = Plan_check.signatures ~shapes plan in
      let keys, function_named = Passed_plans.keys ~version:(Lazy.force where.version) ?before ~asked ~shapes ~kinds signatures in
      let passed = Array.of_list (List.map (function Some key -> Passed_plans.mem kept key | None -> false) keys) in
      let left = List.filteri (fun i (one : Plan_check.signature) -> asked one.func && not passed.(i)) signatures in
      look ?passed:(Some (fun i -> i < Array.length passed && passed.(i))) ?known:(Some { Plan_check.function_named; left }) ();
      if where.writes then (
        List.iteri (fun i key -> if not passed.(i) then Option.iter (Passed_plans.keep kept) key) keys;
        Passed_plans.write kept where.file)

(* Asks both, and gives the plan as clif.ml is to have it. *)
let approved ?(store = lazy (store ())) ~before ~shapes ((marked, kinds, modes) as plan) =
  let look ?passed ?known () = Lost.check ?passed ~before marked; Plan_check.check ?known ~shapes plan in
  but_for_passed store ~before ~shapes plan look;
  (List.map (fun (f : Core.func) -> { f with body = Core.without_marks f.body }) marked, kinds, modes)

let placed ?store ?keep ?(shapes = no_shapes ()) functions fresh =
  if not !Plan_check.on then Memory.placed ?keep functions fresh
  else
    let before = ref [] in
    let plan = Memory.placed ?keep ~before:(fun functions -> before := functions) ~shapes functions fresh in
    approved ?store ~before:!before ~shapes plan

(* Only what In_loops has made, and only whether the plan is right: nothing is lost there that lost.ml could count. *)
let look_at_filled ?(store = lazy (store ())) ~asked ~shapes plan =
  but_for_passed store ~asked ~shapes plan (fun ?passed:_ ?known () -> Plan_check.check ?known ~shapes ~asked plan)

(* In_loops makes other functions out of some of this plan. So these are looked at too: what came into a loop has to fit in there. *)
let with_loops_filled ?store fresh ~shapes (functions, kinds, modes) =
  let filled = In_loops.program fresh ~shapes (functions, kinds) in
  (if !Plan_check.on && filled != functions then
     let before = Hashtbl.create 256 in
     List.iter (fun (f : Core.func) -> Hashtbl.replace before f.name f) functions;
     look_at_filled ?store ~shapes ~asked:(fun (f : Core.func) -> Hashtbl.find before f.name != f) (filled, kinds, modes));
  filled

let counted ({ code; last } : Memory.lowered) =
  let next = ref last in
  let fresh () = incr next; !next in
  let shapes = no_shapes () and store = lazy (store ()) in
  let ((_, kinds, _) as plan) = placed ~store ~shapes code fresh in
  (with_loops_filled ~store fresh ~shapes plan, kinds)
