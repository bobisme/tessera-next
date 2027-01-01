(* A second opinion on the memory plan. What it asks for stands at the top of plan_check.ml. *)

(* Off, unless TESSERA_CHECK_PLAN=1. *)
val on : bool ref

(* What `check` says of a wrong plan, for whoever sees it. *)
exception Wrong of string

type argument = Takes | Lends | Place | Kept | Is_number | Takes_any | Takes_marked | Lends_any | By_clif
type promise = { arguments : argument list; gives_object : bool }

(* backend/runtime/holds.txt, by the names without tes_. None: no plan may call it. For the test that compares it with the runtime. *)
val read_promises : string -> (string, promise option Lazy.t) Hashtbl.t
val promises : (string, promise option Lazy.t) Hashtbl.t Lazy.t

type plan := Core.func list * Core.kind Core.Table.t * (string, bool array) Hashtbl.t

(* The first fault of each function. The last part of a plan: which parameters a function says it takes over. `shapes`: what Flat says of cases that travel as their words. *)
val faults : ?shapes:Core.shapes -> ?asked:(Core.func -> bool) -> plan -> string list
val check : ?shapes:Core.shapes -> ?asked:(Core.func -> bool) -> plan -> unit
