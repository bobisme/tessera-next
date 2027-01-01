(* Is something gone from a program that no mark speaks of? What it asks for, and what it cannot see, stands at the top of lost.ml. *)

(* All faults, function by function. `before`: the functions as `Memory.placed ~before` hands them out. The others: its plan, with the marks still in it. *)
val faults : ?passed:(int -> bool) -> before:Core.func list -> Core.func list -> string list

(* Raises Plan_check.Wrong with the first one, and says whose mistake it is. *)
val check : ?passed:(int -> bool) -> before:Core.func list -> Core.func list -> unit
