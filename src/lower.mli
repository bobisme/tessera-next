(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

type Core.ty += Type of Types.ty

type lowered = Memory.lowered = { code : Core.func list; last : int }
type state
type test = { title : string; work : Core.exp }
type tests = { state : state; functions : Core.func list; tests : test list }

(* Is there a main, and of a form that `run` takes? *)
val can_run : Typed.program -> bool

val joins : bool ref
val run : Typed.program -> Core.func list * Core.kind Core.Table.t
val run_lowered : Typed.program -> lowered

val explained :
  Typed.program -> (string * Types.ty list) list -> Core.func list * Core.kind Core.Table.t * (string, bool array) Hashtbl.t * string list

val tests : Typed.program -> Core.func list * Core.kind Core.Table.t
val tests_lowered : Typed.program -> lowered
val all_tests : Typed.program -> tests
val test_program : tests -> unchanged:int -> Core.func list * Core.kind Core.Table.t
val unchanged_words : int -> string
