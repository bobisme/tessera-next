(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

type own = { parse : (Types.ty list * Types.ty * string option * bool) option; look : bool }

val refused :
  Types.table -> texts:(string -> bool) -> library:(string -> bool) -> own:(Types.ty -> own) -> writes:bool -> (string * string) list -> Types.ty -> string option

(* The types with a parse and a look in the rows of tables that a file writes, each at its first place, and the types whose parse its properties call, by the name or by reading a table. *)
type trials = { cells : (string * Place.pos) list; tried : string list }

(* That nobody has tried whether the two agree. *)
type untried = { at : Place.pos; key : string }

val trials : Types.table -> Typed.func list -> (string * Typed.expr) list -> Typed.test list -> trials
val untried : has_parse:(string -> bool) -> trials list -> untried list
val cells : Typed.program -> Types.ty -> Types.ty list

(* Can a property draw and compare values of this type of the program? *)
val can_be_drawn : Types.table -> string -> bool
