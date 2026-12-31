(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

module T = Typed

val function_id : Scope.world -> library:bool -> string -> string
val uses_of : Scope.world -> library:bool -> Syntax.definition list -> (string * (string * Syntax.pos) list) list
val define : Scope.world -> Scope.names -> (string, T.func) Hashtbl.t -> library:bool -> Syntax.definition -> T.test list
val signature : Scope.world -> library:bool -> string -> Syntax.param list -> Syntax.typ -> (string * Syntax.typ) list -> asks:string option -> Scope.signature
