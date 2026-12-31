(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

val program : ?library:bool -> string -> string -> Syntax.definition list
val parts : ?library:bool -> string -> string -> (Syntax.definition * Lexer.lexeme array) list
val ok_ifs : (Syntax.pos, string) Hashtbl.t
val no_return : string
val shortened : int -> string -> string
