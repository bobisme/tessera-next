(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

(* `placed`: false leaves out the places, so that two trees can be compared with =. *)
val program : ?library:bool -> ?placed:bool -> ?packages:string list -> string -> string -> Syntax.definition list
val parts : ?library:bool -> ?placed:bool -> ?packages:string list -> string -> string -> (Syntax.definition * Lexer.lexeme array) list
val ok_ifs : (Syntax.pos, string) Hashtbl.t
val no_return : string
val shortened : int -> string -> string

(* ---- only for fmt.ml, which goes through the words in the same way ---- *)

type parser = {
  tokens : Lexer.lexeme array;
  mutable i : int;
  mutable indent : int;
  mutable from : int;
  mutable inside : bool;
  mutable results : (string * Syntax.pos * Syntax.typ) list option;
  mutable guards : int;
  mutable arrow : int;
  library : bool;
  placed : bool;
  modules : string list;
  named : (string * Syntax.pos) list ref;
  is_named : (string, unit) Hashtbl.t;
  types : (string, Syntax.pos) Hashtbl.t;
}

val raw : parser -> Lexer.lexeme
val hidden : parser -> Lexer.lexeme -> bool
val peek : parser -> Lexer.token
val pos : parser -> Syntax.pos
val next : parser -> Lexer.lexeme
val advance : parser -> unit
val fail : parser -> string -> 'a
val is : parser -> string -> bool
val is_word : parser -> string -> bool
val within : parser -> int -> int -> (unit -> 'a) -> 'a
val brackets : parser -> string -> (unit -> 'a) -> 'a list
val lines_of : parser -> (unit -> 'a) -> 'a list
val starts_below : parser -> bool
val behind_brackets : parser -> int
val is_binding : parser -> bool
val is_guard : parser -> bool
val at_member : parser -> bool
val is_case : parser -> bool
val is_rule : parser -> bool
