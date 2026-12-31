(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

type found

val found :
  (on_call:(Proven.call -> unit) -> on_dropped:(Dropped.t -> unit) -> on_unused:(Effects.unused -> unit) -> on_untried:(Csv.untried -> unit) -> 'a) -> 'a * found list

val answer : all:bool -> keep:int -> file:string -> texts:(string * string) list -> found list -> string

val listed : all:bool -> keep:int -> file:string -> texts:(string * string) list -> found list -> (Syntax.pos * string) list * int
