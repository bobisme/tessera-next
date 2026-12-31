(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

val refused :
  Types.table ->
  texts:(string -> bool) ->
  library:(string -> bool) ->
  own:(string -> Types.ty -> (string * Types.ty) list option) ->
  (string * string) list ->
  string ->
  Types.ty ->
  string option
