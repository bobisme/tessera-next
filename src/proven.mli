(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

val characters : string -> int
val limits_asked : int ref

type call = { at : Syntax.pos; callee : string; words : string; is_proven : bool; is_too_much : bool }

type taken_for = {
  term : int;
  around : int;
  within : int;
  exactly : [ `Real of float | `Text of string | `Truth of bool | `Whole of int ] option;
  shows : [ `At_least of int | `At_most of int | `Is of bool | `Longer of int | `Shorter of int ] -> bool;
}

val a_constant : string
val as_function : string -> Typed.expr -> Typed.func
val of_test : Syntax.pos -> Typed.test -> Typed.func list

val calls :
  ?file:string ->
  ?on_limit:(Syntax.pos * string -> unit) ->
  ?works_out:(string -> Types.ty list -> Typed.expr list -> [ `Breaks of string | `Holds | `Unknown ]) ->
  ?watch:(Typed.expr -> taken_for -> unit) ->
  find:(string -> Typed.func) ->
  looked:(string -> unit) ->
  table:(string, Types.declared) Hashtbl.t ->
  has_rules:bool ->
  (string, Typed.expr) Hashtbl.t ->
  Typed.func list ->
  call list
