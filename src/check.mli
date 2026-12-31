(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

module T = Typed

val library : (Scope.world * (string, T.func) Hashtbl.t) Lazy.t
val library_now : (Scope.world * (string, T.func) Hashtbl.t) Lazy.t ref
val library_counts : (int * int) ref
val check_library : string -> Scope.world * (string, T.func) Hashtbl.t
val snapshot : unit -> string
val use_snapshot : string -> unit
val let_through : (Syntax.pos * string) list ref option ref

type source = {
  name : string;
  is_lib : bool;
  path : string;
  text : string;
  uses : string list;
  alone : (string * string) list; (* the types of other files that stand alone in this one, and those files *)
  definitions : Syntax.definition list Lazy.t;
  outline : Syntax.definition list Lazy.t;
  index : Kept.index Lazy.t; (* what is asked of it without that *)
  signatures : string Lazy.t;
  own_key : string option Lazy.t;
  asked : string Lazy.t;
  keep_asked : string -> unit;
  offers : string Lazy.t;
  below : string Lazy.t;
  mutable key : string option;
}

val single : string -> Syntax.definition list -> source

val most_reached : int
val last : (source * bool) list ref

val program :
  ?reuse:bool -> (* false: all is found out anew, and kept *)
  ?helpers:bool ->
  ?wanted:Reach.wanted ->
  ?on_call:(Proven.call -> unit) ->
  ?on_dropped:(Dropped.t -> unit) ->
  ?on_unused:(Effects.unused -> unit) ->
  ?on_untried:(Csv.untried -> unit) ->
  ?packages:(string * string) list ->
  ?rights:Permissions.rights ->
  file:string ->
  source list ->
  (T.program, (Syntax.pos * string) list) result
