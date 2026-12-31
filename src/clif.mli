(* What other modules use. All else can change without that they are compiled again: see src/dune. *)

type site = { func : string; op : string; mark : Core.mark; words : int }

type counting = {
  is_library : string -> bool;
  closures : (string, unit) Hashtbl.t;
  mutable sites : site list;
  mutable site_count : int;
  counted : (string, int) Hashtbl.t;
  mutable counted_list : string list;
  around : (Place.pos -> string option) option;
  by_line : bool;
  places : (Place.pos, int) Hashtbl.t;
  owners : (string, int) Hashtbl.t;
}

val counting : ?around:(Place.pos -> string option) -> ?by_line:bool -> (string -> bool) -> counting
val program : ?counting:counting -> Core.func list * Core.kind Core.Table.t -> string
