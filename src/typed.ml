(* A checked program: every name is found, every value has a type. The evaluator and the native code both start here. *)

open Types

type expr = { e : desc; ty : ty; pos : Syntax.pos }

and desc =
  | Int of int64
  | Float of float
  | Text of string
  | Rune of int
  | Bool of bool
  | Unit
  | Join of expr list (* texts, one behind the other *)
  | Show of expr (* the text of a value *)
  | Local of string (* each has a name of its own: line.3 *)
  | Global of string * ty list (* a function, and what its type parameters stand for *)
  | Constant of string
  | Case of int * expr list
  | Product of expr list (* a tuple, or a record with the fields in the order of its type *)
  | Part of expr * int
  | Array of item list
  | Index of expr * expr
  | Call of expr * expr list
  | Lambda of (pattern * ty) list * expr
  | If of expr * expr * expr
  | Match of expr * arm list
  | Let of pattern * expr * expr
  | Arithmetic of Syntax.arithmetic * expr * expr
  | Compare of Syntax.compare * expr * expr
  | Negative of expr
  | ToFloat of expr
  | Try of expr

and item = One of expr | Spread of expr
and arm = { pattern : pattern; guard : expr option; body : expr }
and pattern = { p : pattern_desc; pty : ty }

and pattern_desc =
  | PAny
  | PName of string
  | PInt of int64 (* also characters *)
  | PText of string
  | PCase of int * pattern list (* also Bool: 0 and 1 *)
  | PProduct of pattern list
  | PArray of pattern list * pattern option * pattern list
  | PRange of int64 * int64
  | POr of pattern list

type func = {
  id : string; (* parseLine, Array.map, .descending for a library function without a type *)
  types : string list; (* its type parameters *)
  params : (pattern * ty) list;
  result : ty;
  uses : string list; (* its effects: fs.read *)
  body : expr option; (* None: the runtime has it *)
  at : Syntax.pos;
}

type statement =
  | Assert of expr * Syntax.pos
  | Bind of pattern * expr

type test =
  | Row of { name : string; actual : expr; expected : expr }
  | Block of { name : string; body : statement list }
  | Property of { name : string; draws : (string * string * ty) list; body : statement list } (* name, local, type *)

type program = {
  types : Types.table;
  functions : (string, func) Hashtbl.t;
  constants : (string, expr) Hashtbl.t;
  tests : test list;
  file : string; (* the one that the compiler was given, as in the positions *)
}
