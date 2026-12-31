(* A program as it was written. Names are not looked up and types are not known yet. *)

include Place
include Common

type typ = { t : typ_desc; tpos : pos }

and typ_desc =
  | TName of string * typ list (* Array I64, cli.Exit, or a: a lowercase name is any type *)
  | TTuple of typ list
  | TKinds of typ list (* (IOError | Problem), the errors of a Result *)
  | TFun of typ list * typ
  | TSized of typ * size * string (* Array I64 [n + 1] and I64[1..=9], with what stands in the brackets as it was written *)

type pattern = { p : pattern_desc; ppos : pos }

and pattern_desc =
  | PAny
  | PName of string
  | PInt of int64
  | PText of string
  | PRune of int
  | PBool of bool
  | PCase of string * pattern list
  | PTuple of pattern list
  | PRecord of (string * pattern) list
  | PArray of pattern list * pattern option * pattern list (* [a, ..rest, z] *)
  | PRange of int64 option * int64 option (* both ends belong to it *)
  | POr of pattern list

type expr = { e : expr_desc; pos : pos }

and expr_desc =
  | Int of int64
  | Float of float
  | Text of string
  | Rune of int
  | Bool of bool
  | Unit
  | Format of piece list (* f"..." *)
  | Name of string (* a value, a function, or a case such as None or Edge.Skip; fs.readText is a Field *)
  | Member of typ * string (* Array.repeat, (Array Sale).fromJson *)
  | Call of expr * expr list
  | Field of expr * string
  | Part of expr * int (* pair.0 *)
  | Index of expr * expr
  | Each of expr * expr (* items[].price.cents: the array, and what is read from each item, which is an It in there *)
  | Reads of expr (* .price.cents alone: a function that reads this from an It *)
  | It
  | Array of item list
  | Tuple of expr list
  | Record of base * (string * expr) list
  | Named of string * base * (string * expr) list (* Point⟨x: 1, y: 2⟩ *)
  | Inside of string list * expr (* ⟨..run, now.state.n: 1⟩: the value of the field now is Inside (["state"; "n"], 1). It stands only there, behind an Old *)
  | Lambda of param list * expr
  | If of expr * expr * expr
  | Match of expr * arm list
  | Let of binding * expr
  | Line of expr * expr (* io.print("...")? on a line of its own, and what follows *)
  | For of pattern * expr * expr * bool (* for name in names, and its lines, which end with a Unit; stands only as a Line. Is there a guard in them? *)
  | Guard of expr * expr * expr (* guard n > 0 else None, and what follows *)
  | Holds of expr * string * expr (* assert n > 0, how the condition is written, and what follows *)
  | Held of expr * expr * string (* xs → assert(isSorted): the value, the function, and how it is written *)
  | Arithmetic of arithmetic * expr * expr
  | Range of expr * expr * bool (* 0..<n, or 1..=n, which is true *)
  | Compare of expr * (compare * expr) list (* 1 ≤ n ≤ 9 *)
  | Near of expr * expr * expr (* mean = 2.5 ± 0.01; behind ≠ it is the Not of this *)
  | In of expr * expr
  | Is of expr * pattern
  | And of expr * expr
  | Or of expr * expr
  | Not of expr
  | Negative of expr
  | Square of expr
  | Product of expr * expr (* @, of two matrices, or of a matrix and an array *)
  | Try of expr
  | Primitive (* a lone ?, in the library only: the runtime has it *)

(* What a record written out begins with, or ends with: nothing, ⟨..old, n: 1⟩, ⟨n: 1, ..⟩ *)
and base = New | Old of expr | Defaults

and piece = Letters of string | Value of expr
and item = One of expr | Spread of expr
and param = { name : pattern; ptype : typ option }
and arm = { pattern : pattern; guard : expr option; body : expr }
and binding = { target : pattern; annotation : typ option; value : expr }

(* f(a, _): a function that waits for the value in the gap. notes/gaps.md *)
let is_gap e = match e.e with Name "_" -> true | _ -> false
let has_gap e = match e.e with Call (_, arguments) -> List.exists is_gap arguments | _ -> false

(* The expressions in this one. *)
let inner e =
  match e.e with
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Name _ | Member _ | It | Primitive -> []
  | Format pieces -> List.filter_map (function Letters _ -> None | Value e -> Some e) pieces
  | Call (f, arguments) -> f :: arguments
  | Field (a, _) | Part (a, _) | Reads a | Inside (_, a) | Lambda (_, a) | Is (a, _) | Not a | Negative a | Square a | Try a -> [ a ]
  | Index (a, b) | Each (a, b) | Line (a, b) | Holds (a, _, b) | Held (a, b, _) | Arithmetic (_, a, b) | Range (a, b, _) | In (a, b) | And (a, b) | Or (a, b) | Product (a, b) | For (_, a, b, _) -> [ a; b ]
  | Array items -> List.map (function One e | Spread e -> e) items
  | Tuple parts -> parts
  | Record (base, fields) | Named (_, base, fields) -> (match base with Old e -> [ e ] | New | Defaults -> []) @ List.map snd fields
  | If (a, b, c) | Guard (a, b, c) | Near (a, b, c) -> [ a; b; c ]
  | Match (value, arms) -> value :: List.concat_map (fun (arm : arm) -> Option.to_list arm.guard @ [ arm.body ]) arms
  | Let (binding, body) -> [ binding.value; body ]
  | Compare (first, rest) -> first :: List.map snd rest

(* A condition in a signature, and how it is written: `0 ≤ n`. *)
type condition = { test : expr; words : string }

(* Behind ensures stands a condition, or below it a line for each case of the result: Some(i) → items[i] = wanted. *)
type ensured = Always of condition | Cases of (pattern * condition) list

type promises = {
  requires : condition list;
  validates : (condition * expr) list; (* and the error *)
  ensures : ensured list;
  shrinks : condition option; (* the number that gets smaller at each call of itself *)
  results : (string * pos * typ) list; (* names in the type of the result, each with the very part of it that has this name *)
}

type variants = { case : string; parts : typ list; word : string option (* Open as "open" *); cpos : pos }

type definition =
  | Function of {
      name : string; (* total; Money.cents if it stands below the type Money; Array.map in the library *)
      params : param list;
      result : typ;
      where : (string * typ) list; (* Ord a *)
      uses : (string * pos) list; (* fs.read *)
      promises : promises;
      body : expr;
      pub : bool; (* other files may use it; in the library: programs *)
      pos : pos;
    }
  | Constant of { name : string; annotation : typ option; value : expr; pub : bool; pos : pos }
  (* `length`: the n of type Table [n]; `rules`: what stands behind `requires` below it *)
  | RecordType of { name : string; params : string list; length : (string * pos) option; fields : (string * typ) list; rules : condition list; defaults : (string * expr) list; opaque : bool; pub : bool; pos : pos }
  | CaseType of { name : string; params : string list; cases : variants list; ordered : bool (* < between them *); opaque : bool; pub : bool; pos : pos }
  | Use of { path : string list; names : (string * pos) list option (* None: the module itself *); pub : bool; pos : pos }
  | File of { file : string; pos : pos } (* a file whose name stands in full somewhere in this one, as in self.report.total. The parser makes these, behind all others *)
  (* A type that stands alone somewhere in this file and is not declared here, as in at: Place and Cents.Cents(250). Cents(250) names none: that is a case of the
     type that is wanted there. The parser makes these too. *)
  | Type_named of { name : string; pos : pos }
  (* pub self.amounts.total and pub Amount in lib.tes: what others may use of this package *)
  | Offer of { file : string option; name : string; pos : pos }
  | Alias of { name : string; params : string list; length : (string * pos) option; target : typ; pub : bool; pos : pos }
  | RowTest of { name : string; (* of a function, as there *) rows : row list; pos : pos }
  | BlockTest of { name : string; body : statement list; pos : pos }
  | Property of { name : string; draws : (string * typ) list; body : statement list; pos : pos }

(* `input`: the arguments as they stand there, for a row without a name. *)
and row = { label : string option; input : string; arguments : expr list; expected : expr; rpos : pos }
and statement = Assert of expr * pos | Bind of binding | Rounds of pattern * expr * statement list * pos (* for wanted in 1..=6, and its lines *)

(* ---- modules of the library ---- *)

(* Those that are built so far. *)
let modules = [ "cli"; "csv"; "date"; "env"; "fs"; "io"; "process"; "random"; "time" ]

(* What a function can do besides returning a value, in the order in which messages name them. *)
let effects =
  [ "args"; "env"; "stdin"; "stdout"; "stderr"; "fs.read"; "fs.write"; "fs.remove"; "process"; "net"; "time"; "random"; "task" ]

(* Those that are built so far. *)
let built_effects = [ "args"; "env"; "stdout"; "fs.read"; "fs.write"; "fs.remove"; "process"; "random" ]

(* The names that a pattern binds, with their places. *)
let rec names_in (p : pattern) =
  match p.p with
  | PName name -> [ (name, p.ppos) ]
  | PCase (_, parts) | PTuple parts -> List.concat_map names_in parts
  | PRecord fields -> List.concat_map (fun (_, p) -> names_in p) fields
  | PArray (before, rest, after) -> List.concat_map names_in (before @ Option.to_list rest @ after)
  | POr parts -> names_in (List.hd parts)
  | PAny | PInt _ | PRune _ | PText _ | PBool _ | PRange _ -> []

(* Names that get their values together, such as those of all parameters: each of them once. *)
let once names =
  let seen = Hashtbl.create 8 in
  List.iter
    (fun (name, pos) ->
      match Hashtbl.find_opt seen name with
      | Some (first : pos) -> error pos "the name %s stands twice, first at %d:%d; take another name for one of them" name first.line first.col
      | None -> Hashtbl.replace seen name pos)
    names
