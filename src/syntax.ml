(* A program as it was written. Names are not looked up and types are not known yet. *)

(* A place in a file, both counted from 1. Columns count characters. *)
type pos = { file : string; line : int; col : int }

exception Mistake of pos * string

let error pos format = Printf.ksprintf (fun message -> raise (Mistake (pos, message))) format

(* In front of what a running program says. `main`: the file that the compiler was given; only the others are named. *)
let place ~main pos =
  if pos.file = "library" then Printf.sprintf "in the library, line %d: " pos.line
  else if pos.file = main then Printf.sprintf "line %d: " pos.line
  else Printf.sprintf "in %s, line %d: " (Filename.basename pos.file) pos.line

type typ = { t : typ_desc; tpos : pos }

and typ_desc =
  | TName of string * typ list (* Array I64, cli.Exit, or a: a lowercase name is any type *)
  | TTuple of typ list
  | TKinds of typ list (* (IOError | Problem), the errors of a Result *)
  | TFun of typ list * typ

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

type compare = Eq | Ne | Lt | Le | Gt | Ge
type arithmetic = Add | Sub | Mul | Div | FloorDiv

type expr = { e : expr_desc; pos : pos }

and expr_desc =
  | Int of int64
  | Float of float
  | Text of string
  | Rune of int
  | Bool of bool
  | Unit
  | Format of piece list (* f"..." *)
  | Name of string (* a value, a function, or a case such as None or fs.NotFound; fs.readText is a Field *)
  | Member of typ * string (* Array.repeat, (Array Sale).fromJson *)
  | Call of expr * expr list
  | Field of expr * string
  | Part of expr * int (* pair.0 *)
  | Index of expr * expr
  | Array of item list
  | Tuple of expr list
  | Record of base * (string * expr) list
  | Lambda of param list * expr
  | If of expr * expr * expr
  | Match of expr * arm list
  | Let of binding * expr
  | Line of expr * expr (* io.print("...")? on a line of its own, and what follows *)
  | For of pattern * expr * expr (* for name in names, and its lines, which end with a Unit; stands only as a Line *)
  | Arithmetic of arithmetic * expr * expr
  | Compare of expr * (compare * expr) list (* 1 ≤ n ≤ 9 *)
  | In of expr * expr
  | Is of expr * pattern
  | And of expr * expr
  | Or of expr * expr
  | Not of expr
  | Negative of expr
  | Try of expr
  | Primitive (* a lone ?, in the library only: the runtime has it *)

(* What a record written out begins with, or ends with: nothing, ⟨..old, n: 1⟩, ⟨n: 1, ..⟩ *)
and base = New | Old of expr | Defaults

and piece = Letters of string | Value of expr
and item = One of expr | Spread of expr
and param = { name : pattern; ptype : typ option }
and arm = { pattern : pattern; guard : expr option; body : expr }
and binding = { target : pattern; annotation : typ option; value : expr }

(* A condition in a signature, and how it is written: `0 ≤ n`. *)
type condition = { test : expr; words : string }

type promises = {
  requires : condition list;
  validates : (condition * expr) list; (* and the error *)
  ensures : condition list;
  results : (string * pos * typ) list; (* names in the type of the result, each with the very part of it that has this name *)
}

type variants = { case : string; parts : typ list; word : string option (* Open as "open" *); cpos : pos }

type definition =
  | Function of {
      name : string; (* total, or Array.map in the library *)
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
  | RecordType of { name : string; params : string list; fields : (string * typ) list; defaults : (string * expr) list; pub : bool; pos : pos }
  | CaseType of { name : string; params : string list; cases : variants list; ordered : bool (* < between them *); pub : bool; pos : pos }
  | Use of { path : string list; names : (string * pos) list option (* None: the module itself *); pub : bool; pos : pos }
  | Alias of { name : string; params : string list; target : typ; pub : bool; pos : pos }
  | RowTest of { name : string; rows : row list; pos : pos }
  | BlockTest of { name : string; body : statement list; pos : pos }
  | Property of { name : string; draws : (string * typ) list; body : statement list; pos : pos }

and row = { label : string; arguments : expr list; expected : expr; rpos : pos }
and statement = Assert of expr * pos | Bind of binding

(* ---- modules of the library ---- *)

(* Those that are built so far. *)
let modules = [ "cli"; "date"; "fs"; "io" ]

(* What a function can do besides returning a value, in the order in which messages name them. *)
let effects =
  [ "args"; "env"; "stdin"; "stdout"; "stderr"; "fs.read"; "fs.write"; "fs.remove"; "process"; "net"; "time"; "random"; "task" ]

(* Those that are built so far. *)
let built_effects = [ "args"; "stdout"; "fs.read" ]

(* fs.NotFound: the module, or "" if there is none, and the name in it. *)
let split_name name =
  match String.index_opt name '.' with
  | Some i -> (String.sub name 0 i, String.sub name (i + 1) (String.length name - i - 1))
  | None -> ("", name)

(* Of a type or a case, also with a module in front. *)
let is_upper_name name =
  let _, own = split_name name in
  own <> "" && own.[0] >= 'A' && own.[0] <= 'Z'

(* ---- texts ---- *)

let utf8 rune =
  let buffer = Buffer.create 4 in
  Buffer.add_utf_8_uchar buffer (Uchar.of_int rune);
  Buffer.contents buffer

(* A text as it stands in a program. *)
let quoted ?(mark = '"') text =
  let buffer = Buffer.create (String.length text + 2) in
  Buffer.add_char buffer mark;
  String.iter
    (fun c ->
      match c with
      | '\n' -> Buffer.add_string buffer "\\n"
      | '\t' -> Buffer.add_string buffer "\\t"
      | '\r' -> Buffer.add_string buffer "\\r"
      | '\\' -> Buffer.add_string buffer "\\\\"
      | c when c = mark ->
          Buffer.add_char buffer '\\';
          Buffer.add_char buffer c
      | c -> Buffer.add_char buffer c)
    text;
  Buffer.add_char buffer mark;
  Buffer.contents buffer
