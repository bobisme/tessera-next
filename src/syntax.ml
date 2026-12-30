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

(* 2 × n + 1: each name with how often it is taken, and 1. *)
type amount = { names : (string * int64 * pos) list; plus : int64 }

(* What stands in the brackets of a type. Both ends of a range belong to it, so ..<n goes up to n - 1. *)
type size = Any (* _ *) | Exactly of amount | Between of amount * amount option

(* A length or limit in a type, as somebody wrote it at `sat`. `title`: the name that the type has there, or "". *)
type sized = { size : size; swords : string; title : string; sat : pos }

(* n × (m + 1), if n × m stands there. *)
let times n amount = { names = List.map (fun (name, k, at) -> (name, Int64.mul n k, at)) amount.names; plus = Int64.mul n amount.plus }

(* The same with this amount in place of the name. *)
let with_amount name (amount : amount) size =
  let inside (a : amount) =
    let one found (other, k, at) =
      let part = if other = name then times k amount else { names = [ (other, k, at) ]; plus = 0L } in
      let add names (m, k, at) = if List.exists (fun (n, _, _) -> n = m) names then List.map (fun (n, j, at) -> (n, (if n = m then Int64.add j k else j), at)) names else names @ [ (m, k, at) ] in
      { names = List.filter (fun (_, k, _) -> k <> 0L) (List.fold_left add found.names part.names); plus = Int64.add found.plus part.plus }
    in
    List.fold_left one { names = []; plus = a.plus } a.names
  in
  match size with Any -> Any | Exactly a -> Exactly (inside a) | Between (low, high) -> Between (inside low, Option.map inside high)

(* All lengths and limits in a type: its own one, and those of the types inside of it, each with the number of that type: 0 for the a of Option a, 1 for the second part of
   a tuple. Only those that say something stand in `inside`. *)
type limits = { own : sized option; inside : (int * limits) list }

let unlimited = { own = None; inside = [] }
let rec all_sized limits = Option.to_list limits.own @ List.concat_map (fun (_, limits) -> all_sized limits) limits.inside
let says_nothing limits = List.for_all (fun one -> one.size = Any) (all_sized limits)
let rec change_sizes f limits = { own = Option.map f limits.own; inside = List.map (fun (i, limits) -> (i, change_sizes f limits)) limits.inside }

(* As it stands between the brackets of a type. *)
let words_of_size size =
  let amount (a : amount) =
    let one (name, k, _) = if Int64.abs k = 1L then name else Printf.sprintf "%Ld × %s" (Int64.abs k) name in
    let add text (((_, k, _) as part)) = if text = "" then (if k < 0L then "-" else "") ^ one part else text ^ (if k < 0L then " - " else " + ") ^ one part in
    let text = List.fold_left add "" a.names in
    if text = "" then Int64.to_string a.plus else if a.plus = 0L then text else Printf.sprintf "%s %s %Ld" text (if a.plus < 0L then "-" else "+") (Int64.abs a.plus)
  in
  match size with
  | Any -> "_"
  | Exactly a -> amount a
  | Between (low, None) -> amount low ^ ".."
  | Between (low, Some high) when high.names <> [] -> amount low ^ "..<" ^ amount { high with plus = Int64.succ high.plus }
  | Between (low, Some high) -> amount low ^ "..=" ^ amount high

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
  | Index (a, b) | Each (a, b) | Line (a, b) | Arithmetic (_, a, b) | Range (a, b, _) | In (a, b) | And (a, b) | Or (a, b) | Product (a, b) | For (_, a, b, _) -> [ a; b ]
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
  | Alias of { name : string; params : string list; length : (string * pos) option; target : typ; pub : bool; pos : pos }
  | RowTest of { name : string; (* of a function, as there *) rows : row list; pos : pos }
  | BlockTest of { name : string; body : statement list; pos : pos }
  | Property of { name : string; draws : (string * typ) list; body : statement list; pos : pos }

(* `input`: the arguments as they stand there, for a row without a name. *)
and row = { label : string option; input : string; arguments : expr list; expected : expr; rpos : pos }
and statement = Assert of expr * pos | Bind of binding

(* ---- modules of the library ---- *)

(* Those that are built so far. *)
let modules = [ "cli"; "date"; "env"; "fs"; "io"; "time" ]

(* What a function can do besides returning a value, in the order in which messages name them. *)
let effects =
  [ "args"; "env"; "stdin"; "stdout"; "stderr"; "fs.read"; "fs.write"; "fs.remove"; "process"; "net"; "time"; "random"; "task" ]

(* Those that are built so far. *)
let built_effects = [ "args"; "env"; "stdout"; "fs.read"; "fs.write"; "fs.remove" ]

(* fs.readText: the module, or "" if there is none, and the name in it. *)
let split_name name =
  match String.index_opt name '.' with
  | Some i -> (String.sub name 0 i, String.sub name (i + 1) (String.length name - i - 1))
  | None -> ("", name)

(* Of a type or a case, also with a module in front. *)
let is_upper_name name =
  let _, own = split_name name in
  own <> "" && own.[0] >= 'A' && own.[0] <= 'Z'

(* What stands below a type without a name of its own, such as f"{Cents(n)}" ← …, is a function too, Money."". No program can write such a
   name, and other files need no pub: it counts wherever a value of the type is. *)
let own_look = "\"\""

(* Money.+, and Money.…× for (k: I64) × Cents(a), where only the right side is a Money. No / in it, which stands behind the name of a file. *)
let operator = function Add -> "+" | Sub -> "-" | Mul -> "×" | Div -> "÷" | FloorDiv -> "÷÷"
let from_right name = "…" ^ name
let own_negative = "-x"
let is_unnamed name = name <> "" && not ((name.[0] >= 'a' && name.[0] <= 'z') || name.[0] = '_')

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

(* As Rust writes it with {:?}: the shortest text that reads back as the same number. *)
let float_text x =
  let rec shortest n =
    let s = Printf.sprintf "%.*e" n x in
    if n >= 17 then s
    else if float_of_string s = x then upper n s
    else
      (* Above a power of two there is twice as much room as below: 2^-1017 is 7.120236347223045e-307, although ...0444e-307 is nearer to ...044. *)
      let up = next s in
      if float_of_string up = x then up else shortest (n + 1)
  (* The last digit is no 9 if this one is asked for: then a shorter text would have done. *)
  and next s =
    let e = String.index s 'e' in
    String.mapi (fun i c -> if i = e - 1 && c < '9' then Char.chr (Char.code c + 1) else c) s
  (* Exactly between two texts, as 999999999999990.25 is between .2 and .3: printf takes the even digit, Rust the upper one. *)
  and upper n s =
    let e = String.index s 'e' in
    let exact = Printf.sprintf "%.*e" (n + 60) x in
    let behind = String.sub exact (if n = 0 then e + 1 else e) 60 in
    if String.starts_with ~prefix:(String.sub s 0 e) exact && behind = "5" ^ String.make 59 '0' then
      let up = next s in
      if float_of_string up = x then up else s
    else s
  in
  if x = 0.0 then if 1.0 /. x < 0.0 then "-0.0" else "0.0"
  else
    let s = shortest 0 in
    let e = String.index s 'e' in
    let exponent = int_of_string (String.sub s (e + 1) (String.length s - e - 1) |> fun t -> if t.[0] = '+' then String.sub t 1 (String.length t - 1) else t) in
    let negative = s.[0] = '-' in
    let digits = String.concat "" (String.split_on_char '.' (String.sub s (Bool.to_int negative) (e - Bool.to_int negative))) in
    let n = String.length digits in
    let body =
      if exponent < -4 || exponent >= 16 then
        String.sub digits 0 1 ^ (if n > 1 then "." ^ String.sub digits 1 (n - 1) else "") ^ "e" ^ string_of_int exponent
      else if exponent < 0 then "0." ^ String.make (-exponent - 1) '0' ^ digits
      else if n <= exponent + 1 then digits ^ String.make (exponent + 1 - n) '0' ^ ".0"
      else String.sub digits 0 (exponent + 1) ^ "." ^ String.sub digits (exponent + 1) (n - exponent - 1)
    in
    (if negative then "-" else "") ^ body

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
