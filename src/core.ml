(* The small language between the checked program and the machine code. Every type is concrete, and every value is one word:
   a number, the bits of an F64, or the address of an object. *)

type exp =
  | Var of int
  | Int of int64
  | Str of string
  | Let of int * exp * exp
  | If of exp * exp * exp
  | Call of string * exp list (* a function of this program *)
  | Runtime of string * exp list (* tes_... *)
  | Closure of string * exp list (* a function, and the values it takes along *)
  | Apply of exp * exp list
  | Object of exp list (* its words, one behind the other *)
  | Plain of int (* a case that holds nothing: an object with only the number of the case *)
  | Array of exp list
  | Word of exp * int (* of an object *)
  | Item of exp * exp (* of an array, the index is known to be good *)
  | Byte of exp * exp (* of a text, the same *)
  | Op of op * exp list
  | Checked of checked * exp * exp * string (* stops if the result does not fit; the text is the place *)
  | Finite of exp * string (* stops if an F64 got too large *)
  | Block of int * exp * exp (* the first; if it jumps to the label, the second *)
  | Jump of int
  | Return of exp
  | Once of string * exp (* worked out the first time, for constants *)
  | Stop of string
  | StopNumbers of string * exp * string * exp * string (* place, a, sign, b, reason *)

and op =
  | IAdd | ISub | IEqual | INotEqual | ILess | ILessEqual | IQuotient | IRemainder | IShiftRight
  | FAdd | FSub | FMul | FDiv | FNegative | FEqual | FNotEqual | FLess | FLessEqual
  | FromInt

and checked = CAdd | CSub | CMul

type func = { name : string; params : int list; body : exp }

let op_name = function
  | IAdd -> "+" | ISub -> "-" | IEqual -> "=" | INotEqual -> "≠" | ILess -> "<" | ILessEqual -> "≤" | IQuotient -> "quotient"
  | IRemainder -> "remainder" | IShiftRight -> "shiftRight" | FAdd -> "+." | FSub -> "-." | FMul -> "×." | FDiv -> "÷."
  | FNegative -> "negative" | FEqual -> "=." | FNotEqual -> "≠." | FLess -> "<." | FLessEqual -> "≤." | FromInt -> "F64.from"

(* For people: tessera core p.tes *)
let print func =
  let out = Buffer.create 1024 in
  let line depth text =
    Buffer.add_string out (String.make (2 * depth) ' ');
    Buffer.add_string out text;
    Buffer.add_char out '\n'
  in
  let rec small e =
    let all es = String.concat ", " (List.map small es) in
    match e with
    | Var v -> Printf.sprintf "v%d" v
    | Int n -> Int64.to_string n
    | Str s -> Syntax.quoted s
    | Call (f, es) -> Printf.sprintf "%s(%s)" f (all es)
    | Runtime (f, es) -> Printf.sprintf "%%%s(%s)" f (all es)
    | Closure (f, es) -> Printf.sprintf "closure %s[%s]" f (all es)
    | Apply (f, es) -> Printf.sprintf "%s(%s)" (small f) (all es)
    | Object es -> Printf.sprintf "⟨%s⟩" (all es)
    | Plain n -> Printf.sprintf "⟨%d⟩" n
    | Array es -> Printf.sprintf "[%s]" (all es)
    | Word (e, i) -> Printf.sprintf "%s.%d" (small e) i
    | Item (e, i) | Byte (e, i) -> Printf.sprintf "%s[%s]" (small e) (small i)
    | Op (op, es) -> Printf.sprintf "(%s)" (String.concat (" " ^ op_name op ^ " ") (List.map small es))
    | Checked (op, a, b, _) ->
        Printf.sprintf "(%s %s! %s)" (small a) (match op with CAdd -> "+" | CSub -> "-" | CMul -> "×") (small b)
    | Finite (e, _) -> Printf.sprintf "finite(%s)" (small e)
    | Jump l -> Printf.sprintf "jump L%d" l
    | Return e -> "return " ^ small e
    | Stop why -> "stop " ^ Syntax.quoted why
    | StopNumbers (_, _, _, _, why) -> "stop " ^ Syntax.quoted why
    | If (a, b, c) -> Printf.sprintf "if %s then %s else %s" (small a) (small b) (small c)
    | Let (v, a, b) -> Printf.sprintf "(v%d ← %s; %s)" v (small a) (small b)
    | Block (l, a, b) -> Printf.sprintf "(%s; L%d: %s)" (small a) l (small b)
    | Once (name, e) -> Printf.sprintf "once %s (%s)" name (small e)
  in
  let rec go depth e =
    match e with
    | Let (v, ((If _ | Block _ | Let _) as a), b) ->
        line depth (Printf.sprintf "v%d ←" v);
        go (depth + 1) a;
        go depth b
    | Let (v, a, b) ->
        line depth (Printf.sprintf "v%d ← %s" v (small a));
        go depth b
    | If (a, b, c) ->
        line depth ("if " ^ small a);
        go (depth + 1) b;
        line depth "else";
        go (depth + 1) c
    | Block (l, a, b) ->
        go depth a;
        line depth (Printf.sprintf "L%d:" l);
        go depth b
    | e -> line depth (small e)
  in
  line 0 (Printf.sprintf "%s(%s) ←" func.name (String.concat ", " (List.map (Printf.sprintf "v%d") func.params)));
  go 1 func.body;
  Buffer.contents out
