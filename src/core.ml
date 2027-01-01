(* The small language between the checked program and the machine code. Every type is concrete, and every value is one word:
   a number, the bits of an F64, or the address of an object. *)

type kind =
  | Raw (* a number of some sort *)
  | Ref (* the address of an object with a count *)
  | Maybe (* the same, or 0: a word of a case that another case of this value has no use for. See Flat *)

let is_object kind = kind <> Raw

(* Tables of variables. *)
module Table = Numbered

(* An object with this many words; `refs` says which of them are references. `always`: a record or a tuple, so its words are there
   whatever was tested. The words of a case are there only behind the test for it; `case` is its number. *)
type layout = { size : int; refs : bool array; always : bool; case : int }

(* A case that travels as its words has one of these shapes: these numbers have these values, and of the words that may be 0 (`Maybe`) exactly those in `there` are objects.
   `opened`: as which layouts the program makes or takes apart the object in each word that is one here, `Ref` or `Maybe`. None at all: nobody looks into it, as into a text.
   A word that is an object and not in this list: Flat does not know all of them.
   All by position in the value. Only for the check of the memory plan (plan_check.ml), which believes none of it: no code hangs on it. *)
type shape = { numbers : (int * int64) list; there : int list; opened : (int * layout list) list }

(* One value among others: its words are those from `first` to `last`. `shapes`: all that it can have. *)
type shaped = { first : int; last : int; shapes : shape list }

(* Which values among the parameters and the results of each function, by its name, and among the words of each Many, by its first variable, are such a case. *)
type shapes = { of_params : (string, shaped list) Hashtbl.t; of_results : (string, shaped list) Hashtbl.t; of_many : (int, shaped list) Hashtbl.t }

(* Where in the program something is made, and what: a type, or "" where the code shows it. Only for whoever counts what a program makes (test/made.ml);
   no decision may depend on it. *)
(* `by`: if code of another function was written in the place of a call, where that call is. Only while Explain asks (`told`), else nowhere. *)
type mark = { pos : Place.pos; what : string; by : Place.pos }

let nowhere =
  let pos = { Place.file = ""; line = 0; col = 0 } in
  { pos; what = ""; by = pos }

let in_library (pos : Place.pos) = pos.file = "library" || pos.line = 0

(* What the variables are called in the program, and where they are read. Only for Explain, which needs words for them; else nobody asks, and it is None. *)
type ty = .. (* its type, from lower.ml. Not from types.ml by name: the way from here to the machine code would then count as changed with each edit of the types *)
type named = { name : string; ty : ty; from_library : bool }

type told = {
  names : named Table.t;
  parts : (int * named) Table.t; (* names of the program for parts of a variable: which word, and its name. One or more *)
  words : (int * int) Table.t; (* a word that Flat made of a record: the record, and which field it belongs to *)
  read_at : Place.pos Table.t; (* one or more *)
  ends : (Place.pos, Place.pos) Hashtbl.t; (* where a value of the program begins, and the last place in it *)
  around : Place.pos -> string option; (* the function of the program that this place is in *)
}

let told : told option ref = ref None
let tell f = match !told with Some told -> f told | None -> ()

(* What is made of constants only. It stands in the program, so it is there once and nobody makes or frees it. *)
type fixed =
  | Number of int64
  | Text of string
  | Bare of int (* as Plain *)
  | Function of string (* one that takes nothing along *)
  | Fields of fixed list (* the words of an object *)
  | Items of fixed list * int (* an array, and what the runtime has to know of its items *)

(* `tested`: the variable that holds the number of the case, and that number. *)
type sure = { words : int list; tested : (int * int64) option }

(* Why a piece never runs. In `Is_not` and `Is` the value is a variable, a number, or `Tag` of a variable: the number of its case (how many
   cases there are stands at the test, not here: 0). *)
type because =
  | Is_not of { value : exp; asked : int64; found : int64 } (* the piece is for `asked`, but on every way here a test has said that it is `found` *)
  | Is of { value : exp; found : int64 } (* the piece is for all others *)
  | Never_gives (* it stood behind `rest`, which gives no value: it stops, returns or jumps away *)
  | No_jump of int (* it stood behind this label, and nothing in `rest` jumps there *)
  | Left_out of int * exp (* nothing but marks in `rest` asks for this variable, so it is not read any more: this `Part` was its value (bn-1ytn) *)

(* What a pass took out, and why. Only for who checks that: see `Memory.placed`. *)
and gone = { because : because; lost : exp list }

and exp =
  | Var of int
  | Int of int64
  | Str of string
  | Message of string (* the same, but only for whoever reads why something failed: Unchanged leaves it out *)
  | Let of int * exp * exp
  | Many of int list * exp * exp (* the same with a value that comes as several words. From Flat, as the next one *)
  | Words of exp list (* such a value: only as the result of a piece *)
  | If of exp * exp * exp
  | Call of string * exp list * Place.pos (* a function of this program, and where it is called: only for Explain, no decision may depend on it *)
  | Runtime of string * exp list * mark (* tes_... *)
  | Closure of string * exp list * mark (* a function, and the values it takes along *)
  | Apply of exp * exp list * kind * Place.pos (* the same *)
  | Object of bool * exp list * mark (* its words, one behind the other. true: a case, whose first word is its number *)
  | Gone of gone * exp (* `rest`: here a piece was taken out, and it goes on with this. No code comes of it *)
  | Sure of sure * exp (* from here on these words are those of the case that was tested. In front of it they may be of another one, so nobody may look into them there *)
  | Case of exp * layout (* the same value, which is known to be this case here. Flat takes it out again *)
  | Plain of int (* a case that holds nothing: an object with only the number of the case *)
  | Array of exp list * int * mark (* what the runtime has to know of the items: Lower.items_flag *)
  | Join of exp list * mark (* texts, one behind the other *)
  | Tag of exp * int (* the number of the case, and how many cases the type has. No code hangs on that: the last arm of a match has no test, and plan_check.ml wants to know why *)
  | Length of exp (* of an array or a text *)
  | Part of exp * int * layout (* word i of an object *)
  | Item of exp * exp * kind (* of an array, the index is known to be good *)
  | Byte of exp * exp (* of a text, the same *)
  | Op of op * exp list
  (* The last one is the place that a stop names: a Message, or the variable with the one that this function was given. *)
  | Checked of checked * exp * exp * exp (* stops if the result does not fit *)
  | Finite of exp * exp (* stops if an F64 got too large *)
  | Block of int * exp * exp (* the first; if it jumps to the label, the second *)
  | Jump of int
  | Return of exp
  | Once of string * exp * kind (* worked out the first time, for constants *)
  | Stop of string
  | StopNumbers of exp * exp * string * exp * string (* place, a, sign, b, reason *)
  (* Put in by Memory: *)
  | Fixed of fixed
  | Dup of int * exp (* one more holder *)
  | Drop of int * exp (* one less *)
  | Open of int * layout * (int * int) list * int option * exp
      (* Takes an object apart: word i becomes variable v, and the object is dropped. If nobody else held it, the last
         variable is its memory, otherwise 0. *)
  | Reuse of int * exp list * mark (* an object in the memory of another one, or in new memory for 0 *)
  | Release of int * exp (* memory that nobody used again *)

and op =
  | IAdd | ISub | IAnd | IEqual | INotEqual | ILess | ILessEqual | IQuotient | IRemainder | IShiftRight
  | FAdd | FSub | FMul | FDiv | FNegative | FEqual | FNotEqual | FLess | FLessEqual
  | FRoot | FromInt | ToInt

and checked = CAdd | CSub | CMul

(* `results`: one, but for a function that gives its value in words. *)
type func = { name : string; params : (int * kind) list; results : kind list; body : exp }

(* The operands of an operation, and how to put others in their place. *)
let operands e =
  let one f = function [ a ] -> f a | _ -> assert false in
  let two f = function [ a; b ] -> f a b | _ -> assert false in
  (* A text is no operand: only the stop itself needs it. *)
  let placed place = match place with Message _ -> ([], fun _ -> place) | _ -> ([ place ], List.hd) in
  match e with
  | Call (f, es, pos) -> (es, fun es -> Call (f, es, pos))
  | Runtime (f, es, mark) -> (es, fun es -> Runtime (f, es, mark))
  | Closure (f, es, mark) -> (es, fun es -> Closure (f, es, mark))
  | Apply (f, es, k, pos) -> (f :: es, function f :: es -> Apply (f, es, k, pos) | [] -> assert false)
  | Object (case, es, mark) -> (es, fun es -> Object (case, es, mark))
  | Words es -> (es, fun es -> Words es)
  | Case (a, layout) -> ([ a ], one (fun a -> Case (a, layout)))
  | Array (es, k, mark) -> (es, fun es -> Array (es, k, mark))
  | Join (es, mark) -> (es, fun es -> Join (es, mark))
  | Tag (a, cases) -> ([ a ], one (fun a -> Tag (a, cases)))
  | Length a -> ([ a ], one (fun a -> Length a))
  | Part (a, i, layout) -> ([ a ], one (fun a -> Part (a, i, layout)))
  | Finite (a, place) ->
      let place, back = placed place in
      (a :: place, function a :: place -> Finite (a, back place) | [] -> assert false)
  | Item (a, b, k) -> ([ a; b ], two (fun a b -> Item (a, b, k)))
  | Byte (a, b) -> ([ a; b ], two (fun a b -> Byte (a, b)))
  | Op (op, es) -> (es, fun es -> Op (op, es))
  | Checked (op, a, b, place) ->
      let place, back = placed place in
      (a :: b :: place, function a :: b :: place -> Checked (op, a, b, back place) | _ -> assert false)
  | StopNumbers (place, a, sign, b, why) ->
      let place, back = placed place in
      (a :: b :: place, function a :: b :: place -> StopNumbers (back place, a, sign, b, why) | _ -> assert false)
  | _ -> assert false

let is_ref layout i = layout.refs.(i)

(* Where a program starts. No function of a program can have this name. *)
let entry = "the entry"

(* A function that the runtime calls, by the address in a function value without values: it has the calling convention of the runtime, and looks at what it
   gets without taking it over. No function of a program can have this name. *)
let for_the_runtime = "the order in the runtime"
let is_for_the_runtime name = String.starts_with ~prefix:for_the_runtime name

(* A copy of a function (known.ml), and the function that it is a copy of: whoever reads about it knows only that one. Also for names that are made of its name. *)
let copy_name name number = Printf.sprintf "%s ~%d" name number
let rec original name =
  match String.index_opt name '~' with
  | None -> name
  | Some i ->
      let length = String.length name in
      let rec behind j = if j < length && name.[j] >= '0' && name.[j] <= '9' then behind (j + 1) else j in
      let rest = behind (i + 1) in
      let is_copy = i > 0 && name.[i - 1] = ' ' && rest > i + 1 in
      String.sub name 0 (if is_copy then i - 1 else rest) ^ original (String.sub name rest (length - rest))

(* Stands where a test would be, but the checker has proven that the pattern fits. *)
let no_test = "this pattern is known to fit"

(* What the runtime does with its arguments, `true` for those that it takes over, and what it gives. *)
let runtime = function
  | "Array_push" -> ([ true; true ], Ref)
  | "Array_append" -> ([ true; false ], Ref)
  | "task_enter" -> ([ true ], Raw)
  | "task_all" -> ([ true; false; false ], Ref)
  | "Array_slice" -> ([ true; false; false ], Ref)
  | "Array_sortInPlace" -> ([ true; false ], Ref)
  | "Array_sortByKeys" -> ([ true; false; false ], Ref)
  | "Array_exchange" | "Array_put" -> ([ true; false; true ], Ref)
  | "Array_repeat" -> ([ false; true; false ], Ref)
  | "Array_withRoom" | "Array_join" | "String_byteSlice" | "String_from" | "Rune_text" | "I64_text" | "F64_text" | "F64_formatFixed" | "F64_sumsOfLines" | "readInput"
  | "String_upper" | "String_lower"
  | "cli_args" | "env_values" | "fs_entries" | "fs_loaded" | "fs_open" | "process_open" | "process_errors" | "process_heldBack" | "http_ask" | "fs_line" | "hash_add" | "hash_finish" | "io_reason" -> ([], Ref)
  | _ -> ([], Raw)

let op_name = function
  | IAdd -> "+" | ISub -> "-" | IAnd -> "and" | IEqual -> "=" | INotEqual -> "≠" | ILess -> "<" | ILessEqual -> "≤" | IQuotient -> "quotient"
  | IRemainder -> "remainder" | IShiftRight -> "shiftRight" | FAdd -> "+." | FSub -> "-." | FMul -> "×." | FDiv -> "÷."
  | FNegative -> "negative" | FEqual -> "=." | FNotEqual -> "≠." | FLess -> "<." | FLessEqual -> "≤." | FromInt -> "F64.from"
  | FRoot -> "root" | ToInt -> "whole"

(* A mark goes in front of the step whose value it stood in, so that all who look what a step does see the same as without it. *)
let rec before_marks e k = match e with Gone (g, e) -> Gone (g, before_marks e k) | e -> k e

(* Of a test whose answer is known: which arm stays and which one is lost, so that no pass mixes them up. The reason that the mark gives is the one that decides here, and
   plan_check.ml looks whether it is true. *)
let arms because yes no = match because with Is_not _ | Is { value = Int 0L; _ } -> (no, yes) | _ -> (yes, no)

let rec without_marks e =
  let go = without_marks in
  match e with
  | Gone (_, e) -> go e
  (* Most pieces have none, and stay the same object. *)
  | Let (v, a, b) -> let a' = go a in let b' = go b in if a' == a && b' == b then e else Let (v, a', b')
  | Many (vs, a, b) -> let a' = go a in let b' = go b in if a' == a && b' == b then e else Many (vs, a', b')
  | If (a, b, c) -> let a' = go a in let b' = go b in let c' = go c in if a' == a && b' == b && c' == c then e else If (a', b', c')
  | Block (l, a, b) -> let a' = go a in let b' = go b in if a' == a && b' == b then e else Block (l, a', b')
  | Return a -> let b = go a in if b == a then e else Return b
  | Once (name, a, k) -> let b = go a in if b == a then e else Once (name, b, k)
  | Sure (s, a) -> let b = go a in if b == a then e else Sure (s, b)
  | Dup (v, a) -> let b = go a in if b == a then e else Dup (v, b)
  | Drop (v, a) -> let b = go a in if b == a then e else Drop (v, b)
  | Release (v, a) -> let b = go a in if b == a then e else Release (v, b)
  | Open (v, layout, parts, memory, a) -> let b = go a in if b == a then e else Open (v, layout, parts, memory, b)
  | e -> e

(* For people: tessera core p.tes *)
let print func =
  let out = Buffer.create 1024 in
  let line depth text =
    Buffer.add_string out (String.make (2 * depth) ' ');
    Buffer.add_string out text;
    Buffer.add_char out '\n'
  in
  let opened (v, layout, parts, memory) =
    Printf.sprintf "⟨%s⟩ ← open v%d%s"
      (String.concat ", "
         (List.init layout.size (fun i -> match List.assoc_opt i parts with Some v -> Printf.sprintf "v%d" v | None -> "_")))
      v
      (match memory with Some m -> Printf.sprintf ", memory v%d" m | None -> "")
  in
  let names vs = String.concat ", " (List.map (Printf.sprintf "v%d") vs) in
  let rec fixed = function
    | Number n -> Int64.to_string n
    | Text s -> Place.quoted s
    | Bare n -> Printf.sprintf "⟨%d⟩" n
    | Function f -> "closure " ^ f
    | Fields all -> Printf.sprintf "⟨%s⟩" (String.concat ", " (List.map fixed all))
    | Items (all, _) -> Printf.sprintf "[%s]" (String.concat ", " (List.map fixed all))
  in
  let rec reason (g : gone) =
    match g.because with
    | Is_not { value; asked; found } -> Printf.sprintf "gone: for %s = %Ld, but it is %Ld" (small value) asked found
    | Is { value; found } -> Printf.sprintf "gone: for others than %s = %Ld" (small value) found
    | Never_gives -> "gone: what stood behind this"
    | No_jump l -> Printf.sprintf "gone: what stood behind label %d" l
    | Left_out (v, e) -> Printf.sprintf "gone: v%d ← %s" v (small e)
  and small e =
    let all es = String.concat ", " (List.map small es) in
    match e with
    | Var v -> Printf.sprintf "v%d" v
    | Int n -> Int64.to_string n
    | Str s | Message s -> Place.quoted s
    | Call (f, es, _) -> Printf.sprintf "%s(%s)" f (all es)
    | Runtime (f, es, _) -> Printf.sprintf "%%%s(%s)" f (all es)
    | Closure (f, es, _) -> Printf.sprintf "closure %s[%s]" f (all es)
    | Apply (f, es, _, _) -> Printf.sprintf "%s(%s)" (small f) (all es)
    | Sure (s, e) -> Printf.sprintf "(sure of %s; %s)" (names s.words) (small e)
    | Gone (g, e) -> Printf.sprintf "(%s; %s)" (reason g) (small e)
    | Words es -> Printf.sprintf "words %s" (all es)
    | Many (vs, a, b) -> Printf.sprintf "(%s ← %s; %s)" (names vs) (small a) (small b)
    | Case (e, layout) -> Printf.sprintf "%s as case %d" (small e) layout.case
    | Object (_, es, _) -> Printf.sprintf "⟨%s⟩" (all es)
    | Plain n -> Printf.sprintf "⟨%d⟩" n
    | Fixed x -> "fixed " ^ fixed x
    | Array (es, _, _) -> Printf.sprintf "[%s]" (all es)
    | Join (es, _) -> Printf.sprintf "join(%s)" (all es)
    | Tag (e, _) -> small e ^ ".case"
    | Length e -> small e ^ ".length"
    | Part (e, i, _) -> Printf.sprintf "%s.%d" (small e) i
    | Item (e, i, _) | Byte (e, i) -> Printf.sprintf "%s[%s]" (small e) (small i)
    | Op (op, es) -> Printf.sprintf "(%s)" (String.concat (" " ^ op_name op ^ " ") (List.map small es))
    | Checked (op, a, b, _) ->
        Printf.sprintf "(%s %s! %s)" (small a) (match op with CAdd -> "+" | CSub -> "-" | CMul -> "×") (small b)
    | Finite (e, _) -> Printf.sprintf "finite(%s)" (small e)
    | Jump l -> Printf.sprintf "jump L%d" l
    | Return e -> "return " ^ small e
    | Stop why -> "stop " ^ Place.quoted why
    | StopNumbers (_, _, _, _, why) -> "stop " ^ Place.quoted why
    | If (a, b, c) -> Printf.sprintf "if %s then %s else %s" (small a) (small b) (small c)
    | Let (v, a, b) -> Printf.sprintf "(v%d ← %s; %s)" v (small a) (small b)
    | Block (l, a, b) -> Printf.sprintf "(%s; L%d: %s)" (small a) l (small b)
    | Once (name, e, _) -> Printf.sprintf "once %s (%s)" name (small e)
    | Dup (v, e) -> Printf.sprintf "(dup v%d; %s)" v (small e)
    | Drop (v, e) -> Printf.sprintf "(drop v%d; %s)" v (small e)
    | Open (v, layout, parts, memory, e) -> Printf.sprintf "(%s; %s)" (opened (v, layout, parts, memory)) (small e)
    | Reuse (m, es, _) -> Printf.sprintf "⟨%s⟩ in v%d" (all es) m
    | Release (m, e) -> Printf.sprintf "(release v%d; %s)" m (small e)
  in
  let rec go depth e =
    match e with
    | Let (v, ((If _ | Block _ | Let _ | Many _ | Open _ | Drop _ | Dup _) as a), b) ->
        line depth (Printf.sprintf "v%d ←" v);
        go (depth + 1) a;
        go depth b
    | Let (v, a, b) ->
        line depth (Printf.sprintf "v%d ← %s" v (small a));
        go depth b
    | Many (vs, ((If _ | Block _ | Let _ | Many _ | Open _ | Drop _ | Dup _) as a), b) ->
        line depth (names vs ^ " ←");
        go (depth + 1) a;
        go depth b
    | Sure ({ words = vs; _ }, e) ->
        line depth ("sure of " ^ names vs);
        go depth e
    | Gone (g, e) ->
        line depth (reason g);
        List.iter (go (depth + 2)) g.lost;
        go depth e
    | Many (vs, a, b) ->
        line depth (Printf.sprintf "%s ← %s" (names vs) (small a));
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
    | Dup (v, e) ->
        line depth (Printf.sprintf "dup v%d" v);
        go depth e
    | Drop (v, e) ->
        line depth (Printf.sprintf "drop v%d" v);
        go depth e
    | Open (v, layout, parts, memory, e) ->
        line depth (opened (v, layout, parts, memory));
        go depth e
    | Release (m, e) ->
        line depth (Printf.sprintf "release v%d" m);
        go depth e
    | e -> line depth (small e)
  in
  let param (v, _) = Printf.sprintf "v%d" v in
  line 0 (Printf.sprintf "%s(%s) ←" func.name (String.concat ", " (List.map param func.params)));
  go 1 func.body;
  Buffer.contents out
