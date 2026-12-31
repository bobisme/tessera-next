(* Text to tokens. Each token knows whether it is the first of its line, since the layout has a meaning. *)

open Syntax
include Spelling

type token =
  | INT of int64
  | FLOAT of float
  | TEXT of string
  | RUNE of int
  | FORMAT of part list
  | LOWER of string (* names of values *)
  | UPPER of string (* names of types and cases *)
  | WORD of string (* reserved words *)
  | SIGN of string (* everything else, in its main spelling: × for * *)
  | END

and part = PLetters of string | PCode of lexeme array
and lexeme = { token : token; at : pos; first : bool; glued : bool (* no space in front *) }

(* Longer ones first. The second is what the parser sees. *)
let signs =
  [
    ("..=", "..="); ("..<", "..<"); ("..", ".."); ("//", "//"); ("==", "="); ("!=", "≠"); ("<=", "≤"); (">=", "≥");
    ("<-", "←"); ("->", "→"); ("=>", "⇒"); ("|->", "↦"); ("←", "←"); ("→", "→"); ("⇒", "⇒"); ("↦", "↦"); ("⟨", "⟨");
    ("⟩", "⟩"); ("≠", "≠"); ("≤", "≤"); ("≥", "≥"); ("×", "×"); ("÷", "÷"); ("∧", "∧"); ("∨", "∨"); ("¬", "¬"); ("²", "²"); ("@", "@");
    ("∈", "∈"); ("∉", "∉"); ("(", "("); (")", ")"); ("[", "["); ("]", "]"); ("{", "{"); ("}", "}"); (",", ",");
    (":", ":"); (".", "."); ("+-", "±"); ("±", "±"); ("+", "+"); ("-", "-"); ("*", "×"); ("/", "÷"); ("=", "="); ("<", "<"); (">", ">");
    ("|", "|"); ("?", "?");
  ]

(* Those that start with each byte, in the same order. In one walk, since each start of the compiler makes them. *)
let by_first_byte written all =
  let found = Array.make 256 [] in
  List.iter (fun one -> let byte = Char.code (written one).[0] in found.(byte) <- one :: found.(byte)) (List.rev all);
  found

let signs_from = by_first_byte fst signs

(* The same for the reserved words, of which none is longer than this. *)
let reserved_from = by_first_byte Fun.id reserved
let longest = List.fold_left (fun n word -> max n (String.length word)) 0 reserved
let is_reserved word = String.length word <= longest && match reserved_from.(Char.code word.[0]) with [] -> false | words -> List.exists (String.equal word) words

type state = { file : string; text : string; mutable i : int; mutable line : int; mutable start : int (* of the line *);
  mutable known : int; mutable col : int (* the column of a place on this line, to count on from there *);
  note : (from:int -> until:int -> unit) option (* gets where each token stands in the text, for fmt.ml *) }

(* The last one stands first in `found`. Not Array.of_list: that fills the array with the first item, and if the array is long and the item new, OCaml first
   collects all that is new. For a long file that cost more than reading it. *)
let nothing = { token = END; at = { file = ""; line = 0; col = 0 }; first = false; glued = false }

let backwards found =
  let all = Array.make (List.length found) nothing in
  List.iteri (fun i lexeme -> all.(Array.length all - 1 - i) <- lexeme) found;
  all

(* Characters, not bytes, in front of this place on its line. *)
let position s i =
  if i < s.known then (s.known <- s.start; s.col <- 1);
  for k = s.known to i - 1 do
    if Char.code s.text.[k] land 0xC0 <> 0x80 then s.col <- s.col + 1
  done;
  s.known <- i;
  { file = s.file; line = s.line; col = s.col }

let here s = position s s.i
let peek s = if s.i < String.length s.text then s.text.[s.i] else '\000'
let looking_at s word =
  let n = String.length word in
  let rec same k = k = n || (s.text.[s.i + k] = word.[k] && same (k + 1)) in
  s.i + n <= String.length s.text && same 0

let new_line s =
  s.i <- s.i + 1;
  s.line <- s.line + 1;
  s.start <- s.i;
  s.known <- s.i;
  s.col <- 1

let rune s =
  let d = String.get_utf_8_uchar s.text s.i in
  if not (Uchar.utf_decode_is_valid d) then error (here s) "this is not valid UTF-8";
  s.i <- s.i + Uchar.utf_decode_length d;
  Uchar.to_int (Uchar.utf_decode_uchar d)

(* Behind a backslash. *)
let escape s =
  let at = here s in
  let c = peek s in
  s.i <- s.i + 1;
  match c with
  | 'n' -> 10
  | 't' -> 9
  | 'r' -> 13
  | '0' -> 0
  | '\\' | '"' | '\'' -> Char.code c
  | _ -> error at "unknown escape, use \\n \\t \\r \\0 \\\\ \\\" or \\'"

let number s =
  let from = s.i in
  let digits () = while is_digit (peek s) || peek s = '_' do s.i <- s.i + 1 done in
  let at = here s in
  digits ();
  (* f(x).0.1 reads part 1 of part 0. In 0..<n the dot in front belongs to the sign. *)
  let is_part = from > 0 && s.text.[from - 1] = '.' && not (from > 1 && s.text.[from - 2] = '.') in
  let fraction =
    (not is_part) && peek s = '.' && s.i + 1 < String.length s.text && is_digit s.text.[s.i + 1]
    && (s.i <- s.i + 1; digits (); true)
  in
  let exponent =
    (peek s = 'e' || peek s = 'E')
    && (s.i <- s.i + 1;
        if peek s = '-' || peek s = '+' then s.i <- s.i + 1;
        if not (is_digit (peek s)) then error (here s) "expected the digits of an exponent";
        digits ();
        true)
  in
  let word = String.concat "" (String.split_on_char '_' (String.sub s.text from (s.i - from))) in
  if fraction || exponent then
    let x = float_of_string word in
    if Float.is_finite x then FLOAT x else error at "%s is too large for an F64" word
  else
    (* 0u: read without a sign, so that -9223372036854775808 can be written. The parser checks the rest. *)
    match Int64.of_string_opt ("0u" ^ word) with
    | Some n when n >= 0L || n = Int64.min_int -> INT n
    | _ -> error at "%s does not fit into an I64" word

(* Most who get here wanted a text of several lines. *)
let no_end at = error at "this text has no closing \" on its line; one of several lines is join([\"first\", \"second\"], \"\\n\")"

let rec text s =
  let at = here s in
  s.i <- s.i + 1;
  let buffer = Buffer.create 16 in
  let rec go () =
    match peek s with
    | '"' -> s.i <- s.i + 1
    | '\000' | '\n' -> no_end at
    | '\\' ->
        s.i <- s.i + 1;
        Buffer.add_string buffer (utf8 (escape s));
        go ()
    | _ ->
        Buffer.add_string buffer (utf8 (rune s));
        go ()
  in
  go ();
  Buffer.contents buffer

(* f"a {b} c": the code in braces is read by the same lexer, so it may hold texts and braces too. *)
and format s =
  let at = here s in
  s.i <- s.i + 2;
  let buffer = Buffer.create 16 in
  let letters rest = if Buffer.length buffer = 0 then rest else (
    let found = Buffer.contents buffer in
    Buffer.clear buffer;
    PLetters found :: rest)
  in
  let rec go parts =
    match peek s with
    | '"' ->
        s.i <- s.i + 1;
        List.rev (letters parts)
    | '\000' | '\n' -> no_end at
    | '\\' ->
        s.i <- s.i + 1;
        Buffer.add_string buffer (utf8 (escape s));
        go parts
    | '{' when looking_at s "{{" ->
        s.i <- s.i + 2;
        Buffer.add_char buffer '{';
        go parts
    | '}' when looking_at s "}}" ->
        s.i <- s.i + 2;
        Buffer.add_char buffer '}';
        go parts
    | '}' -> error (here s) "write }} for a brace in the text"
    | '{' ->
        let parts = letters parts in
        s.i <- s.i + 1;
        let code = tokens s ~inside:true in
        go (PCode code :: parts)
    | _ ->
        Buffer.add_string buffer (utf8 (rune s));
        go parts
  in
  go []

(* All tokens up to the end, or up to the } that closes a value in a text. *)
and tokens s ~inside =
  let found = ref [] in
  let first = ref (not inside) in
  let depth = ref 0 in
  let add ~from ~glued at token =
    (match s.note with Some note when not inside -> note ~from ~until:s.i | _ -> ());
    found := { token; at; first = !first; glued } :: !found;
    first := false
  in
  let rec go glued =
    let at = here s and add = add ~from:s.i ~glued in
    match peek s with
    | '\000' when s.i >= String.length s.text ->
        if inside then error at "a value in this text has no closing }";
        add at END
    | ' ' | '\r' ->
        while peek s = ' ' || peek s = '\r' do s.i <- s.i + 1 done;
        go false
    | '\t' -> error at "indent with spaces, not with a tab"
    | '\n' ->
        if inside then error at "a value in a text has to end on its line";
        new_line s;
        first := true;
        go false
    | '#' ->
        while s.i < String.length s.text && peek s <> '\n' do s.i <- s.i + 1 done;
        go false
    | '}' when inside && !depth = 0 ->
        add at END;
        s.i <- s.i + 1
    | '"' ->
        let value = text s in
        add at (TEXT value);
        go true
    | 'f' when looking_at s "f\"" ->
        let parts = format s in
        add at (FORMAT parts);
        go true
    | '\'' ->
        let no_character () = error at "a character stands between two ', as in 'a'; a text between \"" in
        s.i <- s.i + 1;
        if s.i >= String.length s.text || peek s = '\n' then no_character ();
        let value = if peek s = '\\' then (s.i <- s.i + 1; escape s) else rune s in
        if peek s <> '\'' then no_character ();
        s.i <- s.i + 1;
        add at (RUNE value);
        go true
    | c when is_digit c ->
        let value = number s in
        add at value;
        go true
    | c when is_lower c || is_upper c ->
        let from = s.i in
        while is_name (peek s) do s.i <- s.i + 1 done;
        let word = String.sub s.text from (s.i - from) in
        add at (if is_reserved word then WORD word else if is_upper c then UPPER word else LOWER word);
        go true
    | c -> (
        match List.find_opt (fun (written, _) -> looking_at s written) signs_from.(Char.code c) with
        | None when looking_at s "∑" -> error at "%s is not built yet" (utf8 (rune s))
        | None -> error at "unexpected %s" (if c = '&' then "&, write ∧ or and" else utf8 (rune s))
        | Some (written, sign) ->
            s.i <- s.i + String.length written;
            if sign = "{" then incr depth;
            if sign = "}" then decr depth;
            add at (SIGN sign);
            go true)
  in
  go false;
  backwards !found

let read ?note file text = tokens { file; text; i = 0; line = 1; start = 0; known = 0; col = 1; note } ~inside:false

(* For a digest that stays the same if only other lines have changed. The columns count, since the layout has a meaning. *)
let rec without_lines tokens =
  let one lexeme =
    let part = function PCode tokens -> PCode (without_lines tokens) | letters -> letters in
    let token = match lexeme.token with FORMAT parts -> FORMAT (List.map part parts) | token -> token in
    { lexeme with token; at = { file = ""; line = 0; col = lexeme.at.col } }
  in
  Array.map one tokens

let describe = function
  | INT n -> Printf.sprintf "%Lu" n
  | FLOAT x -> float_text x
  | TEXT t -> quoted t
  | RUNE r -> quoted ~mark:'\'' (utf8 r)
  | FORMAT _ -> "a text"
  | LOWER w | UPPER w | WORD w | SIGN w -> w
  | END -> "the end"
