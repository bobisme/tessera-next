(* tessera fmt: one look for all programs, without options.

   - What fits on a line stands on one line. Otherwise the largest bracket opens: one parameter, argument, field or item on each line, a comma behind the
     last one, the closing bracket on a line of its own. A lambda in the last place stays open on its line, if behind the call stand only brackets,
     commas and ?.
   - What has no brackets goes below its ←, → or ↦ if it fits there. Pipelines, ∧, ∨ and the cases of a type get a line for each part, with the sign in front.
   - The body of a function begins below ← if it is a match or if the signature takes several lines.
   - As it was written: comments, texts (but {a and b} in f"…" becomes {a ∧ b}), the order of the definitions, and blank lines, of which several become one.

   The lines come only from the tokens and the comments, never from the lines that were there. So twice gives the same as once. The tokens are read by the rules of
   layout of parser.ml, with its functions. *)

open Syntax
open Lexer
open Parser

(* The longest line, in characters. *)
let width = 100

(* ---- tokens with their comments ---- *)

(* `col`: where it stood. `blank`: is there a blank line in front of it? *)
type comment = { words : string; col : int; blank : bool }

(* `apart`: a space in front of a sign that has none otherwise, since the sign begins a value. `sticks`: no space behind it. *)
type word = {
  lexeme : lexeme;
  text : string;
  mutable above : comment list; (* on lines of their own *)
  mutable behind : string option; (* on the same line *)
  blank : bool; (* a blank line right above it *)
  mutable apart : bool;
  mutable sticks : bool;
}

let letters text =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) text;
  !n

(* What stands between two tokens: the comment behind the first one, those above the second one, and whether a blank line comes last. *)
let between ~starts text from until =
  let lines = String.split_on_char '\n' (String.sub text from (until - from)) in
  let comment line = Option.map (fun i -> (i + 1, String.trim (String.sub line i (String.length line - i)))) (String.index_opt line '#') in
  let behind, lines =
    match lines with
    | first :: rest when not starts -> (Option.map snd (comment first), rest)
    | all -> (None, all)
  in
  let rec go above blank = function
    | [] -> (List.rev above, blank)
    | line :: rest -> (
        match comment line with
        | Some (col, words) -> go ({ words; col; blank } :: above) false rest
        (* The last one is the start of the line of the token. *)
        | None -> go above (blank || rest <> []) rest)
  in
  let above, blank = go [] false lines in
  (behind, above, blank)

(* The code in the braces of a text gets the signs that it would have outside. All else in there stays: a text is one word, on one line. *)
let with_signs_inside (lexeme : lexeme) text =
  (* From a column to a place in `text`. *)
  let place col =
    let rec go i left = if left = 0 then i else go (i + Uchar.utf_decode_length (String.get_utf_8_uchar text i)) (left - 1) in
    go 0 (col - lexeme.at.col)
  in
  (* Each with where it begins and ends, the first one first. *)
  let rec of_part all = function PLetters _ -> all | PCode code -> of_code all (Array.to_list code)
  and of_code all = function
    | { token = WORD "is"; _ } :: { token = WORD "not"; _ } :: rest -> of_code all rest
    | { token = WORD "not"; at; _ } :: { token = WORD "in"; at = last; _ } :: rest -> of_code ((place at.col, place (last.col + 2), "∉") :: all) rest
    | { token = WORD "not"; at; _ } :: (next :: _ as rest) -> of_code ((place at.col, place next.at.col, "¬") :: all) rest
    | { token = WORD (("and" | "or" | "in") as word); at; _ } :: rest ->
        let from = place at.col in
        of_code ((from, from + String.length word, match word with "and" -> "∧" | "or" -> "∨" | _ -> "∈") :: all) rest
    | { token = SIGN sign; at; _ } :: rest ->
        let from = place at.col in
        let stands (written, _) = from + String.length written <= String.length text && String.sub text from (String.length written) = written in
        of_code ((from, from + String.length (fst (List.find stands Lexer.signs)), sign) :: all) rest
    | { token = FORMAT parts; _ } :: rest -> of_code (List.fold_left of_part all parts) rest
    | _ :: rest -> of_code all rest
    | [] -> all
  in
  match lexeme.token with
  | FORMAT parts ->
      let out = Buffer.create (String.length text) in
      let one from (start, till, sign) = Buffer.add_string out (String.sub text from (start - from)); Buffer.add_string out sign; till in
      let last = List.fold_left one 0 (List.rev (List.fold_left of_part [] parts)) in
      Buffer.add_string out (String.sub text last (String.length text - last));
      Buffer.contents out
  | _ -> text

let words_of_file file text =
  let places = ref [] in
  let tokens = Lexer.read ~note:(fun ~from ~until -> places := (from, until) :: !places) file text in
  let places = Array.of_list (List.rev !places) in
  let word i lexeme =
    let from, until = places.(i) in
    let text' = match lexeme.token with SIGN sign -> sign | _ -> with_signs_inside lexeme (String.sub text from (until - from)) in
    let _, above, blank = between ~starts:(i = 0) text (if i = 0 then 0 else snd places.(i - 1)) from in
    let behind = if i + 1 < Array.length places then (let behind, _, _ = between ~starts:false text until (fst places.(i + 1)) in behind) else None in
    { lexeme; text = text'; above; behind; blank; apart = false; sticks = false }
  in
  (tokens, Array.mapi word tokens)

(* ---- the program as it is laid out ---- *)

(* `size`: its width if it stands on one line, or `too_wide` if it cannot. *)
type node = { shape : shape; size : int; first : word; last : word }

and shape =
  | Word of word
  | Group of { opening : word; items : node list; closing : word }
  | Row of node list
  | Chain of node * (word * node) list (* a → b → c, with the sign in front of each line *)
  | Variants of word option * node * (word * node) list (* the cases of a type; the first sign may be there or not *)
  | Choice of { if_ : word; test : node; then_ : word; yes : node; else_ : word; no : node }
  | Lambda of { params : node; arrow : word; body : node }
  | Cases of { match_ : word; value : node; arms : node }
  | Block of block
  | Binding of { left : node; arrow : word; right : node; is_function : bool } (* also a constant, a function, and an arm of a match *)
  | Promising of { left : node; clauses : node list; arrow : word; body : node } (* a function with something between its signature and ← *)
  | Guard of { guard : word; test : node; else_ : word; other : node }
  | Headed of node * node (* a line and the lines that belong to it *)

(* `ends`: comments behind the last line, as far in as the lines. *)
and block = { lines : line list; mutable ends : comment list }

(* `tail`: comments behind it that stand further in. *)
and line = { node : node; tail : comment list }

let too_wide = 1_000_000

let is_opening = function SIGN ("(" | "[" | "⟨") -> true | _ -> false
let is_closing = function SIGN (")" | "]" | "⟩") -> true | _ -> false

let space (a : word) (b : word) =
  if a.sticks then false
  else
    match (a.lexeme.token, b.lexeme.token) with
    | SIGN ("(" | "[" | "⟨" | "."), _ -> false
    | _ when b.apart -> true
    | _, SIGN ("," | ")" | "]" | "⟩" | ":" | "." | ".." | "?" | "²") -> false
    | SIGN ("..<" | "..="), _ | _, SIGN ("..<" | "..=") -> false
    (* f(x) is a call, f (x) is not. *)
    | (LOWER _ | UPPER _ | INT _ | FLOAT _ | TEXT _ | RUNE _ | FORMAT _ | SIGN (")" | "]" | "⟩" | "²" | "?") | WORD ("true" | "false")), next when is_opening next -> not b.lexeme.glued
    | _ -> true

let has_comment (a : word) (b : word) = a.behind <> None || b.above <> []
let gap a b = if has_comment a b then too_wide else if space a b then 1 else 0

let of_word word = { shape = Word word; size = letters word.text; first = word; last = word }

let size_of nodes =
  let rec go total = function
    | a :: (b :: _ as rest) -> go (total + a.size + gap a.last b.first) rest
    | [ last ] -> total + last.size
    | [] -> 0
  in
  min too_wide (go 0 nodes)

let made ?size shape nodes =
  let first = (List.hd nodes).first and last = (List.nth nodes (List.length nodes - 1)).last in
  { shape; size = (match size with Some size -> size | None -> size_of nodes); first; last }

let row nodes =
  match List.concat_map (fun node -> match node.shape with Row parts -> parts | _ -> [ node ]) nodes with
  | [ one ] -> one
  | parts -> made (Row parts) parts

let with_signs head rest = head :: List.concat_map (fun (sign, node) -> [ of_word sign; node ]) rest
let chain head rest = if rest = [] then head else made (Chain (head, rest)) (with_signs head rest)

(* The parts of a node that stand side by side, for one line. None for commas. *)
let parts_of shape =
  match shape with
  | Word _ | Group _ | Block _ -> []
  | Row parts -> parts
  | Chain (head, rest) -> with_signs head rest
  | Variants (sign, head, rest) -> Option.to_list (Option.map of_word sign) @ with_signs head rest
  | Choice { if_; test; then_; yes; else_; no } -> [ of_word if_; test; of_word then_; yes; of_word else_; no ]
  | Lambda { params; arrow; body } -> [ params; of_word arrow; body ]
  | Cases { match_; value; arms } -> [ of_word match_; value; arms ]
  | Binding { left; arrow; right; _ } -> [ left; of_word arrow; right ]
  | Promising { left; clauses; arrow; body } -> (left :: clauses) @ [ of_word arrow; body ]
  | Guard { guard; test; else_; other } -> [ of_word guard; test; of_word else_; other ]
  | Headed (head, below) -> [ head; below ]

let one_line shape = made shape (parts_of shape)
let over_lines shape = made ~size:too_wide shape (parts_of shape)

(* ---- reading ---- *)

type reader = { p : parser; words : word array }

(* The lines with which it ends, if they are no longer inside of a bracket. *)
let rec last_block node =
  match node.shape with
  | Block block -> Some block
  | Word _ | Group _ -> None
  | shape -> last_block (List.hd (List.rev (parts_of shape)))

let take r =
  let word = r.words.(r.p.i) in
  advance r.p;
  word

let take_one r = of_word (take r)

(* and, or, not and in as signs. Not the in of a for, nor the not of is not: these have none. *)
let as_sign (word : word) =
  let sign = match word.lexeme.token with WORD "and" -> "∧" | WORD "or" -> "∨" | WORD "not" -> "¬" | WORD "in" -> "∈" | _ -> word.text in
  if sign = word.text then word else { word with lexeme = { word.lexeme with token = SIGN sign }; text = sign }

(* not in, two words. What stands behind the first or the second one stands behind the sign. *)
let not_in r =
  let not_ = take r in
  let in_ = take r in
  let word = { not_ with lexeme = { not_.lexeme with token = SIGN "∉" }; text = "∉" } in
  let own words = { words; col = 1; blank = false } in
  let next = r.words.(r.p.i) in
  if not_.behind = None && in_.above = [] then word.behind <- in_.behind
  else next.above <- in_.above @ List.map own (Option.to_list in_.behind) @ next.above;
  word

let take_sign r sign = if is r.p sign then take r else fail r.p sign

(* The comments in front of the next token that belong to what has just ended, since they stand that far in. *)
let claim r is_ours =
  let next = r.words.(r.p.i) in
  let rec go ours = function
    | (one : comment) :: rest when is_ours one.col -> go (one :: ours) rest
    | rest -> (List.rev ours, rest)
  in
  let ours, rest = go [] next.above in
  next.above <- rest;
  ours

let lines_of r read =
  let column = (raw r.p).at.col in
  let one () =
    let node = read () in
    let tail = claim r (fun col -> col > column) in
    match last_block node with
    | Some block -> block.ends <- block.ends @ tail; { node; tail = [] }
    | None -> { node; tail }
  in
  let lines = Parser.lines_of r.p one in
  { lines; ends = claim r (fun col -> col >= column) }

let block_of ({ lines; _ } as block) =
  match lines with
  | [] -> failwith "a block without lines"
  | first :: _ -> { shape = Block block; size = too_wide; first = first.node.first; last = (List.nth lines (List.length lines - 1)).node.last }

type kind =
  | Value (* or a pattern *)
  | Type
  | Param (* x: I64, and the fields of a type *)

let is_clause = function LOWER ("where" | "uses" | "shrinks" | "requires" | "validates" | "ensures") -> true | _ -> false

let chain_of r signs read =
  let is_one () = match peek r.p with SIGN sign | WORD sign -> List.mem sign signs | _ -> false in
  let head = read () in
  let rec go rest = if is_one () then (let sign = as_sign (take r) in go ((sign, read ()) :: rest)) else List.rev rest in
  chain head (go [])

(* Do comments stand below its last line? *)
let rec ends_in_comment node =
  match last_block node with
  | Some { ends = _ :: _; _ } -> true
  | Some { lines; _ } -> let last = List.nth lines (List.length lines - 1) in last.tail <> [] || ends_in_comment last.node
  | None -> false

(* The commas are left out here and written again by `group`. Their comments go to what stands beside them. *)
let rec group r kind =
  let p = r.p in
  let saved = p.inside in
  p.inside <- true;
  let opening = ref r.words.(p.i) and closing = ref r.words.(p.i) in
  let read () =
    opening := take r;
    let rec go items =
      if is_closing (peek p) then List.rev items
      else
        let one = item r kind in
        if is p "," then (
          let comma = take r and next = r.words.(p.i) in
          let own words = { words; col = 1; blank = false } in
          let moved = comma.above @ (match (one.last.behind, comma.above, comma.behind) with None, [], words when not (ends_in_comment one) -> one.last.behind <- words; [] | _, _, words -> List.map own (Option.to_list words)) in
          next.above <- moved @ next.above)
        else if not (is_closing (peek p)) then fail p "a comma or the end of the brackets";
        go (one :: items)
    in
    let items = go [] in
    closing := take r;
    items
  in
  let items = within p 0 (-1) read in
  p.inside <- saved;
  let opening = !opening and closing = !closing in
  let rec size total (before : word) = function
    | [] -> total + gap before closing
    | (one : node) :: rest ->
        let gap = if has_comment before one.first then too_wide else if before == opening then 0 else 2 in
        size (total + gap + one.size) one.last rest
  in
  { shape = Group { opening; items; closing }; size = min too_wide (size 2 opening items); first = opening; last = closing }

and item r kind =
  let p = r.p in
  let first = if kind = Type then type_ r else value r in
  let first =
    if not (is p ":") then first
    else
      let colon = take_one r in
      row [ first; colon; (if kind = Value then value r else type_ r) ]
  in
  if is p "|" then chain_of r [ "|" ] (let first = ref (Some first) in fun () -> match !first with Some one -> first := None; one | None -> type_ r)
  else if is p "←" then
    let arrow = take r in
    one_line (Binding { left = first; arrow; right = value r; is_function = false })
  else first

(* ---- types ---- *)

and type_ r = chain_of r [ "→" ] (fun () -> type_row r)

and type_row r =
  let p = r.p in
  let parts = ref [] in
  let add node = parts := node :: !parts in
  let rec atom () =
    (match peek p with
    | SIGN "(" -> add (group r Type)
    | LOWER _ | UPPER _ ->
        add (take_one r);
        while is p "." do add (take_one r); add (take_one r) done
    | _ -> fail p "a type");
    more ()
  and more () =
    match peek p with
    | SIGN "[" when not (raw p).first -> add (group r Value); more ()
    | _ when (raw p).first -> ()
    | token when is_clause token -> ()
    | LOWER _ | UPPER _ | SIGN "(" -> atom ()
    | _ -> ()
  in
  atom ();
  row (List.rev !parts)

(* ---- values and patterns ---- *)

and value r =
  let is_first = ref true in
  (* Behind → stands only a function with its arguments: in x ↦ xs → f > 3 the comparison is about the whole lambda. *)
  let part () = if !is_first then (is_first := false; either r) else operands ~alone:true ~ranges:false r in
  chain_of r [ "→" ] part

and either r = chain_of r [ "∨"; "or" ] (fun () -> chain_of r [ "∧"; "and" ] (fun () -> operands r))

(* Everything that binds closer. `alone`: only one value or pattern, without an operator behind it. *)
and operands ?(alone = false) ?(ranges = true) r =
  let p = r.p in
  let parts = ref [] in
  let add node = parts := node :: !parts in
  let starting () =
    let word = take r in
    word.apart <- true;
    as_sign word
  in
  let glued word = word.sticks <- true; add (of_word word) in
  let rec operand () =
    match peek p with
    (* - 2 is the negative of 2, -2 a number: the same value, but not the same tree. *)
    | SIGN "-" when (match next p with { token = INT _; glued = false; _ } -> true | _ -> false) -> add (of_word (starting ())); operand ()
    | SIGN ("-" | "¬") | WORD "not" -> glued (starting ()); operand ()
    | SIGN ".." -> (
        glued (starting ());
        match peek p with SIGN ("," | ")" | "]" | "⟩") -> () | _ -> operand ())
    | WORD "if" -> add (choice r); behind ()
    | WORD "match" -> add (cases r); behind ()
    | SIGN "(" when at_member p -> add (group r Type); behind ()
    | SIGN "(" when p.tokens.(behind_brackets p).token = SIGN "↦" -> add (lambda r (group r Param)); behind ()
    | SIGN ("(" | "[" | "⟨") -> add (group r Value); behind ()
    | LOWER _ when (next p).token = SIGN "↦" -> add (lambda r (take_one r)); behind ()
    | SIGN "." -> add (of_word (starting ())); add (take_one r); behind ()
    | SIGN "?" -> add (of_word (starting ())); behind ()
    | SIGN _ | END | WORD ("then" | "else" | "in" | "is" | "and" | "or") -> fail p "a value"
    (* Behind → also on a line of its own, below a comment. *)
    | WORD "assert" when alone && (next p).token = SIGN "(" -> glued (take r); add (group r Value); behind ()
    | _ -> add (take_one r); behind ()
  and behind () =
    match peek p with
    | SIGN ("(" | "[" | "⟨") when (raw p).glued -> add (group r Value); behind ()
    | SIGN "." ->
        let before = p.tokens.(p.i - 1).token in
        let dot = take r in
        let is_part = p.i > 2 && p.tokens.(p.i - 3).token = SIGN "." && not (has_comment r.words.(p.i - 3) r.words.(p.i - 2)) in
        (* 1 .0, since 1.0 would be a decimal; in p.1.0 it is not, unless a comment ends the line behind p. And A .b is a field of a value, A.b belongs to a type. *)
        (match (before, peek p) with
        | INT _, INT _ when not is_part -> dot.apart <- true
        | UPPER _, _ -> dot.apart <- not dot.lexeme.glued
        | _ -> ());
        add (of_word dot);
        add (take_one r);
        behind ()
    | SIGN ("?" | "²") -> add (take_one r); behind ()
    | SIGN ("..<" | "..=") when ranges -> add (take_one r); operand ()
    (* I64[1..] *)
    | SIGN ".." -> add (take_one r); if not (is_closing (peek p) || is p ",") then operand ()
    | _ when alone -> ()
    | SIGN ("=" | "≠" | "<" | "≤" | ">" | "≥" | "∈" | "∉" | "±" | "+" | "-" | "×" | "÷" | "//" | "@" | "|") | WORD "in" -> add (of_word (as_sign (take r))); operand ()
    | WORD "is" ->
        add (take_one r);
        if is_word p "not" then add (take_one r);
        operand ()
    | WORD "not" -> add (of_word (not_in r)); operand ()
    | _ -> ()
  in
  operand ();
  row (List.rev !parts)

and pattern r = chain_of r [ "|" ] (fun () -> operands ~alone:true r)

and lambda r params =
  let arrow = take_sign r "↦" in
  one_line (Lambda { params; arrow; body = block r })

(* It may stand in the column of the line. *)
and otherwise r =
  let next = raw r.p in
  if next.token = WORD "else" && ((not (hidden r.p next)) || next.at.col = r.p.indent) then take r else fail r.p "else"

and choice r =
  let if_ = take r in
  let test = value r in
  let then_ = if is_word r.p "then" then take r else fail r.p "then" in
  let yes = block r in
  let else_ = otherwise r in
  one_line (Choice { if_; test; then_; yes; else_; no = block r })

and cases r =
  let match_ = take r in
  let value = within r.p max_int r.p.i (fun () -> value r) in
  let arm () =
    let pattern = pattern r in
    let left = if is_word r.p "if" then (let word = take_one r in row [ pattern; word; either r ]) else pattern in
    let arrow = take_sign r "→" in
    one_line (Binding { left; arrow; right = block r; is_function = false })
  in
  over_lines (Cases { match_; value; arms = block_of (lines_of r arm) })

(* ---- lines ---- *)

(* Behind the lines of a block an operator may follow, about all of it: that would belong to the last value if there were no lines. Not to that of a
   pipeline, which ends in front of any other sign. *)
and ends_here r node =
  let is_pipeline = match node.shape with Chain (_, (sign, _) :: _) -> sign.text = "→" | _ -> false in
  match peek r.p with SIGN ("," | ")" | "]" | "⟩" | "⇒" | "←") -> true | SIGN ("→" | "(" | "[" | "." | "?" | "²") -> false | SIGN _ | WORD ("in" | "is" | "and" | "or" | "not") -> is_pipeline | _ -> true

and block r =
  if not (starts_below r.p) then value r
  else
    let is_value = ref true in
    let line () =
      let node, plain = line r in
      is_value := plain;
      node
    in
    match lines_of r line with
    (* It may as well stand behind the arrow. *)
    | { lines = [ { node; tail = [] } ]; ends = [] } when !is_value && ends_here r node -> node
    | found -> block_of found

(* And whether it is only a value. *)
and line r =
  let p = r.p in
  if is_guard p then
    let guard = take r in
    let test = value r in
    let else_ = otherwise r in
    (one_line (Guard { guard; test; else_; other = block r }), false)
  else if is_word p "for" then
    let word = take_one r in
    let one = operands ~alone:true r in
    let in_ = take_one r in
    let list = within p max_int p.i (fun () -> value r) in
    (over_lines (Headed (row [ word; one; in_; list ], block_of (lines_of r (fun () -> fst (line r))))), false)
  else if is_word p "assert" then
    let word = take_one r in
    (row [ word; value r ], false)
  else if is_binding p then (binding r, false)
  else (value r, true)

(* What stands in front of the ←: a name, a pattern or a signature. And whether it is a function. *)
and left ?(clauses = false) r =
  let p = r.p in
  let rec go parts is_function =
    (* The bracket of a function may stand in the first column. *)
    match if List.length parts = 1 && (raw p).token = SIGN "(" then SIGN "(" else peek p with
    | SIGN "←" | END -> (row (List.rev parts), is_function)
    | token when clauses && parts <> [] && is_clause token -> (row (List.rev parts), is_function)
    | SIGN "-" when parts = [] ->
        let sign = take r in
        sign.sticks <- true;
        go [ of_word sign ] is_function
    | SIGN (("→" | ":") as sign) ->
        let sign_ = take_one r in
        go (type_ r :: sign_ :: parts) (is_function || sign = "→")
    | SIGN ("(" | "[" | "⟨") -> go (group r Param :: parts) is_function
    | _ -> go (take_one r :: parts) is_function
  in
  go [] false

and binding r =
  let left, is_function = left r in
  let arrow = take_sign r "←" in
  one_line (Binding { left; arrow; right = block r; is_function })

(* ---- definitions ---- *)

(* One after another, with commas. *)
let commas r read =
  let rec go found =
    let found = read () :: found in
    if is r.p "," then go (take_one r :: found) else row (List.rev found)
  in
  go []

let clause r =
  let p = r.p in
  let word = r.words.(p.i) in
  let effect_ () =
    let first = take_one r in
    if is p "." then (let dot = take_one r in row [ first; dot; take_one r ]) else first
  in
  match word.lexeme.token with
  | LOWER "where" ->
      let word = take_one r in
      let group () =
        if peek p = LOWER "toJson" then (
          let name = take r in
          name.sticks <- true;
          let given = group r Type in
          let arrow = take_one r in
          row [ of_word name; given; arrow; type_ r ])
        else
        let group = type_ r in
        (* Its type may stand on the next line. *)
        match (group.shape, group.last.lexeme.token, peek p) with Word _, UPPER _, (LOWER _ | UPPER _ | SIGN "(") -> row [ group; type_ r ] | _ -> group
      in
      row [ word; commas r group ]
  | LOWER "uses" ->
      let word = take_one r in
      if starts_below p then over_lines (Headed (word, block_of (lines_of r (fun () -> commas r effect_)))) else row [ word; commas r effect_ ]
  | LOWER "validates" ->
      let guard = take r in
      let test = value r in
      let else_ = otherwise r in
      one_line (Guard { guard; test; else_; other = value r })
  | LOWER "ensures" ->
      let column = if word.lexeme.first then word.lexeme.at.col else p.indent in
      let word = take_one r in
      if (raw p).first && (raw p).at.col > column && is_case p then
        let one () =
          let left = pattern r in
          let arrow = take_sign r "→" in
          one_line (Binding { left; arrow; right = value r; is_function = false })
        in
        over_lines (Headed (word, block_of (lines_of r one)))
      else row [ word; value r ]
  | _ -> let word = take_one r in row [ word; value r ]

let rank clause =
  match clause.first.lexeme.token with
  | LOWER "where" -> 0
  | LOWER "uses" -> 1
  | LOWER "shrinks" -> 2
  | LOWER "requires" -> 3
  | LOWER "validates" -> 4
  | _ -> 5

let clauses r =
  let rec go found = if is_clause (peek r.p) then go (clause r :: found) else List.rev found in
  go []

(* With what stands in front of it already read. `below`: below a type, where Cents(a) + Cents(b) ← … is a function too. *)
let function_or_constant ?(below = false) r front =
  let left, is_function = left ~clauses:true r in
  let left = row (front @ [ left ]) in
  let clauses = List.stable_sort (fun a b -> compare (rank a) (rank b)) (clauses r) in
  let arrow = take_sign r "←" in
  let body = block r in
  if clauses = [] then one_line (Binding { left; arrow; right = body; is_function = is_function || below }) else over_lines (Promising { left; clauses; arrow; body })

let type_definition r front =
  let p = r.p in
  let rec head parts = if is p "←" then row (List.rev parts) else head ((if is p "[" then group r Value else take_one r) :: parts) in
  let left = head (List.rev front) in
  let arrow = take r in
  let variant () =
    let one = type_ r in
    (* If it begins a line, the word as is not read with the type. *)
    let one = if peek p = LOWER "as" then row [ one; take_one r ] else one in
    match peek p with TEXT _ -> row [ one; take_one r ] | _ -> one
  in
  let is_sign () = is p "|" || is p "<" in
  let right =
    if is p "⟨" then group r Param
    else
      let sign = if is p "|" then Some (take r) else None in
      let head = variant () in
      let rec go rest = if is_sign () then (let sign = take r in go ((sign, variant ()) :: rest)) else List.rev rest in
      match (sign, go []) with
      | None, [] -> head
      | Some sign, (_ :: _ as rest) ->
          (* It says nothing if there are several. *)
          head.first.above <- sign.above @ Option.to_list (Option.map (fun words -> { words; col = 1; blank = false }) sign.behind) @ head.first.above;
          one_line (Variants (None, head, rest))
      | sign, rest -> one_line (Variants (sign, head, rest))
  in
  one_line (Binding { left; arrow; right; is_function = false })

let statement r = fst (line r)

let test_row r =
  let p = r.p in
  let label = match (peek p, (next p).token) with TEXT _, SIGN ":" -> let text = take_one r in [ take_one r; text ] | _ -> [] in
  let rec go parts =
    match peek p with
    | SIGN ("," | "⇒") -> go (take_one r :: parts)
    | END -> row (List.rev parts)
    | _ -> go (value r :: parts)
  in
  go label

let below_line r read =
  if not (starts_below r.p) then fail r.p "lines further in";
  block_of (lines_of r read)

let test r front =
  let is_text = match peek r.p with TEXT _ -> true | _ -> false in
  let name = take_one r in
  (* Cents.plus *)
  let is_type = match name.first.lexeme.token with UPPER _ -> true | _ -> false in
  let own = if is_type && is r.p "." then (let dot = take_one r in [ dot; take_one r ]) else [] in
  let head = row (front @ (name :: own)) in
  over_lines (Headed (head, below_line r (fun () -> if is_text then statement r else test_row r)))

let property r front =
  let name = take_one r in
  let read () =
    let word = take_one r in
    let draw () =
      let name = take_one r in
      let colon = take_one r in
      row [ name; colon; type_ r ]
    in
    let head = row [ word; commas r draw ] in
    over_lines (Headed (head, below_line r (fun () -> statement r)))
  in
  over_lines (Headed (row (front @ [ name ]), below_line r read))

let offer r front =
  let rec go parts = match peek r.p with END -> row (List.rev parts) | SIGN "(" -> go (group r Value :: parts) | _ -> go (take_one r :: parts) in
  go (List.rev front)

let rec definition ?(front = []) r =
  let p = r.p in
  let more () = front @ [ take_one r ] in
  match (peek p, (next p).token) with
  | LOWER "pub", _ -> let front = more () in definition ~front r
  (* What lib.tes offers: pub self.report.total and pub Amount. *)
  | LOWER "self", SIGN "." when front <> [] -> offer r front
  | UPPER _, after when front <> [] && not (List.mem after [ SIGN "."; SIGN "(" ]) -> offer r front
  | LOWER "type", (UPPER _ | LOWER _) -> whole_type r (more ())
  (* Here type may even begin a line. *)
  | LOWER "opaque", LOWER "type" -> let front = more () in whole_type r (front @ [ take_one r ])
  | LOWER "test", (LOWER _ | UPPER _ | TEXT _) -> test r (more ())
  | LOWER "property", TEXT _ -> property r (more ())
  | _ -> function_or_constant r front

and whole_type r front =
  let node = type_definition r front in
  if starts_below r.p then over_lines (Headed (node, block_of (lines_of r (fun () -> below_type r)))) else node

and below_type r =
  if is_rule r.p then row (clauses r)
  else if peek r.p = LOWER "pub" then let pub = take_one r in function_or_constant ~below:true r [ pub ]
  else function_or_constant ~below:true r []

(* ---- writing ---- *)

type out = {
  most : int; (* the width *)
  all : Buffer.t;
  line : Buffer.t;
  mutable col : int; (* so many characters stand in the line, with its indentation *)
  mutable indent : int; (* of this line *)
  mutable further : int; (* where the line goes on if a comment ends it in the middle *)
  mutable before : word option; (* on this line *)
  mutable pending : string option; (* the comment that ends this line *)
  mutable lines : int;
  mutable followed : bool; (* on the last line of what is written now, something other than closing brackets and commas comes behind it *)
}

let followed e by work =
  let before = e.followed in
  e.followed <- by;
  work ();
  e.followed <- before

let is_empty e = Buffer.length e.line = 0

let start e indent =
  if not (is_empty e) then (
    Buffer.add_buffer e.all e.line;
    Option.iter (fun words -> Buffer.add_string e.all ("  " ^ words)) e.pending;
    Buffer.add_char e.all '\n';
    e.lines <- e.lines + 1;
    Buffer.clear e.line);
  e.pending <- None;
  e.before <- None;
  e.indent <- indent;
  e.further <- indent + 2;
  e.col <- indent

let put e text =
  if is_empty e then Buffer.add_string e.line (String.make e.indent ' ');
  Buffer.add_string e.line text;
  e.col <- e.col + letters text

let blank e = if Buffer.length e.all > 0 then Buffer.add_char e.all '\n'

(* Afterwards the line is empty. `after`: may a blank line stand in front of the first one? *)
let comments ?(after = true) e indent all =
  let one i (comment : comment) =
    start e indent;
    if comment.blank && (after || i > 0) then blank e;
    put e comment.words
  in
  List.iteri one all;
  start e indent

(* A new line that begins with this word. *)
let begin_line ?(after = false) e indent (word : word) =
  let above = word.above in
  word.above <- [];
  if above = [] then start e indent else comments ~after e indent above;
  if word.blank && (after || above <> []) then blank e

let say e (word : word) =
  if word.above <> [] || e.pending <> None then (
    let further = e.further in
    begin_line e (if is_empty e then e.indent else further) word;
    e.further <- further);
  (match e.before with Some before when space before word -> put e " " | _ -> ());
  put e word.text;
  e.before <- Some word;
  e.pending <- word.behind

let comma e = put e ","

(* On this line. *)
let rec flat e node =
  match node.shape with
  | Word word -> say e word
  | Group { opening; items; closing } ->
      say e opening;
      listed e items;
      say e closing
  | _ -> List.iter (flat e) (parts_of node.shape)

and listed e items =
  let one i item =
    if i > 0 then (comma e; put e " "; e.before <- None);
    flat e item
  in
  List.iteri one items

let gap_here e node = match e.before with Some before -> gap before node.first | None -> 0
let fits e tail node = e.col + gap_here e node + node.size + tail <= e.most

(* Nothing keeps it from standing right behind this word. *)
let can_follow (word : word) node = not (has_comment word node.first)

(* map(xs, x ↦: the items in front of the last one, if that is a lambda and they fit in one line. *)
let open_lambda opening items closing =
  match List.rev items with
  | { shape = Lambda { params; arrow; body }; _ } :: others when closing.above = [] ->
      let others = List.rev others in
      let rec size total (before : word) = function
        | [] -> total + (if has_comment before params.first then too_wide else if before == opening then 0 else 2) + size_of [ params; of_word arrow ]
        | (one : node) :: rest -> size (total + (if has_comment before one.first then too_wide else if before == opening then 0 else 2) + one.size) one.last rest
      in
      Some (others, params, arrow, body, min too_wide (size 1 opening others))
  | _ -> None

(* f(⟨…⟩) and Ok(f(…)) open only the inner bracket. *)
let is_hugging opening items closing =
  match items with
  | [ item ] when can_follow opening item && not (has_comment item.last closing) -> (
      match item.shape with
      | Group { items = _ :: _; _ } -> true
      | Row parts -> (
          match List.rev parts with
          | { shape = Group { items = _ :: _; _ }; _ } :: front -> List.for_all (fun one -> match one.shape with Word _ | Group { items = []; _ } -> true | _ -> false) front
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A ? behind a call counts as nothing: map(xs, x ↦ …)? stays open as without it. *)
let is_try node = match node.shape with Word { lexeme = { token = SIGN "?"; _ }; _ } -> true | _ -> false

(* What stands on the first line at least if it takes several. *)
let rec lead ?(followed = false) node =
  match node.shape with
  | Word _ -> node.size
  | Group { items = []; _ } -> node.size
  | Group { opening; items; closing } -> (
      match open_lambda opening items closing with
      | Some (_, _, _, _, size) when size < too_wide && not followed -> size
      | _ -> if is_hugging opening items closing then 1 + lead ~followed (List.hd items) else 1)
  | Row parts ->
      let rec go total = function
        | ({ shape = Word _ | Group { items = []; _ }; _ } as a) :: (b :: _ as rest) -> go (total + a.size + gap a.last b.first) rest
        | one :: rest -> total + lead ~followed:(followed || not (List.for_all is_try rest)) one
        | [] -> total
      in
      go 0 parts
  | Chain (head, _) -> if head.size < too_wide then head.size else lead head
  | Variants _ -> too_wide
  | Choice { test; _ } -> 8 + min test.size (lead ~followed:true test)
  | Lambda { params; _ } -> params.size + 2
  | Cases { value; _ } -> 6 + value.size
  | Binding { left; _ } -> lead ~followed:true left
  | Promising { left; _ } -> lead left
  | Guard { test; _ } -> 6 + lead test
  | Headed (head, _) -> lead head
  | Block _ -> too_wide

(* What follows then has to begin a line, less far in than that block. *)
let ends_in_block node = last_block node <> None

let rec ends_in_lambda node =
  match node.shape with
  | Lambda _ -> true
  | Word _ | Group _ | Block _ | Cases _ -> false
  | shape -> ends_in_lambda (List.hd (List.rev (parts_of shape)))

(* The same for a value that may go onto such a line. *)
let rec reaches_far node =
  match node.shape with
  | Lambda _ | Choice _ | Cases _ | Block _ -> true
  | Word _ | Group _ -> false
  | shape -> reaches_far (List.hd (List.rev (parts_of shape)))

let rec loose node =
  match node.shape with
  | Word _ | Group _ | Block _ | Cases _ -> [ node ]
  | _ -> List.concat_map loose (parts_of node.shape)

(* `indent`: of the line in which it begins. `tail`: so much has to follow on its last line. `tight`: here a line can only end in brackets. *)
let rec lay ?(tight = false) e indent tail node = if fits e tail node then flat e node else broken ~tight e indent tail node

and broken ?(tight = false) e indent tail node =
  match node.shape with
  | Word word -> say e word
  | Group { opening; items; closing } -> opened e indent tail opening items closing
  | Row parts -> side_by_side ~tight e indent tail parts
  | (Chain _ | Choice _ | Lambda _) when tight -> side_by_side ~tight e indent tail (loose node)
  | Chain (head, rest) ->
      followed e false (fun () -> lay e (if ends_in_block head then indent + 2 else indent) 0 head);
      signs e (indent + 2) tail rest
  | Variants (sign, head, rest) ->
      (match (sign, rest) with
      | Some sign, _ -> begin_line e (indent + 2) sign; say e sign
      | None, (first, _) :: _ when first.text = "|" -> begin_line e (indent + 2) head.first; put e "| "
      | None, _ -> begin_line e (indent + 2) head.first);
      lay e (indent + 2) 0 head;
      signs e (indent + 2) tail rest
  | Choice _ -> choose e ~at:(if e.col = indent && is_empty e then indent else indent + 2) tail node
  | Lambda { params; arrow; body } ->
      followed e true (fun () -> lay ~tight e indent 2 params);
      say e arrow;
      lambda_body e indent tail arrow body
  | Cases { match_; value; arms } ->
      say e match_;
      followed e true (fun () -> lay ~tight:true e indent 0 value); (* else its body would stand in the column of the arms *)
      below e (indent + 2) 0 arms
  | Block block -> write_block e indent block
  | Binding { left; arrow; right; is_function } ->
      let lines = e.lines in
      followed e true (fun () -> (if is_function then signature else lay ~tight:true) e indent 2 left);
      say e arrow;
      if is_function && (e.lines > lines || match right.shape with Cases _ -> true | Chain _ -> not (fits e tail right) | _ -> false) then below e (indent + 2) tail right else behind_arrow e indent tail arrow right
  | Promising { left; clauses; arrow; body } ->
      signature e indent 0 left;
      List.iter (fun (one : node) -> begin_line e (indent + 2) one.first; lay e (indent + 2) 0 one) clauses;
      begin_line e (indent + 2) arrow;
      say e arrow;
      if can_follow arrow body && fits e tail body then flat e body else below e (indent + 2) tail body
  | Guard { guard; test; else_; other } ->
      say e guard;
      let lines = e.lines in
      followed e false (fun () -> lay e (if ends_in_block test then indent + 2 else indent) 5 test);
      let is_long = has_comment else_ other.first || indent + 7 + other.size + tail > e.most in
      if is_long && e.lines = lines && e.col + 5 <= e.most && not (has_comment test.last else_) then (
        say e else_;
        below e (indent + 2) tail other)
      else (
        begin_line e (indent + 2) else_;
        say e else_;
        if can_follow else_ other && fits e tail other then flat e other else below e (indent + 4) tail other)
  | Headed (head, lines) ->
      followed e true (fun () -> lay ~tight:true e indent 0 head);
      below e (indent + 2) 0 lines

and signs e indent tail rest =
  let n = List.length rest in
  let one i (sign, node) =
    begin_line e indent sign;
    say e sign;
    let is_last = i = n - 1 in
    followed e (is_last && e.followed) (fun () -> lay e indent (if is_last then tail else 0) node)
  in
  List.iteri one rest

(* On the next line, that far in. *)
and below e indent tail node =
  match node.shape with
  | Block block -> write_block e indent block
  | _ ->
      begin_line e indent node.first;
      lay e indent tail node

and write_block e indent { lines; ends } =
  let one i { node; tail } =
    begin_line ~after:(i > 0) e indent node.first;
    followed e false (fun () -> lay e indent 0 node);
    (* Further in it would belong to the body of the lambda the next time. *)
    if tail <> [] then comments e (if ends_in_lambda node then indent else indent + 2) tail
  in
  List.iteri one lines;
  if ends <> [] then comments e indent ends

(* The value of a binding or an arm. *)
and behind_arrow e indent tail arrow node =
  let can_follow = can_follow arrow node in
  let below () = below e (indent + 2) tail node in
  match node.shape with
  | Block _ -> below ()
  | Variants _ when not (fits e tail node) -> broken e indent tail node
  | _ when can_follow && fits e tail node -> flat e node
  | Cases _ -> if can_follow && e.col + 1 + lead ~followed:e.followed node <= e.most then broken e indent tail node else below ()
  | Choice _ -> below ()
  | _ when indent + 2 + node.size + tail <= e.most -> below ()
  | _ when can_follow && e.col + 1 + lead ~followed:e.followed node <= e.most -> broken e indent tail node
  | _ -> below ()

and lambda_body e indent tail arrow body =
  match body.shape with
  | Cases _ when can_follow arrow body && e.col + 1 + lead ~followed:e.followed body <= e.most -> broken e indent tail body
  | _ -> below e (indent + 2) tail body

(* if … then …, and else below it. *)
and choose e ~at tail node =
  match node.shape with
  | Choice { if_; test; then_; yes; else_; no } ->
      let part word node tail ~after_break =
        match node.shape with
        | _ when (not after_break) && can_follow word node && fits e tail node -> flat e node
        | Cases _ when can_follow word node && e.col + 1 + lead ~followed:e.followed node <= e.most -> broken e at tail node
        | _ -> below e (at + 2) tail node
      in
      say e if_;
      let lines = e.lines in
      (* A function is no condition, but it can be read as one: if (a, b) ↦ … then. Its body on a line of its own would take the then with it. *)
      followed e (not (ends_in_block test)) (fun () -> lay ~tight:(ends_in_lambda test) e (if ends_in_block test then at + 2 else at) 5 test);
      if ends_in_block test then begin_line e (at + 2) then_;
      say e then_;
      followed e false (fun () -> part then_ yes 0 ~after_break:(e.lines > lines));
      begin_line e at else_;
      say e else_;
      (match no.shape with
      | Choice _ when can_follow else_ no && not (fits e tail no) -> choose e ~at tail no
      | _ -> part else_ no tail ~after_break:false)
  | _ -> lay e at tail node

(* A bracket over several lines. *)
and opened e indent tail opening items closing =
  let close () =
    if is_empty e then start e indent else if e.pending <> None then start e indent;
    say e closing
  in
  say e opening;
  match open_lambda opening items closing with
  | _ when items = [] && can_follow opening (of_word closing) -> say e closing
  | Some (others, params, arrow, body, size) when (not e.followed) && e.col - 1 + size <= e.most ->
      listed e others;
      if others <> [] then (comma e; put e " "; e.before <- None);
      flat e params;
      say e arrow;
      lambda_body e indent (tail + 1) arrow body;
      close ()
  | _ when is_hugging opening items closing && e.col + lead ~followed:e.followed (List.hd items) <= e.most ->
      broken e indent (tail + 1) (List.hd items);
      close ()
  | _ ->
      let n = List.length items in
      let one i (item : node) =
        begin_line ~after:(i > 0) e (indent + 2) item.first;
        followed e false (fun () -> lay e (indent + 2) 1 item);
        if n > 1 then (
          (* Only a comment can be the reason. *)
          if is_empty e then start e (indent + 2);
          comma e)
      in
      List.iteri one items;
      if closing.above <> [] then (
        comments ~after:(items <> []) e (indent + 2) closing.above;
        closing.above <- []);
      start e indent;
      say e closing

(* The parameters come first: one on each line. *)
and signature e indent tail node =
  if fits e tail node then flat e node
  else
    match node.shape with
    | Row parts -> side_by_side ~tight:true ~params:true e indent tail parts
    | _ -> lay ~tight:true e indent tail node

(* Which parts open? The largest one if that is enough, or else the last one, and then more and more of those in front of it. *)
and side_by_side ~tight ?(params = false) e indent tail parts =
  let parts = Array.of_list (if tight then List.concat_map loose parts else parts) in
  let n = Array.length parts in
  let gaps = Array.mapi (fun i part -> if i = 0 then gap_here e part else gap parts.(i - 1).last part.first) parts in
  let is_group i = match parts.(i).shape with Group { items = _ :: _; _ } -> true | Group { items = []; _ } -> parts.(i).size >= too_wide | _ -> false in
  let can_open i = is_group i || match parts.(i).shape with Word _ | Group _ -> false | _ -> true in
  let has_to_open = Array.map (fun part -> part.size >= too_wide) parts in
  if params then (match List.find_opt is_group (List.init n Fun.id) with Some i -> has_to_open.(i) <- true | None -> ());
  let goes_below i = i < n - 1 && reaches_far parts.(i) in
  let rec is_followed i = if i = n - 1 then e.followed else if is_try parts.(i + 1) then is_followed (i + 1) else not (goes_below i) in
  let leads = Array.mapi (fun i part -> lazy (lead ~followed:(is_followed i) part)) parts in
  let is_enough opens =
    let rec go i col =
      if i = n then col + tail <= e.most
      else
        let col = col + if gaps.(i) >= too_wide then 0 else gaps.(i) in
        if opens i then col + Lazy.force leads.(i) <= e.most && go (i + 1) (indent + if is_group i then 1 else 4)
        else col + parts.(i).size <= e.most && go (i + 1) (col + parts.(i).size)
    in
    go 0 e.col
  in
  (* A way says of each part whether it opens. There can be as many ways as parts, so none of them is a list. *)
  let with_ more i = has_to_open.(i) || more i in
  let candidates = List.filter (fun i -> can_open i && not has_to_open.(i)) (List.init n (fun i -> n - 1 - i)) in
  let largest = List.fold_left (fun best i -> match best with Some j when parts.(j).size >= parts.(i).size -> best | _ -> Some i) None candidates in
  let only_largest i = largest = Some i in
  let more_and_more = List.map (fun from i -> i >= from && can_open i) candidates in
  let ways = (if Array.mem true has_to_open then [ Fun.const false ] else []) @ (only_largest :: more_and_more) in
  let opens = Array.init n (with_ (Option.value ~default:only_largest (List.find_opt (fun way -> is_enough (with_ way)) ways))) in
  (* What follows a part on its line, up to the next one that opens. *)
  let rec behind i = if i >= n then tail else gaps.(i) + if opens.(i) then Lazy.force leads.(i) else parts.(i).size + behind (i + 1) in
  let one i part =
    let goes_below i = opens.(i) && goes_below i in
    if i > 0 && goes_below (i - 1) then begin_line e (indent + 2) part.first;
    if goes_below i then followed e false (fun () -> broken ~tight e (indent + 2) 0 part)
    else if opens.(i) then followed e (is_followed i) (fun () -> broken ~tight e indent (min e.most (behind (i + 1))) part)
    else flat e part
  in
  Array.iteri one parts

(* ---- files ---- *)

exception Cannot of string

(* The words of a comment and where they stand among the others do not change; clauses may change their order. *)
let all_comments words =
  let of_word (word : word) = List.map (fun (one : comment) -> one.words) word.above @ Option.to_list word.behind in
  List.sort compare (List.concat_map of_word (Array.to_list words))

let laid_out ~most ~library file text =
  let tokens, words = words_of_file file text in
  let modules = if library then modules else [] in
  let p = { tokens; i = 0; indent = 0; from = -1; inside = false; results = None; guards = 0; arrow = 0; library; placed = false; modules; named = ref []; is_named = Hashtbl.create 1; types = Hashtbl.create 16 } in
  let r = { p; words } in
  let e = { most; all = Buffer.create (String.length text); line = Buffer.create 200; col = 0; indent = 0; further = 2; before = None; pending = None; lines = 0; followed = false } in
  let block = lines_of r (fun () -> definition r) in
  if (raw p).token <> END then fail p "a definition";
  write_block e 0 block;
  let last = words.(p.i) in
  if last.above <> [] then comments e 0 last.above;
  start e 0;
  Buffer.contents e.all

(* The same program in the one look. A program with a mistake in its syntax is refused as everywhere, with Syntax.Mistake. `Cannot`: that is a mistake here. *)
let text ?(most = width) ?(library = false) file text =
  let tree text = Parser.program ~library ~placed:false file text in
  let before =
    try tree text
    with Mistake _ as mistake ->
      (* Again, for the place. *)
      ignore (Parser.program ~library file text);
      raise mistake
  in
  let after = try laid_out ~most ~library file text with Mistake (_, why) | Failure why -> raise (Cannot why) in
  if after <> text then (
    (match tree after with
    | same when same = before -> ()
    | _ -> raise (Cannot "it would become another program")
    | exception Mistake (at, why) -> raise (Cannot (Printf.sprintf "line %d of the new text: %s" at.line why)));
    if all_comments (snd (words_of_file file text)) <> all_comments (snd (words_of_file file after)) then raise (Cannot "a comment would be lost"));
  after

(* The whole new text takes the place of the old one, or nothing changes: it is written beside it first. The file keeps its rights and its owner,
   and a link stays a link. *)
let write path ~before text =
  (* Ctrl-C and the like wait until it is done: else the new text could stay there, beside the file. *)
  let others = Unix.sigprocmask SIG_BLOCK [ Sys.sigint; Sys.sigterm; Sys.sighup ] in
  Fun.protect ~finally:(fun () -> ignore (Unix.sigprocmask SIG_SETMASK others)) @@ fun () ->
  let path = Unix.realpath path in
  let old = Unix.stat path in
  (* A new file could take the place of one that nobody may write to. *)
  Unix.access path [ Unix.W_OK ];
  let beside = Filename.concat (Filename.dirname path) (Printf.sprintf ".%s.%d" (Filename.basename path) (Unix.getpid ())) in
  let out = Unix.openfile beside [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL; Unix.O_CLOEXEC ] 0o600 in
  let is_open = ref true in
  try
    let made = Unix.fstat out in
    if (made.st_uid, made.st_gid) <> (old.st_uid, old.st_gid) then Unix.fchown out old.st_uid old.st_gid;
    Unix.fchmod out old.st_perm;
    let rec go from = if from < String.length text then go (from + Unix.write_substring out text from (String.length text - from)) in
    go 0;
    Unix.fsync out;
    is_open := false;
    Unix.close out;
    (* Somebody may have saved it meanwhile. *)
    if In_channel.with_open_bin path In_channel.input_all <> before then failwith "it has changed meanwhile";
    Unix.rename beside path
  with why ->
    if !is_open then Unix.close out;
    Sys.remove beside;
    raise why

type outcome = Same | Other (* it has been written, or would be *) | Mistaken of pos * string * string (* with the text *) | Left_alone of string

let is_ordinary path = match Unix.stat path with { st_kind = S_REG; _ } -> true | _ -> false | exception Unix.Unix_error _ -> true (* reading says why *)

let file ~writes path =
  if not (is_ordinary path) then Left_alone (path ^ ": this is not a file with text, so it stays as it is")
  else
  match In_channel.with_open_bin path In_channel.input_all with
  | exception Sys_error why -> Left_alone why
  | before -> (
      match text path before with
      | after when after = before -> Same
      | after -> (
          try
            if writes then write path ~before after;
            Other
          with
          | Unix.Unix_error (why, _, _) -> Left_alone (Printf.sprintf "%s: %s, so it stays as it was" path (Unix.error_message why))
          | Sys_error why | Failure why -> Left_alone (Printf.sprintf "%s: %s, so it stays as it was" path why))
      | exception Mistake (at, why) -> Mistaken (at, why, before)
      | exception Cannot why -> Left_alone (Printf.sprintf "%s: it stays as it was, by a mistake in tessera fmt: %s" path why))
