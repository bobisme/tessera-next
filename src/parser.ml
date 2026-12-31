(* Tokens to a syntax tree, by hand, one function for each level of binding.

   Layout: `indent` is the column of the line that the present definition, binding or case starts on. A token that begins a
   line at this column or in front of it does not belong to it any more, so `peek` shows END there. Brackets switch that off. *)

open Syntax
open Lexer

type parser = {
  tokens : lexeme array;
  mutable i : int;
  mutable indent : int;
  mutable from : int; (* the token that starts the present line of a block is visible all the same *)
  mutable inside : bool; (* of a bracket, however many blocks further in *)
  mutable results : (string * pos * typ) list option; (* the names in the type of a result, while it is read *)
  mutable guards : int; (* so many lines began with one so far *)
  mutable arrow : int; (* the token ← of the last function *)
  library : bool;
  placed : bool; (* false: all places in the tree are the same, and nothing is kept as it was written. Then two trees can be compared with = *)
  modules : string list; (* in the library, which writes fs.readText: behind an arrow, that is a function of the module *)
  named : (string * pos) list ref; (* the files whose names stand in full somewhere, as in self.report.total: report, where it stood first *)
  is_named : (string, unit) Hashtbl.t; (* the same: a file can name thousands *)
  types : (string, pos) Hashtbl.t; (* the types that stand alone, as in at: Place, and where first *)
}

let raw p = p.tokens.(p.i)
let hidden p lexeme = lexeme.first && lexeme.at.col <= p.indent && p.i <> p.from
let peek p = if hidden p (raw p) then END else (raw p).token
let nowhere = { file = ""; line = 0; col = 0 }
let pos p = if p.placed then (raw p).at else nowhere
let next p = p.tokens.(min (p.i + 1) (Array.length p.tokens - 1))
let advance p = if p.i < Array.length p.tokens - 1 then p.i <- p.i + 1

let found p = if hidden p (raw p) then "the end of the line" else describe (raw p).token
let fail p expected = error (pos p) "expected %s, found %s" expected (found p)

(* Circle 3, as in Haskell. *)
let fail_end p =
  match (p.tokens.(max 0 (p.i - 1)).token, peek p) with
  | UPPER name, (INT _ | FLOAT _ | TEXT _ | RUNE _ | FORMAT _ | LOWER _) -> error (pos p) "expected the end of the line, found %s; what a case holds stands in brackets: %s(…)" (found p) name
  | _ -> fail p "the end of the line"

let is p sign = match peek p with SIGN other -> String.equal sign other | _ -> false
let is_word p word = match peek p with WORD other -> String.equal word other | _ -> false
let accept p sign = is p sign && (advance p; true)
let expect p sign = if not (accept p sign) then fail p sign
let expect_word p word = if is_word p word then advance p else fail p word

let lower p what =
  match peek p with
  | LOWER name when name <> "_" -> advance p; name
  | _ -> fail p what

(* size, or "content-type" for a name that cannot stand without quotes. *)
let field_name p =
  match peek p with
  | TEXT "" -> error (pos p) "the name of a field cannot be empty"
  | TEXT name -> advance p; name
  | _ -> lower p "the name of a field"

let upper p what =
  match peek p with
  | UPPER name -> advance p; name
  | _ -> fail p what

let behind p n = p.tokens.(min (p.i + n) (Array.length p.tokens - 1))

(* At self.report or std.fs, in front of a name in it? *)
let at_root p =
  match peek p with
  | LOWER root when is_root root -> (
      match (behind p 1, (behind p 2).token, behind p 3, (behind p 4).token) with
      (* In one piece, as money.Cents. *)
      | { token = SIGN "."; glued = true; _ }, LOWER m, { token = SIGN "."; glued = true; _ }, (LOWER _ | UPPER _) -> Some (root, m)
      | _ -> None)
  | _ -> None

(* Reads it, up to the dot behind it: one name, which no value can have. *)
let root p (root, m) =
  let at = pos p in
  if root = "self" && not (Hashtbl.mem p.is_named m) then (Hashtbl.replace p.is_named m (); p.named := (m, at) :: !(p.named));
  for _ = 1 to 3 do advance p done;
  root ^ "." ^ m

let root_alone pos name =
  error pos "%s stands only in front of %s, so nothing else has this name" name
    (if name = "self" then "a file of your own and a name in it, as in self.report.total" else "a module of the library and a name in it, as in std.fs.readText")

(* At money.Cents, cli.Exit or std.cli.Exit? A field never starts with a capital letter. So many tokens stand in front of the name. *)
let in_module p =
  match (at_root p, (behind p 4).token) with
  | Some _, UPPER _ -> Some 4
  | Some _, _ -> None
  | None, _ -> (
      match (peek p, behind p 1, (behind p 2).token) with
      | LOWER _, { token = SIGN "."; glued = true; _ }, UPPER _ -> Some 2
      | _ -> None)

(* Edge.Skip: a case with its type in front, for a program that has a Skip of its own. *)
let case_below p name =
  let behind n = p.tokens.(min (p.i + n) (Array.length p.tokens - 1)) in
  match (peek p, behind 1) with
  | SIGN ".", { token = UPPER case; glued = true; _ } when (raw p).glued ->
      advance p;
      advance p;
      name ^ "." ^ case
  | SIGN ":", { token = SIGN ":"; glued = true; _ } when (raw p).glued -> (
      match (behind 2).token with UPPER case -> error (pos p) "write %s.%s, with a dot" name case | _ -> name)
  | _ -> name

let stands_alone p at name =
  let name = match String.index_opt name '.' with Some i -> String.sub name 0 i | None -> name in
  if (not p.library) && is_upper_name name && not (Hashtbl.mem p.types name) then Hashtbl.replace p.types name at

(* The name of a type or a case, where a module may stand in front. *)
let upper_of_module p what =
  match in_module p with
  | Some _ ->
      let m = match at_root p with Some found -> root p found | None -> lower p what in
      advance p;
      m ^ "." ^ upper p what
  | None -> upper p what

(* With another layout while `read` runs. *)
let within p indent from read =
  let saved = (p.indent, p.from) in
  p.indent <- indent;
  p.from <- from;
  let result = read () in
  p.indent <- fst saved;
  p.from <- snd saved;
  result

(* Up to the closing sign, with commas between. A comma may stand at the end. *)
let list_until p close read =
  let rec go items =
    if accept p close then List.rev items
    else
      let item = read () in
      if accept p "," then go (item :: items)
      else (
        if not (is p close) then fail p (Printf.sprintf ", or %s" close);
        advance p;
        List.rev (item :: items))
  in
  go []

let brackets p close read =
  let saved = p.inside in
  p.inside <- true;
  let items = within p 0 (-1) (fun () -> advance p; list_until p close read) in
  p.inside <- saved;
  items

(* A bracket or a comma ends all blocks that were opened inside of its bracket. *)
let ends_blocks p = p.inside && match (raw p).token with SIGN ("," | ")" | "]" | "⟩") -> true | _ -> false

(* Lines that start at the same column. *)
let lines_of p read =
  let first = raw p in
  let column = first.at.col in
  let rec go items =
    let next = raw p in
    if next.first && next.at.col = column && next.token <> END && not (items <> [] && ends_blocks p) then
      let item = within p column p.i read in
      let after = raw p in
      (* Directly in a bracket, an else or a then may follow too. *)
      if after.token = END || after.first || p.indent = 0 || ends_blocks p then go (item :: items) else fail_end p
    else List.rev items
  in
  go []

let starts_below p = (raw p).first && (raw p).token <> END && (raw p).at.col > p.indent

(* Tokens as text again, for messages: with the spaces of the program, but on one line and with the main spelling of each sign. *)
let rec written tokens =
  let is signs lexeme = match lexeme.token with SIGN sign -> List.mem sign signs | _ -> false in
  let one = function
    | FORMAT parts ->
        let part = function
          | PLetters text ->
              let text = quoted text in
              let double text c = String.concat (String.make 2 c) (String.split_on_char c text) in
              double (double (String.sub text 1 (String.length text - 2)) '{') '}'
          | PCode tokens -> "{" ^ written (Array.to_list tokens) ^ "}"
        in
        "f\"" ^ String.concat "" (List.map part parts) ^ "\""
    | END -> ""
    | token -> describe token
  in
  let rec go = function
    (* The one that may stand at the end of a list says nothing. *)
    | { token = SIGN ","; _ } :: (b :: _ as rest) when is [ ")"; "]"; "⟩" ] b -> go rest
    | a :: (b :: _ as rest) ->
        let close = b.glued || b.token = END || (b.first && (is [ "("; "["; "⟨" ] a || is [ ")"; "]"; "⟩" ] b)) in
        one a.token ^ (if close then "" else " ") ^ go rest
    | [ last ] -> one last.token
    | [] -> ""
  in
  go tokens

(* For the tree: what stands between these places. *)
let kept p from until = if p.placed then written (Array.to_list (Array.sub p.tokens from (until - from))) else ""

(* ---- types ---- *)

let is_new_in_types () = Not_in_tessera.form "lengths and limits in types"

let rec typ p =
  let at = pos p in
  if is p "(" then (
    let parts = brackets p ")" (fun () -> kinds p) in
    if accept p "→" then { t = TFun (parts, applied p); tpos = at }
    else match parts with [ one ] -> one | _ -> { t = TTuple parts; tpos = at })
  else
    let one = applied p in
    if accept p "→" then { t = TFun ([ one ], applied p); tpos = at } else one

(* In brackets: a type, or several with | between. *)
and kinds p =
  let at = pos p in
  match (p.results, peek p, (next p).token) with
  | Some _, LOWER name, SIGN ":" ->
      (* → Result (left: I64) String *)
      advance p;
      advance p;
      let named = kinds p in
      p.results <- Option.map (fun others -> (name, at, named) :: others) p.results;
      named
  | _ -> (
      let first = typ p in
      let rec more found = if accept p "|" then more (typ p :: found) else List.rev found in
      match more [ first ] with [ one ] -> one | all -> { t = TKinds all; tpos = at })

(* Result (Option a) String, and Array I64 [n] *)
and applied p =
  let at = pos p in
  let one = applied_plain p in
  if not (is p "[") || (raw p).first then one
  else (
    is_new_in_types ();
    match one.t with
    | TName ("I64", []) -> error (pos p) "limits stand directly behind the I64, as in I64[1..=9]"
    | TSized (_, _, words) -> error (pos p) "there is a [%s] already" words
    | _ -> sized p at one)

(* The brackets behind a type. *)
and sized p at one =
  let is_length = one.t <> TName ("I64", []) in
  let from = p.i + 1 in
  let found = brackets p "]" (fun () -> size p) in
  let words = kept p from (p.i - 1) in
  match found with
  | [ Exactly _ ] when not is_length -> error at "the limits of an I64 are a range, as in I64[1..=9] or I64[0..<n]; in front of a length stands a space, as in Array I64 [3]"
  | [ Any ] when not is_length -> error at "an I64 without limits is written I64"
  | [ size ] -> { t = TSized (one, size, words); tpos = at }
  | [] -> error at "between [ and ] stands a length, as in Array I64 [3], or _ for one that nobody knows"
  | _ -> error at "a grid with its two lengths, as in Array F64 [m, n], is not built yet; write requires, or Array (Array F64) without lengths"

and size p =
  let one sign found =
    let at = pos p in
    let name () = match (peek p, (next p).token) with LOWER name, after when name <> "_" && not (List.mem after [ SIGN "("; SIGN "." ]) -> advance p; Some name | _ -> None in
    let number () = match peek p with INT n when n >= 0L && n < 0x1_0000_0000L -> advance p; Some n | _ -> None in
    let times n name = { found with names = found.names @ [ (name, Int64.mul sign n, at) ] } in
    let plus n = { found with plus = Int64.add found.plus (Int64.mul sign n) } in
    let unknown () =
      match peek p with
      | INT _ -> error at "no number in brackets can be larger than %d; for more than that write requires" 0xffff_ffff
      | _ -> fail p "a number, a name, or a sum of these, as in [n + 1]; for anything else write requires"
    in
    match (number (), name ()) with
    | Some n, None -> if accept p "×" then match name () with Some name -> times n name | None -> unknown () else plus n
    | None, Some name -> if accept p "×" then match number () with Some n -> times n name | None -> unknown () else times 1L name
    | _ -> unknown ()
  in
  let rec amount found = if accept p "+" then amount (one 1L found) else if accept p "-" then amount (one (-1L) found) else found in
  let amount () = amount (one (if accept p "-" then -1L else 1L) { names = []; plus = 0L }) in
  if peek p = LOWER "_" then (advance p; Any)
  else
    let low = amount () in
    if accept p "..=" then Between (low, Some (amount ()))
    else if accept p "..<" then let high = amount () in Between (low, Some { high with plus = Int64.pred high.plus })
    else if accept p ".." then Between (low, None)
    else Exactly low

and applied_plain p =
  let at = pos p in
  match peek p with
  | _ when in_module p <> None || (match peek p with UPPER _ -> true | _ -> false) ->
      let name = upper_of_module p "a type" in
      stands_alone p at name;
      let rec go arguments =
        match peek p with
        | _ when (raw p).first -> List.rev arguments
        | LOWER ("where" | "uses" | "requires" | "validates" | "ensures" | "shrinks") -> List.rev arguments
        | UPPER _ | LOWER _ | SIGN "(" -> go (type_atom p :: arguments)
        | _ -> List.rev arguments
      in
      if is p "[" && (raw p).glued then limited p at name else { t = TName (name, go []); tpos = at }
  | _ -> type_atom p

(* Directly behind a name, so that Array I64[1..=9] is about each number and Array I64 [1..=9] about how many there are. *)
and limited p at name =
  is_new_in_types ();
  if name = "I64" then sized p at { t = TName (name, []); tpos = at }
  else error (pos p) "write a space in front of a length, as in Array %s [n]; only an I64 has limits directly behind it, as in I64[1..=9]" name

and type_atom p =
  let at = pos p in
  match peek p with
  | LOWER _ when in_module p <> None -> { t = TName (upper_of_module p "a type", []); tpos = at }
  | UPPER name | LOWER name ->
      advance p;
      stands_alone p at name;
      if is p "[" && (raw p).glued then limited p at name else { t = TName (name, []); tpos = at }
  | SIGN "(" -> (
      match brackets p ")" (fun () -> kinds p) with
      | [ one ] -> one
      | parts -> { t = TTuple parts; tpos = at })
  | _ -> fail p "a type"

(* ---- patterns ---- *)

let integer p =
  let at = pos p in
  let negative = accept p "-" in
  match peek p with
  | INT n ->
      advance p;
      if negative then Int64.neg n
      else if n < 0L then error at "%Lu does not fit into an I64" n
      else n
  | _ -> fail p "a whole number"

let rec pattern p =
  let at = pos p in
  let first = single_pattern p in
  if is p "|" then (
    let rec go found = if accept p "|" then go (single_pattern p :: found) else List.rev found in
    { p = POr (go [ first ]); ppos = at })
  else first

and rest_pattern p =
  let at = pos p in
  match single_pattern p with
  | { p = PAny | PName _; _ } as rest -> rest
  | _ -> error at "behind .. stands a name, or nothing"

and single_pattern p =
  let at = pos p in
  let make p = { p; ppos = at } in
  match peek p with
  | _ when in_module p <> None || (match peek p with UPPER _ -> true | _ -> false) ->
      let first = upper_of_module p "a case" in
      let name = case_below p first in
      if name <> first then stands_alone p at name;
      if is p "⟨" && (raw p).glued then error at "in a pattern a record has no name in front; leave out %s" name;
      let parts = if is p "(" && (raw p).glued then brackets p ")" (fun () -> pattern p) else [] in
      make (PCase (name, parts))
  | LOWER "_" -> advance p; make PAny
  | LOWER name when is_root name -> root_alone (pos p) name
  | LOWER name -> advance p; make (PName name)
  | TEXT text -> advance p; make (PText text)
  | RUNE rune -> advance p; make (PRune rune)
  | WORD "true" -> advance p; make (PBool true)
  | WORD "false" -> advance p; make (PBool false)
  | INT _ | SIGN "-" ->
      let low = integer p in
      if accept p "..=" then make (PRange (Some low, Some (integer p)))
      else if accept p "..<" then (
        let high = integer p in
        if high = Int64.min_int then error at "this range is empty";
        make (PRange (Some low, Some (Int64.pred high))))
      else make (PInt low)
  | SIGN "(" -> (
      match brackets p ")" (fun () -> pattern p) with
      | [ one ] -> one
      | parts -> make (PTuple parts))
  | SIGN "⟨" ->
      let field () =
        let at = pos p in
        let name = field_name p in
        (name, if accept p ":" then pattern p else { p = PName name; ppos = at })
      in
      make (PRecord (brackets p "⟩" field))
  | SIGN "[" ->
      let item () =
        let at = pos p in
        if not (accept p "..") then `One (pattern p) else if is p "," || is p "]" then `Rest { p = PAny; ppos = at } else `Rest (rest_pattern p)
      in
      let rec split before = function
        | [] -> make (PArray (List.rev before, None, []))
        | `One one :: more -> split (one :: before) more
        | `Rest rest :: more ->
            let after = List.map (function `One one -> one | `Rest r -> error r.ppos "only one .. in a pattern") more in
            make (PArray (List.rev before, Some rest, after))
      in
      split [] (brackets p "]" item)
  | FLOAT x -> error at "an F64 cannot be a pattern; write n if n = %s" (float_text x)
  | _ -> fail p "a pattern"

(* ---- expressions ---- *)

(* At an opening bracket: the token behind the closing one. *)
let behind_brackets p =
  let rec go i depth =
    match p.tokens.(i).token with
    | SIGN ("(" | "[" | "⟨" | "{") -> go (i + 1) (depth + 1)
    | SIGN (")" | "]" | "⟩" | "}") -> if depth = 1 then i + 1 else go (i + 1) (depth - 1)
    | END -> i
    | _ -> go (i + 1) depth
  in
  go p.i 0

let promising = [ "uses"; "requires"; "validates"; "ensures"; "shrinks" ]

(* Does the line hold a ← outside of brackets? Then it is a binding. So is go(k: I64) → I64 with requires below it: `binding` says that this is not built. Behind g(1) + or
   a → at the end of the line, `requires` is a name like any other: there no type can end. *)
let is_binding p =
  let rec go i depth =
    let lexeme = p.tokens.(i) in
    if depth = 0 && lexeme.first && i <> p.i then
      match (lexeme.token, p.tokens.(p.i), p.tokens.(p.i + 1)) with
      | LOWER word, { token = LOWER _; at; _ }, { token = SIGN "("; glued = true; _ } when List.mem word promising && lexeme.at.col > at.col ->
          (not p.tokens.(i + 1).glued) && (match p.tokens.(i - 1).token with SIGN (")" | "]") | LOWER _ | UPPER _ -> true | _ -> false)
      | _ -> false
    else
      match lexeme.token with
      | SIGN "←" when depth = 0 -> true
      | SIGN ("(" | "[" | "⟨" | "{") -> go (i + 1) (depth + 1)
      | SIGN (")" | "]" | "⟩" | "}") -> depth > 0 && go (i + 1) (depth - 1)
      | END -> false
      | _ -> go (i + 1) depth
  in
  go p.i 0

let make pos e = { e; pos }

(* This name, and another value right behind it on the same line? *)
let is_before_value p word =
  (match peek p with LOWER name -> String.equal name word | _ -> false)
  &&
  let behind = next p in
  (not behind.first)
  &&
  match behind.token with
  | INT _ | FLOAT _ | TEXT _ | RUNE _ | FORMAT _ | LOWER _ | UPPER _ | WORD ("true" | "false" | "if" | "match") | SIGN ("¬" | "⟨") -> true
  | SIGN ("(" | "[") -> not behind.glued
  | SIGN "-" -> (not behind.glued) && p.tokens.(min (p.i + 2) (Array.length p.tokens - 1)).glued
  | WORD "not" -> p.tokens.(min (p.i + 2) (Array.length p.tokens - 1)).token <> WORD "in"
  | _ -> false

(* Does a guard begin here, as in guard n > 0 else None? It is no reserved word. A line that begins with a value or a function of this name goes
   on with a sign, or right behind the name: guard ← n, guard(n), guard - 1. So what counts is that another value begins. *)
let is_guard p = is_before_value p "guard"

let no_return = "there is no return: a function gives its last value, and a guard ends it early, as in guard n > 0 else None"

(* What to write in place of each okIf(condition, error), which the library had before there was a guard. *)
let ok_ifs : (pos, string) Hashtbl.t = Hashtbl.create 1

(* At (Array Sale).fromJson? Only for these names: in (Cents(3) + tax).cents a value stands in the brackets. *)
let at_member p =
  is p "("
  &&
  let i = behind_brackets p in
  let token i = p.tokens.(min i (Array.length p.tokens - 1)).token in
  (* As for every other value, the point may stand on the next line only where that goes on with this one: not behind match (Array Sale). *)
  let is_seen () =
    let here = p.i in
    p.i <- i;
    Fun.protect (fun () -> is p ".") ~finally:(fun () -> p.i <- here)
  in
  token i = SIGN "." && is_seen () && match token (i + 1) with LOWER ("fromJson" | "fromJsonStrict" | "fromCsv" | "fromCsvStrict" | "fromCsvRows" | "fromCsvEach") -> true | _ -> false

let member p =
  let at = pos p in
  let typ = type_atom p in
  advance p;
  make at (Member (typ, lower p "the name of a function"))

(* Behind the name of a type or a case: State.parse, or the case alone. *)
let of_type p at name =
  let first = name in
  let name = case_below p name in
  let is_glued sign = is p sign && (raw p).glued in
  if name <> first || is_glued "." || is_glued "⟨" then stands_alone p at name;
  if is_glued "." then (
    advance p;
    make at (Member ({ t = TName (name, []); tpos = at }, lower p "the name of a function")))
  else make at (Name name)

let rec expr p =
  let rec stages value =
    let at = pos p in
    if is p "→" && is_gap value then error value.pos "a pipeline begins with a value, not with a gap; for a function write x ↦ x → …";
    if accept p "→" then stages (stage p at value) else value
  in
  stages (disjunction p)

(* x → f(a) is f(x, a); x → f(a, _) is f(a, x). *)
and stage p at value =
  if is_word p "assert" then assured p at value else
  let head_at = pos p in
  let head =
    match peek p with
    | LOWER _ when in_module p <> None -> of_type p head_at (upper_of_module p "a case")
    | LOWER name when is_root name -> (
        match at_root p with
        | Some found -> let m = root p found in advance p; make head_at (Field (make head_at (Name m), lower p "the name of a function"))
        | None -> root_alone (pos p) name)
    | LOWER name when List.mem name p.modules && (next p).token = SIGN "." ->
        (* path → fs.readText is a function of the module, not a field of fs(path). *)
        advance p;
        advance p;
        make head_at (Field (make head_at (Name name), lower p "the name of a function"))
    | LOWER name -> advance p; make head_at (Name name)
    | UPPER name -> advance p; of_type p head_at name
    | _ when at_member p -> member p
    | SIGN "." -> error head_at "behind → stands a function; read a field right behind the value, as in value.name, and that of each item with → map(.name)"
    | _ -> fail p "a function"
  in
  let arguments = if is p "(" && (raw p).glued then brackets p ")" (fun () -> expr p) else [] in
  let arguments =
    match List.filter is_gap arguments with
    | [] -> value :: arguments
    | [ _ ] -> List.map (fun a -> if is_gap a then value else a) arguments
    | _ :: second :: _ -> error second.pos "the value in front of → goes into one gap; to use it twice, give it a name on a line above"
  in
  postfix p (make at (Call (head, arguments)))

(* xs → sort → assert(isSorted) hands the value on. *)
and assured p at value =
  Not_in_tessera.form "assert in a function";
  advance p;
  if not (is p "(" && (raw p).glued) then error (pos p) "behind → assert stands a function in brackets, as in → assert(isSorted)";
  let from = p.i + 1 in
  match brackets p ")" (fun () -> expr p) with
  | [ test ] -> postfix p (make at (Held (value, test, kept p from (p.i - 1))))
  | _ -> error at "assert takes one function here, as in → assert(isSorted)"

and disjunction p =
  let left = conjunction p in
  let at = pos p in
  if accept p "∨" || (is_word p "or" && (advance p; true)) then make at (Or (left, disjunction p)) else left

and conjunction p =
  let left = comparison p in
  let at = pos p in
  if accept p "∧" || (is_word p "and" && (advance p; true)) then make at (And (left, conjunction p)) else left

(* mean = 2.5 ± 0.01. What stands in front of it is read already. *)
and tolerance p at found =
  Not_in_tessera.form "±";
  let place = pos p in
  advance p;
  match found with
  | [ (left, op, right) ] when op = Eq || op = Ne ->
      let near = make at (Near (left, right, sum p)) in
      if List.exists (is p) [ "="; "≠"; "<"; "≤"; ">"; "≥"; "±" ] then error (pos p) "behind a tolerance the comparison ends; put another one behind ∧";
      if op = Eq then near else make at (Not near)
  | [ (_, (Lt | Le), _) ] -> error place "± stands only behind = and ≠; with < and ≤ add the tolerance: a < b + 0.01"
  | [ _ ] -> error place "± stands only behind = and ≠; with > and ≥ take the tolerance away: a > b - 0.01"
  | [] -> error place "± stands only on the right side of = or ≠, as in mean = 2.5 ± 0.01%s" (if (raw p).glued then "; for a number below zero write + (-n)" else "")
  | _ -> error place "± stands in a comparison of two values; put the other one behind ∧"

and comparison p =
  let left = range p in
  let at = pos p in
  let sign () =
    match peek p with
    | SIGN "=" -> Some Eq
    | SIGN "≠" -> Some Ne
    | SIGN "<" -> Some Lt
    | SIGN "≤" -> Some Le
    | SIGN ">" -> Some Gt
    | SIGN "≥" -> Some Ge
    | _ -> None
  in
  let rec chain found =
    match sign () with
    | Some compare ->
        advance p;
        chain ((compare, range p) :: found)
    | None -> List.rev found
  in
  if is p "±" then tolerance p at [] else
  if accept p "∈" || (is_word p "in" && (advance p; true)) then make at (In (left, range p))
  else if accept p "∉" then make at (Not (make at (In (left, range p))))
  else if is_word p "not" then (
    advance p;
    expect_word p "in";
    make at (Not (make at (In (left, range p)))))
  else if is_word p "is" then (
    advance p;
    let opposite = is_word p "not" && (advance p; true) in
    let wanted = pattern p in
    let rec binds q =
      match q.p with
      | PName _ -> true
      | PCase (_, parts) | PTuple parts | POr parts -> List.exists binds parts
      | PRecord fields -> List.exists (fun (_, q) -> binds q) fields
      | PArray (a, rest, b) -> List.exists binds (a @ Option.to_list rest @ b)
      | PAny | PInt _ | PText _ | PRune _ | PBool _ | PRange _ -> false
    in
    (match wanted.p with
    | PName name -> error wanted.ppos "behind 'is' stands a pattern such as Some(_); to compare with a value, write %s %s" (if opposite then "≠" else "=") name
    | PAny -> error wanted.ppos "_ fits everything, so this asks nothing"
    | _ when opposite && binds wanted -> error wanted.ppos "'is not' binds no names, since the pattern does not fit then; write _"
    | _ -> ());
    let asked = make at (Is (left, wanted)) in
    if opposite then make at (Not asked) else asked)
  else
    match chain [] with
    | [] -> left
    | (op, right) :: others when is p "±" -> tolerance p at ((left, op, right) :: List.map (fun (op, right) -> (left, op, right)) others)
    | found -> make at (Compare (left, found))

and range p =
  let left = sum p in
  let at = pos p in
  if is p "..<" || is p "..=" then (
    let closed = is p "..=" in
    advance p;
    let right = sum p in
    if is p "..<" || is p "..=" then error (pos p) "a range has two ends, as in 0..<n";
    make at (Range (left, right, closed)))
  else if is p ".." then error at "a range is written 0..<n without its end, or 1..=n with it"
  else left

and sum p =
  let rec go left =
    let at = pos p in
    if accept p "+" then go (make at (Arithmetic (Add, left, factor p)))
    else if accept p "-" then go (make at (Arithmetic (Sub, left, factor p)))
    else left
  in
  go (factor p)

and factor p =
  let rec go left =
    let at = pos p in
    if accept p "×" then go (make at (Arithmetic (Mul, left, prefix p)))
    else if accept p "÷" then go (make at (Arithmetic (Div, left, prefix p)))
    else if accept p "@" then go (make at (Product (left, prefix p)))
    else if accept p "//" then go (make at (Arithmetic (FloorDiv, left, prefix p)))
    else left
  in
  go (prefix p)

and prefix p =
  let at = pos p in
  if is p "-" then
    match next p with
    (* -3² is -(3²), as -x² is. *)
    | { token = INT _; glued = true; _ } when p.i + 2 >= Array.length p.tokens || p.tokens.(p.i + 2).token <> SIGN "²" -> postfix p (make at (Int (integer p)))
    | _ ->
        advance p;
        make at (Negative (prefix p))
  else if accept p "¬" || (is_word p "not" && (advance p; true)) then make at (Not (prefix p))
  else postfix p (atom p)

and postfix p value =
  let next = raw p in
  let at = pos p in
  match peek p with
  | SIGN "(" when next.glued && (match value.e with Name "okIf" -> true | _ -> false) -> postfix p (make value.pos (Call (value, old_guard p value.pos)))
  | SIGN "(" when next.glued -> postfix p (make value.pos (Call (value, brackets p ")" (fun () -> expr p))))
  | SIGN "[" when next.glued -> postfix p (step p value)
  | SIGN "." -> postfix p (step p value)
  | SIGN "?" -> advance p; postfix p (make at (Try value))
  | SIGN "²" -> advance p; postfix p (make at (Square value))
  | _ -> value

(* One .name, .0 or [index], or a [] with all steps behind it: those are for each item (notes/each.md). *)
and step p value =
  let at = pos p in
  if is p "[" then
    match brackets p "]" (fun () -> expr p) with
    | [ index ] -> make at (Index (value, index))
    | [] -> make at (Each (value, steps p (make at It)))
    | _ -> error at "expected one index"
  else (
    advance p;
    match peek p with
    | LOWER name ->
        advance p;
        let at = match value.e with Name m when in_root m || List.mem m modules || List.mem m p.modules -> value.pos | _ -> at in
        make at (Field (value, name))
    | TEXT _ -> make at (Field (value, field_name p))
    | INT n when n < 0L || n > 1000000L -> error (pos p) "no tuple has so many parts"
    | INT n -> advance p; make at (Part (value, Int64.to_int n))
    | UPPER case -> error (pos p) "write the type in front of a case, as in Type.%s; a field begins with a small letter" case
    | _ -> fail p "the name of a field")

(* All steps that follow. A ? or a call is none: it is about the whole. *)
and steps p value =
  match peek p with
  | SIGN "." -> steps p (step p value)
  | SIGN "[" when (raw p).glued -> steps p (step p value)
  | _ -> value

and old_guard p at =
  let argument () =
    let from = p.i in
    let value = expr p in
    (value, written (Array.to_list (Array.sub p.tokens from (p.i - from))))
  in
  let found = brackets p ")" argument in
  (match found with [ (_, test); (_, bad) ] -> Hashtbl.replace ok_ifs at (Printf.sprintf "guard %s else Err(%s)" test bad) | _ -> ());
  List.map fst found

and atom p =
  let at = pos p in
  match peek p with
  (* With a minus it may be a value of this name, minus something: if there is none, calls.ml says the same. *)
  | LOWER "return" when is_before_value p "return" && (next p).token <> SIGN "-" -> error at "%s" no_return
  | INT _ -> make at (Int (integer p))
  | FLOAT x -> advance p; make at (Float x)
  | TEXT text -> advance p; make at (Text text)
  | RUNE rune -> advance p; make at (Rune rune)
  | FORMAT parts -> advance p; make at (Format (List.map (piece p) parts))
  | WORD "true" -> advance p; make at (Bool true)
  | WORD "false" -> advance p; make at (Bool false)
  | WORD "if" -> choice p
  | WORD "match" -> cases p
  | LOWER _ when in_module p <> None -> in_front p (of_type p at (upper_of_module p "a case"))
  | LOWER name when is_root name -> ( match at_root p with Some found -> make at (Name (root p found)) | None -> root_alone (pos p) name)
  | LOWER name ->
      advance p;
      if is p "↦" then lambda p at [ { name = { p = (if name = "_" then PAny else PName name); ppos = at }; ptype = None } ]
      else make at (Name name)
  | UPPER name -> advance p; in_front p (of_type p at name)
  | SIGN "?" when p.library -> advance p; make at Primitive
  | SIGN "(" when at_member p -> member p
  | SIGN "(" when p.tokens.(behind_brackets p).token = SIGN "↦" ->
      let param () =
        let name = pattern p in
        { name; ptype = (if accept p ":" then Some (typ p) else None) }
      in
      lambda p at (brackets p ")" param)
  | SIGN "(" -> (
      match brackets p ")" (fun () -> expr p) with
      | [] -> make at Unit
      | [ one ] -> one
      | parts -> make at (Tuple parts))
  | SIGN "[" -> make at (Array (brackets p "]" (fun () -> if accept p ".." then Spread (expr p) else One (expr p))))
  | SIGN "⟨" -> record p
  | SIGN "." -> make at (Reads (steps p (make at It)))
  | _ -> fail p "a value"

and piece p = function
  | PLetters text -> Letters text
  | PCode tokens ->
      let inner = { p with tokens; i = 0; indent = 0; from = -1; inside = false } in
      let value = expr inner in
      if peek inner <> END then fail inner "}";
      Value value

and lambda p at params =
  expect p "↦";
  make at (Lambda (params, block p))

(* Point⟨x: 1, y: 2⟩ *)
and in_front p value =
  match value.e with
  | Name name when is p "⟨" && (raw p).glued -> let base, fields = record_parts p in make value.pos (Named (name, base, fields))
  | _ -> value

and record p =
  let at = pos p in
  let base, fields = record_parts p in
  make at (Record (base, fields))

and record_parts p =
  let at = pos p in
  let base = ref New in
  let field () =
    let at = pos p in
    if !base = Defaults then error at "the two dots that take the defaults stand at the end, as in ⟨name: 1, ..⟩";
    if accept p ".." then (
      let ends = is p "⟩" || is p "," in
      (match !base with
      | Old _ when ends -> error at "a copy has all fields already; leave out the two dots at the end"
      | Old _ -> error at "only one record can be copied"
      | _ -> ());
      base := if ends then Defaults else Old (expr p);
      None)
    else
      let quoted = match peek p with TEXT _ -> true | _ -> false in
      let name = field_name p in
      let rec path found = if accept p "." then path (field_name p :: found) else List.rev found in
      let within = path [] in
      if is p "[" && (raw p).glued then
        error (pos p) "behind .. a path goes only through the fields of records; for one item write %s: update(…, i, x ↦ …), and for each of them %s: map(…, x ↦ …)" (String.concat "." (name :: within)) (String.concat "." (name :: within));
      if within <> [] && (match !base with Old _ -> false | _ -> true) then
        error at "%s changes a field of an old record, which stands first, as in ⟨..old, %s: 1⟩" (String.concat "." (name :: within)) (String.concat "." (name :: within));
      if (quoted || within <> []) && not (is p ":") then fail p "a colon and the value of this field";
      let value = if accept p ":" then expr p else make at (Name name) in
      Some (name, if within = [] then value else make at (Inside (within, value)))
  in
  match brackets p "⟩" field with
  | fields ->
      (match (!base, fields) with
      | Old _, Some _ :: _ -> error at "the record that is copied stands first, as in ⟨..old, name: 1⟩"
      | _ -> ());
      (!base, List.filter_map Fun.id fields)

and choice p =
  let at = pos p in
  expect_word p "if";
  let test = expr p in
  expect_word p "then";
  let yes = block p in
  match otherwise p with Some no -> make at (If (test, yes, no)) | None -> error (raw p).at "this if has no else"

(* An else may stand right below its if or guard. *)
and otherwise p =
  let next = raw p in
  if next.token = WORD "else" && ((not (hidden p next)) || next.at.col = p.indent) then (
    advance p;
    Some (block p))
  else None

and cases p =
  let at = pos p in
  expect_word p "match";
  let value = within p max_int p.i (fun () -> expr p) in
  if not (starts_below p) then error (pos p) "expected the cases of this match on the next lines, further in";
  let arm () =
    let pattern = pattern p in
    let guard = if is_word p "if" then (advance p; Some (disjunction p)) else None in
    expect p "→";
    { pattern; guard; body = block p }
  in
  make at (Match (value, lines_of p arm))

(* One value on this line, or bindings and a value on lines further in. *)
and block p =
  if starts_below p then
    let at = pos p in
    let rec line () =
      let at = pos p in
      if is_guard p then (
        advance p;
        p.guards <- p.guards + 1;
        let test = expr p in
        match otherwise p with
        | Some other -> `Guard (at, test, other)
        | None when peek p <> END -> fail p "else, as in 'guard n > 0 else None', or 'guard x is Some(n) else None' to take a value out"
        | None -> error at "this guard has no else; behind that stands what the function gives if the condition is false, as in guard n > 0 else None")
      else if is_word p "assert" then (
        Not_in_tessera.form "assert in a function";
        advance p;
        let from = p.i in
        let test = expr p in
        `Holds (at, test, kept p from p.i))
      else if is_word p "for" then (
        advance p;
        let target = pattern p in
        expect_word p "in";
        let list = within p max_int p.i (fun () -> expr p) in
        if not (starts_below p) then error (pos p) "expected the lines of this for below it, further in";
        let guards = p.guards in
        let lines = lines_of p line in
        (match List.nth lines (List.length lines - 1) with
        | `Bind (b : binding) -> error b.target.ppos "nobody can use this name, since each round of the for ends here; to add up use fold or sum"
        | `Value _ | `For _ | `Guard _ | `Holds _ -> ());
        `For (make at (For (target, list, build (lines @ [ `Value (make at Unit) ]), p.guards > guards))))
      else if is_binding p then `Bind (binding p)
      else
        let value = expr p in
        (match value.e with
        | Call ({ e = Name "guard"; pos }, _) when is_word p "else" -> error pos "write a space behind guard: guard … else …"
        | _ -> ());
        `Value value
    and build = function
      | [ `Value value ] -> value
      | [ `For { pos; _ } ] -> error pos "a for has no value; below it stands what this block gives, such as Ok(())"
      | [ `Guard (at, _, _) ] -> error at "behind a guard the function goes on, so more lines stand below it; in the last line write if … then … else …"
      | [ `Holds (at, _, _) ] -> error at "behind an assert the function goes on, so what it gives stands below it"
      | [ `Bind { target = { p = PName name; _ }; value; _ } ] ->
          error value.pos "a block ends with its value, not with a binding; behind it %s is forgotten. To go on with a new value, write %s ← if … then … else …" name name
      | [ `Bind { value; _ } ] -> error value.pos "a block ends with its value, not with a binding"
      | `Bind b :: rest -> make b.target.ppos (Let (b, build rest))
      | `Guard (at, test, other) :: rest -> make at (Guard (test, other, build rest))
      | `Holds (at, test, words) :: rest -> make at (Holds (test, words, build rest))
      | (`Value value | `For value) :: rest -> make value.pos (Line (value, build rest))
      | [] -> error at "expected a value"
    in
    build (lines_of p line)
  else if is_guard p then error (pos p) "a guard stands on a line of its own, with the lines that need it below"
  else if is_word p "assert" then error (pos p) "an assert stands on a line of its own, and what the function gives stands below it"
  else expr p

and binding p =
  let at = pos p in
  let next = next p in
  match (peek p, next) with
  | LOWER name, { token = SIGN "("; glued = true; _ } ->
      (* free(j: I64) → Bool ← j > n *)
      advance p;
      let params, result, names = signature p in
      List.iter (fun (_, at, _) -> error at "a name for the result of a local function is not built yet") names;
      (match peek p with
      | LOWER word when List.mem word promising -> error (pos p) "%s at a local function is not built yet; make it a function of the file, or leave %s out" word word
      | _ -> ());
      expect p "←";
      let lambda = make at (Lambda (params, block p)) in
      let types = List.map (fun q -> Option.get q.ptype) params in
      let annotation = Some { t = TFun (types, result); tpos = at } in
      { target = { p = PName name; ppos = at }; annotation; value = lambda }
  | _ ->
      let target = pattern p in
      let annotation = if accept p ":" then Some (typ p) else None in
      expect p "←";
      { target; annotation; value = block p }

and signature p =
  let param () =
    let name = pattern p in
    if not (accept p ":") then error name.ppos "give this parameter a type; leaving it out is not built yet";
    { name; ptype = Some (typ p) }
  in
  let params = brackets p ")" param in
  if not (accept p "→") then fail p "→ and the type of the result";
  p.results <- Some [];
  let result = typ p in
  let names = List.rev (Option.get p.results) in
  p.results <- None;
  (params, result, names)

(* ---- definitions ---- *)

let left_out = [ "group"; "replaced"; "deprecated" ]

(* Only the library defines names with a module in front. *)
let own_upper p what = if p.library then upper_of_module p what else upper p what

let type_definition ?(opaque = false) p ~pub at =
  let name = own_upper p "the name of a type" in
  let rec go params = let at = pos p in match peek p with LOWER a -> advance p; go ((a, at) :: params) | _ -> List.rev params in
  let named = go [] in
  once named;
  let params = List.map fst named in
  let length =
    if not (is p "[") then None
    else (
      is_new_in_types ();
      let at = pos p in
      let one () = let at = pos p in match peek p with LOWER name when name <> "_" -> advance p; (name, at) | _ -> error at "here stands a name for the length, as in type Table [n]" in
      match brackets p "]" one with
      | [ one ] -> once (named @ [ one ]); Some one
      | [] -> error at "here stands a name for the length, as in type Table [n]"
      | _ -> error at "a type with two lengths, as in type Grid [m, n], is not built yet")
  in
  expect p "←";
  let alias () =
    if opaque then error at "a second name hides nothing; give the type a case of its own, as in pub opaque type %s ← %s(…)" name name;
    Alias { name; params; length; target = typ p; pub; pos = at }
  in
  if is p "⟨" then
    let defaults = ref [] in
    let field () =
      let field = field_name p in
      expect p ":";
      let ty = typ p in
      if accept p "←" then defaults := (field, expr p) :: !defaults;
      (field, ty)
    in
    let fields = brackets p "⟩" field in
    RecordType { name; params; length; fields; rules = []; defaults = List.rev !defaults; opaque; pub; pos = at }
  else
    (* Open as "open" *)
    let at_word () = (next p).token = LOWER "as" && not (List.mem "as" params) in
    match (peek p, (next p).token) with
    | LOWER _, _ when not p.library -> alias ()
    (* Result (a, b) String is a type, Circle(I64) a case. So is what has the name of its type, or another case behind it. *)
    | UPPER first, SIGN "(" when (not (next p).glued) && first <> name && not (List.mem p.tokens.(behind_brackets p).token [ SIGN "|"; SIGN "<" ]) -> alias ()
    | UPPER _, (UPPER _ | LOWER _ | SIGN ("→" | "[") | END) | SIGN "(", _ when not (at_word ()) -> alias ()
    | _ ->
        Option.iter (fun (_, at) -> error at "a type with cases that has a length of its own is not built yet; a record and a second name can have one, as in type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩") length;
        (* The sign between the cases, as soon as there was one. *)
        let sign = ref (if accept p "|" then Some "|" else None) in
        let another () =
          match peek p with
          | SIGN (("|" | "<") as found) ->
              if !sign <> None && !sign <> Some found then
                error (pos p) "between the cases of a type stands | everywhere, or < everywhere if they have an order, the smallest first";
              sign := Some found;
              advance p;
              true
          | _ -> false
        in
        let word parts =
          if peek p <> LOWER "as" then None
          else (
            advance p;
            let at = pos p in
            match peek p with
            | TEXT "" -> error at "the word of a case cannot be empty"
            | TEXT _ when parts <> [] -> error at "a case that holds values cannot have a word"
            | TEXT word -> advance p; Some word
            | _ -> fail p "the word of this case, as in Open as \"open\"")
        in
        let rec go cases =
          let cpos = pos p in
          let case = own_upper p "the name of a case" in
          (* On the next line it begins something that stands below the type. *)
          let parts = if is p "(" && not (raw p).first then brackets p ")" (fun () -> typ p) else [] in
          let cases = { case; parts; word = word parts; cpos } :: cases in
          if another () then go cases else List.rev cases
        in
        let cases = go [] in
        CaseType { name; params; cases; ordered = !sign = Some "<"; opaque; pub; pos = at }

let rec commas p read =
  let one = read () in
  if accept p "," then one :: commas p read else [ one ]

(* Is there a → in this line, outside of brackets? *)
let is_case p =
  let rec look i depth =
    match p.tokens.(i) with
    | { first = true; _ } when i <> p.i && depth = 0 -> false
    | { token = SIGN "→"; _ } when depth = 0 -> true
    | { token = END | SIGN "←"; _ } -> false
    | { token = SIGN ("(" | "[" | "⟨"); _ } -> look (i + 1) (depth + 1)
    | { token = SIGN (")" | "]" | "⟩"); _ } -> look (i + 1) (depth - 1)
    | _ -> look (i + 1) depth
  in
  look p.i 0

(* What stands between the signature and the ←, in any order. `results`: the names in the type of the result. *)
let clauses ?(is_rule = false) p results =
  let group () =
    match peek p with
    | LOWER "toJson" ->
        advance p;
        expect p "(";
        let typ = type_atom p in
        expect p ")";
        expect p "→";
        if upper p "String" <> "String" then error (pos p) "toJson gives a String, as in 'where toJson(a) → String'";
        ("toJson", typ)
    | LOWER "toCsv" when p.library -> advance p; ("toCsv", type_atom p)
    | LOWER name when (next p).token = SIGN "(" -> error (pos p) "a function such as %s behind where is not built yet, only toJson(a) → String" name
    | _ ->
        let group = upper p "a group such as Ord" in
        (group, type_atom p)
  in
  let effect_ () =
    let at = pos p in
    let first = lower p "an effect such as stdout" in
    ((if accept p "." then first ^ "." ^ lower p "an effect such as fs.read" else first), at)
  in
  let condition word =
    advance p;
    let from = p.i in
    let test = expr p in
    if is_rule && is_word p "else" then error (pos p) "the rule of a type has no else; leave it out. make gives an Err with the line that is broken";
    if word <> "validates" && is_word p "else" then error (pos p) "'%s' has no else: it stops the program. To return an error write 'validates'" word;
    if is p "," then error (pos p) "one condition on each line; write '%s' again for the next one" word;
    { test; words = kept p from p.i }
  in
  (* Some(i) → items[i] = wanted *)
  let case () =
    let from = p.i in
    if not (is_case p) then
      error (pos p) "each line below ensures is about one case of the result, as in Some(i) → 0 ≤ i; a condition about every result stands behind an ensures of its own";
    let wanted = pattern p in
    if is_word p "if" then error (pos p) "a case below ensures has no if; write it behind the →, as in Some(i) → i < 0 ∨ i > 9";
    expect p "→";
    let test = expr p in
    if is_word p "else" then error (pos p) "'ensures' has no else: it stops the program. To return an error write 'validates'";
    if is p "," then error (pos p) "one condition for each case; put several together with ∧";
    (wanted, { test; words = kept p from p.i })
  in
  let ensured () =
    let word = raw p in
    let next = p.tokens.(p.i + 1) in
    if next.first && next.at.col > (if word.first then word.at.col else p.indent) && (advance p; let found = is_case p in p.i <- p.i - 1; found) then (
      advance p;
      Cases (lines_of p case))
    else (
      let from = p.i in
      advance p;
      (* Any other word can begin a condition with a → in it: names → isSorted. *)
      let is_one = match (raw p).token with UPPER ("Some" | "None" | "Ok" | "Err") | LOWER "_" -> is_case p | _ -> false in
      if is_one then error (pos p) "the cases of a result stand on lines of their own below ensures, further in";
      p.i <- from;
      Always (condition "ensures"))
  in
  let rec go where uses promises =
    let once what found =
      if found <> None then fail p (Printf.sprintf "'%s' once, with commas" what);
      advance p
    in
    match peek p with
    | LOWER "where" ->
        once "where" where;
        go (Some (commas p group)) uses promises
    | LOWER "uses" ->
        once "uses" uses;
        (* On this line, or on lines of their own. *)
        let lines = starts_below p in
        go where (Some (if lines then List.concat (lines_of p (fun () -> commas p effect_)) else commas p effect_)) promises
    | LOWER "requires" -> let one = condition "requires" in go where uses { promises with requires = promises.requires @ [ one ] }
    | LOWER "ensures" -> let one = ensured () in go where uses { promises with ensures = promises.ensures @ [ one ] }
    | LOWER "validates" ->
        let one = condition "validates" in
        if not (is_word p "else") then fail p "else and the error, as in 'validates 0 < n else \"too small\"'";
        advance p;
        let bad = expr p in
        go where uses { promises with validates = promises.validates @ [ (one, bad) ] }
    | LOWER "shrinks" ->
        Not_in_tessera.form "shrinks";
        if promises.shrinks <> None then error (pos p) "'shrinks' once: one number gets smaller at each call; for two that take turns write their sum";
        advance p;
        let from = p.i in
        let test = expr p in
        if is p "," then error (pos p) "shrinks says one number; for two that take turns write their sum";
        let words = kept p from p.i in
        go where uses { promises with shrinks = Some { test; words } }
    | _ -> (Option.value where ~default:[], Option.value uses ~default:[], promises)
  in
  go None None { requires = []; validates = []; ensures = []; shrinks = None; results }

let words_of p from until = written (Array.to_list (Array.sub p.tokens from (max 0 (until - from))))

let shortened most text =
  let rec go i n = if i >= String.length text then text else if n = most then String.sub text 0 i ^ "…" else go (i + Uchar.utf_decode_length (String.get_utf_8_uchar text i)) (n + 1) in
  go 0 0

(* Where this sign stands last in the row, outside of brackets, and where the row ends. *)
let last_in_row p sign =
  let rec go i depth found =
    let lexeme = p.tokens.(i) in
    if lexeme.token = END || (depth <= 0 && i <> p.from && lexeme.first && lexeme.at.col <= p.indent) then (found, i)
    else
      match lexeme.token with
      | SIGN ("(" | "[" | "⟨") -> go (i + 1) (depth + 1) found
      | SIGN (")" | "]" | "⟩") -> go (i + 1) (depth - 1) found
      | SIGN other when other = sign && depth = 0 -> go (i + 1) depth (Some i)
      | _ -> go (i + 1) depth found
  in
  go p.i 0 None

(* Does a line of its own begin in there? Then it cannot be said again in one line. *)
let over_lines p from until = Array.exists (fun lexeme -> lexeme.first) (Array.sub p.tokens (from + 1) (max 0 (until - from - 1)))

(* ratio(7, 2) = 3, where assert is missing. *)
let compares p =
  (match (raw p).token with WORD _ | LOWER "for" -> false | _ -> true)
  && List.exists (fun sign -> fst (last_in_row p sign) <> None) [ "="; "≠"; "<"; "≤"; ">"; "≥" ]

let rec statement p =
  let at = pos p in
  if is_word p "assert" then (
    advance p;
    Assert (expr p, at))
  else if peek p = LOWER "let" && (match (next p).token with LOWER _ -> true | _ -> false) then (
    advance p;
    error at "a name gets its value without let: %s ← …" (words_of p p.i (p.i + 1)))
  else if is_guard p then error at "a guard ends the function around it, and a test is none; write assert"
  else if is_word p "for" then (
    advance p;
    let target = pattern p in
    expect_word p "in";
    let list = within p max_int p.i (fun () -> expr p) in
    if not (starts_below p) then error (pos p) "expected the lines of this for below it, further in";
    let lines = lines_of p (fun () -> statement p) in
    (match List.nth lines (List.length lines - 1) with
    | Bind b -> error b.target.ppos "nobody can use this name, since each round of the for ends here; write what holds with assert"
    | Assert _ | Rounds _ -> ());
    Rounds (target, list, lines, at))
  else if is_binding p then Bind (binding p)
  else
    match last_in_row p "⇒" with
    | Some sign, _ when (match last_in_row p "," with Some i, _ -> i < sign | None, _ -> false) ->
        error (pos p) "rows with ⇒ stand below the name of a function without quotes, as in test quotient"
    | Some sign, stop ->
        error (pos p) "rows with ⇒ stand below the name of a function, as in test quotient; here write assert %s = %s" (shortened 80 (words_of p p.i sign))
          (shortened 80 (words_of p (sign + 1) stop))
    | None, stop when compares p && not (over_lines p p.i stop) -> error (pos p) "a test says what holds with assert: assert %s" (shortened 80 (words_of p p.i stop))
    | None, _ -> fail p "assert or a binding"

let below p what read =
  if is p ":" then error (pos p) "no colon stands here; what belongs to it follows on the next lines, further in";
  if starts_below p then lines_of p read else error (pos p) "expected %s on the next lines, further in" what

(* ---- rows: "whole part": 7, 2 ⇒ 3, or without the name ---- *)

(* The arguments if quotient(7, 2) and nothing else stands from here to there: from where to where. *)
let own_call p name until =
  let start = p.i + if String.contains name '.' then 3 else 1 in
  if start >= until || words_of p p.i start <> name || p.tokens.(start).token <> SIGN "(" then None
  else
    let rec go i depth =
      match p.tokens.(i).token with
      | SIGN ("(" | "[" | "⟨") -> go (i + 1) (depth + 1)
      | SIGN (")" | "]" | "⟩") when depth = 1 -> if i = until - 1 then Some (start + 1, i) else None
      | SIGN (")" | "]" | "⟩") -> go (i + 1) (depth - 1)
      | END -> None
      | _ -> go (i + 1) depth
    in
    go start 0

let row p name =
  let rpos = pos p in
  let label = match (peek p, (next p).token) with TEXT label, SIGN ":" -> advance p; advance p; Some label | _ -> None in
  let from = p.i in
  let better sign stop =
    let first, last = Option.value (own_call p name sign) ~default:(from, sign) in
    let short from until = if over_lines p from until then "…" else shortened 80 (words_of p from until) in
    short first last ^ " ⇒ " ^ short (sign + 1) stop
  in
  (* 3.0 ⇒ 1.5 ± 0.1 *)
  let no_tolerance (sign, stop) =
    match (sign, last_in_row p "±") with
    | Some sign, (Some near, _) when near > sign ->
        Not_in_tessera.form "±";
        let first, last = Option.value (own_call p name sign) ~default:(from, sign) in
        let short from until = if over_lines p from until then "…" else shortened 80 (words_of p from until) in
        (* 5 +-1 *)
        let is_negative = p.tokens.(near + 1).glued && not p.tokens.(near).glued in
        error p.tokens.(near).at "a row compares exactly; for a tolerance write a test with a text as its name, and in it: assert %s(%s) = %s%s" name (short first last) (short (sign + 1) stop)
          (if is_negative then ". For a number below zero write + (-n)" else "")
    | _ -> ()
  in
  (match (peek p, (next p).token) with
  | LOWER word, SIGN ":" when label = None -> error (pos p) "the name of a row is a text, or left out: \"%s\": …" word
  | _ -> ());
  (match last_in_row p "⇒" with
  | Some sign, stop -> (
      if List.for_all (fun compares -> fst (last_in_row p compares) = None) [ "="; "≠" ] then no_tolerance (Some sign, stop);
      match own_call p name sign with
      (* Behind a name it may be the function of another type with the same name: the checker knows. *)
      | Some _ when label = None ->
          error (pos p) "test %s calls %s already, so write only the arguments: %s; if %s(%s(…)) is meant, give the row a name or put brackets around the call" name name
            (better sign stop) name name
      | _ -> ())
  | None, _ -> (
      if label = None && (is_word p "assert" || peek p = LOWER "let" || is_binding p) then
        error (pos p) "below test %s stand only rows such as 7, 2 ⇒ 3; for bindings and assert give the test a text as its name: test %s" name (quoted name);
      let between (sign, stop) =
        match sign with
        (* The → of a match over several lines belongs to that. *)
        | Some sign when not (over_lines p from sign) -> error p.tokens.(sign).at "between the arguments and the result stands ⇒: %s" (better sign stop)
        | _ -> ()
      in
      no_tolerance (last_in_row p "=");
      between (last_in_row p "=");
      between (last_in_row p "→")));
  let rec go found =
    let found = expr p :: found in
    if accept p "," then go found else List.rev found
  in
  let arguments = if is p "⇒" then [] else go [] in
  let input = kept p from p.i in
  (* Not on the next line, where the row has ended. *)
  if peek p = END then error rpos "this row has no ⇒ and no result, as in 7, 2 ⇒ 3";
  if not (accept p "⇒") then fail p "⇒ and the result, as in 7, 2 ⇒ 3";
  { label; input; arguments; expected = expr p; rpos }

let test p at =
  match peek p with
  | TEXT name ->
      advance p;
      BlockTest { name; body = below p "assert" (fun () -> statement p); pos = at }
  | LOWER _ | UPPER _ ->
      (* cents, or Money.cents *)
      let owner = match peek p with UPPER owner -> advance p; expect p "."; owner ^ "." | _ -> "" in
      let name = owner ^ lower p "the name of a function" in
      RowTest { name; rows = below p "rows such as 7, 2 ⇒ 3" (fun () -> row p name); pos = at }
  | _ -> fail p "the name of a function or a text"

let property p at =
  let name = match peek p with TEXT name -> advance p; name | _ -> fail p "what holds, as a text" in
  let read () =
    expect_word p "for";
    let rec draws found =
      let at = pos p in
      let name = lower p "the name of a value" in
      expect p ":";
      let found = ((name, at), typ p) :: found in
      if accept p "," then draws found else List.rev found
    in
    let draws = draws [] in
    once (List.filter (fun (name, _) -> name <> "_") (List.map fst draws));
    let draws = List.map (fun ((name, _), ty) -> (name, ty)) draws in
    (draws, below p "assert" (fun () -> statement p))
  in
  match below p "for and the values to draw" read with
  | [ (draws, body) ] -> Property { name; draws; body; pos = at }
  | _ -> error at "a property has one 'for'"

(* use std.fs (readText) and pub use self.report (Row, total), as programs had them once: names stand in full where they are used, and the message says how. *)
let no_use p ~pub at =
  let rec path found =
    let found = lower p "the name of a module" :: found in
    if accept p "." then path found else List.rev found
  in
  let path = match path [] with first :: _ as path when is_root first || List.mem first p.modules -> path | first :: _ as path when List.mem first modules -> "std" :: path | path -> "self" :: path in
  let name () = match peek p with LOWER name when name <> "_" -> advance p; name | _ -> upper p "a name of this module" in
  let is_whole = peek p = END || (raw p).first in
  let names = if is p "(" then brackets p ")" name else [] in
  let full = String.concat "." path in
  let is_own = List.hd path = "self" and is_type name = Spelling.is_upper name.[0] in
  let instead name = if is_own && is_type name then name else full ^ "." ^ name in
  let all names = String.concat ", " (List.map instead names) in
  match path with
  | package :: _ when not (is_root package) && List.mem package p.modules ->
      if pub then error at "there are no lines with use, and src/lib.tes offers only what stands in files of your own"
      else error at "there are no lines with use; what the package %s offers has its full name wherever it is used, %s" package (if names = [] then package ^ ".…" else String.concat ", " (List.map (fun name -> package ^ "." ^ name) names))
  | _ when List.tl path = [] || (names = [] && not is_whole) -> error at "there are no lines with use; what stands elsewhere has its full name wherever it is used, as in self.report.total and std.fs.readText"
  | _ :: m :: _ when not (is_own || List.mem m modules) -> error at "there are no lines with use, and there is no module %s; those of the library are %s" full (String.concat ", " (List.map (fun m -> "std." ^ m) modules))
  | _ when pub && not is_own -> error at "there are no lines with use, and src/lib.tes offers only what stands in files of your own; wherever it is used, write %s" (if names = [] then full ^ ".…" else all names)
  | _ when pub -> error at "there are no lines with use; src/lib.tes offers names of other files, each on a line of its own: %s" (String.concat ", " (List.map (fun name -> "pub " ^ instead name) (if names = [] then [ "total" ] else names)))
  | _ when names = [] -> error at "there are no lines with use; what stands in %s has its full name wherever it is used, %s.…%s" (if is_own then String.concat "/" (List.tl path) ^ ".tes" else full) full (if is_own then ", and a type with pub stands alone" else "")
  (* The parser does not know which names of the library are cases. *)
  | _ -> error at "there are no lines with use; wherever it is used, write %s%s" (all names) (if List.exists is_type names && not is_own then "; a case stands behind its type instead, as in IOError.NotFound" else "")

let rec definition ?(pub = false) p =
  let at = pos p in
  match (peek p, (next p).token) with
  | LOWER ("pub" | "test" | "property"), (LOWER _ | UPPER _ | TEXT _) when pub ->
      error at "pub stands once, in front of a function, a type or a constant"
  | LOWER "pub", (LOWER _ | UPPER _) when (match (behind p 1).token with LOWER word -> is_root word | UPPER _ -> not (List.mem (behind p 2).token [ SIGN "."; SIGN "(" ]) | _ -> false) && (* fmt gives no name *) at.file <> "" && Filename.basename at.file <> "lib.tes" ->
      error at "only src/lib.tes says what a package offers; everywhere else pub stands in front of a definition"
  | LOWER "pub", LOWER word when is_root word -> (
      advance p;
      match at_root p with
      | Some (("self", m) as found) ->
          ignore (root p found);
          advance p;
          let name = match peek p with UPPER name -> advance p; name | _ -> lower p "a name of this file" in
          Offer { file = Some m; name; pos = at }
      | _ -> error at "pub offers what stands in a file of your own, as in pub self.report.total")
  | LOWER "pub", UPPER name when not (List.mem (behind p 2).token [ SIGN "."; SIGN "(" ]) ->
      advance p;
      (* pub, and the name on the next line: that begins something new. *)
      if peek p = END then fail p "a definition";
      stands_alone p (pos p) name;
      advance p;
      Offer { file = None; name; pos = at }
  | LOWER "pub", _ -> advance p; definition ~pub:true p
  | LOWER "use", LOWER _ -> advance p; no_use p ~pub at
  | LOWER "type", UPPER _ -> advance p; type_definition p ~pub at
  | LOWER "type", LOWER _ when p.library -> advance p; type_definition p ~pub at
  | LOWER "opaque", LOWER "type" ->
      if not pub then error at "opaque hides from other files what is in a type, so pub stands in front of it: pub opaque type";
      advance p;
      let at = pos p in
      advance p;
      type_definition ~opaque:true p ~pub at
  | LOWER "test", (LOWER _ | UPPER _ | TEXT _) -> advance p; test p at
  | LOWER "property", TEXT _ -> advance p; property p at
  | LOWER word, (LOWER _ | UPPER _) when List.mem word left_out -> error at "'%s' is not built yet" word
  | LOWER name, SIGN "(" -> advance p; func p ~pub at name
  | LOWER name, SIGN "." when p.library ->
      advance p;
      advance p;
      (* date.Date.parse *)
      let name = match peek p with UPPER typ -> advance p; expect p "."; name ^ "." ^ typ | _ -> name in
      func p ~pub at (name ^ "." ^ lower p "the name of a function")
  | LOWER name, _ ->
      advance p;
      let annotation = if accept p ":" then Some (typ p) else None in
      expect p "←";
      Constant { name; annotation; value = block p; pub; pos = at }
  | UPPER typ, SIGN "." when p.library ->
      advance p;
      advance p;
      func p ~pub at (typ ^ "." ^ lower p "the name of a function")
  | _ -> fail p "a definition"

and func p ~pub at name =
  let params, result, names = signature p in
  let where, uses, promises = clauses p names in
  p.arrow <- p.i;
  expect p "←";
  Function { name; params; result; where; uses; promises; body = block p; pub; pos = at }

(* One value of the type `owner` in a pattern: Cents(n), or (g: Goods). *)
let operand p =
  let at = pos p in
  let typed () =
    let name = pattern p in
    expect p ":";
    { name; ptype = Some (typ p) }
  in
  if is p "(" then match brackets p ")" typed with [ one ] -> one | _ -> error at "in these brackets stands one value with its type, as in (k: I64)"
  else
    match single_pattern p with
    | { p = PCase _ | PRecord _; _ } as name -> { name; ptype = None }
    | { p = PName name; _ } -> error at "give this value a type, as in (%s: I64)" name
    | _ -> error at "expected a case of this type, or a name with a type, as in (k: I64)"

let nothing_promised = { requires = []; validates = []; ensures = []; shrinks = None; results = [] }

(* What stands below the type `owner`. Its functions become definitions like all others, with the name of the type in front. *)
let rec below_type ?(pub = false) p ((owner, params) as own) =
  let at = pos p in
  let itself = { t = TName (owner, List.map (fun name -> { t = TName (name, []); tpos = at }) params); tpos = at } in
  let of_itself (param : param) = if param.ptype = None then { param with ptype = Some itself } else param in
  let unnamed name params result =
    if pub then error at "without pub: other files find this by the type";
    let where, uses, promises = if name = own_look then ([], [], nothing_promised) else clauses p [] in
    if uses <> [] || promises <> nothing_promised then error at "an operator is called wherever its sign stands, so behind it stands only 'where'; for anything else write a function";
    p.arrow <- p.i;
    expect p "←";
    Function { name = owner ^ "." ^ name; params = List.map of_itself params; result; where; uses; promises; body = block p; pub; pos = at }
  in
  let is_own (param : param) = match param.ptype with None -> true | Some { t = TName (name, _); _ } -> name = owner | Some _ -> false in
  let binary () =
    let a = operand p in
    let sign_at = pos p in
    let sign = match peek p with SIGN sign -> sign | _ -> "" in
    (match sign with
    | "+" | "-" | "×" | "÷" | "//" | "<" -> advance p
    | "=" | "≠" -> error sign_at "= compares all parts and cannot be changed"
    | ">" | "≤" | "≥" -> error sign_at "write the line for <; it gives >, ≤, ≥, sort, min and max as well"
    | _ -> fail p "an operator: + - × ÷ // or <");
    let b = operand p in
    let name = if sign = "//" then operator FloorDiv else sign in
    if not (is_own a || is_own b) then error at "one of the two sides is a %s" owner;
    if sign = "<" then
      if is_own a && is_own b then unnamed name [ a; b ] { t = TName ("Bool", []); tpos = at } else error at "< compares two values of type %s" owner
    else
      let result = if accept p "→" then typ p else itself in
      unnamed (if is_own a then name else from_right name) [ a; b ] result
  in
  match (peek p, (next p).token) with
  | LOWER "pub", _ when not pub -> advance p; below_type ~pub:true p own
  | LOWER "where", _ when (next p).token <> SIGN "(" -> error at "'where' below a type is not built yet"
  | LOWER ("validates" | "ensures" | "shrinks" as word), _ when (next p).token <> SIGN "(" -> error at "the rule of a type stands behind 'requires', not behind '%s'" word
  | LOWER name, SIGN "(" when name <> "_" -> advance p; func p ~pub at (owner ^ "." ^ name)
  | LOWER _, _ -> error at "only functions stand below a type; every other definition starts in the first column"
  | FORMAT [ PCode tokens ], _ ->
      advance p;
      let inner = { p with tokens; i = 0; indent = 0; from = -1; inside = false } in
      let value = if (match peek inner with LOWER _ -> true | _ -> false) && (next inner).token = END then { name = pattern inner; ptype = None } else operand inner in
      if peek inner <> END then fail inner "}";
      unnamed own_look [ value ] { t = TName ("String", []); tpos = at }
  | FORMAT _, _ -> error at "in front of the ← stands one value alone, as in f\"{value}\" ← …, and behind it the whole text"
  | (UPPER _ | INT _ | SIGN ("(" | "⟨" | "-")), _ when pub -> error at "without pub: other files find this by the type"
  | INT ((0L | 1L) as n), _ -> advance p; unnamed (Int64.to_string n) [] itself
  | INT _, _ -> error at "only 0 and 1 stand below a type; for another number write a function, as in ofCents(n: I64) → %s" owner
  | SIGN "-", _ ->
      advance p;
      let value = operand p in
      if is_own value then unnamed own_negative [ value ] itself else error at "behind this - stands a %s" owner
  | (UPPER _ | SIGN ("(" | "⟨")), _ -> binary ()
  | _ -> fail p "a function of this type"

(* requires 0 ≤ points ≤ most, below a record type. A function called requires has its bracket right behind the name. *)
let is_rule p = peek p = LOWER "requires" && not ((next p).token = SIGN "(" && (next p).glued)

let rule p =
  Not_in_tessera.form "requires below a type";
  let at = pos p in
  match clauses ~is_rule:true p [] with
  | [], [], ({ validates = []; ensures = []; shrinks = None; _ } as found) -> found.requires
  | _ -> error at "behind the rule of a type stands nothing else"

(* Those of `packages` that stand somewhere with a name behind them, as in markdown.Block, and where first. Such a word can also be a value of this file, and then the package only
   stands there for nothing. *)
let named_packages packages tokens =
  let found = Hashtbl.create 4 in
  let rec all tokens =
    (* uses fs.read, stdout *)
    let in_uses = ref false in
    let token i = if i >= 0 && i < Array.length tokens then tokens.(i).token else END in
    Array.iteri
      (fun i (lexeme : lexeme) ->
        (match lexeme.token with LOWER "uses" -> in_uses := true | LOWER _ | SIGN ("." | ",") -> () | _ -> in_uses := false);
        match (lexeme.token, token (i + 1), token (i + 2)) with
        | LOWER name, SIGN ".", LOWER own when !in_uses && List.mem (name ^ "." ^ own) effects -> ()
        | LOWER name, SIGN ".", (LOWER _ | UPPER _) when token (i - 1) <> SIGN "." && List.mem name packages -> if not (Hashtbl.mem found name) then Hashtbl.replace found name lexeme.at
        | FORMAT parts, _, _ -> List.iter (function PCode tokens -> all tokens | _ -> ()) parts
        | _ -> ())
      tokens
  in
  if packages <> [] then all tokens;
  List.sort compare (Hashtbl.fold (fun name (pos : pos) found -> (pos.line, pos.col, Package { name; pos }) :: found) found [])

(* Each definition with its tokens; of a function only those in front of the ←. `packages`: those of others that this file may name. *)
let parts ?(library = false) ?(placed = true) ?(packages = []) file text =
  let tokens = Lexer.read file text in
  let p = { tokens; i = 0; indent = 0; from = -1; inside = false; results = None; guards = 0; arrow = 0; library; placed; modules = (if library then modules else packages); named = ref []; is_named = Hashtbl.create 4; types = Hashtbl.create 16 } in
  (* `owner`: the type above, and the column of what stands below it, or 0 if nothing does so far. *)
  let rec go (owner : [ `Type of (string * string list) * int | `Second of string | `None ]) found =
    let { token; at; _ } = raw p in
    if token = END then
      let own = List.concat_map (function (RecordType { name; _ } | CaseType { name; _ } | Alias { name; _ }), _ -> [ name ] | _ -> []) found in
      let types = Hashtbl.fold (fun name pos all -> if List.mem name own then all else (pos, Type_named { name; pos }) :: all) p.types [] in
      let types = List.sort (fun ((a : pos), _) ((b : pos), _) -> compare (a.line, a.col) (b.line, b.col)) types in
      List.rev_append found (List.rev_map (fun (file, pos) -> (File { file; pos }, [||])) !(p.named) @ List.map (fun (_, one) -> (one, [||])) types @ List.map (fun (_, _, one) -> (one, [||])) (named_packages packages tokens))
    else
      let from = p.i in
      let one, owner =
        match owner with
        | _ when at.col = 1 -> (
            let one = within p 1 from (fun () -> definition p) in
            (match one with (Function { name; pos; _ } | Constant { name; pos; _ }) when is_root name -> root_alone pos name | _ -> ());
            match one with
            | RecordType { name; params; _ } | CaseType { name; params; _ } -> (`One one, `Type ((name, params), 0))
            | Alias { name; _ } -> (`One one, `Second name)
            | _ -> (`One one, `None))
        | `Type (_, column) when column > 0 && column <> at.col -> error at "all that stands below a type starts in the same column"
        | `Type ((name, _) as own, _) when is_rule p ->
            let rules = within p at.col from (fun () -> rule p) in
            (`Rules (name, rules), `Type (own, at.col))
        | `Type (name, _) -> (`One (within p at.col from (fun () -> below_type p name)), `Type (name, at.col))
        | `Second name -> error at "%s is a second name for a type, so nothing stands below it. For a type of its own write a case, as in type %s ← %s(…)" name name name
        | `None -> error at "a definition starts in the first column"
      in
      if not ((raw p).token = END || (raw p).first) then fail_end p;
      match one with
      | `One one ->
          let until = match one with Function _ -> p.arrow | _ -> p.i in
          go owner ((one, Array.sub tokens from (until - from)) :: found)
      | `Rules (name, rules) ->
          let there = ref false in
          let add = function
            | RecordType type_, line when type_.name = name -> there := true; (RecordType { type_ with rules = type_.rules @ rules }, Array.append line (Array.sub tokens from (p.i - from)))
            | other -> other
          in
          let found = List.map add found in
          if not !there then error at "a rule stands below a record type, since it calls the fields by their names, as in type %s ← ⟨…⟩" name;
          go owner found
  in
  go `None []

let program ?library ?placed ?packages file text = List.map fst (parts ?library ?placed ?packages file text)
