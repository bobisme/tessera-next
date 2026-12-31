(* What guide/WRITING.md shows: its blocks of Tessera, the forms and results in its text and lists, and its table of what is not built yet. For parts/guide.ml. *)

type t = {
  blocks : string list list;  (** of Tessera, as lines *)
  lists : string list;  (** the lines of the other blocks: the library *)
  paragraphs : string list;  (** a point of a list is one of its own; without the table *)
  table : (string list * string list) list;  (** what is in backticks on the left and on the right *)
}

let contains text part = match Str.search_forward (Str.regexp_string part) text 0 with _ -> true | exception Not_found -> false
let blanks = Str.regexp "[ \n]+"
let squeezed text = Str.global_replace blanks " " text

(* What stands in backticks; it may go on in the next line. *)
let rec quoted text =
  match String.index_opt text '`' with
  | None -> []
  | Some i -> (
      match String.index_from_opt text (i + 1) '`' with
      | None -> []
      | Some j -> squeezed (String.sub text (i + 1) (j - i - 1)) :: quoted (String.sub text (j + 1) (String.length text - j - 1)))

let read text =
  let close now found = match now with [] -> found | lines -> String.concat "\n" (List.rev lines) :: found in
  let rec go shown now lines =
    match lines with
    | [] -> { shown with paragraphs = close now shown.paragraphs }
    | line :: rest when String.starts_with ~prefix:"```" line ->
        let rec inside found = function
          | "```" :: rest -> (List.rev found, rest)
          | line :: rest -> inside (line :: found) rest
          | [] -> failwith ("no end of the block " ^ line)
        in
        let block, rest = inside [] rest in
        let shown = { shown with paragraphs = close now shown.paragraphs } in
        if line = "```" then failwith "a block needs its language: tessera, or text for what is no program";
        go (if line = "```tessera" then { shown with blocks = block :: shown.blocks } else { shown with lists = List.rev_append block shown.lists }) [] rest
    | line :: rest when String.starts_with ~prefix:"| " line ->
        let row = match String.split_on_char '|' line with [ _; left; right; _ ] -> (quoted left, quoted right) | _ -> failwith ("a row of the table has two columns: " ^ line) in
        go { shown with table = row :: shown.table } now rest
    | "" :: rest -> go { shown with paragraphs = close now shown.paragraphs } [] rest
    | line :: rest when String.starts_with ~prefix:"- " line -> go { shown with paragraphs = close now shown.paragraphs } [ line ] rest
    | line :: rest -> go shown (line :: now) rest
  in
  let shown = go { blocks = []; lists = []; paragraphs = []; table = [] } [] (String.split_on_char '\n' text) in
  { blocks = List.rev shown.blocks; lists = List.rev shown.lists; paragraphs = List.rev shown.paragraphs; table = List.rev shown.table }

let starts_far_left line = line <> "" && line.[0] <> ' '

(* A block as a program. Outside of a test, `a ⇒ b` shows a result: here that is a line of a test. *)
let program lines =
  let shows = Str.regexp "\\(.*[^ ]\\) +⇒ \\(.*\\)$" and remark = Str.regexp "   *#.*$" in
  let step (top, checks, in_test) line =
    let first = starts_far_left line in
    let in_test = if first then String.starts_with ~prefix:"test " line || String.starts_with ~prefix:"property " line else in_test in
    if first && (not in_test) && Str.string_match shows line 0 then
      let left = Str.matched_group 1 line and right = Str.matched_group 2 line in
      (top, Printf.sprintf "  assert (%s) = %s" left (Str.replace_first remark "" right) :: checks, in_test)
    else (line :: top, checks, in_test)
  in
  let top, checks, _ = List.fold_left step ([], [], false) lines in
  String.concat "\n" (List.rev top @ if checks = [] then [] else "" :: "test \"as shown\"" :: List.rev checks)

(* The block without each definition or result that has one of `texts` in it, and without these lines. A text that is not there would hide nothing: that is a mistake. *)
let without texts ~single lines =
  (match List.filter (fun line -> not (List.exists (fun other -> String.trim other = line) lines)) single with [] -> () | gone -> failwith ("the block has no line " ^ String.concat ", " gone));
  let lines = List.filter (fun line -> not (List.mem (String.trim line) single)) lines in
  let step definitions line =
    match definitions with
    | first :: rest when not (starts_far_left line) -> (line :: first) :: rest
    | _ -> [ line ] :: definitions
  in
  let definitions = List.rev_map List.rev (List.fold_left step [] lines) in
  let has definition text = List.exists (fun line -> contains line text) definition in
  (match List.filter (fun text -> not (List.exists (fun d -> has d text) definitions)) texts with [] -> () | gone -> failwith ("the block has no " ^ String.concat ", " gone));
  List.concat (List.filter (fun definition -> not (List.exists (has definition) texts)) definitions)

(* Cuts "each item with the next one: pairs([1, 4]) ⇒ [(1, 4)], as in Rust" at the signs that stand in no brackets and in no text. *)
let pieces text =
  let n = String.length text in
  let at i part = i + String.length part <= n && String.sub text i (String.length part) = part in
  let rec skip i = if i >= n then n else if text.[i] = '\\' then skip (i + 2) else if text.[i] = '"' then i + 1 else skip (i + 1) in
  let rec go i from depth found =
    if i >= n then List.rev (String.sub text from (n - from) :: found)
    else if text.[i] = '"' then go (skip (i + 1)) from depth found
    else if text.[i] = '\'' && i + 2 < n && text.[i + 2] = '\'' then go (i + 3) from depth found
    else if List.exists (at i) [ "("; "["; "{"; "⟨" ] then go (i + 1) from (depth + 1) found
    else if List.exists (at i) [ ")"; "]"; "}"; "⟩" ] then go (i + 1) from (depth - 1) found
    else if depth = 0 && List.exists (at i) [ ", "; "; "; ": " ] then go (i + 2) (i + 2) 0 (String.sub text from (i - from) :: found)
    else go (i + 1) from depth found
  in
  go 0 0 0 []

(* The results in the text, `7 // 2 ⇒ 3`, and in the remarks of the lists, as lines of a test. `modules`: those that are not built. *)
let results shown ~modules =
  let remark line = match Str.bounded_split_delim (Str.regexp "\\(^\\| \\)# ") line 2 with [ _; said ] -> pieces said | _ -> [] in
  let arrow = Str.regexp " +⇒ +" and a_word = Str.regexp "[a-z]+$" in
  let one text =
    match Str.split arrow text with
    | [ left; right ] when not (Str.string_match a_word left 0 || List.exists (fun name -> String.starts_with ~prefix:("std." ^ name ^ ".") left) modules) -> Some (Printf.sprintf "  assert (%s) = %s" left right)
    | _ -> None
  in
  List.filter_map one (List.concat_map quoted shown.paragraphs @ List.concat_map remark shown.lists)

let modules text =
  let rec go i = match Str.search_forward (Str.regexp "std\\.\\([a-z]+\\)") text i with _ -> let name = Str.matched_group 1 text in let next = Str.match_end () in name :: go next | exception Not_found -> [] in
  List.sort_uniq compare (go 0)

(* All full names of values in the library, such as std.fs.chunks. A type in it has a capital letter, and std.fs.Kind.Folder is one of those. *)
let library_names text =
  let name = Str.regexp "std\\.[a-z]+\\.[a-z][A-Za-z0-9]*" in
  let rec go i = match Str.search_forward name text i with _ -> let one = Str.matched_string text in let next = Str.match_end () in one :: go next | exception Not_found -> [] in
  List.sort_uniq compare (go 0)

(* The forms that need a program. In a point of a list that says something about a length or a limit: all but single words. In the one about what the compiler knows: these too. *)
let forms shown =
  let about = Str.regexp "I64\\[\\|\\bDay\\b\\|[A-Z][A-Za-z0-9]*\\( [a-z]\\| [A-Z][A-Za-z0-9]*\\)* \\[\\|^\\[[a-z_][a-z_, +0-9]*\\]$" and a_word = Str.regexp "[A-Za-z0-9.]+$" in
  let is_about form = match Str.search_forward about form 0 with _ -> true | exception Not_found -> false in
  let one paragraph =
    let forms = quoted paragraph in
    if contains paragraph "**What the compiler knows about lengths:**" then forms
    else
      let is_point = String.starts_with ~prefix:"- " paragraph && List.exists is_about forms in
      List.filter (fun form -> is_about form || (is_point && not (Str.string_match a_word form 0))) forms
  in
  List.sort_uniq compare (List.concat_map one shown.paragraphs)

(* Does the form stand in this program? A single word as a word: `split` is no `splitWhen`. And `length(xs) - width` is not there if it goes on with `+ 1`. *)
let noted work =
  let known = Hashtbl.create 64 in
  fun key -> match Hashtbl.find_opt known key with Some found -> found | None -> let found = work key in Hashtbl.replace known key found; found

(* Each form is asked of each program. *)
let squeezed_once = noted squeezed
let pattern =
  noted (fun form ->
      if Str.string_match (Str.regexp "[A-Za-z0-9.]+$") form 0 then Str.regexp ("\\b" ^ Str.quote form ^ "\\b") else Str.regexp (Str.quote form ^ "\\( ?$\\| ?[^ +]\\)"))

let stands_in program form = match Str.search_forward (pattern form) (squeezed_once program) 0 with _ -> true | exception Not_found -> false

(* The names of guide.txt: "not built, `A`, `B`: NAME", "until then: NAME", "block `FIRST LINE`", "rest of block `FIRST LINE`", or "`FORM`, `FORM`". *)
type entry = { name : string; not_built : string list; until_then : bool; block : string option; rest : bool; program : string; wanted : string }

let entry (name, program, wanted) =
  let behind prefix text = if String.starts_with ~prefix text then Some (String.sub text (String.length prefix) (String.length text - String.length prefix)) else None in
  let rec items text =
    match String.index_from_opt text 1 '`' with
    | Some j when text.[0] = '`' -> (
        let item = String.sub text 1 (j - 1) and rest = String.sub text (j + 1) (String.length text - j - 1) in
        match (behind ", " rest, behind ": " rest) with
        | Some more, _ -> let found, name = items more in (item :: found, name)
        | None, Some name -> ([ item ], name)
        | None, None -> failwith ("guide.txt: " ^ text))
    | _ -> failwith ("guide.txt: " ^ text)
  in
  let not_built, said = match behind "not built, " name with Some text -> items text | None -> ([], name) in
  let block = Str.regexp "\\(rest of \\)?block `\\(.*\\)`$" in
  let block, rest = if Str.string_match block said 0 then (Some (Str.matched_group 2 said), String.starts_with ~prefix:"rest of " said) else (None, false) in
  { name; not_built; until_then = String.starts_with ~prefix:"until then: " name; block; rest; program; wanted }

(* Is one of these messages, `LINE:COLUMN: …`, about a definition with this form in it? If not, the program is refused for something else. *)
let is_about form ~program messages =
  let lines = String.split_on_char '\n' program in
  let definition n =
    let before = List.filteri (fun i _ -> i < n) lines and behind = List.filteri (fun i _ -> i >= n) lines in
    let rec back = function line :: rest -> if starts_far_left line then [ line ] else line :: back rest | [] -> [] in
    let rec on = function line :: rest when not (starts_far_left line) -> line :: on rest | _ -> [] in
    String.concat "\n" (List.rev (back (List.rev before)) @ on behind)
  in
  let number = Str.regexp "\\([0-9]+\\):[0-9]+: " in
  List.exists (fun message -> Str.string_match number message 0 && stands_in (definition (int_of_string (Str.matched_group 1 message))) form) (String.split_on_char '\n' messages)

(* The program of an entry, with `shown` where the line … stands. *)
let filled entry shown =
  let lines = String.split_on_char '\n' entry.program in
  if List.mem "…" lines then String.concat "\n" (List.map (fun line -> if line = "…" then shown else line) lines) else entry.program

(* The lines "without TEXT", a definition, and "without the line LINE" in front of the program of the rest of a block. *)
let left_out entry =
  let part prefix lines =
    let of_line line = if String.starts_with ~prefix line then Either.Left (String.sub line (String.length prefix) (String.length line - String.length prefix)) else Right line in
    List.partition_map of_line lines
  in
  let single, lines = part "without the line " (String.split_on_char '\n' entry.program) in
  let texts, lines = part "without " lines in
  (texts, single, { entry with program = String.concat "\n" lines })
