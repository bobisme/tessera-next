(* Texts for comparisons: all .tes files, the programs of test/refused, and damaged pieces of them. *)

open Tessera

let rec files folder =
  let inside name =
    let path = Filename.concat folder name in
    if name.[0] = '.' || List.mem name [ "_build"; "target"; "node_modules" ] then []
    else if Sys.is_directory path then files path
    else if Filename.check_suffix name ".tes" then [ path ]
    else []
  in
  List.concat_map inside (List.sort compare (Array.to_list (Sys.readdir folder)))

(* Where a mistake is likely. *)
let signs =
  [ "\""; "'"; "f\""; "{"; "}"; "{{"; "}}"; "\\"; "\\n"; "\t"; "\r"; "\n"; " "; "&"; "@"; "±"; "²"; "∑"; "+-"; "|->"; "..="; "..<"; "."; "/"; "1e"; "1e400"; "1.5e-3";
    "4.9e-324"; "1_0"; "_"; "9223372036854775807"; "9223372036854775808"; "9223372036854775809"; "99999999999999999999999"; "0.1"; "1."; ".5"; "007"; "1E+5"; "≤"; "∉";
    "é"; "日"; "😀"; "#"; "~"; "$"; "\000"; "\127"; "f\"a {f\"{b}\"} c\""; "'a'"; "'\\''"; "'\\0'"; "'\n'"; "f\"{"; "\"}"; "if"; "A"; "z" ]

(* The same for the parser. *)
let phrases =
  [ " "; "\n"; "\n  "; "\n    "; ", "; ")"; "("; "["; "]"; "⟨"; "⟩"; ".."; "..old, "; "|"; " | "; "<"; ":"; ": I64"; " ← "; "←"; " → "; "→"; " ⇒ "; "↦"; "x ↦ "; "(a, b) ↦ ";
    "("; "?"; "[]"; "[].price"; "[0]"; ".price"; ".0"; "x.y[][].z"; "[]("; "-"; " - "; "-1"; "+ "; " × "; "÷"; "//"; "="; " ≠ "; " < b < "; " ∧ "; " or "; " and "; "not "; "¬"; " is "; " is not "; " is Some(x)"; " in "; " ∉ "; " not in ";
    "if "; " then "; " else "; "\n  else "; "match x"; "match x\n    1 → 2\n"; "for x in xs\n"; "for "; "guard "; "guard a else b\n"; "\n  guard a else b\n  "; "guard"; "assert "; "test "; "test \"a\"\n  "; "property \"p\"\n  for x: I64\n    ";
    "type A ← "; "type "; "pub "; "use "; "use std.fs\n"; "use std.io (print)\n"; "opaque "; "a: "; "A⟨"; "..old, a.b: "; "Row⟨name: \"a\"⟩"; "⟨..⟩"; "\nx ← 1\n"; "\n  y ← 2\n  "; "\nf(a: I64) → I64 ← a\n"; "where Ord a ";
    " uses stdout "; "\n  ensures\n    Some(i) → i > 0\n    None → a < 1\n"; "\n  ensures\n"; "    _ → true\n"; " ensures Some(i) → a "; " requires a > 0 "; " ensures a > 0 "; " validates a > 0 else 1 "; " shrinks a "; " as \"a\""; " as "; "fs.readText"; "fs."; "io.Failed"; ".0"; ".name"; ".";
    "1..=2"; "1..<2"; "_"; "(_, "; ", _)"; "f(_, 1)"; "a"; "A"; "Some(a)"; "A.b"; "1"; "2.5"; "\"t\""; "'c'"; "f\"{a}\""; "f\"{\""; "f\"{a b}\""; "9223372036854775808"; "-9223372036854775808"; "true"; "go(i: I64) → I64 ← i\n" ]

let pick options = options.(Random.int (Array.length options))

(* Only valid UTF-8, since Tessera reads nothing else: cut and changed at whole characters. *)
let rec whole text i = if i < String.length text && Char.code text.[i] land 0xC0 = 0x80 then whole text (i + 1) else i

let change pieces text =
  let i = whole text (Random.int (String.length text + 1)) in
  let behind = if Random.int 3 = 0 then whole text (min (String.length text) (i + 1 + Random.int 3)) else i in
  String.sub text 0 i ^ (if behind > i && Random.bool () then "" else pick (Array.of_list pieces)) ^ String.sub text behind (String.length text - behind)

let rec times n f x = if n = 0 then x else times (n - 1) f (f x)

let damaged pieces texts =
  let text = pick texts in
  let from = whole text (Random.int (String.length text + 1)) in
  let until = whole text (min (String.length text) (from + pick [| 5; 50; 400; 4000 |])) in
  times (pick [| 1; 1; 2; 4 |]) (change pieces) (String.sub text from (until - from))

(* From the start of a line to the start of another one that is as far in or less: often a definition or a block, so that a mistake can
   stand anywhere in it. *)
let indent line = let rec go i = if i < String.length line && line.[i] = ' ' then go (i + 1) else i in go 0

(* The place in front of or behind a word or a sign. *)
let edges text =
  let kind c = match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> 0 | ' ' -> 1 | '\n' -> 2 | c when Char.code c >= 0x80 -> 3 | _ -> 4 in
  List.filter (fun i -> i = 0 || kind text.[i] <> kind text.[i - 1] || kind text.[i] = 4) (List.init (String.length text) Fun.id)

let damaged_definition pieces texts =
  let lines = Array.of_list (String.split_on_char '\n' (pick texts)) in
  let n = Array.length lines in
  let starts = List.filter (fun i -> lines.(i) <> "" && indent lines.(i) = 0 && lines.(i).[0] <> '#' && lines.(i).[0] <> ')') (List.init n Fun.id) in
  if starts = [] then damaged pieces texts
  else
    let from = pick (Array.of_list starts) in
    let until = Option.value (List.find_opt (fun i -> i > from) starts) ~default:n in
    let text = String.concat "\n" (Array.to_list (Array.sub lines from (until - from))) ^ "\n" in
    let edit text =
      match edges text with
      | [] -> text
      | all ->
          let all = Array.of_list all in
          let i = Random.int (Array.length all) in
          let at = all.(i) in
          let next = if i + 1 < Array.length all then all.(i + 1) else String.length text in
          let piece () = if Random.bool () then pick (Array.of_list pieces) else let j = Random.int (Array.length all) in String.sub text all.(j) ((if j + 1 < Array.length all then all.(j + 1) else String.length text) - all.(j)) in
          let new_, behind = match Random.int 3 with 0 -> ("", next) | 1 -> (piece (), next) | _ -> (piece (), at) in
          String.sub text 0 at ^ new_ ^ String.sub text behind (String.length text - behind)
    in
    times (pick [| 0; 1; 1; 1; 2 |]) edit text

(* files: name and text; none: the program stands in the file `name`, with others beside it. *)
type program = { name : string; files : (string * string) list }

let main = "main.tes"

let write folder program =
  Build.make_folder folder;
  List.iter (fun (name, text) -> Build.write_file (Filename.concat folder name) text) program.files

let remove folder program =
  List.iter (fun (name, _) -> Sys.remove (Filename.concat folder name)) program.files;
  Unix.rmdir folder

(* The first file is main.tes, each of the others stands behind === and its name. *)
let split text =
  let step (name, lines, found) line =
    if String.starts_with ~prefix:"=== " line then (String.sub line 4 (String.length line - 4), [], (name, lines) :: found) else (name, line :: lines, found)
  in
  let name, lines, found = List.fold_left step (main, [], []) (String.split_on_char '\n' text) in
  let text i lines = String.concat "\n" (List.rev lines) ^ if i = List.length found then "" else "\n" in
  List.mapi (fun i (name, lines) -> (name, text i lines)) (List.rev ((name, lines) :: found))

(* The programs of test/refused, which have nearly every message: each stands between a line with == and one with --. *)
let refused () =
  let of_file path =
    let blocks = Str.split (Str.regexp "^== ") (Build.read_file path) in
    List.mapi
      (fun i block ->
        let lines = List.tl (String.split_on_char '\n' block) in
        let rec code = function line :: rest when not (String.starts_with ~prefix:"-- " line) -> line :: code rest | _ -> [] in
        (Printf.sprintf "%s, program %d" path (i + 1), String.concat "\n" (code lines) ^ "\n"))
      blocks
  in
  List.concat_map (fun name -> of_file (Filename.concat "refused" name)) (List.sort compare (Array.to_list (Sys.readdir "refused")))

(* The files of the program that begins with this one, if they are small together: whoever checks one of its files checks all that it uses. *)
let small_program path =
  let text = Build.read_file path in
  let { Files.texts; mistakes; _ } = Files.load ~read:Build.try_read path text in
  let files = List.map (fun (own, text) -> ((if own = path then main else Filename.basename own), text)) texts in
  let bytes = List.fold_left (fun sum (_, text) -> sum + String.length text) 0 files in
  if mistakes <> [] || List.length files = 1 || bytes > 12_000 || List.length (List.sort_uniq compare (List.map fst files)) < List.length files then None else Some files

(* A whole program with a little damage in one of its files: most of its definitions stay as they are, so a type checker gets far. A smaller part of a large file, with the
   definitions that stand in front of it. *)
let damaged_program pieces programs =
  let files = pick programs in
  let files = match files with [ (name, text) ] when String.length text >= 12_000 -> [ (name, damaged_definition [ "" ] [| text |]) ] | _ -> files in
  let chosen, text = pick (Array.of_list files) in
  (* Often another word of the same program: a name for a name, a type for a type. *)
  let source = String.concat "\n" (List.map snd files) in
  let words = lazy (Array.of_list (edges source)) in
  let some_word () =
    let all = Lazy.force words in
    let i = Random.int (Array.length all) in
    String.sub source all.(i) ((if i + 1 < Array.length all then all.(i + 1) else String.length source) - all.(i))
  in
  let edit text =
    match edges text with
    | [] -> text
    | all ->
        let all = Array.of_list all in
        let i = Random.int (Array.length all) in
        let same_kind a b = a <> "" && b <> "" && (Char.lowercase_ascii a.[0] = a.[0]) = (Char.lowercase_ascii b.[0] = b.[0]) && (Char.code (Char.lowercase_ascii a.[0]) >= 97) = (Char.code (Char.lowercase_ascii b.[0]) >= 97) in
        let old = String.sub text all.(i) ((if i + 1 < Array.length all then all.(i + 1) else String.length text) - all.(i)) in
        let rec other n = let one = some_word () in if n = 0 || (same_kind old one && one <> old) then one else other (n - 1) in
        let new_ = match Random.int 8 with 0 -> "" | 1 -> pick (Array.of_list pieces) | 2 -> pick [| "1"; "2.5"; "true"; "\"t\""; "()"; "None"; "[]"; "(1, 2)" |] | _ -> other 30 in
        String.sub text 0 all.(i) ^ new_ ^ String.sub text (all.(i) + String.length old) (String.length text - all.(i) - String.length old)
  in
  (* Nearly always one that the parser takes, since its messages are compared elsewhere. *)
  let is_good text = match Parser.program "" text with _ -> true | exception Syntax.Mistake _ -> false in
  let rec go tries = let found = times (pick [| 1; 1; 1; 2; 3 |]) edit text in if tries = 0 || is_good found then found else go (tries - 1) in
  let damaged = go 12 in
  List.map (fun (name, text) -> (name, if name = chosen then damaged else text)) files
