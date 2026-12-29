(* The lexer and the parser in Tessera against those in OCaml: for all .tes files, and for damaged pieces of them.

   compare_tokens tokens|tree|library SEED COUNT FOLDER   the files stand somewhere in this folder
   compare_tokens tokens|tree|library FILE                only prints what OCaml finds in it *)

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
    "("; "?"; "-"; " - "; "-1"; "+ "; " × "; "÷"; "//"; "="; " ≠ "; " < b < "; " ∧ "; " or "; " and "; "not "; "¬"; " is "; " is not "; " is Some(x)"; " in "; " ∉ "; " not in ";
    "if "; " then "; " else "; "\n  else "; "match x"; "match x\n    1 → 2\n"; "for x in xs\n"; "for "; "guard "; "guard a else b\n"; "\n  guard a else b\n  "; "guard"; "assert "; "test "; "test \"a\"\n  "; "property \"p\"\n  for x: I64\n    ";
    "type A ← "; "type "; "pub "; "use "; "use std.fs\n"; "use std.io (print)\n"; "opaque "; "a: "; "\nx ← 1\n"; "\n  y ← 2\n  "; "\nf(a: I64) → I64 ← a\n"; "where Ord a ";
    " uses stdout "; "\n  ensures\n    Some(i) → i > 0\n    None → a < 1\n"; "\n  ensures\n"; "    _ → true\n"; " ensures Some(i) → a "; " requires a > 0 "; " ensures a > 0 "; " validates a > 0 else 1 "; " shrinks a "; " as \"a\""; " as "; "fs.readText"; "fs."; "io.Failed"; ".0"; ".name"; ".";
    "1..=2"; "1..<2"; "_"; "a"; "A"; "Some(a)"; "A.b"; "1"; "2.5"; "\"t\""; "'c'"; "f\"{a}\""; "f\"{\""; "f\"{a b}\""; "9223372036854775808"; "-9223372036854775808"; "true"; "go(i: I64) → I64 ← i\n" ]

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

(* At most four processes at a time. *)
let workers = 4

let compare_all what seed count folder =
  let pieces = if what = "tokens" then signs else phrases @ phrases @ signs in
  let ocaml text = match what with "tokens" -> Tokens.of_text text | _ -> Trees.of_text ~library:(what = "library") text in
  Random.init seed;
  let whole = List.map (fun path -> (path, Build.read_file path)) (files folder) in
  let small = refused () in
  let texts = Array.of_list (List.filter (fun text -> text <> "") (List.map snd (whole @ small))) in
  let cases = Array.of_list (whole @ small @ List.init count (fun i -> (Printf.sprintf "damaged %d" i, (if what = "tokens" || i mod 4 = 0 then damaged else damaged_definition) pieces texts))) in
  let own = Filename.temp_dir "tessera-tokens" "" in
  let command = Filename.concat own "tokens" in
  (* Not the copy in _build: dune renews that one only for the tests. *)
  let source = Filename.concat folder "programs/compiler/src/main.tes" in
  (match Files.program ~read:Build.try_read source (Build.read_file source) with
  | Ok program, _ -> Build.link (Lower.run program) command
  | Error ((at, message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" at.file at.line at.col message)
  | Error [], _ -> assert false);
  flush_all ();
  let worker n =
    match Unix.fork () with
    | 0 ->
        let file = Filename.concat own (string_of_int n) in
        let differ = ref 0 in
        Array.iteri
          (fun i (name, text) ->
            if i mod workers = n then (
              Build.write_file file text;
              let wanted = ocaml text and got = Build.execute command [ what; file ] in
              if got <> wanted then (
                incr differ;
                if !differ <= 3 then (
                  let show (o : Eval.outcome) = Printf.sprintf "%s%s(code %d)" o.out o.err o.code in
                  let a = String.split_on_char '\n' (show wanted) and b = String.split_on_char '\n' (show got) in
                  let rec first = function x :: a, y :: b -> if x = y then first (a, b) else (x, y) | x :: _, [] -> (x, "nothing") | [], y :: _ -> ("nothing", y) | [], [] -> ("", "") in
                  let x, y = first (a, b) in
                  Printf.printf "%s: OCaml %S, Tessera %S\n  in %S\n%!" name x y (if String.length text > 500 then "a long text" else text)))))
          cases;
        Sys.remove file;
        Unix._exit (if !differ > 0 then 1 else 0)
    | pid -> pid
  in
  let pids = List.init workers worker in
  let ended = List.map (fun pid -> snd (Unix.waitpid [] pid)) pids in
  let good = List.for_all (fun how -> how = Unix.WEXITED 0) ended in
  Sys.remove command;
  Unix.rmdir own;
  let mistakes = Array.fold_left (fun n (_, text) -> if (ocaml text).code = 0 then n else n + 1) 0 cases in
  Printf.printf "%s: %d files, %d refused programs and %d damaged pieces, %d of them with a mistake: %s\n" what (List.length whole) (List.length small) count mistakes (if good then "all the same" else "NOT the same");
  (* What nobody has compared: a message that never came. *)
  if Sys.getenv_opt "TESSERA_MESSAGES" <> None then (
    let seen = Hashtbl.create 100 in
    let count text = Hashtbl.replace seen text (1 + Option.value (Hashtbl.find_opt seen text) ~default:0) in
    let without_place line = match String.index_opt line ' ' with Some i when String.contains (String.sub line 0 i) ':' -> String.sub line (i + 1) (String.length line - i - 1) | _ -> line in
    Array.iter
      (fun (_, text) ->
        let o = ocaml text in
        if o.code = 0 then List.iter (fun line -> match String.split_on_char ' ' (without_place (String.trim line)) with "pub" :: word :: _ | word :: _ -> count ("node " ^ word) | [] -> ()) (String.split_on_char '\n' o.out)
        else count (List.hd (String.split_on_char '\n' (Str.global_replace (Str.regexp "found .*") "found" (without_place o.err)))))
      cases;
    List.iter (fun (text, n) -> Printf.printf "%7d %s\n" n text) (List.sort compare (List.of_seq (Hashtbl.to_seq seen))));
  if not good then exit 1

let () =
  match Array.to_list Sys.argv with
  | [ _; what; seed; count; folder ] -> compare_all what (int_of_string seed) (int_of_string count) folder
  | [ _; what; file ] ->
      let text = Build.read_file file in
      let found = if what = "tokens" then Tokens.of_text text else Trees.of_text ~library:(what = "library") text in
      print_string found.out;
      prerr_string found.err;
      exit found.code
  | _ -> prerr_endline "compare_tokens tokens|tree|library SEED COUNT FOLDER, or the same with FILE"; exit 2
