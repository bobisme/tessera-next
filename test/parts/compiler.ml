(* The compiler in Tessera, programs/compiler: its lexer, parser and types against those in OCaml. *)

open Tessera
open Harness

(* The lexer in Tessera on small pieces, against the one in OCaml. `./check tokens` compares far more. *)
let compiler = "../programs/compiler/src/main.tes"

let token_files =
  List.mapi
    (fun i text -> (Printf.sprintf "piece %d" i, text))
    [
      "a ← 2*x\nf\"n {a}\"\n"; "# only a comment"; " \r\n\n  é"; "x_1 A if ..=..<..//==!=<=>=<-->=>|->|";
      "1 1_000 1.5 1..2 1.a 007 2e3 2.5E-3 1e400"; "9223372036854775808 9223372036854775807"; "9223372036854775809"; "1e+"; "999999999999990.25 -999999999999990.75 0.5 2.5 0.1 4.9e-324 1e16 123456789012345680.0 1e-5";
      "\"a\\n\\t\\r\\0\\\\\\\"\\'日\" 'a' '\\'' '\"' '\\\\'"; "\"a\n"; "\"\\x\""; "'ab'"; "'"; "'\\"; "'\n'"; "\"\000\""; "a \000"; "\tx";
      "f\"a {{b}} {f\"{x} \"} {{ {[{1}, {2}]}\" {}}"; "f\"}\""; "f\"{a"; "f\"{a\n}\""; "f\"a"; "a +- 1"; "a &"; "2²"; "€"; "f\"{\t}\"";
      "← → ⇒ ↦ ⟨ ⟩ ≠ ≤ ≥ × ÷ ∧ ∨ ¬ ∈ ∉ ( ) [ ] { } , : . + - * / = < > | ? if then else match for in is with and or not true false assert";
    ]

(* For the parser: a program with every kind of node, and the mistakes that the damaged pieces of `./check tree` hardly meet. *)
let tree_files =
  List.mapi
    (fun i text -> (Printf.sprintf "tree %d" i, text))
    [
      Build.read_file "files/every_node.txt"; "a ← match b\n  1..<-9223372036854775808 → 1"; "a ← match b\n  [..c, 1, ..d] → 1"; "property \"p\"\n  for a: I64\n    assert a\n  for b: I64\n    assert b";
      "test 1"; "f(a: I64) → I64\n  requires a +\n  b, c\n  ← a"; "a ← (b\n  c)"; "a ← ⟨b, ..c⟩"; "a ← ⟨.., b⟩"; "a ← ⟨..b, ..⟩"; "a ← ⟨..b, ..c⟩"; "a ← f\"{b c}\""; "a ← b is not Some(c)"; "a ← b is c";
      "type A ← B | C < D"; "type A ← B as \"\""; "type A ← B(I64) as \"b\""; "a ←\n  for b in c\n    d ← b\n  d"; "a ←\n  b ← 1"; "a ←\n  (b, c) ← 1"; "a ←\n  for b in c\n    b"; "a ← if b then c\nelse d\n e"; "x ← a.9223372036854775807";
      "type A ← ⟨\"\": I64⟩"; "a ← b.\"\""; "a ← ⟨\"b\"⟩"; "a ← match b\n  ⟨\"c\"⟩ → 1"; "a ← (b).fromJson"; "a ← (b.c).fromJson"; "a ← (B c, d).fromJson"; "a ← b → (C).fromJso()"; "a ← date.b";
      "f(a: I64) → I64 where toJson(a) → I64 ← 1"; "f(a: I64) → I64 where toJson(a) String ← 1"; "f(a: I64) → I64 where shown(a) → String ← 1"; "f(a: I64) → I64 where toJson ← 1";
      "a ← match b\n  [.., 1, ..] → 1"; "a ← match b\n  [..c, ..] → 1"; "a ← match b\n  [..1] → 1"; "a ← match b\n  1.50 → 1";
      "a ← b[]"; "a ← b[](c)"; "a ← b[][].c?.d"; "a ← b []"; "a ← b .c [0]"; "a ← b(.c [0])"; "a ← b → .c"; "a ← b[1, 2]"; "a ← .1.0"; "a ← ."; "a ← (b)\n- c"; "a ← (x ↦\n  y ↦\n    b, c)";
      "type A ← A (I64)"; "type A ← B (I64)\n  | C"; "type A ← B (I64) < C"; "type A ← B (I64) C";
      "a ←\n    b ← if c then d\n  else e\n    b"; "a ← match b\n  - c\n  1 → 2"; "a ← b → c(1, 2, _)";
      "f(a: I64) → I64\n  ensures\n    Some([b, ..]) → f(b → c)\n      → d\n    (_, 1) → a\n  requires a\n  ensures b → c\n  ← a"; "f(a: I64) → I64 ensures\n  Ok(b) → b\n  ← a";
      "f(a: I64) → I64\n  ensures Ok(b) → b\n  ← a"; "f(a: I64) → I64\n  ensures\n  None → b\n  ← a"; "f(a: I64) → I64\n  ensures\n    b → a\n    a\n  ← a";
      "f(a: I64) → I64\n  ensures\n    b if a → a\n  ← a"; "f(a: I64) → I64\n  ensures\n    b → a else c\n  ← a"; "f(a: I64) → I64\n  ensures\n    b → a, c\n  ← a";
      "f(a: I64) → I64\n  ensures\n    [b → c]\n  ← a"; "a ← - 1 - 1"; "a ← (b ↦\n  c ↦\n    d ← (1)\n    d, e)";
    ]

(* A mistake in there would hide all the rest of it, since both parsers would print the same message. *)
let () = if (Trees.of_text (snd (List.hd tree_files))).code <> 0 then failwith "files/every_node.txt has a mistake"

(* As a file of the library. *)
let library_files = [ ("library 0", "pub type date.Date ← ⟨day: I64⟩\npub date.Date.parse(text: String) → date.Date ← ?\nfs.read(a: I64) → I64 ← a\nArray.first(xs: Array a) → a ← xs[0]\n") ]

(* For the types: every kind of step, and a few files of `./check types`. *)
let step_files = List.map (fun name -> (name, Build.read_file ("files/" ^ name))) [ "steps_all.txt"; "steps_12.txt"; "steps_16.txt"; "steps_26.txt" ]

let compiler_cases =
  ([], "usage: compiler tokens FILE, compiler tree FILE, compiler library FILE or compiler types FILE\n(code 2)")
  :: ([ "tree"; "nothing" ], "reading nothing: NotFound\n(code 1)")
  :: List.map (fun (name, text) -> ([ "tokens"; name ], show (Tokens.of_text text))) token_files
  @ List.map (fun (name, text) -> ([ "tree"; name ], show (Trees.of_text text))) tree_files
  @ List.map (fun (name, text) -> ([ "library"; name ], show (Trees.of_text ~library:true text))) library_files
  @ List.filter_map
      (fun (name, text) ->
        let wanted = Steps.of_text text in
        if !Steps.new_from = None then Some ([ "types"; name ], show wanted) else (Printf.printf "%s: not compared, it has a form that is new in OCaml\n" name; None))
      step_files

let compiler_with_words () =
  let files = token_files @ tree_files @ library_files @ step_files in
  (* Its own tests as well, from the same checked program: to check these 3,400 lines costs 0.3 G. To make the machine code of all of them twice, once with `main`
     and once with the tests, costs 0.6 G more: so after an edit only the evaluator runs them, and the cases below: natively those are
     0.8 G more, and nearly all that they find is found by the programs of `natively` in good.ml too. *)
  let checked = mistakes compiler (Build.read_file compiler) in
  good_file compiler ~checked ~slow_native:true ~others:[ "lexer.tes"; "syntax.tes"; "parser.tes"; "tree.tes"; "types.tes"; "fit.tes"; "steps.tes"; "scope.tes"; "typed.tes" ];
  (* Random steps, 0.4 G in the evaluator. steps_all.txt has every kind of step. *)
  let slow_words = function [ "types"; name ] -> name <> "steps_all.txt" | _ -> false in
  with_files files @@ fun where -> words where compiler ~checked ~slow_native:true ~slow_words ~words_files:files compiler_cases ""

let () = part __FILE__ compiler_with_words
