(* What tessera run says to a main that it cannot start: is that a program, once it is pasted? *)

open Tessera
open Harness

let cases =
  [
    ("main() → String ← \"a\"", "", "a\n(code 0)");
    ("main() → I64 ← 3", "", "3\n(code 0)");
    ("main() → Result String String ← Err(\"no\")", "", "no\n(code 1)");
    ("main() → Result (Array I64) (std.cli.Exit | IOError)\n  uses args\n  ← if std.cli.args() = [] then Err(std.cli.exit(3, \"none\")) else Ok([])", "", "none\n(code 3)");
    ("main(input: String) → Result String String ← Ok(input)", "b", "b(code 0)");
    ("main(input: String) → Result Unit String\n  uses stdout\n  ← mapErr(std.io.print(input), why ↦ f\"{why}\")", "b", "b\n(code 0)");
    ("main(input: String) → Array String ← lines(input)", "b\nc", "[\"b\", \"c\"](code 0)");
    ("main(n: I64) → Array I64 ← if n = 0 then [] else [n, ..main(n - 1)]", "2", "[2, 1](code 0)");
    ("main(ns: Array I64) → I64 ← sum(ns)", "[1, 2]", "3(code 0)");
    ("type P ← ⟨x: I64⟩\nanswer ← 1\nmain(a: I64, b: P) → I64 ← a + b.x + answer", "[1, {\"x\": 2}]", "4(code 0)");
  ]

let is_good text = match mistakes "other.tes" text with Ok program -> Lower.can_run program | Error _ -> false

(* The name that the old one gets, and what stands in front of it. *)
let pasted said text =
  match Str.bounded_split (Str.regexp_string ":\n\n") said 2 with
  | [ words; wrapper ] when Str.string_match (Str.regexp ".*Call this one \\([A-Za-z]+\\)") words 0 -> wrapper ^ "\n" ^ Mains.renamed (Str.matched_group 1 words) text
  | _ -> ""

let command check tessera file =
  List.iter
    (fun (text, input, wanted) ->
      match mistakes "other.tes" text with
      | Error why -> check text ~got:why ~wanted:""
      | Ok program ->
          let new_one = pasted (Mains.advice ~is_good (Hashtbl.find program.functions "main") text) text in
          let got = match mistakes "other.tes" new_one with Ok program when Hashtbl.mem program.functions "main" -> show (Eval.run_main program input) | Ok _ -> "no wrapper" | Error why -> why in
          check ("pasted: " ^ text) ~got ~wanted)
    cases;
  (* A function cannot be read from a text, nor printed, and an Err would look like a success. *)
  List.iter
    (fun text ->
      match mistakes "other.tes" text with
      | Ok program -> check ("without a wrapper: " ^ text) ~got:(Mains.advice ~is_good (Hashtbl.find program.functions "main") text) ~wanted:(Mains.forms ^ "\n")
      | Error why -> check ("without a wrapper: " ^ text) ~got:why ~wanted:"")
    [ "main(f: I64 → I64) → I64 ← f(1)"; "main() → I64 → I64 ← x ↦ x"; "main() → Result (Result I64 String) String ← Ok(Err(\"a\"))"; "main() → Option (Result I64 String) ← Some(Err(\"a\"))" ];
  Build.write_file file "main() → String ← \"a\"\n";
  tessera [ "core"; file ]
    ~wanted:(file ^ ":1:1: " ^ Mains.forms ^ ". Call this one answer, and write in front of it what stands here:\n\nmain() → Result Unit IOError\n  uses stdout\n  ← std.io.print(answer())\n(code 1)")
