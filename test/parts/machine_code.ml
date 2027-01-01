(* What the object writer refuses, and frames that are larger than a page. *)

open Tessera
open Harness

(* The object writer looks at a function once, for what it gets. Without that, a mistake in clif.ml would become machine code. *)
let refused_text () =
  let head = "function local f#0\ncode\nfunction u0:0(i64) -> i64 tail {\nblock0(v0: i64):\n" in
  let said lines =
    match Build.link_text (head ^ lines) (Filename.concat folder "refused") with
    | () -> "it made a program"
    | exception Build.Failed why -> if Str.string_match (Str.regexp "the object writer failed:[^\000]*Verifier") why 0 then "refused" else why
  in
  check "a text with a wrong type is no machine code" ~got:(said "    v1 = bitcast.f64 v0\n    return v1\n}\n") ~wanted:"refused";
  (* clif.ml writes no imul, so reader.rs does not know it. Then Cranelift reads the function. *)
  let only_theirs = "    v2 = imul v0, v0\n    v1 = bitcast.f64 v2\n    return v1\n}\n" in
  let unknown = said only_theirs in
  check "the tests hear of what only Cranelift can read" ~got:(string_of_bool (Str.string_match (Str.regexp "the object writer failed:[^\000]*reader.rs does not know") unknown 0)) ~wanted:"true";
  Unix.putenv "TESSERA_OWN_READER" "0";
  check "nor one that only Cranelift can read" ~got:(said only_theirs) ~wanted:"refused";
  Unix.putenv "TESSERA_OWN_READER" "1";
  (* If this fails for a new instruction, everything still works, but slower: tell reader.rs of it. *)
  let program =
    "type Shape ← Dot | Circle(F64) | Box(F64, F64)\narea(s: Shape) → F64 ← match s\n  Dot → 0.0\n  Circle(r) → r × r × 3.0\n  Box(wide, high) → wide × high - 0.5\n\
     main(input: String) → String ←\n  n ← length(input)\n  shapes ← [Shape.Dot, Shape.Circle(F64.from(n)), Shape.Box(2.0, -sqrt(4.0) ÷ 3.0)]\n\
    \  f\"{sum(map(shapes, area))} {n × 3 - 7} {quotient(n, 3)} {floor(2.5)} {sort([n, 2])}\"\n"
  in
  match mistakes "forms.tes" program with
  | Error found -> check "a program with many forms" ~got:found ~wanted:"a good program"
  | Ok program ->
      let file = Filename.concat folder "forms.clif" in
      Build.write_file file (Clif.program (Lower.run program));
      let o = Build.execute (Filename.concat (Lazy.force Build.backend) "tessera-object") [ "--compare"; file ] in
      check "both readers of machine code find the same" ~got:(Str.global_replace (Str.regexp "^[0-9]+ functions") "N functions" (show o)) ~wanted:"N functions, 0 of them only for Cranelift's own reader\n(code 0)"

(* A function without an end whose frame has this size and which writes only to the lowest word of it. The stack has 4 MB in the checking mode and one page below
   it is guarded, so a frame that does not touch each page on its way down writes into other memory. The second call with 3 MB does so wherever the stack begins.
   Up to four pages are touched one by one, more of them in a loop. *)
let large_frames () =
  List.iter
    (fun size ->
      let base = Filename.concat folder (Printf.sprintf "frame%d" size) in
      Build.link_text
        (Printf.sprintf
           "function export tessera_entry\nfunction local deep#1\ncode\nfunction u0:0() -> i64 system_v {\n    sig0 = (i64) -> i64 tail\n    fn0 = colocated u0:1 sig0\n\
            block0:\n    v0 = iconst.i64 7\n    v1 = call fn0(v0)\n    return v1\n}\n\n\
            function u0:1(i64) -> i64 tail {\n    ss0 = explicit_slot %d, align = 8\n    sig0 = (i64) -> i64 tail\n    fn0 = colocated u0:1 sig0\n\
            block0(v0: i64):\n    v1 = stack_addr.i64 ss0\n    store notrap aligned v0, v1\n    v2 = call fn0(v0)\n    v3 = iadd v2, v0\n    return v3\n}\n"
           size)
        base;
      check (Printf.sprintf "too deep with a frame of %d bytes" size) ~got:(show (Build.execute ~check:true base [])) ~wanted:"stopped: calls are nested too deeply\n(code 101)")
    [ 16000; 30000; 3000000 ]

(* A loop has its F64 in registers for floats, and nothing in it goes there and back: that takes longer than an addition (notes/floats.md). Nobody would see it by what a program says. *)
let float_registers () =
  let program =
    "steps(xs: Array F64, i: I64, most: F64, before: F64, total: F64) → F64 ←\n  if i = length(xs) then total\n  else\n    other ← xs[length(xs) - 1 - i]\n    near ← if i > 2 then other else xs[i]\n\
    \    steps(xs, i + 1, most, xs[i], if before > most then total else total + near)\nmain(input: String) → String ← f\"{steps(map(words(input), w ↦ F64.from(length(w))), 0, 2.0, 0.0, 0.5)}\"\n"
  in
  match mistakes "floats.tes" program with
  | Error found -> check "floats in a loop" ~got:found ~wanted:"a good program"
  | Ok program ->
      let text = Clif.program (Lower.run program) in
      let from what text = match Str.search_forward (Str.regexp_string what) text 0 with at -> String.sub text at (String.length text - at) | exception Not_found -> "" in
      let own = List.hd (Str.split (Str.regexp "\n}") (from "; steps\n" text)) in
      let loop = from "\nblock1(" own in
      let head = List.hd (Str.split (Str.regexp ":\n") loop) in
      check "floats in a loop: what each round gets" ~got:(Str.global_replace (Str.regexp "v[0-9]+: ") "" (String.trim head)) ~wanted:"block1(i64, i64, f64, f64, f64)";
      check "floats in a loop: none comes out of another register" ~got:(from "bitcast.f64" loop) ~wanted:""

let () = part __FILE__ ~side:"small ones" (fun () -> refused_text (); large_frames (); float_registers (); good_file ~slow:true ~also_unknown:true "files/last_place.tes")
