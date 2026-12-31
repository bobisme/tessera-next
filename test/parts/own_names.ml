(* One's own functions with the names of the library. *)

open Tessera
open Harness

(* From here on, no program of this process sees a function of the library by itself. *)
let forget_library () =
  let world, _ = Lazy.force !Check.library_now in
  Hashtbl.iter (fun id _ -> Hashtbl.replace world.library.hidden ("function " ^ id) ()) world.library.functions

(* A function NAME for each name of the library, and calls of it. Where it is not refused, they have to do the same as if the library had no functions. *)
let own_calls =
  [
    ( "a record type", "NAME(p: P) → I64 ← p.x + 1",
      [ "NAME(⟨x: 1⟩)"; "⟨x: 1⟩ → NAME"; "NAME(one)"; "NAME(many[0])"; "each(NAME, one)"; "NAME(if yes then ⟨x: 1⟩ else one)"; "NAME(if yes then one else ⟨x: 1⟩)";
        "each(p ↦ NAME(p), one)" ] );
    ("two of them", "NAME(a: P, b: P) → P ← if b.x < a.x then b else a", [ "NAME(⟨x: 1⟩, ⟨x: 2⟩)"; "NAME(NAME(NAME(one, ⟨x: 0⟩), one), one)" ]);
    ("I64", "NAME(n: I64) → I64 ← n × 3", [ "NAME(3)"; "NAME(NAME(1 + 2))"; "each(NAME, 5)"; "NAME(one.x)"; "NAME(-4)" ]);
    ("F64", "NAME(n: F64) → F64 ← n × 3", [ "NAME(3)"; "NAME(1 + 2)"; "NAME(NAME(3))"; "NAME(-3)"; "NAME(if yes then 1 else 2)"; "same(NAME(1 ÷ 2))"; "each(NAME, 5.0)" ]);
    ( "any type", "NAME(x: a) → a ← x",
      [ "NAME(3)"; "NAME(\"a\")"; "NAME([1])"; "NAME(Some(1))"; "NAME((1, 2))"; "NAME(one)"; "decimal(NAME(3))"; "decimal(NAME(NAME(3)))"; "each(NAME, 5)"; "NAME(x ↦ x + 1)(2)" ] );
    ( "arrays of any type", "NAME(xs: Array a, more: Array a) → Array a ← [..xs, ..more]",
      [ "decimals(NAME([1], [2]))"; "decimals(NAME([1, 2.5], []))"; "NAME([], [one])"; "NAME(many, [⟨x: 1⟩])"; "NAME([], [])" ] );
    ("arrays of one type", "NAME(xs: Array P) → I64 ← xs[0].x", [ "NAME([⟨x: 4⟩])"; "NAME(many)"; "NAME([one, ⟨x: 1⟩])"; "NAME([⟨x: 1⟩, one])" ]);
    ("arrays of F64", "NAME(xs: Array F64) → F64 ← xs[0]", [ "NAME([1, 2])"; "NAME([..[1], 2.5])" ]);
    ( "a Result", "NAME(r: Result F64 (P | Q), other: F64) → F64 ← match r\n  Ok(n) → n\n  _ → other",
      [ "NAME(Ok(1), 2)"; "NAME(Err(one), 2)"; "NAME(failed(one), 2)" ] );
    ("an Option", "NAME(o: Option F64, other: F64) → F64 ← match o\n  Some(n) → n\n  None → other", [ "NAME(Some(1), 2)"; "NAME(None, 2)"; "NAME(same(None), 2)" ]);
    ("a function", "NAME(f: I64 → I64, n: I64) → I64 ← f(n)", [ "NAME(n ↦ n + 1, 2)"; "NAME(same, 2)"; "NAME(if yes then same else double, 2)" ]);
    ("a tuple", "NAME((a, b): (P, F64)) → F64 ← if a.x = 1 then b else 0.5", [ "NAME((⟨x: 1⟩, 2))"; "NAME((one, 2))"; "NAME(same((one, 2.0)))" ]);
    ("a text", "NAME(t: String, n: F64) → String ← f\"{t} {n}\"", [ "NAME(\"a\", 1)"; "NAME(NAME(f\"{1}\", 2), 3)" ]);
    ("a type with a name that the library keeps for itself", "NAME(d: Descending) → I64 ← d.x", [ "NAME(⟨x: 1, own: true⟩)" ]);
  ]

let own_helpers =
  "type P ← ⟨x: I64⟩\ntype Q ← ⟨x: I64⟩\ntype Descending ← ⟨x: I64, own: Bool⟩\none: P ← ⟨x: 7⟩\nmany: Array P ← [one, ⟨x: 2⟩]\nyes ← true\n\
   same(x: a) → a ← x\neach(f: a → b, x: a) → b ← f(x)\ndouble(n: I64) → I64 ← n × 2\ndecimal(x: F64) → F64 ← x\n\
   decimals(xs: Array F64) → Array F64 ← xs\nfailed(p: P) → Result F64 P ← Err(p)\n"

(* What stands in the calls below as NAME, of the names in `some`. *)
let refused_of_some =
  let any = "compare descending min" in
  [ ("a record type", ""); ("two of them", ""); ("I64", "abs " ^ any); ("F64", "abs compare descending from min"); ("any type", "abs compare contains descending from getOr length map min sum");
    ("arrays of any type", "compare contains descending length map min sum"); ("arrays of one type", "compare contains descending length map min sum");
    ("arrays of F64", "compare contains descending length map min sum"); ("a Result", "compare descending getOr map min"); ("an Option", "compare descending getOr map min");
    ("a function", any); ("a tuple", any); ("a text", "compare contains descending from length min"); ("a type with a name that the library keeps for itself", "") ]

let own_names () =
  let replace name text =
    let out = Buffer.create (String.length text + 100) and last = String.length text - 1 in
    let rec go i =
      if i <= last then
        if text.[i] = 'N' && i + 3 <= last && String.sub text i 4 = "NAME" then (Buffer.add_string out name; go (i + 4)) else (Buffer.add_char out text.[i]; go (i + 1))
    in
    go 0;
    Buffer.contents out
  in
  (* One of a kind is enough: sin, and stencil. *)
  let like_sin = [ "acos"; "asin"; "atan"; "cos"; "exp"; "ln"; "log10"; "log2"; "tan" ] in
  let like_stencil = [ "allPairs"; "cells"; "gridStencil"; "mapFold"; "partitionPoint"; "splitWhen"; "table"; "update"; "zipWith" ] in
  let every = List.filter (fun name -> not (List.mem name like_sin || List.mem name like_stencil)) (Own_functions.library_names ()) in
  (* There for one type, for several, for any type, and for both. `./check all` takes every name and every file. *)
  let some = [ "abs"; "compare"; "contains"; "descending"; "from"; "getOr"; "length"; "map"; "min"; "sum" ] in
  check "names that the library has" ~got:(string_of_bool (List.length every > 80 && List.for_all (fun name -> List.mem name every) some)) ~wanted:"true";
  let names = if everything then every else some in
  (* All calls for some names, a third of them for each of all names. *)
  let chosen name i = (not everything) || List.mem name some || (Hashtbl.hash name + i) mod 3 = 0 in
  let said ~free definition calls () =
    let each name = replace name definition ^ "\n" ^ String.concat "\n" (List.filteri (fun i _ -> chosen name i) (List.mapi (fun i call -> replace name (Printf.sprintf "NAMEcall%d() → String ← f\"{%s}\"" i call)) calls)) ^ "\n" in
    let all = List.concat_map (fun name -> List.filteri (fun i _ -> chosen name i) (List.mapi (fun i _ -> Printf.sprintf "{%scall%d()}" name i) calls)) free in
    let main = Printf.sprintf "main(input: String) → String ← f\"%s\"\n" (String.concat "\\n" all) in
    match mistakes "main.tes" (own_helpers ^ String.concat "" (List.map each free) ^ main) with Error found -> { Eval.out = found; err = ""; code = 1 } | Ok program -> Eval.run_main program ""
  in
  let one (what, definition, calls) =
    evaluated
      (fun () ->
        let refused = Own_functions.refused own_helpers (List.map (fun name -> (name, replace name definition)) names) in
        let free = List.filter (fun name -> not (List.mem name refused)) names in
        let full = said ~free definition calls () in
        forget_library ();
        [ { Eval.out = String.concat " " (List.filter (fun name -> List.mem name some) refused); err = ""; code = List.length (List.concat_map (fun name -> List.filteri (fun i _ -> chosen name i) calls) free) };
          full; said ~free definition calls () ])
      (function
        | [ refused; full; without ] ->
            check ("one's own functions for " ^ what ^ ", which of some are refused") ~got:refused.out ~wanted:(List.assoc what refused_of_some);
            check ("one's own functions for " ^ what ^ ", without a library") ~got:(Printf.sprintf "%d %d" without.code (if without.out = "" then 0 else List.length (String.split_on_char '\n' without.out)))
              ~wanted:(Printf.sprintf "0 %d" refused.code);
            check ("one's own functions for " ^ what) ~got:(show full) ~wanted:(show without)
        | found -> check ("one's own functions for " ^ what) ~got:(all show found) ~wanted:"three answers")
  in
  List.iter one own_calls;
  (* And the other way around: with such functions a program that was good is refused where they stand, or does the same as before. *)
  List.iteri
    (fun nth path ->
      let text = Build.read_file path in
      List.iter
        (fun shift ->
          let what = Printf.sprintf "%s with functions of one's own, %d" path shift in
          match mistakes path (Own_functions.behind text shift) with
          | Error found -> check what ~got:found ~wanted:"a good program"
          (* Each shift meets other types, and that is a question for the checker. What the program does then is asked for the first one. *)
          | Ok _ when shift <> nth -> check what ~got:"good" ~wanted:"good"
          | Ok program -> tests_in_evaluator program (fun o -> check what ~got:(all show o) ~wanted:(all_good path)))
        (if everything then [ nth; nth + 6; nth + 12 ] else [ nth ]))
    ([ "good/library_arrays.tes"; "good/results.tes" ] @ if everything then [ "good/library_dicts.tes"; "good/library_texts.tes"; "good/library_values.tes" ] else [])

let () = part __FILE__ own_names
