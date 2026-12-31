(* files/promises.tes: what a program says when a promise is broken. *)

open Harness

(* The place is that of the caller for requires, and that of the condition for ensures. *)
let cases =
  [
    ("caller", "stopped: line 79: average requires ¬isEmpty(scores), but scores = []" ^ "\n(code 101)");
    ("second condition", "stopped: line 81: several requires b > a, but b = 2, a = 3" ^ "\n(code 101)");
    ("before validates", "stopped: line 82: small requires n > 3, but n = 0" ^ "\n(code 101)");
    ("handed on", "stopped: line 86: half requires remainder(n, 2) = 0, but n = 3" ^ "\n(code 101)");
    ("library handed on", "stopped: line 88: take requires 0 ≤ n, but n = -1" ^ "\n(code 101)");
    ("behind an arrow", "stopped: line 91: take requires 0 ≤ n, but n = -1" ^ "\n(code 101)");
    ("arguments first", "stopped: line 93: division by zero" ^ "\n(code 101)");
    ("ensures", "stopped: line 25: rest ensures 0 ≤ left < stock, but left = -1, stock = 2" ^ "\n(code 101)");
    ("in Ok", "stopped: line 29: above ensures it > 5, but it = 0" ^ "\n(code 101)");
    ("in Err", "stopped: line 33: parsed ensures why ≠ NumberError.NotANumber, but why = NumberError.NotANumber" ^ "\n(code 101)");
    ("further in", "stopped: line 39: inside ensures index < end, but index = 4, end = 3" ^ "\n(code 101)");
    ("without a name", "stopped: line 44: unnamed ensures n < 0, but n = 0" ^ "\n(code 101)");
    ("itself", "stopped: line 48: itself ensures it ≥ n, but it = 0, n = 1" ^ "\n(code 101)");
    ("spelled", "stopped: line 100: spelled requires 1 ≤ n≤limit and share × 1.0 > 0.5 and not (f\"{n} \\\"{{\" = \"a\"), but n = 11, limit = 10, share = 0.5" ^ "\n(code 101)");
    ("several lines", "stopped: line 101: lines3 requires (a > b ∨ b > 3), but a = 0, b = 2" ^ "\n(code 101)");
    ("long", "stopped: line 102: long requires length(xs) = length(text) ∧ xs ≠ [] ∧ text ≠ \"\", but xs = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, … (1000 items), text = \"ééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééé… (200 characters)" ^ "\n(code 101)");
    ("long and pushed", "stopped: line 103: pushed requires sum(xs) < 9, but xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, … (200 items)" ^ "\n(code 101)");
    ("any type", "stopped: line 104: holding requires holds(x), but x = Some(\"a\")" ^ "\n(code 101)");
    ("stops by itself", "stopped: line 72: index 0 is out of bounds, the length is 0" ^ "\n(code 101)");
    ("case none", "stopped: line 121: place ensures None → x ∉ xs, but x = 6, xs = [5, 6]" ^ "\n(code 101)");
    ("case first", "stopped: line 118: place ensures Some(0) → xs[0] = x, but xs = [5, 6], x = 6" ^ "\n(code 101)");
    ("case second", "stopped: line 120: place ensures Some(i) → 0 < i ∧ xs[i] = x, but i = 2, xs = [5, 6, 7], x = 6" ^ "\n(code 101)");
    ("cases", "[Ok(Some(3)), Ok(Some(12)), Err((-1, \"\")), Err((1, \"\"))](code 0)");
    ("case of alternatives", "stopped: line 127: sorted ensures Ok(Some(_) | None) → n < 20, but n = 21" ^ "\n(code 101)");
    ("case in Err", "stopped: line 128: sorted ensures Err((1 | 2, _)) → n < 30, but n = 30" ^ "\n(code 101)");
    ("case of the rest", "stopped: line 129: sorted ensures _ → n < 40, but n = 40" ^ "\n(code 101)");
  ]

let () = part __FILE__ ~side:"programs with input" (fun () -> run_file "files/promises.tes" cases)
