(* Is it true what Proven says? Random functions call others with a random `requires`, and the evaluator runs them for many inputs. A call that is said to
   be proven must never stop because of that condition: ./check proven SEED COUNT. *)

open Tessera

let pick list = List.nth list (Random.int (List.length list))
let sp = Printf.sprintf

(* What stands in every program: things that ensure something, and a predicate that only stands for itself. *)
let helpers =
  "above(n: I64) → (r: I64)\n  ensures r > n\n  ← n + 1 + modulo(n, 2)\n\
   checked(n: I64, m: I64) → Result (r: I64) String\n  validates n > 0 else \"n\"\n  ensures 0 ≤ r ≤ n\n  ← if m > n then Err(\"m\") else Ok(max(m, 0))\n\
   place(xs: Array I64, n: I64) → Option (i: I64)\n  ensures 0 ≤ i < length(xs)\n  ← findIndex(xs, x ↦ x = n)\n\
   odd(n: I64) → Bool ← modulo(n, 2) = 1\n\
   half(n: I64) → (h: I64)\n  requires n ≥ 1\n  ensures 0 ≤ h < n\n  ← n // 2\n\
   kind(n: I64) → Option I64\n  ensures\n    Some(0) → n < 0\n    Some(k) → 1 ≤ k ≤ n\n    None → n = 0\n\
   \  ← if n < 0 then Some(0) else if n = 0 then None else Some(n // 2 + 1)\n\
   asked(n: I64, m: I64) → Result I64 I64\n  validates m > 0 else 0\n  ensures\n    Err(0) → m < 1\n    Err(_) → n > 3\n    _ → n ≤ 3\n\
   \  ensures\n    Ok(k) → n ≤ k ∧ 0 ≤ k\n  ← if n > 3 then Err(n) else Ok(max(n, 0))\n\
   same(xs: Array I64, ys: Array I64) → I64\n  requires length(xs) = length(ys)\n  ← length(ys)\n\
   twin(xs: Array I64) → (ys: Array I64)\n  ensures length(ys) = length(xs)\n  ← map(xs, x ↦ x + 1)\n\
   longer(xs: Array I64, n: I64) → (ys: Array I64)\n  requires n ≤ 9\n  ensures length(ys) = length(xs) + max(0, n)\n  ← if n < 1 then xs else longer([..xs, n], n - 1)\n\
   half2(xs: Array I64) → (ys: Array I64)\n  requires length(xs) ≥ 2\n  ensures length(ys) = 2\n  ← [length(xs), xs[1]]\n"

(* Does this program have large numbers? Then none of its arrays may be as long as one of them. *)
let large = ref false

type scope = { numbers : string list; arrays : string list }

let rec number scope depth =
  let deeper () = number scope (depth - 1) in
  if depth = 0 then if Random.int 4 = 0 then
      (* Otherwise many calls are certain to break something, and the program is refused. *)
      sp "(%s × 0 + %d)" (List.hd (List.rev scope.numbers)) (Random.int 6 - 2) else pick scope.numbers
  else
    match Random.int 22 with
    | 20 ->
        (* Only one of the two is worked out. What half ensures is true only if it was called: it says that n ≥ 1. *)
        let n = number scope 0 in
        sp "(if %s > 0 then %s else %s)" n (halved scope n) (deeper ())
    | 0 | 1 | 2 -> sp "(%s + %s)" (deeper ()) (deeper ())
    | 3 | 4 -> sp "(%s - %s)" (deeper ()) (deeper ())
    | 5 -> sp "(%s × %s)" (deeper ()) (deeper ())
    | 6 -> sp "(%s // %d)" (deeper ()) (1 + Random.int 3)
    | 7 -> sp "(%s // %s)" (deeper ()) (deeper ())
    | 8 -> sp "%s(%s, %s)" (pick [ "modulo"; "remainder"; "quotient" ]) (deeper ()) (pick [ "2"; "3"; deeper () ])
    | 9 | 10 -> sp "%s(%s, %s)" (pick [ "min"; "max" ]) (deeper ()) (deeper ())
    | 11 -> sp "abs(%s)" (deeper ())
    | 12 -> sp "(if %s then %s else %s)" (condition scope 0) (deeper ()) (deeper ())
    | 13 -> sp "above(%s)" (deeper ())
    | 14 | 15 -> sp "length(%s)" (array scope 1)
    | 16 -> sp "count(%s, q ↦ q > %s)" (array scope 0) (deeper ())
    (* So large that a few of them added up in the prover do not fit into 64 bits. *)
    | 17 | 18 when !large -> pick [ sp "(%s × %d)" (number scope 0) (pick [ 5; 1000000; 1048575 ]); sp "((999999999999 - %s) // %d)" (deeper ()) (pick [ 1000000; 1048575 ]); sp "(%s - 900000000000)" (deeper ()) ]
    | _ -> number scope 0

(* half(n), alone or in something. *)
and halved scope n =
  let k = number scope 0 in
  match Random.int 5 with
  | 0 -> sp "remainder(%s, half(%s))" k n
  | 1 -> sp "(%s // max(1, half(%s)))" k n
  | 2 -> sp "min(%s, half(%s))" k n
  | _ -> sp "half(%s)" n

and array scope depth =
  if depth = 0 then pick scope.arrays
  else
    let xs = array scope (depth - 1) in
    match Random.int 22 with
    (* What went wrong in the first compiler: a value of two branches had the length of one of them, and so did a loop whose state is filtered. *)
    | 18 -> sp "(if %s then %s else %s)" (condition scope 0) (changed scope xs) xs
    | 19 -> sp "fold(%s, %s, %s)" (pick scope.arrays) xs (pick [ "(all, q) ↦ filter(all, r ↦ r ≠ q)"; "(all, q) ↦ map(all, r ↦ r - q)"; "(all, _) ↦ drop(all, 1)"; "(all, _) ↦ twin(all)" ])
    | 20 -> pick [ sp "twin(%s)" xs; sp "longer(%s, min(3, %s))" xs (number scope 0) ]
    | 21 -> sp "(if length(%s) > 1 then half2(%s) else %s)" (pick scope.arrays) (pick scope.arrays) xs
    | 12 -> sp "(%s %s %s)" xs (pick [ "+"; "×" ]) (number scope 0)
    | 13 ->
        let a = pick scope.arrays and b = pick scope.arrays in
        pick [ sp "(%s + sort(%s))" a a; sp "(if length(%s) = length(%s) then %s - %s else %s)" a b a b xs; sp "map(pairs(%s), ((q, r)) ↦ r - q)" xs ]
    | 0 -> sp "take(%s, %s)" xs (number scope 0)
    | 1 -> sp "drop(%s, %s)" xs (number scope 0)
    | 2 -> sp "dropLast(%s, 1)" xs
    | 3 -> sp "takeLast(%s, 2)" xs
    | 4 -> sp "[%s, ..%s]" (number scope 0) xs
    | 5 -> sp "[..%s, ..%s, 1]" xs (pick scope.arrays)
    | 6 -> sp "sort(%s)" xs
    | 7 -> sp "filter(%s, q ↦ q > %s)" xs (number scope 0)
    | 8 -> sp "map(%s, q ↦ q + %s)" xs (number scope 0)
    | 9 -> sp (if !large then "Array.repeat(max(0, min(%s, 9)), 7)" else "Array.repeat(max(0, %s), 7)") (number scope 0)
    | 10 ->
        let a = pick scope.arrays and b = pick scope.arrays in
        if Random.bool () then sp "map(zip(%s, sort(%s)), ((q, r)) ↦ q + r)" a a
        else sp "(if length(%s) = length(%s) then map(zip(%s, %s), ((q, r)) ↦ q + r) else %s)" a b a b xs
    | 11 -> "[1, 2]"
    | _ -> xs

(* The same array with more or fewer items, or as many. *)
and changed scope xs =
  pick
    [ sp "drop(%s, 1)" xs; sp "twin(%s)" xs; sp "sort(%s)" xs; sp "take(%s, %s)" xs (number scope 0); sp "[..%s, 1]" xs; sp "longer(%s, 1)" xs; sp "filter(%s, q ↦ q > 1)" xs;
      sp "[..take(%s, 1), ..drop(%s, 1)]" xs xs; sp "(if isEmpty(%s) then [] else twin(%s))" xs xs; sp "fold(%s, %s, (all, q) ↦ [..all, q])" xs xs ]

and condition scope depth =
  let n () = number scope (Random.int 2) in
  if depth > 0 && Random.int 3 = 0 then
    match Random.int 6 with
    | 4 -> let n = number scope 0 in sp "(%s > 0 ∧ %s > %s)" n (halved scope n) (number scope 0)
    | 5 -> let n = number scope 0 in sp "(%s < 1 ∨ %s > %s)" n (halved scope n) (number scope 0)
    | 0 -> sp "(%s ∨ %s)" (condition scope (depth - 1)) (condition scope (depth - 1))
    | 1 -> sp "¬(%s)" (condition scope (depth - 1))
    | _ -> sp "(%s ∧ %s)" (condition scope (depth - 1)) (condition scope (depth - 1))
  else if !large && Random.int 4 = 0 then
    let v () = pick scope.numbers and factor = pick [ 5; 1000000; 1048575 ] in
    pick
      [ sp "%s × %d ≥ %d - %s" (v ()) factor (Random.int 6) (v ()); sp "0 ≤ %s × %d" (v ()) factor; sp "0 ≤ (999999999999 - %s) // %d" (v ()) factor;
        sp "%s - %s 0" (v ()) (String.concat "" (List.init (1 + Random.int 7) (fun _ -> "900000000000 - ")) ^ "0 ≥") ]
  else
    match Random.int 16 with
    | 0 -> sp "%s ≤ %s < %s" (n ()) (n ()) (n ())
    | 1 -> sp "0 ≤ %s ≤ %s" (n ()) (n ())
    | 2 -> sp "¬isEmpty(%s)" (array scope (Random.int 2))
    | 3 -> sp "isEmpty(%s)" (array scope 0)
    | 4 -> sp "%s ∈ [0, 1, 3]" (n ())
    | 5 -> sp "odd(%s)" (n ())
    | 6 -> sp "%s ≤ length(%s)" (n ()) (array scope 0)
    | 7 -> sp "%s = %s" (array scope 0) (array scope (Random.int 2))
    | 8 -> sp "F64.from(%s) %s %d.5" (number scope 0) (pick [ "<"; "≤"; ">"; "≥" ]) (Random.int 3)
    | _ -> sp "%s %s %s" (n ()) (pick [ "<"; "≤"; ">"; "≥"; "="; "≠" ]) (n ())

let callees = 5

let program () =
  let out = Buffer.create 4000 in
  large := Random.int 3 = 0;
  Buffer.add_string out helpers;
  for i = 0 to callees - 1 do
    Printf.bprintf out "g%d(a: I64, b: I64, xs: Array I64) → I64\n" i;
    for _ = 0 to Random.int 2 do Printf.bprintf out "  requires %s\n" (condition { numbers = [ "a"; "b" ]; arrays = [ "xs" ] } 1) done;
    Printf.bprintf out "  ← a - b + length(xs)\n"
  done;
  let names = ref 0 in
  let name letter = incr names; sp "%s%d" letter !names in
  let call scope = sp "g%d(%s, %s, %s)" (Random.int callees) (number scope (Random.int 2)) (number scope (Random.int 2)) (array scope (Random.int 2)) in
  (* A block whose value is a Result. Every name in it is used, as the compiler wants it. *)
  let rec block scope indent depth =
    let line text = Printf.bprintf out "%s%s\n" (String.make indent ' ') text in
    let with_number n = { scope with numbers = n :: n :: scope.numbers } in
    let go scope = block scope indent (depth - 1) and inner scope = block scope (indent + 2) (depth - 1) in
    let given scope = if Random.bool () then "Err(\"no\")" else sp "Ok(%s)" (number scope 1) in
    let last () = line (sp "Ok(%s)" (String.concat " + " (List.sort_uniq compare scope.numbers @ List.map (sp "length(%s)") (List.sort_uniq compare scope.arrays)))) in
    if depth = 0 then last ()
    else
      match Random.int 22 with
      | 19 | 20 | 21 ->
          let n = name "n" and xs = array scope (Random.int 2) in
          line (sp "%s ← same(%s, %s)" n (changed scope xs) (if Random.int 3 = 0 then changed scope xs else xs));
          go (with_number n)
      (* A name that comes again, for the rest of the array or for its first item. In the else it is the old one. *)
      | 17 | 18 ->
          let xs = pick scope.arrays and n = name "n" in
          let others = List.filter (( <> ) xs) scope.arrays in
          let wanted, below =
            if others <> [] && Random.bool () then (sp "[%s, .._]" xs, { numbers = xs :: xs :: scope.numbers; arrays = others })
            else (sp "[%s, ..%s]" n xs, with_number n)
          in
          let test = sp "%s ∧ %s is %s ∧ %s" (condition scope 0) xs wanted (condition below 1) in
          if Random.bool () then (line (sp "guard %s else %s" test (given scope)); block below indent (depth - 1))
          else (line (sp "if %s then" test); block below (indent + 2) (depth - 1); line "else"; inner scope)
      (* What the promises above say about one case, and what about those that are left. *)
      | 14 ->
          let k = name "k" in
          line (sp "match kind(%s)" (number scope 1));
          let zero = Random.bool () in
          if zero then (line "  Some(0) →"; block scope (indent + 4) (depth - 1));
          line (sp "  Some(%s) →" k); block (with_number k) (indent + 4) (depth - 1);
          line "  _ →"; block scope (indent + 4) (depth - 1)
      | 15 ->
          let k = name "k" and bad = name "bad" in
          line (sp "match asked(%s, %s)" (number scope 0) (number scope 0));
          let good () = line (sp "  Ok(%s) →" k); block (with_number k) (indent + 4) (depth - 1) in
          let first = Random.bool () in
          if first then good ();
          if Random.bool () then (line "  Err(0) →"; block scope (indent + 4) (depth - 1));
          line (sp "  Err(%s) →" bad); block (with_number bad) (indent + 4) (depth - 1);
          if not first then good ()
      | 0 | 1 -> let n = name "n" in line (sp "%s ← %s" n (number scope 2)); go (with_number n)
      | 2 -> let xs = name "xs" in line (sp "%s ← %s" xs (array scope 2)); go { scope with arrays = xs :: scope.arrays }
      | 3 | 4 | 5 -> let n = name "n" in line (sp "%s ← %s" n (call scope)); go (with_number n)
      | 6 | 7 -> line (sp "if %s then" (condition scope 2)); inner scope; line "else"; inner scope
      | 8 -> line (sp "guard %s else %s" (condition scope 1) (given scope)); go scope
      (* Not in the last place, where a call stands behind it. *)
      | 13 ->
          let n = name "n" in
          line (sp "%s ←" n);
          line (sp "  guard %s else %s" (condition scope 1) (given scope));
          line (sp "  %s" (if Random.bool () then call scope else number scope 1));
          go (with_number n)
      | 16 ->
          let x = name "x" in
          line (sp "for %s in %s" x (array scope 1));
          line (sp "  guard %s else %s" (condition (with_number x) 1) (given (with_number x)));
          line (sp "  guard %s > %s - 1000 else Err(\"a\")" (call (with_number x)) x);
          go scope
      | 9 -> let n = name "n" in line (sp "%s ← checked(%s, %s)?" n (number scope 1) (number scope 0)); go (with_number n)
      | 10 ->
          let xs = array scope 1 in
          let f = name "f" and r = name "rest" and one = name "one" and l = name "last" in
          line (sp "match %s" xs);
          line "  []  →"; block scope (indent + 4) (depth - 1);
          line (sp "  [%s] if %s →" one (condition (with_number one) 0)); block (with_number one) (indent + 4) (depth - 1);
          line (sp "  [%s, ..%s, %s] →" f r l); block { numbers = f :: l :: scope.numbers; arrays = r :: scope.arrays } (indent + 4) (depth - 1);
          line "  _ →"; block scope (indent + 4) (depth - 1)
      | 11 ->
          let n = name "n" and m = name "m" in
          line (sp "match (%s, %s)" (number scope 1) (number scope 0));
          line (sp "  (0, %s) | (%s, 1) →" n n); block (with_number n) (indent + 4) (depth - 1);
          line (sp "  (1..=2, %s) if %s →" m (condition (with_number m) 0)); block (with_number m) (indent + 4) (depth - 1);
          line "  _ →"; block scope (indent + 4) (depth - 1)
      | 12 ->
          let i = name "i" in
          line (sp "match %s" (pick [ sp "place(%s, %s)" (pick scope.arrays) (number scope 0); sp "indexOf(%s, %s)" (pick scope.arrays) (number scope 0); sp "%s(%s)" (pick [ "first"; "min"; "max" ]) (pick scope.arrays); sp "get(%s, %s)" (pick scope.arrays) (number scope 0) ]));
          let guarded = Random.bool () in
          line (sp "  Some(%s)%s →" i (if guarded then sp " if %s > %s" i (number scope 0) else "")); block (with_number i) (indent + 4) (depth - 1);
          line (if guarded then "  _ →" else "  None →"); block scope (indent + 4) (depth - 1)
      | _ ->
          let i = name "i" and x = name "x" and n = name "n" in
          let inside = { scope with numbers = i :: x :: scope.numbers } in
          line (sp "%s ← sum(map(enumerate(%s), ((%s, %s)) ↦ %s + %s - %s + %s - %s))" n (array scope 1) i x i x x (call inside) i);
          go (with_number n)
  in
  let functions = 6 in
  for i = 0 to functions - 1 do
    let scope = { numbers = [ "x"; "y" ]; arrays = [ "zs" ] } in
    Printf.bprintf out "f%d(x: I64, y: I64, zs: Array I64) → Result (good: I64) (bad: String)\n" i;
    if Random.bool () then Printf.bprintf out "  requires %s\n" (condition scope 1);
    if Random.int 3 = 0 then Printf.bprintf out "  validates %s else \"v\"\n" (condition scope 0);
    (* These calls are made behind the body, also for an Err that a ? has handed on. *)
    let promise result =
      let one = sp "g%d(%s, %s, zs)" (Random.int callees) (pick [ result; "x"; "y" ]) (number { scope with numbers = result :: scope.numbers } 1) in
      sp "%s - %s ≥ -1000" one result
    in
    let ensures result = Printf.bprintf out "  ensures %s\n" (promise result) in
    if Random.int 3 = 0 then ensures "good";
    if Random.int 3 = 0 then ensures "length(bad)";
    if Random.int 2 = 0 then (
      let some = List.filter (fun _ -> Random.int 3 > 0) [ ("Ok(0)", "x"); ("Ok(k)", "k"); ("Err(\"no\" | \"v\")", "y"); ("Err(w)", "length(w)") ] in
      let all = if List.mem_assoc "Ok(k)" some && List.mem_assoc "Err(w)" some then some else some @ [ ("_", "x") ] in
      Buffer.add_string out "  ensures\n";
      List.iter (fun (case, value) -> Printf.bprintf out "    %s → %s ∧ %s - %s < 1000\n" case (promise value) value value) all);
    Buffer.add_string out "  ←\n";
    block scope 2 (2 + Random.int 3)
  done;
  for i = 0 to functions - 1 do
    for k = 0 to 24 do
      Printf.bprintf out "test \"%d of f%d\"\n  (x, y, zs) ← (%d, %d, %s)\n  assert isOk(f%d(x, y, zs)) = true\n" k i (Random.int 7 - 2) (Random.int 7 - 2) (pick [ "[]"; "[1]"; "[0, 2]"; "[2, -1, 3]"; "[1, 1, 0, 4]" ]) i
    done
  done;
  Buffer.contents out

let is_at text i sub =
  let n = String.length sub in
  let rec same k = k = n || (String.unsafe_get text (i + k) = String.unsafe_get sub k && same (k + 1)) in
  i + n <= String.length text && same 0

(* Where `sub` stands. A search for each condition, with a copy of each piece of the text, cost more than the programs themselves. *)
let places_of sub text =
  let rec go i found =
    match String.index_from_opt text i sub.[0] with
    | None -> List.rev found
    | Some i -> go (i + 1) (if is_at text i sub then i :: found else found)
  in
  go 0 []

(* Prints what is wrong, and gives how much was looked at, how much was proven, and what was wrong. `show`: also why a program is refused. *)
let run ?(show = false) seed rounds =
  let proven = ref 0 and all = ref 0 and refused = ref 0 and stopped = ref 0 and wrong = ref 0 in
  for round = seed to seed + rounds - 1 do
    Random.init round;
    let text = program () in
    let calls = ref [] in
    match Files.program ~on_call:(fun call -> calls := call :: !calls) ~read:(fun _ -> Error "no file") "p.tes" text with
    | Error ((pos, why) :: _), _ -> incr refused; if show then Printf.printf "%d: line %d: %s\n%s\n" round pos.line why (List.nth (String.split_on_char '\n' text) (pos.line - 1))
    | Error [], _ -> incr refused
    | Ok program, _ ->
        Random.init round;
        let said = (Eval.run_tests program).out in
        stopped := !stopped + List.length (places_of " requires " said);
        let lines = places_of "line " said in
        List.iter
          (fun (call : Proven.call) ->
            incr all;
            if call.is_proven then (
              incr proven;
              (* The same words can stand twice in a line, once proven and once not. And b ≤ a is not the beginning of b ≤ a < 1. *)
              let twice = List.exists (fun (other : Proven.call) -> other.at.line = call.at.line && other.words = call.words && not other.is_proven) !calls in
              if (not twice) && List.exists (fun behind -> let words = sp "line %d: %s%s" call.at.line call.words behind in List.exists (fun i -> is_at said i words) lines) [ ", but "; "\n" ] then (
                incr wrong;
                Printf.printf "WRONG in program %d: line %d: %s is said to be proven\n" round call.at.line call.words;
                if !wrong < 3 then print_endline text)))
          !calls
  done;
  (sp "%d programs (%d refused), %d conditions, %d proven, %d stops by requires; %d wrong" rounds !refused !all !proven !stopped !wrong, !proven, !wrong)
