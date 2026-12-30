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
   half2(xs: Array I64) → (ys: Array I64)\n  requires length(xs) ≥ 2\n  ensures length(ys) = 2\n  ← [length(xs), xs[1]]\n\
   with4(f: (I64, I64, Array I64, Array I64) → I64, a: I64, b: I64, xs: Array I64, ys: Array I64) → I64 ← f(a, b, xs, ys)\n"

(* Does this program have large numbers? Then none of its arrays may be as long as one of them. *)
let large = ref false

(* Does this program have lengths and limits in types? Then `h0` and `h1` take some, and `r0` to `r3` give some back. *)
let sized = ref false

(* Does it have types whose fields and cases have some? Then there are T [n], P and S, `m0` to `m2` make such values, and `h2` takes a T [n]. *)
let typed = ref false

type kind = T | P | S

(* `made`: names of values of these types. *)
type scope = { numbers : string list; arrays : string list; made : (kind * string) list }

(* What a value of a type brings along. *)
let with_made scope kind name =
  let scope = { scope with made = (kind, name) :: scope.made } in
  match kind with
  | T -> { scope with numbers = sp "%s.at" name :: sp "length(%s.vs)" name :: scope.numbers; arrays = sp "%s.us" name :: sp "%s.vs" name :: scope.arrays }
  | P -> { scope with numbers = sp "%s.low" name :: sp "%s.high" name :: scope.numbers; arrays = sp "%s.more" name :: scope.arrays }
  | S -> scope

let rec number scope depth =
  let deeper () = number scope (depth - 1) in
  if depth = 0 then if Random.int 4 = 0 then
      (* Otherwise many calls are certain to break something, and the program is refused. *)
      sp "(%s × 0 + %d)" (List.hd (List.rev scope.numbers)) (Random.int 6 - 2) else pick scope.numbers
  else
    match Random.int 22 with
    | 0 | 9 when !sized && Random.bool () -> sp "r%d(%s, %s, %s)" (2 + Random.int 2) (deeper ()) (number scope 0) (array scope 0)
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
    | 8 | 16 | 17 when !sized -> sp "r%d(%s, %s, %s)" (Random.int 2) (number scope 0) (number scope 0) xs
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

(* What stands in the brackets of a type: `names` are lengths and numbers. *)
let amount names =
  let n = pick names in
  pick [ n; n; n; n ^ " + 1"; n ^ " - 1"; sp "%s + %s" n (pick names); "2 × " ^ n; string_of_int (Random.int 4) ]

let range names =
  match Random.int 7 with
  | 0 -> "1.."
  | 1 -> "1..=7"
  | 2 -> sp "0..<%s" (pick names)
  | 3 -> sp "0..=%s" (amount names)
  | 4 -> sp "%s.." (amount names)
  | 5 -> "-1..=3"
  | _ -> sp "%s..=%s + 2" (pick names) (pick names)

let length names = match Random.int 5 with 0 -> "_" | 1 | 2 -> range names | _ -> amount names

(* The types. In P a field that is a number says something about the others. *)
let types () =
  let least = pick [ "1.."; "1..=7"; "0.."; "-1..=3"; "2..=4" ] and few = pick [ "1.."; "2"; "0..=2"; "1..=3" ] in
  sp "type T [n] ← ⟨us: Array I64 [n], vs: Array I64 [%s], at: I64[%s]⟩\n" (amount [ "n" ]) (range [ "n" ])
  ^ sp "type P ← ⟨low: I64%s, high: I64[%s], more: Array I64 [%s]⟩\n" (pick [ ""; "[0..]"; "[0..=5]" ]) (range [ "low" ]) (pick [ amount [ "low" ]; "0..=low"; "1..=3"; "low.." ])
  ^ sp "type S ← Both(I64[%s], Array I64 [%s]) | One(I64[%s]) | Nothing\n" least few (pick [ "1.."; "0..=4"; "-1..=3" ])

(* A new value, or an old one, also with something else in it. Mostly it has a chance. *)
let made scope kind =
  let n () = number scope (Random.int 2) and xs = pick scope.arrays in
  let small () = pick [ n (); "1"; "2"; "0"; sp "min(max(%s, 1), 3)" (n ()); sp "(length(%s) - 1)" xs; sp "modulo(%s, max(1, length(%s)))" (n ()) xs ] in
  let known = List.filter_map (fun (other, name) -> if other = kind then Some name else None) scope.made in
  match kind with
  | (T | P) when known <> [] && Random.int 3 = 0 -> (
      let old = pick known in
      match (kind, Random.int 4) with
      | _, 0 -> old
      | T, 1 -> sp "⟨..%s, at: %s⟩" old (small ())
      | T, 2 -> sp "⟨us: [..%s.us, 1], vs: [..%s.vs, 2], at: %s.at⟩" old old old
      | T, _ -> sp "⟨..%s, us: %s, vs: %s⟩" old (changed scope (old ^ ".us")) (changed scope (old ^ ".vs"))
      | _, 1 -> sp "⟨..%s, high: %s⟩" old (pick [ small (); sp "%s.high + 1" old; sp "%s.low" old ])
      | _, 2 -> sp "⟨..%s, low: %s⟩" old (pick [ small (); sp "%s.low + 1" old ])
      | _ -> sp "⟨..%s, more: %s⟩" old (changed scope (old ^ ".more")))
  | T -> sp "⟨us: %s, vs: %s, at: %s⟩" xs (pick [ xs; xs; changed scope xs; sp "[..%s, 1]" xs; sp "[..%s, ..%s]" xs xs; array scope 1 ]) (small ())
  | P ->
      let low = small () in
      sp "⟨low: %s, high: %s, more: %s⟩" low (pick [ low; sp "%s + 1" low; small () ])
        (pick [ sp "Array.repeat(max(0, min(%s, 9)), 7)" low; xs; "[1, 2]"; "[4]"; sp "take(%s, max(0, %s))" xs low ])
  | S -> pick (known @ [ sp "S.Both(%s, %s)" (small ()) (pick [ xs; "[1, 2]"; "[3]"; sp "take(%s, 2)" xs; array scope 1 ]); sp "S.One(%s)" (small ()); "S.Nothing" ])

(* Takes two arrays and two numbers. At least one array has a plain length, so that n means something. *)
let taking i =
  let n = [ "n"; "n"; "b" ] in
  let maybe text = if Random.int 3 > 0 then text else "" in
  sp "h%d(a: I64%s, b: I64%s, xs: Array I64 [n], ys: Array I64%s) → I64 ← a - b + n + length(ys)\n" i (maybe (sp "[%s]" (range n))) (maybe (sp "[%s]" (pick [ "0.."; "1..=5"; "0..<n"; "-2..=n" ])))
    (maybe (sp " [%s]" (length n)))

let taking_made () =
  sp "h2(t: T [n], a: I64%s, xs: Array I64%s) → I64 ← t.at - a + n + length(xs) + length(t.us)\n" (pick [ ""; sp "[%s]" (range [ "n" ]); "[0..<n]" ]) (pick [ ""; " [n]"; sp " [%s]" (length [ "n" ]) ])

(* One that gives back an array or a number with a length or limit, `r0` to `r3`, or a value of a type with some, `m0` to `m2`. It ends in several places, and each
   has to fit. *)
let giving out ?kind i =
  let scope = { numbers = [ "x"; "y"; "n" ]; arrays = [ "zs"; "zs"; "ws" ]; made = [] } in
  let some () = match length [ "n"; "n"; "x" ] with "_" -> "n" | size -> size in
  let wants =
    match kind with
    | Some T -> pick [ "T"; "T [_]"; sp "T [%s]" (some ()) ]
    | Some P -> "P"
    | Some S -> "S"
    | None -> if i < 2 then sp "Array I64 [%s]" (some ()) else sp "I64[%s]" (range [ "n"; "n"; "x" ])
  in
  let letter = if kind = None then "r" else "m" in
  Printf.bprintf out "%s%d(x: I64, y: I64%s, zs: Array I64 [n]) → %s ←\n  ws ← %s\n" letter i (pick [ ""; "[0..]"; "" ]) wants (changed scope "zs");
  let value scope =
    if kind <> None then made scope (Option.get kind)
    else if i < 2 then pick [ array scope (Random.int 2); array scope (Random.int 3); changed scope "zs"; "ws"; "map(zs, q ↦ q + 1)"; "take(zs, max(0, x))"; "[..zs, y]"; "Array.repeat(max(0, min(x, 9)), y)" ]
    else pick [ number scope (Random.int 2); number scope 2; "n"; "min(max(x, 0), n)"; "max(1, min(y, 7))"; "modulo(x, max(1, n))"; "modulo(y, 7) + 1"; "length(ws)" ]
  in
  let names = ref 0 in
  let name () = incr names; sp "v%d" !names in
  let rec block scope indent depth =
    let line text = Printf.bprintf out "%s%s\n" (String.make indent ' ') text in
    let inner scope = block scope (indent + 2) (depth - 1) and go scope = block scope indent (depth - 1) in
    let test () = pick [ condition scope 1; condition scope 0; "length(ws) = n"; "0 ≤ x < n"; "1 ≤ y ≤ 7"; "x = n"; "¬isEmpty(zs)" ] in
    (* Itself, or the other one with such a result, which may call this one. So a proof takes the promise that it is about for true. y goes down, so it ends; from 4 on, a list that each call doubles took a minute. *)
    let again () = sp "%s%d(%s, min(y, 3) - 1, %s)" letter (if kind = None then pick [ i; i lxor 1 ] else i) (pick [ "x"; number scope 0 ]) (pick [ "zs"; "zs"; "ws"; array scope 1 ]) in
    match if depth = 0 then 11 else Random.int 17 with
    | 13 | 14 ->
        line "if y > 0 then";
        line ("  " ^ again ());
        line "else";
        inner scope
    (* Not in the last place: behind it, what it promises is known. *)
    | 15 | 16 ->
        let v = name () in
        line "if y > 0 then";
        line (sp "  %s ← %s" v (again ()));
        inner (if kind <> None then with_made scope (Option.get kind) v else if i < 2 then { scope with numbers = sp "length(%s)" v :: scope.numbers; arrays = v :: v :: scope.arrays } else { scope with numbers = v :: v :: scope.numbers });
        line "else";
        inner scope
    | 12 ->
        let p = name () in
        line (sp "for %s in %s" p (pick scope.arrays));
        line (sp "  guard %s > %s else %s" p (number scope 0) (value { scope with numbers = p :: scope.numbers }));
        go scope
    (* The function can end in the middle. In the last place a guard is only another `if`. *)
    | 8 | 9 ->
        let v = name () in
        line (sp "%s ←" v);
        line (sp "  guard %s else %s" (test ()) (value scope));
        line (sp "  %s" (number scope 1));
        go { scope with numbers = v :: v :: scope.numbers }
    | 0 | 1 | 2 -> line (sp "if %s then" (test ())); inner scope; line "else"; inner scope
    | 3 | 4 | 5 -> line (sp "guard %s else %s" (test ()) (value scope)); go scope
    | 6 -> let v = name () in line (sp "%s ← %s" v (number scope 1)); go { scope with numbers = v :: v :: scope.numbers }
    | 7 ->
        let v = name () in
        line (sp "match %s" (pick scope.arrays));
        line "  [] →"; block scope (indent + 4) (depth - 1);
        line (sp "  [%s] →" v); block { scope with numbers = v :: v :: scope.numbers } (indent + 4) (depth - 1);
        line "  _ →"; block scope (indent + 4) (depth - 1)
    (* So that every name is used. *)
    | _ -> line (sp "if %s > -1000 then %s else %s" (String.concat " + " ("length(ws)" :: List.sort_uniq compare scope.numbers)) (value scope) (value scope))
  in
  block scope 2 (Random.int 3)

(* ---- values that look alike ---- *)

(* Types with the same parts that do something else with them, and functions that do for each type what belongs to it. *)
let alike_types =
  "type A1 ← ⟨x: I64[0..=1]⟩\n  f\"{value}\" ← \"a long text\"\ntype A2 ← ⟨x: I64⟩\ntype A3 ← ⟨x: I64, more: I64 ← 0⟩\n  f\"{value}\" ← \"\"\n\
   type N1 ← N1(I64)\n  N1(a) + N1(b) ← N1(a + b)\n  0 ← N1(1)\n  N1(a) < N1(b) ← a < b\n\
   type N2 ← N2(I64)\n  N2(a) + N2(b) ← N2(a + b)\n  0 ← N2(7)\n  N2(a) < N2(b) ← b < a\n\
   shown(x: a) → String ← f\"{x}\"\nlong(x: a) → (n: I64)\n  ensures n = length(f\"{x}\")\n  ← length(f\"{x}\")\n\
   applied(f: a → b, x: a) → b ← f(x)\n"

(* f(value): called, or handed on by its name or in a lambda. *)
let ways =
  [ sp "%s(%s)"; (fun f v -> sp "map([%s], %s)[0]" v f); (fun f v -> sp "map([%s], %s)[0]" v f); (fun f v -> sp "map([%s], q ↦ %s(q))[0]" v f); (fun f v -> sp "map([[%s]], qs ↦ map(qs, %s))[0][0]" v f);
    (fun f v -> sp "applied(%s, %s)" f v); (fun f v -> sp "fold([%s], %s(%s), (_, q) ↦ %s(q))" v f v f) ]

(* Two numbers that come out of the same thing, made in the same way. For half of them the types differ, and only one that looks at the types sees that: then
   what is known of the first one says nothing about the second. *)
let alike out i =
  let way = pick ways in
  let other_way = if Random.int 5 = 0 then pick ways else way in
  let read ty way = sp "(if %s is Ok(p) then p.x else 0)" (way (ty ^ ".fromJson") "t") in
  let text f value way = sp "length(%s)" (way f value) in
  let all =
    match Random.int 7 with
    | 0 | 1 | 2 -> List.map read [ "A1"; "A2"; "A3" ]
    | 3 -> let f = pick [ "shown"; "toJson" ] in List.map (text f) [ "97"; "'a'"; "[97]"; "['a']" ]
    | 4 -> List.map (fun ty way -> text "shown" ("one" ^ ty) way) [ "A1"; "A2"; "A3" ]
    | 5 -> List.map (fun value _ -> sp "long(%s)" value) [ "97"; "'a'"; "oneA2"; "oneA3" ]
    | _ -> let made = pick [ sp "sum(no%s)"; (fun ty -> sp "sort([%s(x), %s(y)])[0]" ty ty) ] in List.map (fun ty _ -> sp "(if %s is %s(k) then k else 0)" (made ty) ty) [ "N1"; "N2" ]
  in
  let first = pick all in
  let second = if Random.int 3 = 0 then first else pick all in
  let low, high = pick [ (0, 1); (2, 4); (1, 3); (5, 99) ] in
  Printf.bprintf out "only%d(n: I64[%d..=%d]) → I64 ← n\n" i low high;
  Printf.bprintf out "u%d(t: String, x: I64, y: I64) → I64 ←\n" i;
  let a = first way and b = second other_way in
  let uses text = List.exists (fun made -> Str.string_match (Str.regexp (".*" ^ Str.quote text)) made 0) [ a; b ] in
  List.iter (fun ty -> if uses ("one" ^ ty) then Printf.bprintf out "  one%s: %s ← ⟨x: 1%s⟩\n" ty ty (if ty = "A3" then ", .." else "")) [ "A1"; "A2"; "A3" ];
  List.iter (fun ty -> if uses ("no" ^ ty) then Printf.bprintf out "  no%s: Array %s ← []\n" ty ty) [ "N1"; "N2" ];
  Printf.bprintf out "  a ← %s\n  b ← %s\n  if %d ≤ a ≤ %d then only%d(b) else 0\n" a b low high i;
  List.iteri
    (fun k (t, x, y) -> Printf.bprintf out "test \"%d of u%d\"\n  assert u%d(%s, %d, %d) ≥ 0\n" k i i t x y)
    [ ("\"{\\\"x\\\": 1}\"", 1, 2); ("\"{\\\"x\\\": 7}\"", 2, 1); ("\"\"", 6, 1); ("\"{\\\"x\\\": 3}\"", 0, 3) ]

let program () =
  let out = Buffer.create 4000 in
  large := Random.int 3 = 0;
  sized := Random.bool ();
  typed := !sized && Random.bool ();
  Buffer.add_string out helpers;
  if !sized then (
    for i = 0 to 1 do Buffer.add_string out (taking i) done;
    if !typed then (Buffer.add_string out (types ()); Buffer.add_string out (taking_made ()));
    (* They call each other, so all of them stop some time. *)
    let calm = !sized in
    sized := false;
    for i = 0 to 3 do giving out i done;
    if !typed then List.iteri (fun i kind -> giving out ~kind i) [ T; P; S ];
    sized := calm);
  for i = 0 to callees - 1 do
    Printf.bprintf out "g%d(a: I64, b: I64, xs: Array I64) → I64\n" i;
    for _ = 0 to Random.int 2 do Printf.bprintf out "  requires %s\n" (condition { numbers = [ "a"; "b" ]; arrays = [ "xs" ]; made = [] } 1) done;
    Printf.bprintf out "  ← a - b + length(xs)\n"
  done;
  let names = ref 0 in
  let name letter = incr names; sp "%s%d" letter !names in
  let call scope =
    let n () = number scope (Random.int 2) and xs = array scope (Random.int 2) in
    if !sized && Random.bool () then
      (* Mostly something that has a chance: random numbers seldom lie in a range. *)
      let small () = pick [ n (); n (); "1"; "2"; sp "min(max(%s, 1), 5)" (n ()); sp "(length(%s) - 1)" xs; sp "modulo(%s, 5)" (n ()); sp "max(0, %s)" (n ()) ] in
      if Random.int 12 = 0 then sp "with4(fold(%s, h%d, (f, _) ↦ f), %s, %s, %s, %s)" (pick [ "1..=2"; "0..=5"; xs ]) (Random.int 2) (small ()) (small ()) xs (changed scope xs)
      else if Random.int 8 = 0 then sp "sum(map(%s, d ↦ h%d(d, %s, %s, %s)))" (pick [ "1..=3"; sp "filter(%s, p ↦ p > 0)" xs; sp "0..<length(%s)" xs ]) (Random.int 2) (small ()) xs (changed scope xs)
      else sp "h%d(%s, %s, %s, %s)" (Random.int 2) (small ()) (small ()) xs (pick [ xs; changed scope xs; changed scope xs; array scope (Random.int 2) ])
    else sp "g%d(%s, %s, %s)" (Random.int callees) (n ()) (n ()) xs
  in
  (* A block whose value is a Result. Every name in it is used, as the compiler wants it. *)
  let rec block scope indent depth =
    let line text = Printf.bprintf out "%s%s\n" (String.make indent ' ') text in
    let with_number n = { scope with numbers = n :: n :: scope.numbers } in
    let go scope = block scope indent (depth - 1) and inner scope = block scope (indent + 2) (depth - 1) in
    let given scope = if Random.bool () then "Err(\"no\")" else sp "Ok(%s)" (number scope 1) in
    let last () = line (sp "Ok(%s)" (String.concat " + " (List.sort_uniq compare scope.numbers @ List.map (sp "length(%s)") (List.sort_uniq compare scope.arrays)))) in
    let small () = pick [ number scope 0; "1"; "2"; sp "length(%s)" (pick scope.arrays) ] in
    let one_made kind =
      let i = match kind with T -> 0 | P -> 1 | S -> 2 in
      sp "m%d(%s, %s, %s)" i (small ()) (small ()) (array scope 1)
    in
    if depth = 0 then last ()
    else
      match Random.int (if !typed then 34 else 22) with
      | 22 | 23 | 24 | 25 | 26 ->
          let kind = pick [ T; T; P ] and v = name "t" in
          line (if Random.int 3 = 0 then sp "%s: %s ← %s" v (if kind = T then "T" else "P") (made scope kind) else sp "%s ← %s" v (one_made kind));
          go (with_made scope kind v)
      | 27 | 28 | 29 ->
          let k = name "k" and ks = name "ks" in
          let known = List.filter_map (function S, name -> Some name | _ -> None) scope.made in
          line (sp "match %s" (if known <> [] && Random.bool () then pick known else one_made S));
          line (sp "  Both(%s, %s) →" k ks);
          block { scope with numbers = k :: k :: scope.numbers; arrays = ks :: ks :: scope.arrays } (indent + 4) (depth - 1);
          line (sp "  One(%s) →" k); block (with_number k) (indent + 4) (depth - 1);
          line "  Nothing →"; block scope (indent + 4) (depth - 1)
      | 30 | 31 | 32 | 33 when List.exists (fun (kind, _) -> kind = T) scope.made ->
          let t = snd (List.find (fun (kind, _) -> kind = T) scope.made) and n = name "n" in
          line (sp "%s ← h2(%s, %s, %s)" n t (pick [ small (); t ^ ".at"; "0" ]) (pick [ t ^ ".us"; t ^ ".vs"; changed scope (t ^ ".us") ]));
          go (with_number n)
      | n when n > 21 ->
          let v = name "s" and k = name "k" in
          line (sp "%s ← %s" v (one_made S));
          line (sp "if %s is Both(%s, _) then" v k);
          block (with_made (with_number k) S v) (indent + 2) (depth - 1);
          line "else"; block (with_made scope S v) (indent + 2) (depth - 1)
      | n -> match n with
      | 19 | 20 | 21 ->
          let n = name "n" and xs = array scope (Random.int 2) in
          line (sp "%s ← same(%s, %s)" n (changed scope xs) (if Random.int 3 = 0 then changed scope xs else xs));
          go (with_number n)
      (* A name that comes again, for the rest of the array or for its first item. In the else it is the old one. *)
      | 17 | 18 ->
          (* Not t.us, which is no name. *)
          let is_name xs = not (String.contains xs '.') in
          let xs = pick (List.filter is_name scope.arrays) and n = name "n" in
          let others = List.filter (( <> ) xs) scope.arrays in
          let wanted, below =
            if List.exists is_name others && Random.bool () then (sp "[%s, .._]" xs, { scope with numbers = xs :: xs :: scope.numbers; arrays = others })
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
          line (sp "  [%s, ..%s, %s] →" f r l); block { scope with numbers = f :: l :: scope.numbers; arrays = r :: scope.arrays } (indent + 4) (depth - 1);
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
    let scope = { numbers = [ "x"; "y" ]; arrays = [ "zs" ]; made = [] } in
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
  (* What promises a length or limit is called directly too, since the calls above seldom get to a wrong one. For r0 and r1, x can be a length. *)
  if !sized then
    for i = 0 to 3 do
      for k = 0 to 24 do
        let call = sp "r%d(%d, %d, %s)" i (if i < 2 then Random.int 5 else Random.int 7 - 2) (Random.int 6) (pick [ "[]"; "[1]"; "[0, 2]"; "[2, -1, 3]"; "[1, 1, 4, 0]" ]) in
        Printf.bprintf out "test \"%d of r%d\"\n  assert %s > -1000000\n" k i (if i < 2 then sp "length(%s)" call else call)
      done
    done;
  if !typed then
    for i = 0 to 2 do
      for k = 0 to 24 do
        let zs = pick [ "[]"; "[1]"; "[0, 2]"; "[2, -1, 3]"; "[1, 1, 4, 0]" ] in
        Printf.bprintf out "test \"%d of m%d\"\n  assert f\"{m%d(%d, %d, %s)}\" ≠ \"\"\n" k i i (Random.int 5) (Random.int 6) zs
      done
    done;
  if !sized then (
    Buffer.add_string out alike_types;
    for i = 0 to 3 do alike out i done);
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

(* Prints what is wrong, and gives how much was looked at, how much was proven, how often a length or limit was wrong in the evaluator, how often one of a field or a case, and what was wrong. `show`: also why a program is refused. *)
let run ?(show = false) seed rounds =
  let proven = ref 0 and all = ref 0 and refused = ref 0 and stopped = ref 0 and wrong = ref 0 in
  let limits = ref 0 and unproven = ref 0 and too_far = ref 0 and of_types = ref 0 in
  for round = seed to seed + rounds - 1 do
    Random.init round;
    let text = program () in
    let calls = ref [] and through = ref [] in
    Check.let_through := Some through;
    Proven.limits_asked := 0;
    match Fun.protect ~finally:(fun () -> Check.let_through := None) @@ fun () -> Files.program ~on_call:(fun call -> calls := call :: !calls) ~read:(fun _ -> Error "no file") "p.tes" text with
    | Error ((pos, why) :: _), _ -> incr refused; if show then Printf.printf "%d: line %d: %s\n%s\n" round pos.line why (List.nth (String.split_on_char '\n' text) (pos.line - 1))
    | Error [], _ -> incr refused
    | Ok program, _ ->
        Random.init round;
        let said = (Eval.run_tests program).out in
        stopped := !stopped + List.length (places_of " requires " said);
        let lines = places_of "line " said in
        limits := !limits + !Proven.limits_asked;
        unproven := !unproven + List.length !through;
        (* line 81: h0 wants a: I64[1..=5], but a = 7. The name of the function stands in front of the word, and the line is that of the call or, for a
           result, that of the type. *)
        let broken word ~same_line =
          List.sort_uniq compare (places_of word said)
          |> List.iter (fun i ->
                 incr too_far;
                 let from = Option.value ~default:0 (Option.map succ (String.rindex_from_opt said i '\n')) in
                 let line = String.sub said from (Option.value ~default:(String.length said) (String.index_from_opt said i '\n') - from) in
                 let at = places_of "line " line |> List.filter (fun k -> k < i - from) |> List.rev |> List.hd in
                 let colon = String.index_from line at ':' in
                 let number = int_of_string (String.sub line (at + 5) (colon - at - 5)) and words = String.sub line (colon + 2) (i - from - colon - 2) ^ word in
                 let behind = String.sub line (i - from) (String.length line - (i - from)) in
                 (* h0 wants a: *)
                 (* T wants at:, or S.One wants I64[1..] *)
                 let colon = Option.map succ (String.index_opt behind ':') and comma = List.nth_opt (places_of ", " behind) 0 in
                 let until = match (colon, comma) with Some a, Some b -> min a b | Some a, None | None, Some a -> a | None, None -> String.length behind in
                 let words = if same_line then words ^ String.sub behind (String.length word) (until - String.length word) else words in
                 let is_known ((at : Syntax.pos), why) = String.starts_with ~prefix:words why && ((not same_line) || at.line = number) in
                 if not (List.exists is_known !through) then (
                   incr wrong;
                   Printf.printf "WRONG in program %d: a limit is said to be proven, but: %s\n" round line;
                   if !wrong < 3 then print_endline text))
        in
        if !typed then List.iter (fun words -> of_types := !of_types + List.length (places_of words said)) [ ": T wants "; ": P wants "; ": S.One wants "; ": S.Both wants " ];
        if !sized then (broken " wants " ~same_line:true; broken " gives back " ~same_line:false);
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
  ( sp "%d programs (%d refused), %d conditions, %d proven, %d stops by requires; %d lengths and limits in types, %d proven, %d stops, %d of them in fields and cases; %d wrong" rounds !refused !all !proven !stopped !limits
      (!limits - !unproven) !too_far !of_types !wrong,
    !proven, !too_far, !of_types, !wrong )
