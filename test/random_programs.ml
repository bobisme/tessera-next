(* Random programs, run as native programs and in the evaluator. Both have to give the same text, or stop with the same
   message.

   random_programs SEED COUNT. Each program holds 32 functions; the input says which of them run.

   Starting a program is dear when several agents test at once (bn-mgr). So one start runs all functions that end well; the
   evaluator says which ones do. If that goes wrong, each runs by itself, to find the one. With more than 60 programs each function
   always gets a start of its own, so that no mistake can hide behind another one. *)

open Tessera

type ty = Num | Dec | Str | Boo | Arr of ty | Opt of ty | Pair of ty * ty | Rec
  | Lev (* cases with an order and words *) | Siz (* cases with an order that hold something *)
  | Def (* a record with defaults *)
  | Mon | Bag (* one case with a number and with an array; operators, an order and a look of their own *)

let rec name = function
  | Num -> "I64"
  | Dec -> "F64"
  | Str -> "String"
  | Boo -> "Bool"
  | Arr t -> "Array (" ^ name t ^ ")"
  | Opt t -> "Option (" ^ name t ^ ")"
  | Pair (a, b) -> "(" ^ name a ^ ", " ^ name b ^ ")"
  | Rec -> "Item"
  | Lev -> "Level"
  | Siz -> "Size"
  | Def -> "Flags"
  | Mon -> "Money"
  | Bag -> "Bag"

let has_order t = List.mem t [ Lev; Siz; Mon; Bag ]

let pick options = List.nth options (Random.int (List.length options))
let next = ref 0

let fresh () =
  incr next;
  Printf.sprintf "x%d" !next

(* A name that nobody uses is refused. So a pattern has the name only if it stands in what follows. *)
let if_used x bodies =
  let n = String.length x in
  let stands_in body =
    let is_other i = i >= 0 && i < String.length body && match body.[i] with 'a' .. 'z' | '0' .. '9' -> true | _ -> false in
    let rec go i = i + n <= String.length body && ((String.sub body i n = x && not (is_other (i - 1) || is_other (i + n))) || go (i + 1)) in
    go 0
  in
  if List.exists stands_in bodies then x else "_"

let rest_if_used y bodies = match if_used y bodies with "_" -> pick [ ".."; ".._" ] | y -> ".." ^ y

let rec some_type depth =
  if depth = 0 then pick [ Num; Num; Dec; Str; Boo; Rec; Lev; Siz; Def; Mon; Bag ]
  else pick [ Num; Num; Str; Boo; Dec; Rec; Lev; Siz; Def; Mon; Mon; Bag; Arr (some_type (depth - 1)); Opt (some_type (depth - 1)); Pair (some_type (depth - 1), some_type (depth - 1)) ]

let number () =
  pick [ string_of_int (Random.int 10); string_of_int (Random.int 200 - 100); "9223372036854775807"; "-9223372036854775808"; "4294967296"; "-1"; "0" ]

(* Only every fourth program: each type that is read brings machine code along. *)
let with_json = ref false

(* Has a type JSON? None in Some would be null, as None is. *)
let rec has_json = function
  | _ when not !with_json -> false
  | Opt (Opt _) -> false
  | Arr t | Opt t -> has_json t
  | Pair (a, b) -> has_json a && has_json b
  | _ -> true

(* An expression of this type, made of the names in `scope`. `functions`: those that were made before. *)
let rec make scope functions depth ty =
  let go = make scope functions (depth - 1) in
  let sub scope = make scope functions (depth - 1) in
  let small scope = make scope functions (depth - 2) in
  let names = List.filter_map (fun (name, t) -> if t = ty then Some name else None) scope in
  let leaf () =
    if names <> [] && Random.int 3 > 0 then pick names
    else
      match ty with
      | Num -> number ()
      | Dec -> pick [ "0.5"; "2.0"; "-1.25"; "1e300"; "0.1"; "3.0" ]
      | Str -> pick [ "\"\""; "\"a\""; "\"b c\""; "\"é日ßΣ\""; "\" x\\n\""; "\"12\"" ]
      | Boo -> pick [ "true"; "false" ]
      | Arr _ -> "[]"
      | Opt _ -> "None"
      | Pair (a, b) -> Printf.sprintf "(%s, %s)" (sub scope a) (sub scope b)
      | Rec -> Printf.sprintf "⟨n: %s, t: \"r\"⟩" (number ())
      | Lev -> pick [ "Low"; "Middle"; "High" ]
      | Def -> pick [ "⟨..⟩"; "⟨level: High, ..⟩"; "⟨size: Huge, ..⟩" ]
      | Siz -> pick [ "Tiny"; "Huge"; "Exact(1, \"a\")"; "Deep(High, (1, Low))" ]
      | Mon -> Printf.sprintf "Cents(%s)" (number ())
      | Bag -> pick [ "Bag([])"; "Bag([1, 2])" ]
  in
  if depth <= 0 then match ty with Pair (a, b) -> Printf.sprintf "(%s, %s)" (make scope functions 0 a) (make scope functions 0 b) | _ -> leaf ()
  else
    let x = fresh () in
    let calls = List.filter (fun (_, _, result) -> result = ty) functions in
    let general =
      [
        leaf;
        (fun () -> Printf.sprintf "(if %s then %s else %s)" (go Boo) (go ty) (go ty));
        (fun () ->
          (* Names of a condition, used behind it and in the `then`. *)
          let t = some_type 1 and y = fresh () and z = fresh () in
          let inner = (x, Opt t) :: (y, Arr (Opt t)) :: scope in
          let value = typed (sub inner (Opt t)) (Opt t) in
          let small = make ((z, t) :: inner) functions (depth - 2) in
          let test = small Boo and yes = small ty in
          let second = Printf.sprintf "%s is Some(%s)" value (if_used z [ test; yes ]) in
          let behind = [ value; test; yes ] in
          let first = Printf.sprintf "%s is [%s, %s]" (typed (make scope functions (depth - 2) (Arr (Opt t))) (Arr (Opt t))) (if_used x behind) (rest_if_used y behind) in
          Printf.sprintf "(if %s ∧ %s ∧ %s then %s else %s)" first second test yes (make scope functions (depth - 2) ty));
        (fun () ->
          let t = some_type 1 in
          let body = sub ((x, t) :: scope) ty in
          Printf.sprintf "(match %s\n    Some(%s) → %s\n    None → %s)" (typed (go (Opt t)) (Opt t)) (if_used x [ body ]) body (go ty));
        (fun () -> Printf.sprintf "(match [%s]\n    [%s] → %s\n    _ → impossible(f\"one, and not {%s}\"))" (typed (go ty) ty) x x (match List.find_opt (fun (_, t) -> t = Num) scope with Some (name, _) -> name | None -> "1"));
        (fun () ->
          let t = some_type 1 in
          let y = fresh () in
          let body = sub ((x, t) :: (y, Arr t) :: scope) ty in
          Printf.sprintf "(match %s\n    [%s, %s] → %s\n    _ → %s)" (typed (go (Arr t)) (Arr t)) (if_used x [ body ]) (rest_if_used y [ body ]) body (go ty));
        (fun () ->
          let t = some_type 1 and u = some_type 1 in
          let y = fresh () and z = fresh () in
          let first = sub ((x, t) :: (y, u) :: scope) ty and second = sub ((z, u) :: scope) ty in
          Printf.sprintf "(match %s\n    (Some(%s), %s) → %s\n    (_, %s) → %s)"
            (typed (go (Pair (Opt t, u))) (Pair (Opt t, u))) (if_used x [ first ]) (if_used y [ first ])
            first (if_used z [ second ]) second);
        (fun () ->
          let which = Random.int 5 in
          if which < 2 then itself scope functions depth ty
          else if which = 2 then again scope functions depth ty
          else
            let t = some_type 1 and u = some_type 1 in
            let y = fresh () in
            let value = Pair (Opt t, Pair (u, Arr t)) in
            let guard = if Random.bool () then "" else " if " ^ small ((x, t) :: (y, u) :: scope) Boo in
            let body = sub ((x, t) :: (y, u) :: scope) ty in
            let x = if_used x [ guard; body ] and y = if_used y [ guard; body ] in
            Printf.sprintf "(match %s\n    (Some(%s), (%s, _)) | (_, (%s, [_, %s, ..] | [%s, .._]))%s → %s\n    _ → %s)" (typed (go value) value) x y y x x guard
              body (small scope ty));
        (fun () ->
          (* To JSON and back. The other value would show a mistake. *)
          if Random.bool () || not (has_json ty) then leaf ()
          else Printf.sprintf "getOr(((%s, Bool)).fromJson(toJson((%s, true))), (%s, false)).0" (name ty) (typed (go ty) ty) (leaf ()));
        (fun () ->
          if calls = [] then leaf ()
          else
            let f, params, _ = pick calls in
            Printf.sprintf "%s(%s)" f (String.concat ", " (List.map go params)));
        (fun () ->
          let t = some_type 1 in
          Printf.sprintf "swapped((%s, %s)).0" (typed (go t) t) (typed (go ty) ty));
      ]
    in
    let own =
      match ty with
      | Num ->
          [
            (fun () -> Printf.sprintf "(%s %s %s)" (go Num) (pick [ "+"; "-"; "×"; "//" ]) (go Num));
            (fun () -> Printf.sprintf "%s(%s, %s)" (pick [ "quotient"; "remainder" ]) (go Num) (go Num));
            (fun () -> Printf.sprintf "length(%s)" (go Str));
            (fun () -> Printf.sprintf "%s(%s)" (pick [ "floor"; "ceiling"; "round"; "truncate" ]) (typed (go Dec) Dec));
            (fun () -> Printf.sprintf "sum(%s)" (typed (go (Arr Num)) (Arr Num)));
            (fun () ->
              let body = sub ((x, Num) :: ("y" ^ x, Num) :: scope) Num in
              Printf.sprintf "fold(%s, %s, (%s, %s) ↦ %s)" (typed (go (Arr Num)) (Arr Num)) (go Num) (if_used x [ body ]) (if_used ("y" ^ x) [ body ]) body);
            (fun () -> Printf.sprintf "%s.n" (typed (go Rec) Rec));
            (fun () -> Printf.sprintf "(-(%s))" (go Num));
            (fun () -> Printf.sprintf "%s[%d]" (typed (go (Arr Num)) (Arr Num)) (Random.int 3));
          ]
      | Dec ->
          [
            (fun () -> Printf.sprintf "(%s %s %s)" (typed (go Dec) Dec) (pick [ "+"; "-"; "×"; "÷" ]) (typed (go Dec) Dec));
            (fun () -> Printf.sprintf "(%s ÷ %s)" (typed (go Num) Num) (typed (go Num) Num));
            (fun () -> Printf.sprintf "F64.from(%s)" (go Num));
            (fun () -> Printf.sprintf "sqrt(abs(%s))" (typed (go Dec) Dec));
            (fun () -> Printf.sprintf "getOr(F64.parse(%s), %s)" (go Str) (go Dec));
          ]
      | Str ->
          [
            (fun () -> Printf.sprintf "f\"{%s}-{%s}\"" (flat go Str) (flat go (some_type 1)));
            (fun () -> Printf.sprintf "f\"{%s}\"" (flat go (some_type 2)));
            (fun () -> let t = some_type 2 in if has_json t then Printf.sprintf "toJson(%s)" (typed (go t) t) else go Str);
            (fun () ->
              let t = some_type 1 in
              if not !with_json then go Str else
              Printf.sprintf "f\"{(Array (%s)).fromJson%s(toJson([%s]))}\"" (name t) (pick [ ""; "Strict" ]) (flat go (some_type 0)));
            (fun () ->
              let t = pick [ Str; Num; Rec ] and k = pick [ Str; Num; Boo ] in
              let key = flat (sub ((x, t) :: scope)) k in
              Printf.sprintf "f\"{entries(groupBy(%s, %s ↦ %s))}\"" (flat go (Arr t)) (if_used x [ key ]) key);
            (fun () -> Printf.sprintf "padStart(%s, %d, '.')" (go Str) (Random.int 9));
            (fun () -> Printf.sprintf "join(%s, \"+\")" (typed (go (Arr Str)) (Arr Str)));
            (fun () -> Printf.sprintf "formatFixed(%s, %d)" (typed (go Dec) Dec) (Random.int 4));
            (fun () -> Printf.sprintf "%s(%s)" (pick [ "upper"; "lower" ]) (typed (go Str) Str));
          ]
      | Boo ->
          [
            (fun () -> Printf.sprintf "(%s %s %s)" (typed (go Num) Num) (pick [ "<"; "≤"; ">"; "≥"; "="; "≠" ]) (typed (go Num) Num));
            (fun () -> Printf.sprintf "(%s %s %s)" (typed (go Dec) Dec) (pick [ "<"; "≤"; ">"; "≥"; "="; "≠" ]) (typed (go Dec) Dec));
            (fun () ->
              let t = some_type 2 in
              Printf.sprintf "(%s = %s)" (typed (go t) t) (typed (go t) t));
            (fun () -> Printf.sprintf "(%s ∧ %s)" (go Boo) (go Boo));
            (fun () -> Printf.sprintf "(%s ∨ %s)" (go Boo) (go Boo));
            (fun () -> Printf.sprintf "(¬%s)" (go Boo));
            (fun () -> Printf.sprintf "(%s %s %s)" (typed (go (Opt Lev)) (Opt Lev)) (pick [ "is"; "is not" ]) (pick [ "None"; "Some(Low)"; "Some(Middle | High)"; "Some(_)" ]));
            (fun () ->
              let body = sub ((x, Num) :: scope) Boo in
              Printf.sprintf "(%s is Exact(%s, _) ∧ %s)" (typed (go Siz) Siz) (if_used x [ body ]) body);
            (fun () -> Printf.sprintf "(%s < %s)" (typed (go Str) Str) (typed (go Str) Str));
            (fun () ->
              let t = pick [ Lev; Siz; Mon; Bag; Pair (Lev, Num); Pair (Str, Siz); Pair (Bag, Mon) ] in
              Printf.sprintf "(%s %s %s)" (typed (go t) t) (pick [ "<"; "≤"; ">"; "≥"; "="; "≠" ]) (typed (go t) t));
            (fun () -> Printf.sprintf "(%s ∈ %s)" (typed (go Num) Num) (typed (go (Arr Num)) (Arr Num)));
          ]
      | Arr t ->
          [
            (fun () -> Printf.sprintf "[%s, ..%s]" (go t) (go ty));
            (fun () -> Printf.sprintf "[..%s, %s]" (go ty) (go t));
            (fun () -> Printf.sprintf "[%s, %s]" (go t) (go t));
            (fun () ->
              let from = some_type 1 in
              let body = sub ((x, from) :: scope) t in
              Printf.sprintf "map(%s, %s ↦ %s)" (typed (go (Arr from)) (Arr from)) (if_used x [ body ]) body);
            (fun () ->
              let body = sub ((x, t) :: scope) Boo in
              Printf.sprintf "filter(%s, %s ↦ %s)" (typed (go ty) ty) (if_used x [ body ]) body);
            (fun () -> if has_order t then Printf.sprintf "sort(%s)" (typed (go ty) ty) else go ty);
            (fun () ->
              let k = pick [ Lev; Siz; Mon; Bag ] in
              let key = typed (sub ((x, t) :: scope) k) k in
              Printf.sprintf "sortBy(%s, %s ↦ descending(%s))" (typed (go ty) ty) (if_used x [ key ]) key);
            (fun () ->
              let first = sub ((x, t) :: scope) Num and second = typed (sub ((x, t) :: scope) Str) Str in
              Printf.sprintf "sortBy(%s, %s ↦ (%s, descending(%s)))" (typed (go ty) ty) (if_used x [ first; second ]) first second);
          ]
      | Opt t ->
          (fun () -> Printf.sprintf "Some(%s)" (go t))
          :: (if has_order t then [ (fun () -> Printf.sprintf "%s(%s)" (pick [ "min"; "max" ]) (typed (go (Arr t)) (Arr t))) ] else [])
      | Lev ->
          [
            (fun () -> Printf.sprintf "%s.level" (typed (go Def) Def));
            (fun () -> Printf.sprintf "getOr(Level.parse(%s), %s)" (pick [ "\"low\""; "\"Middle\""; "\"High\""; go Str; Printf.sprintf "f\"{%s}\"" (flat go Lev) ]) (go Lev));
            (fun () -> Printf.sprintf "%s(%s, %s)" (pick [ "min"; "max" ]) (typed (go Lev) Lev) (typed (go Lev) Lev));
          ]
      | Def ->
          [
            (fun () -> Printf.sprintf "⟨%s: %s, ..⟩" "size" (go Siz));
            (fun () -> Printf.sprintf "⟨names: %s, level: %s, ..⟩" (go (Arr Str)) (go Lev));
            (fun () -> Printf.sprintf "⟨..%s, level: %s⟩" (typed (go Def) Def) (go Lev));
          ]
      | Siz ->
          [
            (fun () -> Printf.sprintf "%s.size" (typed (go Def) Def));
            (fun () -> Printf.sprintf "Exact(%s, %s)" (go Num) (go Str));
            (fun () -> Printf.sprintf "Deep(%s, (%s, %s))" (go Lev) (go Num) (go Lev));
            (fun () -> Printf.sprintf "%s(%s, %s)" (pick [ "min"; "max" ]) (typed (go Siz) Siz) (typed (go Siz) Siz));
            (fun () ->
              let y = fresh () in
              let first = sub ((x, Num) :: scope) Siz and second = sub ((y, Lev) :: scope) Siz in
              Printf.sprintf "(match %s\n    Exact(%s, _) → %s\n    Deep(%s, _) → %s\n    _ → %s)" (typed (go Siz) Siz) (if_used x [ first ]) first (if_used y [ second ]) second
                (go Siz));
          ]
      | Mon ->
          [
            (fun () -> Printf.sprintf "(%s %s %s)" (typed (go Mon) Mon) (pick [ "+"; "-" ]) (typed (go Mon) Mon));
            (fun () -> Printf.sprintf "(%s × %s)" (typed (go Mon) Mon) (typed (go Num) Num));
            (fun () -> Printf.sprintf "(%s × %s)" (typed (go Num) Num) (typed (go Mon) Mon));
            (fun () -> Printf.sprintf "(-%s)" (typed (go Mon) Mon));
            (fun () -> Printf.sprintf "sum(%s)" (typed (go (Arr Mon)) (Arr Mon)));
            (fun () -> Printf.sprintf "Cents(%s)" (go Num));
            (fun () -> let body = sub ((x, Num) :: scope) Mon in Printf.sprintf "(match %s\n    Cents(%s) → %s)" (typed (go Mon) Mon) (if_used x [ body ]) body);
            (fun () -> Printf.sprintf "%s(%s, %s)" (pick [ "min"; "max"; "generic" ]) (typed (go Mon) Mon) (typed (go Mon) Mon));
          ]
      | Bag ->
          [
            (fun () -> Printf.sprintf "(%s + %s)" (typed (go Bag) Bag) (typed (go Bag) Bag));
            (fun () -> Printf.sprintf "sum(%s)" (typed (go (Arr Bag)) (Arr Bag)));
            (fun () -> Printf.sprintf "Bag(%s)" (go (Arr Num)));
            (fun () -> let body = sub ((x, Arr Num) :: scope) Bag in Printf.sprintf "(match %s\n    Bag(%s) → %s)" (typed (go Bag) Bag) (if_used x [ body ]) body);
          ]
      | Pair (a, b) -> [ (fun () -> Printf.sprintf "(%s, %s)" (go a) (go b)) ]
      | Rec -> [ (fun () -> Printf.sprintf "⟨n: %s, t: %s⟩" (go Num) (go Str)); (fun () -> Printf.sprintf "⟨..%s, t: %s⟩" (typed (go Rec) Rec) (go Str)) ]
    in
    (pick (own @ own @ general)) ()

(* A local function that calls itself, in the last place or not. *)
and itself scope functions depth ty =
  let small scope = make scope functions (depth - 2) and x = fresh () in
  let g = fresh () and y = fresh () and t = some_type 1 in
  let inside = (x, Num) :: (y, ty) :: scope in
  let again = Printf.sprintf "%s(%s - 1, %s)" g x (small inside ty) in
  let next = if Random.bool () then again else Printf.sprintf "swapped((%s, %s)).0" (typed (small inside t) t) again in
  Printf.sprintf "(match 0\n    _ →\n     %s(%s: I64, %s: %s) → %s ← if %s ≤ 0 then %s else %s\n     %s(%d, %s))" g x y (name ty) (name ty) x y next g
    (Random.int 4) (small scope ty)

(* Names that are bound again, from their old values. *)
and again scope functions depth ty =
  let small scope = make scope functions (depth - 2) and x = fresh () and y = fresh () in
  let t = some_type 1 in
  let inside = (x, t) :: (y, Arr t) :: scope in
  let one () =
    pick
      [
        Printf.sprintf "%s ← (if %s then %s else %s)" x (small inside Boo) (typed (small inside t) t) x;
        Printf.sprintf "%s ← [..%s, %s]" y y (small inside t);
        Printf.sprintf "(%s, %s) ← (%s, [%s, ..%s])" x y (typed (small inside t) t) x y;
        Printf.sprintf "(%s, %s) ← swapped((%s, %s))" y x x y;
      ]
  in
  let used = Printf.sprintf "swapped(((%s, %s), %s)).0" x y (typed (small inside ty) ty) in
  Printf.sprintf "(match %s\n    [%s, ..%s] →\n     %s\n     %s\n     %s\n    _ → %s)" (typed (small scope (Arr t)) (Arr t)) x y (one ()) (one ()) used (small scope ty)

(* A value says its type, where the place does not: by a function that only hands it on. *)
and typed value ty =
  let what = match ty with Num -> "num" | Dec -> "dec" | Str -> "str" | Boo -> "boo" | Rec -> "rec" | Lev -> "lev" | Siz -> "siz" | Def -> "def" | Mon -> "mon" | Bag -> "bag" | _ -> "" in
  if what <> "" then Printf.sprintf "%s(%s)" what value
  else Printf.sprintf "((v: %s) ↦ v)(%s)" (name ty) value

(* A value in a text has to stand on one line. *)
and flat go ty =
  let rec try_ n =
    let value = typed (go ty) ty in
    if not (String.contains value '\n') then value else if n = 0 then typed (make [] [] 0 ty) ty else try_ (n - 1)
  in
  try_ 20

let head =
  "type Item ← ⟨n: I64, t: String⟩\ntype Level ← Low as \"low\" < Middle < High as \"a, b\"\n\
   type Size ← Tiny as \"tiny\" < Exact(I64, String) < Deep(Level, (I64, Level)) < Huge\nlev(x: Level) → Level ← x\nsiz(x: Size) → Size ← x\n\
   type Flags ← ⟨names: Array String ← words(\"a b\"), level: Level ← Middle, size: Size ← Exact(limit, \"x\")⟩\ndef(x: Flags) → Flags ← x\nlimit ← 7\n\
   type Money ← Cents(I64)\n  Cents(a) + Cents(b) ← Cents(a + b)\n  Cents(a) - Cents(b) ← Cents(a - b)\n  Cents(a) × (k: I64) ← Cents(a × k)\n\
  \  (a: I64) × Cents(b) ← Cents(b - a)\n  -Cents(a) ← Cents(remainder(a, 7))\n  0 ← Cents(3)\n  Cents(a) < Cents(b) ← remainder(a, 10) < remainder(b, 10)\n  f\"{Cents(a)}\" ← f\"{a} ct\"\n\
   type Bag ← Bag(Array I64)\n  Bag(a) + Bag(b) ← Bag([..a, ..b])\n  0 ← Bag([0])\n  Bag(a) < Bag(b) ← length(a) < length(b)\n  f\"{Bag(a)}\" ← f\"{length(a)}{a}\"\n\
   mon(x: Money) → Money ← x\nbag(x: Bag) → Bag ← x\ngeneric(a: a, b: a) → a\n  where Ord a\n  ← if a ≤ b then b else a\n\
   num(x: I64) → I64 ← x\ndec(x: F64) → F64 ← x\nstr(x: String) → String ← x\n\
   boo(x: Bool) → Bool ← x\nrec(x: Item) → Item ← x\nswapped((a, b): (a, b)) → (b, a) ← (b, a)\n"

let program size =
  with_json := Random.int 4 = 0;
  let rec go i functions lines =
    if i = size then (functions, List.rev lines)
    else
      let params = List.init (Random.int 3) (fun _ -> some_type 1) in
      let result = some_type 2 in
      let scope = List.map (fun t -> (fresh (), t)) params in
      let body = make scope functions 4 result in
      let f = Printf.sprintf "f%d" i in
      (* In a list, so that the compiler does not work it out and refuse the calls. *)
      let promise word scope = if Random.int 16 > 0 then "" else Printf.sprintf "\n  %s [%s][0]" word (flat (make scope functions 1) Boo) in
      let requires = promise "requires" scope in
      let ensures = promise "ensures" (("result", result) :: scope) in
      let line =
        Printf.sprintf "%s(%s) → (result: %s)%s%s\n  ←\n  %s" f
          (String.concat ", " (List.map (fun (x, t) -> x ^ ": " ^ name t) scope))
          (name result) requires ensures body
      in
      go (i + 1) ((f, params, result) :: functions) (line :: lines)
  in
  let functions, lines = go 0 [] [] in
  let cases =
    List.mapi
      (fun i (f, params, _) ->
        let call = Printf.sprintf "%s(%s)" f (String.concat ", " (List.map (make [] [] 1) params)) in
        Printf.sprintf "  \"%d\" →\n    value ← %s\n    f\"{value}\"" i call)
      (List.rev functions)
  in
  let one = "one(input: String) → String ← match input\n" ^ String.concat "\n" cases ^ "\n  _ → \"none\"" in
  let main = one ^ "\nmain(input: String) → String ← join(map(words(input), one), \"\\n\")" in
  head ^ String.concat "\n" lines ^ "\n" ^ main ^ "\n"

let folder = Filename.temp_dir "tessera-random" ""

let setup = Results.setup ()
let unchanged = 3

(* The exit code: 0 if both agree on all functions; `unchanged` if so, and the native program did not have to run again. *)
let one ~quick seed size =
  Random.init seed;
  let text = program size in
  let base = Filename.concat folder (string_of_int seed) in
  let bad why =
    (* Beside this program in _build, so that it goes away with it. *)
    let kept = Filename.concat (Sys.getcwd ()) (Printf.sprintf "random-%d.tes" seed) in
    Build.write_file kept text;
    Printf.printf "seed %d: %s\n  the program is in %s\n%!" seed why kept;
    1
  in
  match Check.program ~file:"random.tes" [ Check.single "random.tes" (Parser.program "random.tes" text) ] with
  | exception Syntax.Mistake (pos, message) -> bad (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
  | Error ((pos, message) :: _) -> bad (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
  | Error [] -> assert false
  | Ok program -> (
      let single = List.map (fun input -> (input, Eval.run_main program input)) (List.init size string_of_int) in
      let well, stop = List.partition (fun (_, (o : Eval.outcome)) -> o.code = 0) single in
      let together =
        let all separator what = String.concat separator (List.map what well) in
        (all " " fst, { Eval.out = all "\n" (fun (_, (o : Eval.outcome)) -> o.out); err = ""; code = 0 })
      in
      let runs = if quick && List.length well > 1 then together :: stop else single in
      let text = Clif.program (Lower.run program) in
      let key = Results.key ~setup ~text ~inputs:(List.map fst runs) in
      match if quick then Results.find ~setup key else None with
      | Some outcomes when outcomes = List.map snd runs -> unchanged
      | _ -> (
          match Build.link_text text base with
          | exception Build.Failed why ->
              Results.failed ~setup None;
              bad why
          | () ->
              let native = Hashtbl.create size in
              let differs (input, wanted) =
                let usual = Build.execute ~input base [] in
                let checked = Build.execute ~check:true ~input base [] in
                Hashtbl.replace native input usual;
                if wanted = usual && usual = checked then None
                else
                  let show (o : Eval.outcome) = Printf.sprintf "%S %S code %d" o.out o.err o.code in
                  Some
                    (Printf.sprintf "input %s\n  evaluator: %s\n  native:    %s\n  checked:   %s" input (show wanted) (show usual)
                       (show checked))
              in
              let found =
                match List.nth_opt (List.filter_map differs runs) 0 with
                | Some why when runs != single -> (
                    match List.find_map differs single with
                    | Some why -> Some why
                    | None -> Some ("each function by itself is right, but not one after the other in one start\n" ^ why))
                | found -> found
              in
              Sys.remove base;
              let outcomes = List.filter_map (fun (input, _) -> Hashtbl.find_opt native input) runs in
              match found with
              | Some why ->
                  Results.failed ~setup (Some (key, outcomes));
                  bad why
              | None ->
                  ignore (Results.note_change (Printf.sprintf "seed %d" seed) key outcomes);
                  if quick then Results.passed key outcomes;
                  0))

let () =
  if Sys.argv.(1) = "text" then (Random.init (int_of_string Sys.argv.(2)); print_string (program 32); exit 0);
  let before = Build.cores () in
  let first = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  let size = 32 in
  let at_once = 16 in
  let failed = ref 0 and same = ref 0 in
  (* Here, so that not every process below checks the library again. *)
  ignore (Lazy.force Check.library);
  let wait () = match Unix.wait () with _, Unix.WEXITED 0 -> () | _, Unix.WEXITED 3 -> incr same | _ -> incr failed in
  for i = 0 to count - 1 do
    if i >= at_once then wait ();
    flush_all ();
    if Unix.fork () = 0 then Unix._exit (one ~quick:(count <= 60) (first + i) size)
  done;
  for _ = 1 to min count at_once do wait () done;
  Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  Sys.rmdir folder;
  Printf.printf "random programs: %d of %d agree, %d functions each; %d unchanged, not run again\n" (count - !failed) count size !same;
  let quick = Cost.within_limit "random programs" (float_of_int count /. 5.0) in
  let busy () =
    let t = Unix.times () in
    Build.is_busy ~before ~after:(Build.cores ()) ~ours:(t.tms_utime +. t.tms_stime +. t.tms_cutime +. t.tms_cstime)
  in
  (* Bob on 2026-12-28: on a busy machine this limit only warns. *)
  let too_slow = count <= 60 && (not quick) && not (busy () && (print_endline "warning: over the limit, but other programs keep this machine busy; run ./check all again when it is quiet"; true)) in
  if !failed > 0 || too_slow then exit 1
