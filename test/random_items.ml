(* Random programs with limits inside of types: Array D, Option (Array D [1..]), Dict D I64, where D is I64[1..=4]. What is known of an item, and is what is made here good enough?
   Proven_random.run judges them: a limit that is said to be proven must never stop a run, and each value has to be what the prover takes it for. *)

let pick list = List.nth list (Random.int (List.length list))
let sp = Printf.sprintf

(* What a value is like, without its limits. *)
type shape = I | Array of shape | Option of shape | Result of shape | Dict of shape * shape | Set of shape | Pair of shape * shape

let limits = [ ("D", "1..=4"); ("E", "0..=9"); ("N", "0..") ]

(* This type with limits at some places, and a value that keeps them. *)
let rec limited shape =
  match shape with
  | I -> (
      match Random.int 6 with
      | 0 | 1 | 2 -> ("D", fun () -> string_of_int (1 + Random.int 4))
      | 3 -> ("E", fun () -> string_of_int (Random.int 10))
      | 4 -> ("N", fun () -> string_of_int (Random.int 12))
      | _ -> ("I64", fun () -> string_of_int (Random.int 14 - 3)))
  | Array s ->
      let name, value = limited s and full = Random.int 5 = 0 in
      ((sp "Array %s%s" (inner s name) (if full then " [1..]" else "")), fun () -> sp "[%s]" (several value (if full then 1 else 0)))
  | Option s -> let name, value = limited s in (sp "Option %s" (inner s name), fun () -> if Random.int 3 = 0 then "None" else sp "Some(%s)" (value ()))
  | Result s -> let name, value = limited s in (sp "Result %s String" (inner s name), fun () -> if Random.int 3 = 0 then "Err(\"a\")" else sp "Ok(%s)" (value ()))
  | Set s -> let name, value = limited s in (sp "Set %s" (inner s name), fun () -> sp "Set.from([%s])" (several value 0))
  | Dict (k, v) ->
      let key, a = limited k and name, b = limited v in
      (sp "Dict %s %s" (inner k key) (inner v name), fun () -> sp "Dict.from([%s])" (several (fun () -> sp "(%s, %s)" (a ()) (b ())) 0))
  | Pair (l, r) -> let left, a = limited l and right, b = limited r in (sp "(%s, %s)" left right, fun () -> sp "(%s, %s)" (a ()) (b ()))

and inner shape name = match shape with I | Pair _ -> name | _ -> sp "(%s)" name
and several value least = String.concat ", " (List.init (least + Random.int 4) (fun _ -> value ()))

let count = ref 0
let name letter = incr count; sp "%s%d" letter !count
let uses body name = List.mem name (Str.split (Str.regexp "[^a-zA-Z0-9]+") body)
let named body name = if uses body name then name else "_"

(* The names for a value of this shape: those of its parts, if it is a pair. *)
let rec taken shape =
  match shape with
  | Pair (a, b) ->
      let left, xs = taken a and right, ys = taken b in
      ((fun body -> sp "(%s, %s)" (left body) (right body)), xs @ ys)
  | _ -> let q = name "q" in ((fun body -> named body q), [ (q, shape) ])

(* A function of one such value: the names are used in what `make` gives. *)
let by scope shape make =
  let pattern, names = taken shape in
  let body = make (names @ names @ scope) in
  match shape with Pair _ -> sp "(%s) ↦ %s" (pattern body) body | _ -> sp "%s ↦ %s" (pattern body) body

let by_two scope a b make =
  let first, xs = taken a and second, ys = taken b in
  let body = make (xs @ xs @ ys @ scope) xs in
  sp "(%s, %s) ↦ %s" (first body) (second body) body

let small () = pick [ "0"; "1"; "2"; "3"; "4"; "5"; "9" ]
let any_shape () = pick [ I; I; I; Pair (I, I); Array I; Option I ]

let rec value scope shape depth =
  let here = List.filter (fun (_, s) -> s = shape) scope in
  if depth <= 0 || (here <> [] && Random.int 3 = 0) then
    match here with
    | [] -> plain scope shape
    | _ -> fst (pick here)
  else made scope shape (depth - 1)

(* As short as it can be. *)
and plain scope shape =
  match shape with
  | I -> small ()
  | Array s -> if Random.bool () then "[]" else sp "[%s]" (value scope s 0)
  | Option s -> if Random.int 3 = 0 then "None" else sp "Some(%s)" (value scope s 0)
  | Result s -> if Random.int 3 = 0 then "Err(\"b\")" else sp "Ok(%s)" (value scope s 0)
  | Set s -> sp "Set.from([%s])" (value scope s 0)
  | Dict (k, v) -> sp "Dict.from([(%s, %s)])" (value scope k 0) (value scope v 0)
  | Pair (a, b) -> sp "(%s, %s)" (value scope a 0) (value scope b 0)

and test scope depth =
  let n () = value scope I depth in
  match Random.int 9 with
  | 0 | 1 -> sp "%s > %s" (n ()) (small ())
  | 2 | 3 -> sp "1 ≤ %s ≤ 4" (n ())
  | 4 -> sp "0 ≤ %s ≤ %s" (n ()) (small ())
  | 5 -> sp "%s ≠ %s" (n ()) (small ())
  | 6 -> sp "¬(%s < %s)" (n ()) (small ())
  | 7 -> sp "%s > %s" (n ()) (n ())
  | _ -> sp "(%s > 0 ∧ %s < 5)" (n ()) (n ())

and made scope shape depth =
  let v ?(scope = scope) s = value scope s depth in
  let choice () = let a = v shape in sp "(if %s then %s else %s)" (test scope 0) a (v shape) in
  (* A function that gives this for an item of that. *)
  let to_ from result = by scope from (fun scope -> v ~scope result) in
  let that s = by scope s (fun scope -> test scope 0) in
  match shape with
  | I -> (
      match Random.int 12 with
      | 0 -> sp "(%s + %s)" (v I) (small ())
      | 1 -> sp "(modulo(%s, 4) + 1)" (v I)
      | 2 -> sp "min(max(%s, %s), %s)" (v I) (small ()) (small ())
      | 3 -> sp "length(%s)" (v (Array I))
      | 4 | 5 -> sp "getOr(%s, %s)" (v (Option I)) (small ())
      | 6 -> sp "getOr(%s, %s)" (v (Result I)) (small ())
      | 7 -> let from = any_shape () in sp "fold(%s, %s, %s)" (v (Array from)) (small ()) (by_two scope I from (fun scope _ -> v ~scope I))
      | 8 -> let d = v (Dict (I, I)) in sp "getOr(get(%s, %s), %s)" d (small ()) (small ())
      (* With a number in it: the evaluator ends with an exception for the sum of items whose type nobody knows (bn-2mw). *)
      | 9 -> sp "sum([..%s, 0])" (v (Array I))
      | _ -> choice ())
  | Pair (a, b) -> if Random.int 3 = 0 then choice () else sp "(%s, %s)" (v a) (v b)
  | Array s -> (
      let xs () = v (Array s) in
      let from = any_shape () in
      let own =
        match s with
        | I -> [ (fun () -> sp "sort(%s)" (xs ())); (fun () -> sp "keys(%s)" (v (Dict (I, any_shape ())))); (fun () -> sp "Set.items(%s)" (v (Set I))); (fun () -> sp "1..=%d" (1 + Random.int 9)) ]
        | Pair (I, t) -> [ (fun () -> sp "enumerate(%s)" (v (Array t))); (fun () -> sp "entries(%s)" (v (Dict (I, t)))); (fun () -> let xs = v (Array t) in sp "zip(sort(map(%s, %s)), %s)" xs (to_ t I) xs);
                           (fun () -> let xs = v (Array t) in sp "zip(map(%s, %s), %s)" xs (to_ t I) xs); (fun () -> let xs = v (Array t) in sp "zip(map(%s, %s), map(%s, %s))" xs (to_ t I) xs (to_ t t)) ]
        | Array t -> [ (fun () -> sp "chunks(%s, 2)" (v (Array t))); (fun () -> sp "windows(%s, 2)" (v (Array t))); (fun () -> sp "values(groupBy(%s, %s))" (v (Array t)) (to_ t I)) ]
        | _ -> []
      in
      let own = match s with Pair (a, b) when a = b -> (fun () -> sp "pairs(%s)" (v (Array a))) :: own | _ -> own in
      match Random.int (if own = [] then 24 else 28) with
      | 0 -> sp "[..%s, %s]" (xs ()) (v s)
      | 1 -> sp "[%s, ..%s]" (v s) (xs ())
      | 2 -> sp "[%s, %s]" (v s) (v s)
      | 3 | 4 | 5 -> sp "map(%s, %s)" (v (Array from)) (to_ from s)
      | 6 | 7 -> sp "filter(%s, %s)" (xs ()) (that s)
      | 8 -> sp "%s(%s)" (pick [ "reverse"; "distinct" ]) (xs ())
      | 9 -> sp "%s(%s, %s)" (pick [ "take"; "drop"; "takeLast"; "dropLast" ]) (xs ()) (small ())
      | 10 | 11 -> sp "filterMap(%s, %s)" (v (Array from)) (to_ from (Option s))
      | 12 -> sp "flatMap(%s, %s)" (v (Array from)) (to_ from (Array s))
      | 13 -> if depth > 1 then sp "flatten(%s)" (v (Array (Array s))) else xs ()
      | 14 -> sp "values(%s)" (v (Dict (I, s)))
      | 15 | 16 -> let xs = name "u" in sp "(if %s is [_, .._] then %s else [])" (pick [ value scope (Array s) 0 ]) (let ys = v (Array s) in ignore xs; ys)
      | 17 -> let a = value scope (Array s) 0 in sp "(if isEmpty(%s) then %s else update(%s, 0, %s))" a a a (to_ s s)
      | 18 -> sp "Array.repeat(2, %s)" (v s)
      | 19 | 20 ->
          let body scope names = let kept = fst (List.hd names) in pick [ sp "[..%s, %s]" kept (v ~scope s); sp "(if %s then [..%s, %s] else %s)" (test scope 0) kept (v ~scope s) kept; sp "drop([..%s, %s], 1)" kept (v ~scope s) ] in
          sp "fold(%s, %s, %s)" (v (Array from)) (pick [ "[]"; xs () ]) (by_two scope (Array s) from body)
      | 21 -> sp "%s(%s, %s)" (pick [ "takeWhile"; "dropWhile" ]) (xs ()) (that s)
      | 22 | 23 -> choice ()
      | _ -> (pick own) ())
  | Option s -> (
      let from = any_shape () in
      match Random.int 14 with
      | 0 -> sp "Some(%s)" (v s)
      | 1 -> sp "first(%s)" (v (Array s))
      | 2 -> sp "last(%s)" (v (Array s))
      | 3 -> sp "find(%s, %s)" (v (Array s)) (that s)
      | 4 -> sp "get(%s, %s)" (v (Array s)) (small ())
      | 5 -> sp "get(%s, %s)" (v (Dict (I, s))) (small ())
      | 6 | 7 -> sp "map(%s, %s)" (v (Option from)) (to_ from s)
      | 8 -> sp "andThen(%s, %s)" (v (Option from)) (to_ from (Option s))
      | 9 -> sp "filter(%s, %s)" (v (Option s)) (that s)
      | 10 -> sp "orElse(%s, %s)" (v (Option s)) (v (Option s))
      | 11 -> sp "toOption(%s)" (v (Result s))
      | 12 when s = I -> sp "%s(%s)" (pick [ "min"; "max" ]) (v (Array I))
      | _ -> choice ())
  | Result s -> (
      let from = any_shape () in
      match Random.int 8 with
      | 0 -> sp "Ok(%s)" (v s)
      | 1 | 2 -> sp "okOr(%s, \"c\")" (v (Option s))
      | 3 -> sp "map(%s, %s)" (v (Result from)) (to_ from s)
      | 4 -> sp "andThen(%s, %s)" (v (Result from)) (to_ from (Result s))
      | 5 -> ( match s with Array t -> sp "tryMap(%s, %s)" (v (Array from)) (to_ from (Result t)) | _ -> choice ())
      | 6 -> sp "mapErr(%s, w ↦ f\"{w}d\")" (v (Result s))
      | _ -> choice ())
  | Dict (k, t) -> (
      let d () = v (Dict (k, t)) in
      match Random.int 9 with
      | 0 | 1 -> sp "Dict.from(%s)" (v (Array (Pair (k, t))))
      | 2 | 3 -> sp "insert(%s, %s, %s)" (d ()) (v k) (v t)
      | 4 -> sp "remove(%s, %s)" (d ()) (v k)
      | 5 -> sp "Dict.mapValues(%s, %s)" (d ()) (to_ t t)
      | 6 -> sp "Dict.merge(%s, %s)" (d ()) (d ())
      | 7 when t = I -> sp "frequencies(%s)" (v (Array k))
      | 7 -> ( match t with Array s -> sp "groupBy(%s, %s)" (v (Array s)) (to_ s k) | _ -> choice ())
      | _ -> choice ())
  | Set s -> (
      let set () = v (Set s) in
      match Random.int 6 with
      | 0 | 1 -> sp "Set.from(%s)" (v (Array s))
      | 2 -> sp "Set.insert(%s, %s)" (set ()) (v s)
      | 3 -> sp "Set.%s(%s, %s)" (pick [ "union"; "intersection"; "difference" ]) (set ()) (set ())
      | 4 -> sp "Set.remove(%s, %s)" (set ()) (v s)
      | _ -> choice ())

let shapes = [ I; Array I; Array I; Array I; Option I; Result I; Array (Array I); Array (Option I); Option (Array I); Dict (I, I); Dict (I, Array I); Set I; Pair (I, Array I); Array (Pair (I, I)); Result (Array I) ]

let program () =
  let out = Buffer.create 4000 in
  count := 0;
  List.iter (fun (name, limit) -> Printf.bprintf out "type %s ← I64[%s]\n" name limit) limits;
  let wants = List.init 5 (fun i -> let shape = if i = 0 then I else pick shapes in (sp "k%d" i, shape, limited shape)) in
  List.iter (fun (name, _, (ty, _)) -> Printf.bprintf out "%s(p: %s) → I64 ← length(f\"{p}\")\n" name ty) wants;
  let item = match wants with (name, _, _) :: _ -> name | [] -> "" in
  for i = 0 to 9 do
    let p = pick shapes and r = pick shapes in
    let of_p, a_p = limited p and of_r, a_r = limited r in
    let scope = [ ("p", p); ("p", p); ("r", r); ("n", I); ("zs", Array I) ] in
    let depth = 1 + Random.int 3 in
    (* Some take one of the values as it is: what is known of it has to be right too. *)
    let rec good shape text =
      match shape with
      | I -> sp "%s(%s)" item text
      | Array s | Set s -> let xs = match shape with Set _ -> sp "Set.items(%s)" text | _ -> text in sp "sum(map(%s, %s))" xs (each s)
      | Option s | Result s -> let q = name "q" in sp "(if %s is %s(%s) then %s else 0)" text (match shape with Option _ -> "Some" | _ -> "Ok") q (good s q)
      | Dict (k, v) -> sp "sum(map(entries(%s), %s))" text (each (Pair (k, v)))
      | Pair _ -> sp "sum(map([%s], %s))" text (each shape)
    and each shape = by scope shape (fun names -> let q, s = pick (List.filteri (fun i _ -> i < if match shape with Pair _ -> true | _ -> false then 2 else 1) names) in good s q) in
    let shape = pick [ p; r; pick shapes ] in
    let result, body =
      match Random.int 8 with
      | 0 | 1 ->
          let callee, shape, _ = pick wants in
          ("I64", sp "%s(%s)" callee (value scope shape depth))
      | 2 | 3 -> ("I64", good shape (value scope shape depth))
      | 4 ->
          let xs = match p with Array _ -> "p" | _ -> "zs" in
          let s = match p with Array s -> s | _ -> I in
          let f = name "q" and rest = name "q" in
          ("I64", pick
             [ sp "if length(%s) > 1 then %s else 0" xs (good s (sp "%s[1]" xs)); sp "if %s is [%s, ..%s] then %s + %s else 0" xs f rest (good s f) (good (Array s) rest); sp "if %s is [_, .., %s] then %s else 0" xs f (good s f) ])
      | 5 ->
          let callee, shape, _ = pick wants in
          let q = name "q" in
          ("I64", sp "\n  %s ← %s\n  guard %s else 0\n  %s(%s)" q (value scope shape depth) (test scope 0) callee q)
      | _ -> let ty, _ = limited shape in (ty, value scope shape depth)
    in
    Printf.bprintf out "f%d(p: %s, r: %s, n: I64, zs: Array I64) → %s ← %s\n" i of_p of_r result body;
    for k = 0 to 11 do
      Printf.bprintf out "test \"%d of f%d\"\n  assert f\"{f%d(%s, %s, %d, %s)}\" ≠ \"\"\n" k i i (a_p ()) (a_r ()) (Random.int 9 - 2) (pick [ "[]"; "[1]"; "[0, 2]"; "[2, -1, 3]"; "[1, 1, 4, 0]"; "[5, 3, 3]" ])
    done
  done;
  Buffer.contents out

(* ---- are two items the same one, and is a fact known where it is not? ----
   The programs above hardly compare two items, so they did not see that `ways` in src/proven.ml took items at two places for the same one (four mistakes, 2026-12-30). *)

let more_than () = pick [ "0"; "0"; "1"; "2" ]

(* An array made of this one, in each way that proven.ml knows, and in some that it does not. *)
let rec made_of ?(depth = 1) xs =
  let xs = if depth > 0 && Random.int 4 = 0 then sp "(%s)" (made_of ~depth:(depth - 1) xs) else xs in
  let e = pick [ "0"; "1"; "k" ] and n = pick [ "1"; "1"; "2"; "k" ] and p = sp "x > %s" (more_than ()) in
  let dict = pick [ sp "Dict.from(map(%s, x ↦ (x, x)))" xs; sp "Dict.from(map(enumerate(%s), ((i, x)) ↦ (i, x)))" xs; sp "Dict.zip(distinct(%s), distinct(%s))" xs xs ] in
  let set = sp "Set.from(%s)" xs in
  let other_set = sp "Set.from(filter(%s, x ↦ %s))" xs p in
  match Random.int 52 with
  | 0 | 1 | 2 -> xs
  | 3 -> sp "map(%s, x ↦ x)" xs
  | 4 -> sp "[..%s, %s]" xs e
  | 5 -> sp "[%s, ..%s]" e xs
  | 6 -> sp "[..%s, ..%s]" xs xs
  | 7 -> sp "[..%s, %s, ..%s]" xs e xs
  | 8 | 9 -> sp "filter(%s, x ↦ %s)" xs p
  | 10 -> sp "filterMap(%s, x ↦ if %s then Some(x) else None)" xs p
  | 11 -> sp "filterMap(%s, x ↦ if %s then None else Some(x))" xs p
  | 12 -> sp "map(enumerate(%s), ((_, x)) ↦ x)" xs
  | 13 -> sp "map(enumerate(%s), ((i, _)) ↦ i)" xs
  | 14 -> sp "filterMap(enumerate(%s), ((i, x)) ↦ if %s then Some(i) else None)" xs p
  | 15 -> sp "flatten([%s, [%s]])" xs e
  | 16 -> sp "flatten([[%s], %s])" e xs
  | 17 -> sp "flatMap([0, 1], i ↦ if i = %s then %s else [%s])" (pick [ "0"; "1" ]) xs e
  | 18 -> sp "flatMap(%s, x ↦ [x])" xs
  | 19 -> sp "flatMap(%s, x ↦ if %s then [x] else [])" xs p
  | 20 -> sp "flatMap(%s, x ↦ %s)" (pick [ "[0, 1]"; xs ]) xs |> fun text -> Str.global_replace (Str.regexp_string "x ↦") "_ ↦" text
  | 21 -> sp "%s(%s)" (pick [ "reverse"; "sort"; "distinct" ]) xs
  | 22 | 23 -> sp "%s(%s, %s)" (pick [ "take"; "drop"; "takeLast"; "dropLast" ]) xs n
  | 24 -> sp "%s(%s, x ↦ %s)" (pick [ "takeWhile"; "dropWhile" ]) xs p
  | 25 -> sp "sortBy(%s, x ↦ 0 - x)" xs
  | 26 -> sp "(if %s is [_, ..q] then q else [])" xs
  | 27 -> sp "(if %s is [..q, _] then q else [])" xs
  | 28 -> sp "Set.items(%s)" set
  | 29 | 30 -> sp "Set.items(Set.%s(%s, %s))" (pick [ "remove"; "insert" ]) set n
  | 31 | 32 -> let a, b = pick [ (set, other_set); (other_set, set); (set, sp "Set.from([%s])" e); (sp "Set.from([%s])" e, set) ] in sp "Set.items(Set.%s(%s, %s))" (pick [ "union"; "intersection"; "difference" ]) a b
  | 33 -> sp "%s(%s)" (pick [ "keys"; "values" ]) dict
  | 34 -> sp "%s(Dict.insert(%s, %s, %s))" (pick [ "keys"; "values" ]) dict n e
  | 35 -> sp "%s(Dict.remove(%s, %s))" (pick [ "keys"; "values" ]) dict n
  | 36 -> let a, b = pick [ (dict, sp "Dict.from([(%s, %s)])" n e); (sp "Dict.from([(%s, %s)])" n e, dict); (dict, dict) ] in sp "%s(Dict.merge(%s, %s))" (pick [ "keys"; "values" ]) a b
  | 37 -> sp "%s(Dict.mapValues(%s, x ↦ x))" (pick [ "keys"; "values" ]) dict
  | 38 -> sp "map(entries(%s), ((%s)) ↦ x)" dict (pick [ "x, _"; "_, x" ])
  | 39 -> sp "keys(groupBy(%s, x ↦ x))" xs
  | 40 -> sp "flatten(values(groupBy(%s, x ↦ modulo(x, 2))))" xs
  | 41 -> sp "%s(frequencies(%s))" (pick [ "keys"; "values" ]) xs
  | 42 -> sp "partition(%s, x ↦ %s).%d" xs p (Random.int 2)
  | 43 -> sp "(if isEmpty(%s) then [] else update(%s, 0, x ↦ x%s))" xs xs (pick [ ""; " + 1" ])
  | 44 -> sp "getOr(set(%s, %s, %s), %s)" xs n e xs
  | 45 -> sp "getOr(tryMap(%s, x ↦ if %s then Ok(x) else Err(\"\")), %s)" xs p xs
  | 46 -> sp "map(pairs(%s), ((%s)) ↦ x)" xs (pick [ "x, _"; "_, x" ])
  | 47 -> sp "flatten(%s)" (pick [ sp "chunks(%s, 2)" xs; sp "windows(%s, 2)" xs; sp "splitWhen(%s, (a, b) ↦ a > b)" xs; sp "[%s, %s]" xs xs ])
  | 48 -> sp "map(chunkBy(%s, x ↦ x), ((x, _)) ↦ x)" xs
  | 49 -> sp "map(%s, q ↦ getOr(%s(q), %s))" (pick [ sp "chunks(%s, 2)" xs; sp "windows(%s, 2)" xs ]) (pick [ "first"; "last" ]) e
  | 50 -> sp "map(zip(%s, sort(%s)), ((%s)) ↦ x)" xs xs (pick [ "x, _"; "_, x" ])
  | _ -> sp "(if %s then %s else %s)" (pick [ "c"; "k > 1" ]) xs (made_of ~depth:0 xs)

(* Two arrays made of one, or each of the other: is the difference of the items at one place 0? *)
let two_places () =
  let first = made_of "xs" in
  let second = if Random.int 5 = 0 then first else made_of (pick [ "xs"; "xs"; "u" ]) in
  let last =
    pick
      [ "if length(u) = length(v) then map(zip(u, v), ((a, b)) ↦ a - b) else []"; "if length(u) = length(v) then map(zip(u, v), ((a, b)) ↦ a - b) else []";
        "if length(u) > 0 ∧ length(v) > 0 then [u[0] - v[0]] else []"; "if (first(u), first(v)) is (Some(a), Some(b)) then [a - b] else []"; "map(enumerate(v), ((i, a)) ↦ a - i)";
        "map(pairs(v), ((a, b)) ↦ a - b)" ]
  in
  let v = if uses last "v" then [ ("v", second) ] else [] in
  let u = if uses last "u" || List.exists (fun (_, second) -> uses second "u") v then [ ("u", first) ] else [] in
  ("0..=0", List.map (fun (name, value) -> sp "%s ← %s" name value) (u @ v) @ [ last ])

(* What is known of all items holds only on one side of an `if`, or only if something else does. *)
let one_side () =
  let about = sp "all(%s, x ↦ x > 0)" (pick [ "xs"; "xs"; "xs"; "ys" ]) in
  let test () = pick [ "c"; "c"; "¬c"; about; "¬" ^ about; "k > 1"; "m is Some(_)"; "c ∧ " ^ about; "¬(c ∧ " ^ about ^ ")" ] in
  let rec leaf () =
    match Random.int 15 with
    | 0 | 1 | 2 -> "xs"
    | 3 | 4 -> "map(xs, x ↦ x)"
    | 5 -> "map(xs, x ↦ max(x, 1))"
    | 6 -> pick [ "[..xs, 1]"; "[1, ..xs]"; "[1, ..ys]" ]
    | 7 -> sp "%s(xs)" (pick [ "reverse"; "sort"; "distinct" ])
    | 8 -> "[]"
    | 9 -> "filter(xs, x ↦ x > 0)"
    | 10 -> "getOr(m, [])"
    | 11 -> sp "getOr(m, %s)" (leaf ())
    | 12 -> sp "(if m is Some(q) then q else %s)" (leaf ())
    | 13 -> "Set.items(Set.from(xs))"
    | _ -> "ys"
  in
  let branch () = sp "(if %s then %s else %s)" (test ()) (leaf ()) (leaf ()) in
  let guards =
    match Random.int 9 with
    | 0 -> []
    | 1 -> [ "guard " ^ about ^ " else []" ]
    | 2 -> [ "guard ¬" ^ about ^ " else []" ]
    | _ -> [ sp "guard %s ∨ %s else []" (pick [ "c"; "¬c"; "k > 1"; "k ≤ 1"; "m is Some(_)"; "m is None" ]) (pick [ about; about; about; "¬" ^ about ]) ]
  in
  let guards = if Random.int 3 = 0 then guards @ [ sp "guard m is Some(q) ∧ all(q, x ↦ x > 0) ∨ %s else []" (test ()) ] else guards in
  let last =
    match Random.int 9 with
    | 0 | 1 | 2 -> [ branch () ]
    | 3 -> [ sp "flatten([..(if %s then [%s] else []), %s])" (test ()) (leaf ()) (leaf ()) ]
    | 4 -> [ sp "flatten([%s, ..(if %s then [%s] else [])])" (leaf ()) (test ()) (leaf ()) ]
    | 5 -> [ sp "[..%s, ..%s]" (branch ()) (leaf ()) ]
    | 6 -> [ sp "flatMap([0, 1], i ↦ if i = 0 then %s else %s)" (leaf ()) (branch ()) ]
    | 7 -> [ "u ← " ^ branch (); sp "if %s then u else %s" (test ()) (leaf ()) ]
    | _ -> [ sp "values(if %s then Dict.from(enumerate(%s)) else Dict.from(enumerate(%s)))" (test ()) (leaf ()) (leaf ()) ]
  in
  ("1..", guards @ last)

(* The same text with another number at one place: remove(d, 1) and remove(d, 2). *)
let varied text =
  let digit = Str.regexp " [0-3k][])]" in
  let rec all from = match Str.search_forward digit text from with at -> at :: all (at + 1) | exception Not_found -> [] in
  match all 0 with [] -> text | places -> let at = pick places + 1 in String.sub text 0 at ^ pick [ "1"; "2"; "3" ] ^ String.sub text (at + 1) (String.length text - at - 1)

(* What the two above have no words for: `two_places` never has the same operation twice with two numbers, no row of a row, and only asks for 0, which nearly nothing is. And `one_side`
   seldom has two conditions of which one is false. *)
let apart () =
  let zipped of_two = sp "if length(u) = length(v) then map(zip(u, v), ((a, b)) ↦ %s) else []" of_two in
  match Random.int 5 with
  | 0 | 1 ->
      let shared = made_of ~depth:0 "xs" in
      let first = made_of "w" in
      ("0..=0", (if uses first "w" then [ "w ← " ^ shared ] else []) @ [ "u ← " ^ first; "v ← " ^ varied first; zipped "a - b" ])
  | 2 -> ("0..=0", [ "u ← " ^ made_of ~depth:0 "xs"; sp "flatMap(u, a ↦ map(%s, b ↦ a - b))" (pick [ "u"; "u"; "xs"; made_of ~depth:0 "u" ]) ])
  (* Small ones are added to one side and large ones to the other, so what is wrong can only be the items of xs. *)
  | 3 ->
      let with_ n = let a = pick [ "xs"; "xs"; "reverse(xs)" ] in pick [ sp "flatten([[%s], %s])" n a; sp "flatten([%s, [%s]])" a n; sp "[%s, ..%s]" n a; sp "[..%s, %s]" a n; sp "flatten([%s, [%s], %s])" a n a; sp "flatMap([0, 1], i ↦ if i = 0 then [%s] else %s)" n a ] in
      ("0..", [ "guard all(xs, x ↦ 0 ≤ x ≤ 3) else []"; "u ← " ^ with_ "0"; "v ← " ^ with_ "3"; zipped "b - a" ])
  | _ ->
      let c = pick [ "c"; "¬c" ] and d = pick [ "k > 1"; "¬(k > 1)"; "m is Some(_)" ] and all = "all(xs, x ↦ x > 0)" in
      let some = pick [ sp "%s ∨ %s ∨ %s" c d all; sp "%s ∨ %s ∨ %s" all c d; sp "(%s ∧ %s) ∨ %s" c d all; sp "%s ∨ %s" c all ] in
      let both = pick [ []; []; [ sp "guard %s ∨ ¬(%s) else []" d c ] ] in
      let test = pick [ c; d; sp "¬(%s)" c; sp "¬(%s)" d; sp "%s ∨ %s" c d; sp "%s ∧ %s" c d ] in
      ("1..", [ sp "guard %s else []" some ] @ both @ [ (let a, b = pick [ ("xs", "[]"); ("[]", "xs"); ("map(xs, x ↦ x)", "[1]") ] in sp "u ← if %s then %s else %s" test a b); "u" ])

let compared () =
  let out = Buffer.create 4000 in
  (* Those of `apart` last, so that a number that found something with the others still does. *)
  for i = 0 to 15 do
    let limit, lines = if i > 11 then apart () else if Random.int 5 < 3 then two_places () else one_side () in
    Printf.bprintf out "f%d(xs: Array I64, ys: Array I64, m: Option (Array I64), c: Bool, k: I64) → Array I64[%s] ←\n  %s\n" i limit (String.concat "\n  " lines);
    let some () = sp "[%s]" (String.concat ", " (List.init (Random.int 5) (fun _ -> string_of_int (Random.int 4)))) in
    for n = 0 to 11 do
      let m = pick [ "None"; sp "Some(%s)" (some ()) ] in
      Printf.bprintf out "test \"%d of f%d\"\n  assert f\"{f%d(%s, %s, %s, %b, %d)}\" ≠ \"\"\n" n i i (some ()) (some ()) m (Random.bool ()) (Random.int 4)
    done
  done;
  Buffer.contents out
