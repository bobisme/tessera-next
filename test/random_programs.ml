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
  | Sta (* a state that is handed along, with arrays in a record inside of it *) | Run (* a record with such a state *)
  | Mix (* cases with nothing, with numbers, with references and with both, and one with a tuple *) | Res of ty * ty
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
  | Sta -> "State"
  | Run -> "Run"
  | Mon -> "Money"
  | Bag -> "Bag"
  | Mix -> "Mix"
  | Res (a, b) -> "Result (" ^ name a ^ ") (" ^ name b ^ ")"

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
  else pick [ Num; Num; Str; Boo; Dec; Rec; Lev; Siz; Def; Mon; Mon; Bag; Mix; Mix; Res (some_type (depth - 1), some_type (depth - 1)); Sta; Run; Arr (some_type (depth - 1)); Opt (some_type (depth - 1)); Pair (some_type (depth - 1), some_type (depth - 1)) ]

let number () =
  pick [ string_of_int (Random.int 10); string_of_int (Random.int 200 - 100); "9223372036854775807"; "-9223372036854775808"; "4294967296"; "-1"; "0" ]

(* Only every fourth program: each type that is read brings machine code along. *)
let with_json = ref false

(* Has a type JSON? None in Some would be null, as None is. *)
let rec has_json = function
  | _ when not !with_json -> false
  | Opt (Opt _) | Sta | Run | Mix | Res _ -> false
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
      | Lev -> pick [ "Level.Low"; "Level.Middle"; "Level.High" ]
      | Def -> pick [ "⟨..⟩"; "⟨level: Level.High, ..⟩"; "⟨size: Size.Huge, ..⟩" ]
      | Siz -> pick [ "Size.Tiny"; "Size.Huge"; "Size.Exact(1, \"a\")"; "Size.Deep(Level.High, (1, Level.Low))" ]
      | Sta -> "startState(2)"
      | Run -> "⟨state: startState(3), said: 1⟩"
      | Mon -> Printf.sprintf "Money.Cents(%s)" (number ())
      | Bag -> pick [ "Bag([])"; "Bag([1, 2])" ]
      | Mix -> make_mix (make [] [] 0)
      | Res (a, b) -> if Random.bool () then Printf.sprintf "Ok(%s)" (make scope functions 0 a) else Printf.sprintf "Err(%s)" (make scope functions 0 b)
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
          (* x is Some(x): the same name for what is inside, once or twice. In the else it is the old one. *)
          let t = some_type 1 and twice = Random.bool () in
          let outer = if twice then Opt (Opt t) else Opt t in
          let small scope = make scope functions (depth - 2) in
          let test = small ((x, t) :: scope) Boo and yes = small ((x, t) :: scope) ty and no = small ((x, outer) :: scope) ty in
          let last = Printf.sprintf "%s is Some(%s)" x (if_used x [ test; yes ]) in
          Printf.sprintf "((%s: %s) ↦ if %s%s ∧ %s then %s else %s)(%s)" x (name outer) (if twice then Printf.sprintf "%s is Some(%s) ∧ " x x else "") last test (typed yes ty) (typed no ty)
            (small scope outer));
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
          let which = Random.int 7 in
          if which < 2 then itself scope functions depth ty
          else if which = 2 then again scope functions depth ty
          else if which < 5 then guards scope functions depth ty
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
        (fun () -> through scope functions depth ty);
        (fun () -> through scope functions depth ty);
        (fun () -> mixed scope functions depth ty);
        (fun () -> mixed scope functions depth ty);
        (fun () -> answers scope functions depth ty);
        (fun () -> answers scope functions depth ty);
      ]
    in
    let own =
      match ty with
      | Num ->
          [
            (fun () -> Printf.sprintf "(%s %s %s)" (go Num) (pick [ "+"; "-"; "×"; "//" ]) (go Num));
            (fun () -> Printf.sprintf "%s(%s, %s)" (pick [ "quotient"; "remainder" ]) (go Num) (go Num));
            (fun () -> Printf.sprintf "pow(remainder(%s, 1000), %d)" (typed (go Num) Num) (Random.int 5));
            (fun () -> Printf.sprintf "length(%s)" (go Str));
            (fun () -> Printf.sprintf "%s(%s)" (pick [ "floor"; "ceiling"; "round"; "truncate" ]) (typed (go Dec) Dec));
            (fun () -> Printf.sprintf "sum(%s)" (typed (go (Arr Num)) (Arr Num)));
            (fun () -> Printf.sprintf "sum(%s × %s)" (typed (go (Arr Num)) (Arr Num)) (typed (go Num) Num));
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
            (fun () ->
              let x = typed (go Dec) Dec in
              match Random.int 4 with
              | 0 -> Printf.sprintf "%s(%s)" (pick [ "exp"; "sin"; "cos"; "tan"; "atan" ]) x
              | 1 -> Printf.sprintf "%s(1.0 + abs(%s))" (pick [ "ln"; "log2"; "log10" ]) x
              | 2 -> Printf.sprintf "%s(sin(%s))" (pick [ "asin"; "acos" ]) x
              | _ -> Printf.sprintf "pow(abs(%s), %s)" x (pick [ "0.7"; "3.0"; "2.0"; "0.5" ]));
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
            (fun () ->
              (* One's own function with a gap. *)
              match List.filter (fun (_, params, result) -> result = t && List.length params > 1) functions with
              | [] when t = Num -> Printf.sprintf "map(%s, %s(_, %s))" (typed (go ty) ty) (pick [ "quotient"; "remainder" ]) (go Num)
              | [] -> go ty
              | some ->
                  let f, params, _ = pick some in
                  let gap = Random.int (List.length params) in
                  let given = List.mapi (fun i want -> if i = gap then "_" else flat go want) params in
                  let from = Arr (List.nth params gap) in
                  Printf.sprintf "map(%s, %s(%s))" (typed (go from) from) f (String.concat ", " given));
            (fun () -> if t = Num then range (go Num) else Printf.sprintf "[%s, ..%s]" (go t) (go ty));
            (fun () -> Printf.sprintf "[%s, ..%s]" (go t) (go ty));
            (fun () -> Printf.sprintf "[..%s, %s]" (go ty) (go t));
            (fun () -> Printf.sprintf "[%s, %s]" (go t) (go t));
            (* With each item, with an array that is as long, or now and then with any other one. *)
            (fun () ->
              let rec innermost = function Arr t -> innermost t | t -> t in
              let number = innermost t in
              if not (List.mem number [ Num; Dec ]) then go ty
              else
                let sign = pick (if number = Dec then [ "+"; "-"; "×"; "÷" ] else [ "+"; "-"; "×"; "//" ]) in
                let all = typed (go ty) ty in
                match Random.int 6 with
                | 0 -> Printf.sprintf "(-%s)" all
                | 1 -> Printf.sprintf "%s²" all
                | 2 -> Printf.sprintf "(%s %s %s)" (typed (go number) number) sign all
                | 3 when Random.int 3 = 0 -> Printf.sprintf "(%s %s %s)" all sign (typed (go ty) ty)
                | 3 | 4 -> Printf.sprintf "((%s: %s) ↦ %s %s 2 %s reverse(%s))(%s)" x (name ty) x sign (pick [ "+"; "-" ]) x (go ty)
                | _ -> Printf.sprintf "(%s %s %s)" all sign (typed (go number) number));
            (fun () -> let xs = typed (go ty) ty in Printf.sprintf "getOr(set(%s, %d, %s), %s)" xs (Random.int 3) (go t) (go ty));
            (fun () ->
              let from = some_type 1 in
              let body = sub ((x, from) :: scope) t in
              Printf.sprintf "map(%s, %s ↦ %s)" (typed (go (Arr from)) (Arr from)) (if_used x [ body ]) body);
            (fun () ->
              let body = sub ((x, t) :: scope) Boo in
              Printf.sprintf "filter(%s, %s ↦ %s)" (typed (go ty) ty) (if_used x [ body ]) body);
            (fun () -> if has_order t then Printf.sprintf "sort(%s)" (typed (go ty) ty) else go ty);
            (fun () ->
              (* What each item holds, in three spellings. *)
              let u = some_type 1 and spelling = Random.int 3 in
              let of_ from read =
                let list = typed (go (Arr from)) (Arr from) in
                match spelling with
                | 0 -> list ^ "[]" ^ read
                | 1 when read.[0] = '.' -> Printf.sprintf "map(%s, %s)" list read
                | _ -> Printf.sprintf "map(%s, %s ↦ %s%s)" list x x read
              in
              match (t, Random.int 4) with
              | Num, 0 -> of_ Rec ".n"
              | Arr inner, (0 | 1) -> of_ (Arr (Pair (inner, u))) "[].0"
              | _, 0 -> of_ (Arr t) (Printf.sprintf "[%d]" (Random.int 2))
              | _, 1 -> of_ (Pair (u, t)) ".1"
              | _ -> of_ (Pair (t, u)) ".0");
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
            (fun () -> Printf.sprintf "Size.Exact(%s, %s)" (go Num) (go Str));
            (fun () -> Printf.sprintf "Size.Deep(%s, (%s, %s))" (go Lev) (go Num) (go Lev));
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
            (fun () -> Printf.sprintf "Money.Cents(%s)" (go Num));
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
      | Mix -> [ (fun () -> make_mix go) ]
      | Res (a, b) -> [ (fun () -> Printf.sprintf "Ok(%s)" (go a)); (fun () -> Printf.sprintf "Err(%s)" (go b)) ]
      | Sta -> [ (fun () -> steps scope functions depth); (fun () -> steps scope functions depth); (fun () -> Printf.sprintf "%s.state" (typed (go Run) Run)); (fun () -> Printf.sprintf "note(%s, %s)" (go Sta) (go Num)) ]
      | Run -> [ (fun () -> runs scope functions depth); (fun () -> runs scope functions depth); (fun () -> Printf.sprintf "⟨state: %s, said: %s⟩" (go Sta) (go Num)) ]
      | Rec -> [ (fun () -> Printf.sprintf "⟨n: %s, t: %s⟩" (go Num) (go Str)); (fun () -> Printf.sprintf "⟨..%s, t: %s⟩" (typed (go Rec) Rec) (go Str)) ]
    in
    (pick (own @ own @ general)) ()

(* A match on a value whose case is often written out, with arms for the others too: they ask for words that are not there, or are something else. *)
and mixed scope functions depth ty =
  let small more ty = typed (make (more @ scope) functions (depth - 2) ty) ty in
  let written () = make_mix (fun t -> small [] t) in
  let value = match Random.int 5 with
    | 0 | 1 | 2 -> written ()
    | 3 -> Printf.sprintf "(if %s then %s else %s)" (small [] Boo) (written ()) (written ())
    | _ -> small [] Mix in
  let arm (form, types) =
    let names = List.map (fun t -> (fresh (), t)) types in
    let guard = if Random.int 4 = 0 then " if " ^ small names Boo else "" in
    let body = small names ty in
    let used = List.map (fun (x, _) -> if_used x [ guard; body ]) names in
    let again = if guard = "" then "" else Printf.sprintf "\n    %s → %s" (form (List.map (fun _ -> "_") names)) (small [] ty) in
    Printf.sprintf "\n    %s%s → %s%s" (form used) guard body again
  in
  let three f = function [ a; b; c ] -> Printf.sprintf f a b c | _ -> assert false in
  let arms =
    List.map arm
      (List.sort (fun _ _ -> Random.int 3 - 1)
         [ ((fun _ -> "Bare"), []); (three "Nums(%s, %s, %s)", [ Num; Dec; Num ]); ((function [ a; b ] -> Printf.sprintf "Texts(%s, %s)" a b | _ -> assert false), [ Str; Arr Num ]);
           (three "Both(%s, %s, %s)", [ Num; Str; Arr Str ]); (three "Within((%s, %s), %s)", [ Arr Num; Num; Str ]) ])
  in
  let cut = Random.int 7 in
  let arms = if cut = 0 then List.filteri (fun i _ -> i < 2) arms @ [ "\n    _ → " ^ small [] ty ] else arms in
  Printf.sprintf "(match %s%s)" value (String.concat "" arms)

and make_mix go =
  match Random.int 5 with
  | 0 -> "Mix.Bare"
  | 1 -> Printf.sprintf "Mix.Nums(%s, %s, %s)" (go Num) (go Dec) (go Num)
  | 2 -> Printf.sprintf "Mix.Texts(%s, %s)" (go Str) (go (Arr Num))
  | 3 -> Printf.sprintf "Mix.Both(%s, %s, %s)" (go Num) (go Str) (go (Arr Str))
  | _ -> Printf.sprintf "Mix.Within((%s, %s), %s)" (go (Arr Num)) (go Num) (go Str)

(* Ok and Err with words of different sizes and kinds, that go through functions and end one at a ?. *)
and answers scope functions depth ty =
  let small more ty = typed (make (more @ scope) functions (depth - 2) ty) ty in
  let good = some_type 1 and bad = some_type 1 and x = fresh () and y = fresh () in
  let written good = match Random.int 3 with 0 -> small [] (Res (good, bad)) | 1 -> Printf.sprintf "((v: %s) ↦ v)(Ok(%s))" (name (Res (good, bad))) (small [] good) | _ -> Printf.sprintf "((v: %s) ↦ v)(Err(%s))" (name (Res (good, bad))) (small [] bad) in
  let ends good value =
    let yes = small [ (x, good) ] ty and no = small [ (y, bad) ] ty in
    let yes = Printf.sprintf "\n    Ok(%s) → %s" (if_used x [ yes ]) yes and no = Printf.sprintf "\n    Err(%s) → %s" (if_used y [ no ]) no in
    Printf.sprintf "(match %s%s)" value (if Random.bool () then yes ^ no else no ^ yes)
  in
  if Random.int 3 = 0 then ends good (written good)
  else
    let g = fresh () and r = fresh () and n = fresh () and z = fresh () and next = some_type 1 in
    let scope_ = [ (z, good); (n, Num) ] in
    let last = small scope_ next in
    let early = if Random.bool () then "" else let test = small scope_ Boo and why = small scope_ bad in Printf.sprintf "\n      guard %s else Err(%s)" test why in
    let again = small scope_ good in
    let used = if_used z [ last; early; again ] in
    Printf.sprintf "(match 0\n    _ →\n     %s(%s: %s, %s: I64) → %s ←\n      %s ← %s?%s\n      if 0 < %s < 5 then %s(Ok(%s), %s - 1) else Ok(%s)\n     %s)" g r (name (Res (good, bad))) n
      (name (Res (next, bad))) used r early n g again n last
      (ends next (Printf.sprintf "%s(%s, %d)" g (written good) (Random.int 4)))

(* An array of `ty` that map, filter and the like make, several of them one in the other: nothing stands around it, so that a loop can join them. *)
and chain scope functions depth ty =
  let x = fresh () and y = fresh () in
  let small more ty = typed (make (more @ scope) functions (depth - 2) ty) ty in
  let from ty = if depth > 1 && Random.bool () then chain scope functions (depth - 1) ty else typed (make scope functions (depth - 2) (Arr ty)) (Arr ty) in
  let t = some_type 0 in
  match Random.int 9 with
  | 0 | 1 -> let body = small [ (x, t) ] ty in Printf.sprintf "map(%s, %s ↦ %s)" (from t) (if_used x [ body ]) body
  | 2 | 3 -> let body = small [ (x, ty) ] Boo in Printf.sprintf "filter(%s, %s ↦ %s)" (from ty) (if_used x [ body ]) body
  | 4 -> let body = small [ (x, t) ] (Opt ty) in Printf.sprintf "filterMap(%s, %s ↦ %s)" (from t) (if_used x [ body ]) body
  | 5 | 6 -> let body = small [ (x, Num); (y, t) ] ty in Printf.sprintf "map(enumerate(%s), ((%s, %s)) ↦ %s)" (from t) (if_used x [ body ]) (if_used y [ body ]) body
  | 7 ->
      (* Now and then they are not equally long. *)
      let body = small [ (x, t); (y, Num) ] ty and z = fresh () in
      let other = if Random.int 4 = 0 then from Num else Printf.sprintf "map(%s, _ ↦ %s)" z (small [] Num) in
      Printf.sprintf "((%s: %s) ↦ map(zip(%s, %s), ((%s, %s)) ↦ %s))(%s)" z (name (Arr t)) z other (if_used x [ body ]) (if_used y [ body ]) body (typed (from t) (Arr t))
  | _ -> let body = small [ (x, Num) ] ty in Printf.sprintf "map(0..<%d, %s ↦ %s)" (Random.int 6) (if_used x [ body ]) body

(* What goes through such a chain: all of it, or not to its end. *)
and through scope functions depth ty =
  let x = fresh () and y = fresh () and t = some_type 0 in
  let small more ty = typed (make (more @ scope) functions (depth - 2) ty) ty in
  let from ty = chain scope functions depth ty in
  match (ty, Random.int 4) with
  | (Num | Dec), 0 -> Printf.sprintf "sum(%s)" (from ty)
  | Num, 1 -> let body = small [ (x, t) ] Boo in Printf.sprintf "count(%s, %s ↦ %s)" (from t) (if_used x [ body ]) body
  | Boo, 0 -> let body = small [ (x, t) ] Boo in Printf.sprintf "%s(%s, %s ↦ %s)" (pick [ "any"; "all" ]) (from t) (if_used x [ body ]) body
  | Boo, 1 -> let body = small [ (x, Num); (y, t) ] Boo in Printf.sprintf "any(enumerate(%s), ((%s, %s)) ↦ %s)" (from t) (if_used x [ body ]) (if_used y [ body ]) body
  | Arr t, (0 | 1) -> chain scope functions depth t
  | Opt t, 0 -> Printf.sprintf "first(%s)" (from t)
  | Opt t, 1 -> let body = small [ (x, t) ] Boo in Printf.sprintf "find(%s, %s ↦ %s)" (from t) (if_used x [ body ]) body
  | _, 3 -> let body = small [ (x, ty); (y, Num) ] ty in
      Printf.sprintf "fold(enumerate(%s), %s, (%s, (%s, _)) ↦ %s)" (from t) (small [] ty) (if_used x [ body ]) (if_used y [ body ]) body
  | _ -> let body = small [ (x, ty); (y, t) ] ty in Printf.sprintf "fold(%s, %s, (%s, %s) ↦ %s)" (from t) (small [] ty) (if_used x [ body ]) (if_used y [ body ]) body

(* A local function that calls itself, in the last place or not. *)
and itself scope functions depth ty =
  let small scope = make scope functions (depth - 2) and x = fresh () in
  let g = fresh () and y = fresh () and t = some_type 1 in
  let inside = (x, Num) :: (y, ty) :: scope in
  let again = Printf.sprintf "%s(%s - 1, %s)" g x (small inside ty) in
  let next = if Random.bool () then again else Printf.sprintf "swapped((%s, %s)).0" (typed (small inside t) t) again in
  Printf.sprintf "(match 0\n    _ →\n     %s(%s: I64, %s: %s) → %s ← if %s ≤ 0 then %s else %s\n     %s(%d, %s))" g x y (name ty) (name ty) x y next g
    (Random.int 4) (small scope ty)

(* A local function with guards: in its last place, in the middle of a value and in a `for`. *)
and guards scope functions depth ty =
  let small scope = make scope functions (depth - 2) and g = fresh () and n = fresh () and y = fresh () in
  let guard indent scope =
    let other = small scope ty in
    Printf.sprintf "guard %s else %s" (small scope Boo) (if Random.bool () then other else Printf.sprintf "\n%s  %s" (String.make indent ' ') other)
  in
  let rec go left scope =
    let t = some_type 1 and z = fresh () in
    let more = (z, t) :: scope in
    if left = 0 then if Random.bool () then small scope ty else Printf.sprintf "%s(%s - 1, %s)" g n (small scope ty)
    else
      match Random.int 6 with
      | 0 | 1 -> let line = guard 6 scope in line ^ "\n      " ^ go (left - 1) scope
      | 5 ->
          let test = small more Boo and rest = go (left - 1) more in
          Printf.sprintf "%s ← %s\n      guard %s is Some(%s) ∧ %s else %s\n      %s" z (typed (small scope (Opt t)) (Opt t)) z (if_used z [ test; rest ]) test
            (small ((z, Opt t) :: scope) ty) rest
      | 2 ->
          let test = small more Boo and rest = go (left - 1) more in
          Printf.sprintf "guard %s is Some(%s) ∧ %s else %s\n      %s" (typed (small scope (Opt t)) (Opt t)) (if_used z [ test; rest ]) test (small scope ty) rest
      | 3 ->
          let inner = Printf.sprintf "%s\n        %s" (guard 8 scope) (typed (small scope t) t) and rest = go (left - 1) more in
          Printf.sprintf "%s ←\n        %s\n      %s" (if_used z [ rest ]) inner rest
      | _ ->
          let inner = guard 8 more in
          Printf.sprintf "for %s in %s\n        %s\n      %s" (if_used z [ inner ]) (typed (small scope (Arr t)) (Arr t)) inner (go (left - 1) scope)
  in
  Printf.sprintf "(match 0\n    _ →\n     %s(%s: I64, %s: %s) → %s ←\n      guard %s > 0 else %s\n      %s\n     %s(%d, %s))" g n y (name ty) (name ty) n y
    (go (1 + Random.int 2) ((n, Num) :: (y, ty) :: scope)) g (1 + Random.int 3) (small scope ty)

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

(* Steps that write into the arrays of a state, in a local function that calls itself. The array may be written in place only if nobody
   reads the old one: here some do, and some hand the old state on. *)
and steps scope functions depth =
  let x = fresh () and g = fresh () and n = fresh () and small scope = make scope functions (min 1 (depth - 2)) in
  let inside = (x, Sta) :: (n, Num) :: scope in
  let number () = pick [ n; string_of_int (Random.int 4 - 1); small inside Num ] in
  (* Names that are still to be used. *)
  let waiting = ref [] in
  let hold name = waiting := name :: !waiting in
  let seen () = let all = !waiting in waiting := []; if all = [] then "0" else String.concat " + " all in
  let statement () =
    let a = fresh () and b = fresh () in
    let places new_ old = Printf.sprintf "(match %s\n    Some(%s) → ⟨..%s, store: ⟨..%s.store, slots: %s⟩⟩\n    None → %s)" new_ b x x b old in
    match Random.int 16 with
    | 10 -> Printf.sprintf "%s ← %s" x (places (Printf.sprintf "set(%s.store.slots, %s, %s)" x (number ()) (number ())) (pick [ x; Printf.sprintf "⟨..%s, names: 5⟩" x ]))
    | 11 ->
        Printf.sprintf "%s ← okOr(set(%s.store.slots, %s, 5), f\"none {seen(%s.store)}\")?\n      %s ← ⟨..%s, store: ⟨..%s.store, slots: %s⟩⟩" a x (number ()) x x x x a
    | 12 ->
        (* What stands between them may stop. *)
        Printf.sprintf "%s ← set(%s.store.slots, %s, 4)\n      %s ← seen(%s.store) + %s\n      %s ← ⟨..%s, names: remainder(%s, 100), store: ⟨..%s.store, slots: getOr(%s, %s.store.slots)⟩⟩" a x
          (number ()) b x (number ()) x x b x a x
    | 13 ->
        Printf.sprintf "%s ← (match placed(%s.store, %s)\n    Some(%s) if seen(%s) > %s → ⟨..%s, store: %s⟩\n    Some(_) → %s\n    None → ⟨..%s, names: 3⟩)" x x (number ()) b b (number ()) x b x x
    | 14 ->
        Printf.sprintf "%s ← bumped(%s.store, %s)\n      %s ← (if %s.used > %s.store.used then ⟨..%s, store: %s⟩ else ⟨..%s, names: %s.store.used⟩)" a x (number ()) x a x x a x x
    | 15 -> hold (Printf.sprintf "length(getOr(%s, []))" a); Printf.sprintf "%s ← set(%s.store.slots, %s, 4)\n      %s ← %s" a x (number ()) x (places a x)
    | 9 -> hold (Printf.sprintf "length(f\"{%s}\")" a); Printf.sprintf "%s ← %s.bag\n      %s ← ⟨..%s, bag: %s.bag + Bag([%s]), paid: %s.paid + Money.Cents(%s)⟩" a x x x x (number ()) x (number ())
    | 0 -> hold (Printf.sprintf "seen(%s)" a); Printf.sprintf "%s ← %s.store" a x
    | 1 -> hold (Printf.sprintf "seen(%s.store)" a); Printf.sprintf "%s ← %s" a x
    | 2 -> Printf.sprintf "%s ← ⟨..%s, store: failing(%s.store, %s)?⟩" x x x (number ())
    | 3 -> Printf.sprintf "%s ← %s.store\n      %s ← failing(%s, %s)?\n      %s ← ⟨..%s, store: %s⟩" a x b a (number ()) x x b
    | 4 -> hold a; Printf.sprintf "(%s, %s) ← freshIn(%s.store, %s)\n      %s ← ⟨..%s, store: %s⟩" a b x (number ()) x x b
    | 5 ->
        hold a;
        Printf.sprintf "(%s, %s) ← (match putIn(%s.store, %s)\n    Ok(%s) → (%s.names, ⟨..%s, store: %s⟩)\n    Err(%s) → (seen(%s.store), ⟨..%s, store: %s, names: 7⟩))" a x x (number ()) b x x b b x x b
    | 6 -> Printf.sprintf "%s ← fold([1, %s], %s, (%s, %s) ↦ %s)" x (number ()) x a b (natural a b)
    | 7 ->
        Printf.sprintf "%s ← (if %s then putIn(%s.store, %s) else putIn(%s.store, 1))\n      %s ← (match %s\n    Ok(%s) → ⟨..%s, store: %s⟩\n    Err(_) → %s)" a (small inside Boo) x (number ()) x x a b x b
          (pick [ x; Printf.sprintf "⟨..%s, names: %s.names + 1⟩" x x ])
    | _ -> hold (Printf.sprintf "%s(1).names" a); Printf.sprintf "%s ← (%s: I64) ↦ (match putIn(%s.store, %s)\n    Ok(%s1) | Err(%s1) → ⟨..%s, store: %s1⟩)" a b x b b b x b
  in
  let statements = List.init (1 + Random.int 3) (fun _ -> statement ()) in
  let last = pick [ x; Printf.sprintf "note(%s, %s)" x (small inside Num); natural x (number ()) ] in
  let next = Printf.sprintf "%s(note(%s, %s), %s - 1)" g last (seen ()) n in
  let early =
    match Random.int 6 with
    | 0 -> Printf.sprintf "if %s.names = %d then Err(\"early\") else " x (Random.int 9)
    | 1 -> Printf.sprintf "guard %s.names ≠ %d else %s\n      " x (Random.int 9) (pick [ "Err(\"early\")"; Printf.sprintf "Ok(%s)" x ])
    | _ -> ""
  in
  Printf.sprintf "(match 0\n    _ →\n     %s(%s: State, %s: I64) → Result State String ← if %s ≤ 0 then Ok(%s) else\n      %s\n      %s%s\n     getOr(%s(%s, %d), %s))" g x n n x
    (String.concat "\n      " statements) early next g (typed (small scope Sta) Sta) (1 + Random.int 3) (small scope Sta)

(* The step of a checker that goes on after a mistake. *)
and natural x n =
  let a = fresh () in
  let good = pick [ Printf.sprintf "⟨..%s, store: %s⟩" x a; Printf.sprintf "⟨..%s, store: %s, names: %s.names + seen(%s.store)⟩" x a x x;
        Printf.sprintf "⟨..%s, store: %s, paid: %s.paid + Money.Cents(1), bag: max(%s.bag, Bag([1, 2]))⟩" x a x x ] in
  let bad = pick [ Printf.sprintf "⟨..%s, store: %s, said: [..%s.said, \"no\"]⟩" x a x; Printf.sprintf "(if seen(%s) > 3 then %s else ⟨..%s, store: %s⟩)" a x x a ] in
  Printf.sprintf "(match putIn(%s.store, %s)\n    Ok(%s) → %s\n    Err(%s) → %s)" x n a good a bad

(* The same with the state inside of another record. *)
and runs scope functions depth =
  let x = fresh () and a = fresh () and small scope = make scope functions (min 1 (depth - 2)) in
  let inside = (x, Run) :: scope in
  let put () = Printf.sprintf "putIn(%s.state.store, %s)" x (small inside Num) in
  let new_ more = Printf.sprintf "⟨..%s, state: ⟨..%s.state, store: %s%s⟩⟩" x x a more in
  let found = if Random.bool () then put () else Printf.sprintf "(if %s then %s else %s)" (small inside Boo) (put ()) (put ()) in
  Printf.sprintf "(match %s\n    %s → (match %s\n    Ok(%s) → %s\n    Err(%s) → %s))" (typed (small scope Run) Run) x found a (new_ "") a
    (pick [ new_ (Printf.sprintf ", names: %s.state.names + 1" x); Printf.sprintf "(if seen(%s) > 2 then %s else %s)" a x (new_ ""); Printf.sprintf "⟨..%s, said: seen(%s)⟩" x a ])

(* A value says its type, where the place does not: by a function that only hands it on. *)
(* At most nine numbers. It stands bare in map, sum and the like, where no array is made of it. *)
and range n =
  let low = pick [ "0"; "1"; "-3"; "9223372036854775790"; "-9223372036854775808" ] in
  if Random.bool () then Printf.sprintf "(%s..<%s + modulo(%s, 9))" low low n else Printf.sprintf "(%s..=%s + modulo(%s, 8))" low low n

and is_range text = Str.string_match (Str.regexp "(-?[0-9]+\\.\\.[<=]") text 0

and typed value ty =
  if is_range value then value else
  let what = match ty with Num -> "num" | Dec -> "dec" | Str -> "str" | Boo -> "boo" | Rec -> "rec" | Lev -> "lev" | Siz -> "siz" | Def -> "def" | Mon -> "mon" | Bag -> "bag" | Mix -> "mix" | Sta -> "sta" | Run -> "run" | _ -> "" in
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
   type Flags ← ⟨names: Array String ← words(\"a b\"), level: Level ← Level.Middle, size: Size ← Size.Exact(limit, \"x\")⟩\ndef(x: Flags) → Flags ← x\nlimit ← 7\n\
   type Money ← Cents(I64)\n  Cents(a) + Cents(b) ← Money.Cents(a + b)\n  Cents(a) - Cents(b) ← Money.Cents(a - b)\n  Cents(a) × (k: I64) ← Money.Cents(a × k)\n\
  \  (a: I64) × Cents(b) ← Money.Cents(b - a)\n  -Cents(a) ← Money.Cents(remainder(a, 7))\n  0 ← Money.Cents(3)\n  Cents(a) < Cents(b) ← remainder(a, 10) < remainder(b, 10)\n  f\"{Cents(a)}\" ← f\"{a} ct\"\n\
   type Bag ← Bag(Array I64)\n  Bag(a) + Bag(b) ← Bag([..a, ..b])\n  0 ← Bag([0])\n  Bag(a) < Bag(b) ← length(a) < length(b)\n  f\"{Bag(a)}\" ← f\"{length(a)}{a}\"\n\
   mon(x: Money) → Money ← x\nbag(x: Bag) → Bag ← x\ngeneric(a: a, b: a) → a\n  where Ord a\n  ← if a ≤ b then b else a\n\
   num(x: I64) → I64 ← x\ndec(x: F64) → F64 ← x\nstr(x: String) → String ← x\n\
   boo(x: Bool) → Bool ← x\nrec(x: Item) → Item ← x\nswapped((a, b): (a, b)) → (b, a) ← (b, a)\n\
   type Mix ← Bare | Nums(I64, F64, I64) | Texts(String, Array I64) | Both(I64, String, Array String) | Within((Array I64, I64), String)\nmix(x: Mix) → Mix ← x\n\
   type Store ← ⟨slots: Array I64, words: Array String, used: I64⟩\ntype State ← ⟨store: Store, names: I64, said: Array String, paid: Money, bag: Bag⟩\n\
   type Run ← ⟨state: State, said: I64⟩\nsta(x: State) → State ← x\nrun(x: Run) → Run ← x\n\
   startState(n: I64) → State ← ⟨store: ⟨slots: Array.repeat(n + 1, n), words: [\"a\", f\"{n}\"], used: 0⟩, names: n, said: [], paid: Money.Cents(n), bag: Bag([n])⟩\n\
   note(state: State, n: I64) → State ← ⟨..state, names: remainder(state.names, 1000) + remainder(n, 1000)⟩\n\
   seen(store: Store) → I64 ← fold(store.slots, length(join(store.words, \"\")), (all, one) ↦ remainder(all × 3 + one, 1000))\n\
   putIn(store: Store, n: I64) → Result Store Store ←\n  if n > 100 then putIn(store, 2)\n  else match set(store.slots, n, seen(store))\n    \
   Some(slots) → Ok(⟨slots, words: getOr(set(store.words, n, f\"{n}\"), store.words), used: remainder(store.used + 1, 5)⟩)\n    None → Err(store)\n\
    placed(store: Store, n: I64) → Option Store ← match set(store.slots, n, store.used)\n  Some(slots) → Some(⟨..store, slots⟩)\n  None → None\n\
    bumped(store: Store, n: I64) → Store ← if n > 100 then bumped(store, 1) else match putIn(store, n)\n  Ok(new) → new\n  Err(old) → old\n\
   failing(store: Store, n: I64) → Result Store String ← mapErr(putIn(store, n), old ↦ f\"{seen(old)}\")\n\
   freshIn(store: Store, n: I64) → (I64, Store) ← match putIn(store, n)\n  Ok(new) → (1, new)\n  Err(old) → (0, ⟨..old, slots: [..old.slots, n]⟩)\n"

(* A line for each case of a result, some of them only for what the lines above have left. *)
let cases_of scope functions result =
  let line (pattern, ty) =
    let x = fresh () in
    let test = Printf.sprintf "reverse([%s])[0]" (flat (make (Option.fold ~none:scope ~some:(fun ty -> (x, ty) :: scope) ty) functions 1) Boo) in
    Printf.sprintf "\n    %s → %s" (Str.global_replace (Str.regexp "\\bx\\b") (if_used x [ test ]) pattern) test
  in
  let some lines last = List.filter (fun _ -> Random.int 4 > 0) lines @ if Random.bool () then [ last ] else [] in
  let lines =
    match result with
    | Opt Num -> some [ ("Some(0 | 1)", None); ("Some(x)", Some Num); ("None", None) ] ("_", None)
    | Opt t -> some (if Random.bool () then [ ("Some(x)", Some t); ("None", None) ] else [ ("None", None); ("Some(x)", Some t) ]) ("_", None)
    | Num -> some [ ("1..=9", None); ("0 | 1 | 10", None) ] ("x", Some Num)
    | Siz -> some [ ("Exact(1, _)", None); ("Exact(x, _)", Some Num); ("Deep(x, _)", Some Lev) ] ("_", None)
    | Arr t -> some [ ("[]", None); ("[x]", Some t); ("[x, ..]", Some t) ] ("_", None)
    | Pair (a, _) -> some [] ("(x, _)", Some a)
    | _ -> []
  in
  (* Behind lines for all cases, one for the rest would never be looked at. *)
  let is_full = List.length (List.filter (fun (_, ty) -> ty <> None) lines) > 0 && List.exists (fun (p, _) -> List.mem p [ "None"; "[]" ]) lines in
  let lines = if is_full then List.filter (fun (p, _) -> p <> "_") lines else lines in
  if lines = [] || Random.int 8 > 0 then "" else "\n  ensures" ^ String.concat "" (List.map line lines)

let program size =
  with_json := Random.int 4 = 0;
  let rec go i functions lines =
    if i = size then (functions, List.rev lines)
    else
      (* A few of each program are about states, where it matters most who holds what. *)
      let states = i mod 5 = 4 in
      let params = if states then [ pick [ Sta; Run ]; some_type 1 ] else List.init (Random.int 3) (fun _ -> some_type 1) in
      let result = if states then pick [ Sta; Run; Pair (Num, Sta) ] else some_type 2 in
      let scope = List.map (fun t -> (fresh (), t)) params in
      let body = make scope functions 4 result in
      let f = Printf.sprintf "f%d" i in
      (* In a list turned around, so that the compiler does not work it out and refuse the calls. *)
      let promise word scope = if Random.int 16 > 0 then "" else Printf.sprintf "\n  %s reverse([%s])[0]" word (flat (make scope functions 1) Boo) in
      let requires = promise "requires" scope in
      let ensures = promise "ensures" (("result", result) :: scope) ^ cases_of (("result", result) :: scope) functions result in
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

(* TESSERA_VALGRIND=1: all functions that end well once more, in the usual build, where nothing else looks after the memory. *)
let with_valgrind = Sys.getenv_opt "TESSERA_VALGRIND" <> None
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
              (* If two mistakes stand in one loop, a program may name another one than the evaluator, which makes every array first
                 (notes/joined-loops.md). Then the same program without joined loops has to name that of the evaluator. *)
              let apart = base ^ "-apart" in
              let without_joining =
                lazy
                  (Lower.joins := false;
                   Build.link_text (Fun.protect ~finally:(fun () -> Lower.joins := true) (fun () -> Clif.program (Lower.run program))) apart)
              in
              let names_another input (wanted : Eval.outcome) (usual : Eval.outcome) =
                wanted.code = 101 && usual.code = 101 && wanted.out = usual.out
                && String.starts_with ~prefix:"stopped: " usual.err
                && (Lazy.force without_joining; Build.execute ~input apart [] = wanted)
              in
              let differs (input, wanted) =
                let usual = Build.execute ~input base [] in
                let checked = Build.execute ~check:true ~input base [] in
                Hashtbl.replace native input usual;
                if usual = checked && (wanted = usual || names_another input wanted usual) then None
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
              let found =
                if found <> None || not with_valgrind then found
                else
                  let input = fst together in
                  let command = Printf.sprintf "printf '%%s' '%s' | valgrind -q --leak-check=full --show-leak-kinds=definite --errors-for-leak-kinds=definite --error-exitcode=9 %s > /dev/null 2> %s.said" input base base in
                  let code = Sys.command command in
                  let said = Build.read_file (base ^ ".said") in
                  Sys.remove (base ^ ".said");
                  if code = 0 then None else Some (Printf.sprintf "valgrind, input %s, code %d\n%s" input code (String.sub said 0 (min 1500 (String.length said))))
              in
              Sys.remove base;
              if Lazy.is_val without_joining then Sys.remove apart;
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
