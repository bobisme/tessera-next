(* Random programs, run as native programs and in the evaluator. Both have to give the same text, or stop with the same
   message.

   random_programs SEED COUNT. Each program holds 32 functions; the input says which of them run.
   random_programs held SEED COUNT: those of holders.ml, about who holds what.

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
            (fun () ->
              let t = pick [ Num; Dec; Str; Lev; Boo ] in
              let items = List.init (pick [ 0; 1; 2; 3; 5; 32; 33 ]) (fun _ -> make [] [] 0 t) in
              Printf.sprintf "(%s ∈ [%s])" (typed (go t) t) (String.concat ", " items));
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
              let k = pick [ Lev; Siz; Mon; Bag; Arr Num; Arr Str; Arr (Pair (Num, Dec)); Arr (Arr Siz); Pair (Str, Arr Bag) ] in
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
  match Random.int 13 with
  (* Items that are arrays or tuples of the library, and mostly only read. *)
  | 9 | 10 ->
      let body = reading scope functions (depth - 1) ty x t in
      Printf.sprintf "map(%s(%s, %d), %s ↦ %s)" (pick [ "windows"; "windows"; "chunks" ]) (from t) (1 + Random.int 3) (if_used x [ body ]) body
  | 11 -> let body = small [ (x, t); (y, t) ] ty in Printf.sprintf "map(pairs(%s), ((%s, %s)) ↦ %s)" (from t) (if_used x [ body ]) (if_used y [ body ]) body
  | 12 ->
      let near = fresh () in
      let body = match Random.int 3 with 0 -> small [ (x, t); (near, Arr t) ] ty | _ -> reading ((x, t) :: scope) functions (depth - 1) ty near t in
      let edge = pick [ "Edge.Skip"; "Edge.Nearest"; "Edge.Wrap"; Printf.sprintf "Edge.Constant(%s)" (small [] t) ] in
      let f = Printf.sprintf "(%s, %s) ↦ %s" (if_used x [ body ]) (if_used near [ body ]) body in
      if Random.bool () then Printf.sprintf "stencil(%s, %s, %s, %s)" (from t) (pick [ "[-1, 1]"; "[0, -2, 9]"; "[]"; "[1]" ]) edge f
      else Printf.sprintf "flatten(gridStencil(chunks(%s, %d), %s, %s, %s))" (from t) (1 + Random.int 2) (pick [ "[(-1, 0), (0, 1)]"; "[(1, 1), (0, -3), (0, 0)]" ]) edge f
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

(* `own` is an array of `t`, an item of another one. Mostly it is only gone through, once or more often, and then it need not be made. *)
and reading scope functions depth ty own t =
  let x = fresh () and y = fresh () in
  let small more ty = typed (make (more @ scope) functions (depth - 2) ty) ty in
  let test () = let body = small [ (x, t) ] Boo in Printf.sprintf "%s ↦ %s" (if_used x [ body ]) body in
  let over all t = let body = small [ (x, ty); (y, t) ] ty in Printf.sprintf "fold(%s, %s, (%s, %s) ↦ %s)" all (small [] ty) (if_used x [ body ]) (if_used y [ body ]) body in
  match (ty, Random.int 10) with
  | (Num | Dec), (0 | 1 | 2) when ty = t -> Printf.sprintf "sum(%s)" own
  | Num, 3 -> Printf.sprintf "(length(%s) + count(%s, %s))" own own (test ())
  | Num, (4 | 5) -> Printf.sprintf "count(%s, %s)" own (test ())
  | Boo, (0 | 1 | 2) -> Printf.sprintf "%s(%s, %s)" (pick [ "any"; "all" ]) own (test ())
  | Boo, 3 -> Printf.sprintf "(if %s then %s(%s, %s) else %s(%s, %s))" (small [] Boo) (pick [ "any"; "all" ]) own (test ()) (pick [ "any"; "all" ]) own (test ())
  | _, (6 | 7) when ty = t -> Printf.sprintf "(if length(%s) > 1 then %s[%d] else %s)" own own (Random.int 2) (small [] ty)
  | _, 8 -> small [ (own, Arr t) ] ty
  | _, 9 ->
      let i = fresh () in
      let body = small [ (x, ty); (i, Num); (y, t) ] ty in
      Printf.sprintf "fold(enumerate(%s), %s, (%s, (%s, %s)) ↦ %s)" own (small [] ty) (if_used x [ body ]) (if_used i [ body ]) (if_used y [ body ]) body
  | _, 2 -> let keep = test () in over (Printf.sprintf "filter(%s, %s)" own keep) t
  | _ -> over own t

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
      match Random.int 7 with
      | 6 ->
          (* The same test once more: what is left of the second one is a name for a value that is there already. *)
          let w = fresh () and test = Printf.sprintf "%s = 1" n and one () = typed (make scope functions (depth - 1) t) t in
          Printf.sprintf "guard %s else %s\n      %s ← %s\n      %s ← (if %s then %s else %s)\n      swapped(((%s, %s, %s), %s)).0" test (small scope ty) w (one ()) z test w (one ()) z (one ()) z
            (typed (small more ty) ty)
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
    (go (1 + Random.int 2) ((n, Num) :: (y, ty) :: scope)) g (pick [ 1; 1; 2; 3 ]) (small scope ty)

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
    let places new_ old = Printf.sprintf "(match %s\n    Some(%s) → ⟨..%s, store.slots: %s⟩\n    None → %s)" new_ b x b old in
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
  let short = Printf.sprintf "⟨..%s, state.store: %s, state.names: %s.state.names + 1⟩" x a x in
  let found = if Random.bool () then put () else Printf.sprintf "(if %s then %s else %s)" (small inside Boo) (put ()) (put ()) in
  Printf.sprintf "(match %s\n    %s → (match %s\n    Ok(%s) → %s\n    Err(%s) → %s))" (typed (small scope Run) Run) x found a (new_ "") a
    (pick [ new_ (Printf.sprintf ", names: %s.state.names + 1" x); short; Printf.sprintf "(if seen(%s) > 2 then %s else %s)" a x (new_ ""); Printf.sprintf "⟨..%s, said: seen(%s)⟩" x a ])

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
   freshIn(store: Store, n: I64) → (I64, Store) ← match putIn(store, n)\n  Ok(new) → (1, new)\n  Err(old) → (0, ⟨..old, slots: [..old.slots, n]⟩)\n\
      startLeaf(n: I64) → Leaf ← if n > 1000 then startLeaf(n - 1000) else ⟨slots: [n, 2], word: f\"w{n}\"@leaf⟩\n\
   startBranch(n: I64) → Branch ← ⟨leaves: [startLeaf(n), startLeaf(n + 1)], main: startLeaf(n + 2), n@branch⟩\n\
   startTree(n: I64) → Tree ← ⟨branches: [startBranch(n), startBranch(n + 3)], best: startBranch(n + 6)@tree⟩\nalways ← startBranch(limit)\n\
   written(xs: Array I64, n: I64) → Array I64 ← if n > 1000 then written(xs, n - 1000) else getOr(set(xs, modulo(n, 2), n), [])\n\
   writtenLeaf(leaf: Leaf, n: I64) → Array I64 ← if n > 1000 then writtenLeaf(leaf, n - 1000) else getOr(set(leaf.slots, modulo(n, 2), n), [])\n\
   mainOf(branch: Branch, n: I64) → Result Leaf String ← if n > 1000 then mainOf(branch, n - 1000) else if n > 9 then Err(\"far\") else Ok(branch.main)\n\
   leafOf(branch: Branch, n: I64) → Option Leaf ← if n > 1000 then leafOf(branch, n - 1000) else if n > 1 then None else Some(branch.leaves[modulo(n, 2)])\n\
   constantBranch(tree: Tree, n: I64) → Branch ← if n > 1000 then constantBranch(tree, n - 1000) else always\n\
   constantLeaf(tree: Tree, n: I64) → Leaf ← if n > 1000 then constantLeaf(tree, n - 1000) else always.main\n\
   constantSlots(tree: Tree, n: I64) → Array I64 ← if n > 1000 then constantSlots(tree, n - 1000) else always.main.slots\n\
   aBranch(tree: Tree, n: I64) → Branch ← if n > 1000 then aBranch(tree, n - 1000) else tree.branches[modulo(n, 2)]\n\
   aLeaf(tree: Tree, n: I64) → Leaf ← if n > 1000 then aLeaf(tree, n - 1000) else tree.branches[modulo(n, 2)].main\n\
   someSlots(tree: Tree, n: I64) → Array I64 ← if n > 1000 then someSlots(tree, n - 1000) else tree.branches[modulo(n, 2)].main.slots\n\
   slotsSeen(slots: Array I64) → I64 ← fold(slots, 0, (all, one) ↦ remainder(all × 3 + one, 1000))\n\
   leafSeen(leaf: Leaf) → I64 ← slotsSeen(leaf.slots) + length(leaf.word)\n\
   branchSeen(branch: Branch) → I64 ← fold(branch.leaves, leafSeen(branch.main) + branch.n, (all, one) ↦ remainder(all × 3 + leafSeen(one), 1000))\n\
   treeSeen(tree: Tree) → I64 ← fold(tree.branches, branchSeen(tree.best), (all, one) ↦ remainder(all × 3 + branchSeen(one), 1000))\n\
   longer(count: I64, shape: I64, most: I64, start: I64) → Array I64 ←\n  xs ← map(0..<count, i ↦ modulo((i + 3) × (i + modulo(start, 1000)) × 7919 + i, 2 × most + 1) - most)\n\
  \  rising ← sortWith(xs, compare)\n  if shape = 0 then xs else if shape = 1 then rising else if shape = 2 then reverse(rising) else if shape = 3 then [..rising, ..xs] else map(xs, _ ↦ most)\n"

(* Functions that give back parts of what they get, parts of parts, through three to five others: Memory decides who holds what is given back. Now and then one of them makes
   something new, or has it from a constant. A loop around them writes to one part while another one, or what it is a part of, is still needed. *)
type level = Tree | Branch | Leaf | Slots | Word

let level = function Tree -> "Tree" | Branch -> "Branch" | Leaf -> "Leaf" | Slots -> "Array I64" | Word -> "String"
let levels = [ Tree; Branch; Leaf; Slots; Word ]
let depth_of l = Option.get (List.find_index (( = ) l) levels)

(* Is the one a part of the other, or the same? *)
let within inner outer = inner = outer || (depth_of inner > depth_of outer && not (outer = Slots))

let lenders = [ ("", ""); ("Option (", ")"); ("Result (", ") String"); ("(", ", I64)") ]

(* `known`: the functions so far: name, what they get, what they give, and in which of `lenders`. *)
let rec part known x from into n =
  let calls = List.filter (fun (_, a, b, _) -> within a from && within into b && (a, b) <> (into, into)) known in
  let through (f, a, b, how) =
    let given = part (List.filter (fun (g, _, _, _) -> g < f) known) x from a n in
    let call = Printf.sprintf "%s(%s, %s)" f given (pick [ n; n ^ " + 1"; "1" ]) in
    let whole =
      match how with
      | 0 -> call
      | 1 when Random.bool () -> Printf.sprintf "getOr(%s, %s)" call (part [] x from b n)
      | 1 | 2 ->
          let y = fresh () in
          let other = part [] x from b n in
          Printf.sprintf "(match %s\n    %s(%s) → %s\n    _ → %s)" call (if how = 1 then "Some" else "Ok") y y other
      | _ -> call ^ ".0"
    in
    if b = into then whole
    else
      let y = fresh () in
      Printf.sprintf "((%s: %s) ↦ %s)(%s)" y (level b) (part [] y b into n) whole
  in
  if calls <> [] && Random.int 5 > 0 then through (pick calls)
  else if from = into then x
  else
    match from with
    | Tree -> part known (pick [ x ^ ".best"; Printf.sprintf "%s.branches[modulo(%s, 2)]" x n ]) Branch into n
    | Branch -> part known (pick [ x ^ ".main"; Printf.sprintf "%s.leaves[modulo(%s, 2)]" x n ]) Leaf into n
    | Leaf -> if into = Slots then x ^ ".slots" else x ^ ".word"
    | Slots | Word -> x

let new_part x from into n =
  let old () = part [] x from into n in
  match into with
  | Tree -> Printf.sprintf "startTree(%s)" n
  | Branch -> pick [ Printf.sprintf "startBranch(%s)" n; Printf.sprintf "⟨..%s, n: %s⟩" (old ()) n; "always" ]
  | Leaf -> pick [ Printf.sprintf "startLeaf(%s)" n; Printf.sprintf "⟨..%s, word: f\"{%s}\"⟩" (old ()) n; "always.main" ]
  | Slots -> pick [ Printf.sprintf "[%s, 1]" n; Printf.sprintf "getOr(set(%s, 0, %s), [])" (old ()) n; Printf.sprintf "[..%s, %s]" (old ()) n ]
  | Word -> pick [ Printf.sprintf "f\"{%s}\"" n; "\"w\"" ]

let looked_at x = function
  | Tree -> Printf.sprintf "treeSeen(%s)" x
  | Branch -> Printf.sprintf "branchSeen(%s)" x
  | Leaf -> Printf.sprintf "leafSeen(%s)" x
  | Slots -> Printf.sprintf "slotsSeen(%s)" x
  | Word -> Printf.sprintf "length(%s)" x

(* TESSERA_COPIES=1: no function copies an array more, or needs clearly more memory, because small results travel as their words (Flat). *)
let with_copies = Sys.getenv_opt "TESSERA_COPIES" <> None

(* Gives the lines of functions, and the last one gets a number and gives one. *)
let lending f =
  let lender known k =
    let from = pick [ Tree; Tree; Branch; Leaf ] in
    let into = pick (List.filter (fun l -> within l from) levels) in
    let name = Printf.sprintf "%s_%d" f k and x = fresh () and n = fresh () in
    let how = if Random.int 3 > 0 then 0 else 1 + Random.int 3 in
    let one () = if Random.int 6 = 0 then new_part x from into n else part known x from into n in
    let test () = pick [ Printf.sprintf "%s > %d" n (Random.int 4); Printf.sprintf "remainder(%s, 2) = 0" n; Printf.sprintf "%s > 20" (looked_at x from) ] in
    let wrap value =
      match how with
      | 0 -> value
      | 1 -> Printf.sprintf "Some(%s)" value
      | 2 -> Printf.sprintf "Ok(%s)" value
      | _ -> Printf.sprintf "(%s, %s)" value (pick [ n; looked_at x from ])
    in
    let body =
      match Random.int 8 with
      | 7 when within into Branch -> wrap (part [] "always" Branch into n)
      | 0 | 1 | 7 -> wrap (one ())
      | 2 -> Printf.sprintf "if %s then %s else %s" (test ()) (wrap (one ())) (match how with 1 when Random.bool () -> "None" | 2 when Random.bool () -> "Err(\"none\")" | _ -> wrap (one ()))
      | 3 -> Printf.sprintf "if %s > 2 then %s(%s, %s - 1) else %s" n name (part [] x from from n) n (wrap (one ()))
      | 4 ->
          let y = fresh () and z = fresh () in
          Printf.sprintf "\n  %s ← %s\n  %s ← %s\n  if %s = %s then %s else %s" y (one ()) z (one ()) (looked_at y into) n (wrap y) (wrap z)
      | 5 ->
          (* A loop that keeps one of them. *)
          let i = fresh () and a = fresh () and b = fresh () in
          let item = part known x from into i in
          wrap (Printf.sprintf "fold(map(0..<3, %s ↦ %s), %s, (%s, %s) ↦ if %s > %s then %s else %s)" (if_used i [ item ]) item (one ()) a b (looked_at b into) n b a)
      | _ ->
          (* Not in the last place, so what comes back is looked at. *)
          let y = fresh () in
          let back = if how = 3 then y ^ ".0" else y in
          if how = 0 || how = 3 then
            Printf.sprintf "if %s ≤ 0 then %s else\n  %s ← %s(%s, %s - 2)\n  if %s then %s else %s" n (wrap (one ())) y name x n (Printf.sprintf "%s > 9" (looked_at back into)) y (wrap (one ()))
          else wrap (one ())
    in
    let before, after = List.nth lenders how in
    ((name, from, into, how), Printf.sprintf "%s(%s: %s, %s: I64) → %s%s%s ← %s" name x (level from) n before (level into) after body)
  in
  (* Two that call each other. Only one of them makes something new, or neither. *)
  let turns known k =
    let from = pick [ Tree; Branch ] in
    let into = pick (List.filter (fun l -> within l from && l <> from) levels) in
    let x = fresh () and n = fresh () and y = fresh () and z = fresh () in
    let name i = Printf.sprintf "%s_%d" f (k + i) in
    let signature i x = Printf.sprintf "%s(%s: %s, %s: I64) → %s ← " (name i) x (level from) n (level into) in
    let last = if Random.bool () then new_part z from into n else part known z from into n in
    ( List.init 2 (fun i -> (name i, from, into, 0)),
      [ signature 0 x ^ Printf.sprintf "if %s ≤ 0 then %s else %s(%s, %s - 1)" n (part known x from into n) (name 1) x n;
        signature 1 z ^ Printf.sprintf "if %s ≤ 0 then %s else\n  %s ← %s(%s, %s - 1)\n  if %s > 200 then %s else %s" n (part known z from into n) y (name 0) z n (looked_at y into) last y ] )
  in
  let count = 3 + Random.int 3 in
  let rec all k known lines =
    if k >= count then (known, List.rev lines)
    else if k > 0 && Random.int 5 = 0 then
      let two, its = turns known k in
      all (k + 2) (two @ known) (List.rev_append its lines)
    else
      let one, line = lender known k in
      all (k + 1) (one :: known) (line :: lines)
  in
  let known, lines = all 0 [] [] in
  let x = fresh () and n = fresh () and sum = fresh () in
  let waiting = ref [] in
  let index () = pick [ n; n ^ " + 1"; "0" ] in
  let get into = part known x Tree into (index ()) in
  (* Something that is held on to, and looked at further below; `inside`: where in it. *)
  let keep ?(inside = "") into =
    let y = fresh () in
    waiting := (y ^ inside, into) :: !waiting;
    y
  in
  (* One of the functions, called for all of `x` in one line. *)
  let lent x into index =
    match List.filter (fun (_, a, b, how) -> a = Tree && b = into && how = 0) known with
    | [] -> part [] x Tree into index
    | some -> let name, _, _, _ = pick some in Printf.sprintf "%s(%s, %s)" name x index
  in
  let surely_lent x into index =
    let name = match into with Branch -> "aBranch" | Leaf -> "aLeaf" | Slots -> "someSlots" | _ -> "" in
    if name = "" || Random.int 3 = 0 then lent x into index else Printf.sprintf "%s(%s, %s)" name x index
  in
  (* A leaf that hangs in one word of `x` or in another one, and which one is known only when the value is there. *)
  let from_two_words () =
    let y = fresh () in
    let a, b = pick [ (x ^ ".best", x ^ ".branches[0]"); (Printf.sprintf "%s.branches[modulo(%s, 2)]" x n, x ^ ".best") ] in
    let f, case = pick [ ("mainOf", "Ok"); ("mainOf", "Ok"); ("leafOf", "Some") ] in
    Printf.sprintf "(match %s(%s, %s)\n    %s(%s) → %s\n    _ → %s)" f a (index ()) case y y (part [] b Branch Leaf (index ()))
  in
  let taken_apart () = Printf.sprintf "%s ← ⟨..%s, %s⟩" x x (pick [ "best: " ^ part [] x Tree Branch (index ()); Printf.sprintf "branches: [%s.best]" x; Printf.sprintf "best: startBranch(%s)" n ]) in
  let written_leaf leaf =
    pick [ Printf.sprintf "⟨..%s, slots: getOr(set(%s.slots, modulo(%s, 2), %s), [])⟩" leaf leaf n sum; Printf.sprintf "⟨..%s, slots: [..%s.slots, %s]⟩" leaf leaf n; Printf.sprintf "⟨..%s, word: \"v\"⟩" leaf ]
  in
  let statement () =
    match Random.int 30 with
    | 17 ->
        let value = from_two_words () in
        Printf.sprintf "%s ← [%s]\n    %s ← ⟨..%s, best: %s.branches[modulo(%s, 2)]⟩" (keep ~inside:"[0]" Leaf) value x x x n
    | 18 | 22 | 23 ->
        let value = from_two_words () in
        Printf.sprintf "%s ← writtenLeaf(%s, %s)\n    %s ← ⟨..%s, best: %s.branches[modulo(%s, 2)]⟩" (keep Slots) value n x x x n
    | 24 | 25 ->
        (* Another record holds an array of `whole`, and it is written to there, while a part of `whole` is still in use, which nobody else needs any more. *)
        let whole = fresh () and y = fresh () and z = fresh () in
        let into = pick [ Branch; Leaf; Slots ] in
        let value = lent whole into (index ()) and slots = part [] whole Tree Slots (index ()) in
        let written = keep Slots in
        waiting := (z, into) :: !waiting;
        Printf.sprintf "%s ← ⟨..%s, best: startBranch(%s)⟩\n    %s ← ⟨..always.main, slots: %s⟩\n    %s ← %s\n    %s ← writtenLeaf(%s, %s)" whole
          (pick [ x; Printf.sprintf "startTree(%s)" n ]) n y slots z value written y n
    | 26 | 27 | 28 | 29 ->
        (* Two parts are given back from `whole`, one of them goes on under another name, and an array of `whole` is written to, so nobody may count on `whole`. *)
        let whole = fresh () and slots = fresh () and a = fresh () and b = fresh () and c = fresh () and d = fresh () in
        let into = pick [ Branch; Leaf; Leaf; Slots ] in
        let first = surely_lent whole into (index ()) in
        let second = if Random.int 4 = 0 then part [] whole Tree into (index ()) else surely_lent whole into (index ()) in
        let test = pick [ Printf.sprintf "remainder(%s, 2) = 0" n; Printf.sprintf "%s = 3" n; Printf.sprintf "%s > %s" (looked_at a into) (looked_at b into) ] in
        let joined =
          match Random.int 7 with
          | 0 | 1 -> Printf.sprintf "%s ← if %s then %s else %s" c test a b
          | 2 -> Printf.sprintf "%s ← (match leafOf(always, %s)\n    Some(_) → %s\n    _ → %s)" c n a b
          | 3 ->
              waiting := (d, into) :: !waiting;
              Printf.sprintf "(%s, %s) ← if %s then (%s, %s) else (%s, %s)" c d test a b b a
          | 4 -> Printf.sprintf "%s ← fold(0..<%s, %s, (%s, _) ↦ if %s > 200 then %s else %s)" c n a d (looked_at d into) d b
          | 5 -> Printf.sprintf "%s ← getOr(if %s then Some(%s) else None, %s)" c test a b
          | _ -> Printf.sprintf "%s ← if %s then %s else\n      %s ← %s\n      if %s > 100 then %s else %s" c test a d b (looked_at d into) d (part [] "always" Branch into n)
        in
        let writes = Printf.sprintf "%s ← written(%s, 7)" (keep Slots) slots in
        let between = if Random.int 3 > 0 then [ writes; joined ] else [ joined; writes ] in
        waiting := (c, into) :: !waiting;
        String.concat "\n    "
          ([ Printf.sprintf "%s ← written([%s, 2], %s)" slots n n;
             Printf.sprintf "%s ← ⟨..%s, best: ⟨..startBranch(%s), main: ⟨..startLeaf(%s), slots: %s⟩⟩⟩" whole (pick [ x; Printf.sprintf "startTree(%s)" n ]) n n slots;
             Printf.sprintf "%s ← %s" a first; Printf.sprintf "%s ← %s" b second ]
          @ between
          @ [ Printf.sprintf "%s ← startLeaf(%s + 50)" (keep Leaf) n ])
    | 10 | 11 | 12 ->
        (* Given back, stored in the same value, and then the record is taken apart. *)
        let into = pick [ Branch; Leaf; Leaf; Slots ] in
        let value = if Random.bool () then get into else lent x into (index ()) in
        let y, value =
          match into with
          | Leaf when Random.int 3 = 0 -> (keep ~inside:".main" Leaf, Printf.sprintf "⟨..always, main: %s⟩" value)
          | Slots when Random.bool () -> (keep Leaf, Printf.sprintf "⟨..always.main, slots: %s⟩" value)
          | _ -> (keep ~inside:"[0]" into, Printf.sprintf "[%s]" value)
        in
        Printf.sprintf "%s ← %s\n    %s" y value (taken_apart ())
    | 13 | 20 | 21 ->
        (* What it is a part of has its name only in there. *)
        let into = pick [ Branch; Leaf; Slots ] and z = fresh () in
        let constant = part [] "always" Branch into n in
        let whole = pick [ Printf.sprintf "startTree(%s)" n; Printf.sprintf "⟨..%s, best: startBranch(%s)⟩" x n ] in
        let y = keep into in
        Printf.sprintf "%s ← if remainder(%s, 2) = %d then %s else\n      %s ← %s\n      %s" y n (Random.int 2) constant z whole (lent z into n)
    | 14 ->
        (* Called by their addresses. *)
        let into, constant = pick [ (Branch, "constantBranch"); (Leaf, "constantLeaf"); (Slots, "constantSlots") ] in
        let known = List.filter_map (fun (name, a, b, how) -> if a = Tree && b = into && how = 0 then Some name else None) known in
        let a = pick (constant :: known) in
        Printf.sprintf "%s ← [%s, %s][modulo(%s, 2)](%s, %s)" (keep into) a constant n x n
    | 15 ->
        (* Looked at for the last time when a word of the record has its next owner already. *)
        let into = pick [ Branch; Leaf; Slots ] and y = fresh () and z = fresh () in
        let into, value = if Random.bool () then (Leaf, from_two_words ()) else (into, lent x into (index ())) in
        let word, next = pick [ (x ^ ".best", Printf.sprintf "branches: [%s]" z); (x ^ ".branches", Printf.sprintf "best: startBranch(%s), branches: %s" n z) ] in
        Printf.sprintf "%s ← %s\n    %s ← %s\n    %s ← remainder(%s + %s, 1000)\n    %s ← ⟨..%s, %s⟩" y value z word sum sum (looked_at y into) x x next
    | 16 ->
        (* Handed on to one that writes to it. *)
        let value = lent x Slots (index ()) in
        Printf.sprintf "%s ← written(%s, %s)\n    %s" (keep Slots) value n (taken_apart ())
    | 0 | 1 | 2 -> let into = pick [ Branch; Leaf; Slots; Word ] in let value = get into in Printf.sprintf "%s ← %s" (keep into) value
    | 3 -> let value = get Slots in Printf.sprintf "%s ← getOr(set(%s, modulo(%s, 2), %s), [])" (keep Slots) value n n
    | 4 -> let value = get Branch in Printf.sprintf "%s ← ⟨..%s, best: %s⟩" x x value
    | 5 ->
        let y = fresh () in
        let value = get Branch in
        Printf.sprintf "%s ← %s\n    %s ← ⟨..%s, branches: getOr(set(%s.branches, modulo(%s, 2), ⟨..%s, main: %s⟩), [])⟩" y value x x x n y (written_leaf (y ^ ".main"))
    | 6 -> let y = fresh () in let value = get Leaf in Printf.sprintf "%s ← %s\n    %s ← ⟨..%s, best: ⟨..%s.best, main: %s⟩⟩" y value x x x (written_leaf y)
    | 7 when !waiting <> [] ->
        let y, into = pick !waiting in
        waiting := List.filter (fun (z, _) -> z <> y) !waiting;
        Printf.sprintf "%s ← remainder(%s + %s, 1000)" sum sum (looked_at y into)
    | 8 ->
        let i = fresh () and a = fresh () and b = fresh () and into = pick [ Leaf; Slots; Word ] in
        let item = part known x Tree into i in
        Printf.sprintf "%s ← fold(map(0..<3, %s ↦ %s), %s, (%s, %s) ↦ remainder(%s + %s, 1000))" sum (if_used i [ item ]) item sum a b a (looked_at b into)
    | _ ->
        let i = fresh () and a = fresh () and b = fresh () in
        let item = part known x Tree Leaf i in
        Printf.sprintf "%s ← fold(map(0..<2, %s ↦ %s), %s, (%s, %s) ↦ ⟨..%s, best: ⟨..%s.best, main: %s⟩⟩)" x (if_used i [ item ]) item x a b a a (written_leaf b)
  in
  let statements = List.init (2 + Random.int 4) (fun _ -> statement ()) in
  let seen = List.map (fun (y, into) -> " + " ^ looked_at y into) !waiting in
  let go = f ^ "_go" in
  let loop =
    Printf.sprintf "%s(%s: Tree, %s: I64, %s: I64) → I64 ← if %s ≤ 0 then remainder(%s + treeSeen(%s), 1000) else\n    %s\n    %s(%s, %s - 1, remainder(%s%s, 1000))" go x n sum n sum x
      (String.concat "\n    " statements) go x n sum (String.concat "" seen)
  in
  (* A small part of a large value is needed behind a call that goes deep: the large one must not wait for it. See `more_copies`. *)
  let deep = f ^ "_deep" in
  let far =
    let n = fresh () and whole = fresh () and one = fresh () and rest = fresh () and i = fresh () in
    let into = pick [ Branch; Leaf; Slots; Word ] in
    let large = Printf.sprintf "⟨..startTree(%s), branches: [startBranch(%s), startBranch(1), ..map(0..<%d, %s ↦ startBranch(%s))]⟩" n n (if with_copies then 300 else 1) i i in
    let value = if Random.bool () then surely_lent whole into n else part known whole Tree into n in
    Printf.sprintf "%s(%s: I64) → I64 ← if %s ≤ 0 then 0 else\n    %s ← %s\n    %s ← %s\n    %s ← %s(%s - 1)\n    remainder(%s + %s, 1000)" deep n n whole large one value rest deep n rest
      (looked_at one into)
  in
  let main = Printf.sprintf "%s(n: I64) → I64 ← %s(startTree(modulo(n, 50)), 3, 0) + %s(%d)" f go deep (if with_copies then 12 else 2) in
  String.concat "\n" (lines @ [ loop; far; main ])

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

(* A record of up to three words mostly travels in registers, and then nobody holds it. So in some programs they have more. *)
let with_parts head =
  let more = ", a: I64 ← 1, b: I64 ← 2, c: I64 ← 3" in
  let branch = pick [ ""; more ] in
  let tree = pick [ branch; branch; "" ] and leaf = pick [ ""; ""; ", d: I64 ← 4, e: String ← \"e\"" ] in
  let made head (name, more) = Str.global_replace (Str.regexp_string ("@" ^ name)) (if more = "" then "" else ", ..") head in
  Printf.sprintf "type Leaf ← ⟨slots: Array I64, word: String%s⟩\ntype Branch ← ⟨leaves: Array Leaf, main: Leaf, n: I64%s⟩\ntype Tree ← ⟨branches: Array Branch, best: Branch%s⟩\n" leaf branch tree
  ^ List.fold_left made head [ ("leaf", leaf); ("branch", branch); ("tree", tree) ]

(* Longer arrays in order: natively by the runtime where the compiler makes the order, in the evaluator by the library. With equal items, which only their numbers
   tell apart, and as they come, in order, backwards, in two pieces, or all the same. *)
let sorting f =
  let ty, item =
    pick
      [ ("I64", "n"); ("F64", "if n = 0 then -0.0 else if n = 1 then 0.0 else F64.from(n) ÷ 4.0"); ("String", "f\"{n}\""); ("Rune", "getOr(Rune.fromCodePoint(modulo(n, 200) + 40), 'a')");
        ("(I64, String)", "(modulo(n, 3), f\"{n}\")"); ("(F64, Level)", "(if modulo(n, 3) = 0 then -0.0 else 0.0, if n < 0 then Level.Low else Level.High)");
        ("Size", "if modulo(n, 3) = 0 then Size.Tiny else Size.Exact(n // 2, f\"{modulo(n, 2)}\")"); ("Money", "Money.Cents(n)"); ("(Money, I64)", "(Money.Cents(n), modulo(n, 2))"); ("Bag", "Bag(Array.repeat(modulo(n, 3), n))") ]
  in
  let key = pick [ "x"; "descending(x)"; "(1, x)"; "[x]"; "Array.repeat(modulo(start, 3), x)"; "descending([[x], [], [x, x]])" ] in
  let count = match Random.int 3 with 0 -> Random.int 5 | 1 -> 18 + Random.int 6 | _ -> 30 + Random.int 40 in
  Printf.sprintf "%s(start: I64) → String\n  ←\n  xs: Array (%s) ← map(longer(%d, %d, %s, start), n ↦ %s)\n  f\"{sort(xs)} {sortBy(enumerate(xs), ((_, x)) ↦ %s)} {xs}\"" f ty count
    (Random.int 5) (pick [ "2"; "9"; "1000000" ]) item key

let program size =
  with_json := Random.int 4 = 0;
  let rec go i functions lines =
    if i = size then (functions, List.rev lines)
    else if i mod 10 = 3 then
      let f = Printf.sprintf "f%d" i in
      let line = lending f in
      go (i + 1) ((f, [ Num ], Num) :: functions) (line :: lines)
    else if i mod 10 = 6 then
      let f = Printf.sprintf "f%d" i in
      let line = sorting f in
      go (i + 1) ((f, [ Num ], Str) :: functions) (line :: lines)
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
  with_parts head ^ String.concat "\n" lines ^ "\n" ^ main ^ "\n"

let own, title, program =
  match Sys.argv.(1) with
  | "held" -> ("held-", " about who holds what", Holders.program)
  | "handed" -> ("handed-", " about functions that are handed on", Handed.program)
  | "nested" -> ("nested-", " about cases in cases", Nested.program)
  | _ -> ("", "", program)

let words = if own = "" then Sys.argv else Array.append [| Sys.argv.(0) |] (Array.sub Sys.argv 2 (Array.length Sys.argv - 2))

let functions = if own = "held-" then 28 else 32

let folder = Leftovers.folder "random"

let setup = Results.setup ()

(* TESSERA_VALGRIND=1: all functions that end well once more, in the usual build, where nothing else looks after the memory. *)
let with_valgrind = Sys.getenv_opt "TESSERA_VALGRIND" <> None
let unchanged = 3

(* The machine code without one of the ways to make a program fast. *)
let text_without switch program =
  switch := false;
  Fun.protect ~finally:(fun () -> switch := true) (fun () -> Clif.program (Lower.run program))

let more_copies program base inputs =
  let made = base ^ "-made" in
  Build.link_text (text_without Flat.on program) made;
  let count base input =
    let said = (Build.execute ~input "/usr/bin/env" [ "TESSERA_CHECK=copies"; base ]).err in
    List.fold_left (fun n line -> match Scanf.sscanf_opt line "%d arrays copied%!" Fun.id with Some n -> n | None -> n) (-1) (String.split_on_char '\n' said)
  in
  let one input =
    let before = count made input and now = count base input in
    if before < 0 || now < 0 then Some (Printf.sprintf "input %s: nobody says how many arrays are copied" input)
    else if now > before then Some (Printf.sprintf "input %s: %d arrays copied if small results travel as words, %d if they are made" input now before)
    else None
  in
  let most base input =
    let said = (Build.execute ~input "/usr/bin/time" [ "-f"; "%M most"; base ]).err in
    List.fold_left (fun n line -> match Scanf.sscanf_opt line "%d most%!" Fun.id with Some n -> n | None -> n) (-1) (String.split_on_char '\n' said)
  in
  let memory input =
    (* Now and then the system says far too little for one start. *)
    let clearly_more before now = now > (before * 5 / 4) + 500 in
    let before = most made input and now = most base input in
    let before = if clearly_more before now then max before (max (most made input) (most made input)) else before in
    if before < 0 || now < 0 then Some (Printf.sprintf "input %s: nobody says how much memory is needed" input)
    else if clearly_more before now then Some (Printf.sprintf "input %s: %d KB of memory if small results travel as words, %d KB if they are made" input now before)
    else None
  in
  let found = match List.find_map one inputs with None -> List.find_map memory inputs | found -> found in
  Sys.remove made;
  found

(* The exit code: 0 if both agree on all functions; `unchanged` if so, and the native program did not have to run again. *)
let one ~quick seed size =
  Random.init seed;
  let text = program size in
  let base = Filename.concat folder (string_of_int seed) in
  let bad why =
    (* Beside this program in _build, so that it goes away with it. *)
    let kept = Filename.concat (Sys.getcwd ()) (Printf.sprintf "random-%s%d.tes" own seed) in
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
      let source = text in
      let text = Clif.program (Lower.run program) in
      let with_own () =
        match Check.program ~file:"random.tes" [ Check.single "random.tes" (Parser.program "random.tes" (Own_functions.behind source seed)) ] with
        | exception Syntax.Mistake (pos, message) | Error ((pos, message) :: _) -> Some (Printf.sprintf "%d:%d: %s" pos.line pos.col message)
        | Error [] -> assert false
        | Ok program -> if Clif.program (Lower.run program) = text then None else Some "other machine code"
      in
      match if quick && seed mod 4 > 0 then None else with_own () with Some why -> bad ("with functions of one's own (Own_functions.behind): " ^ why) | None ->
      let key = Results.key ~setup ~text ~inputs:(List.map fst runs) in
      match if quick && not (with_valgrind || with_copies) then Results.find ~setup key else None with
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
                lazy (Build.link_text (text_without Lower.joins program) apart)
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
                  let code = (Build.execute "/bin/sh" [ "-c"; command ]).code in
                  let said = Build.read_file (base ^ ".said") in
                  Sys.remove (base ^ ".said");
                  if code = 0 then None else Some (Printf.sprintf "valgrind, input %s, code %d\n%s" input code (String.sub said 0 (min 1500 (String.length said))))
              in
              (* Not for functions that are handed on: a function that gives back a field of a record may copy it with one and not with the other (bn-ncb5). *)
              let found = if found <> None || not with_copies || own = "handed-" then found else more_copies program base (List.map fst well) in
              (* The same answers, stops and messages without copies for known functions. *)
              let without_copies () =
                let plain = base ^ "-plain" in
                Build.link_text (text_without Known.on program) plain;
                let differs (input, _) = if Build.execute ~input plain [] = Hashtbl.find native input then None else Some (Printf.sprintf "input %s: something else without copies for known functions" input) in
                let found = List.find_map differs runs in
                Sys.remove plain;
                found
              in
              let found = if found <> None || own <> "handed-" then found else without_copies () in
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

(* A crash of the compiler says which program it was. *)
let one ~quick seed size =
  try one ~quick seed size
  with e ->
    let kept = Filename.concat (Sys.getcwd ()) (Printf.sprintf "random-%s%d.tes" own seed) in
    Random.init seed;
    Build.write_file kept (program size);
    Printf.printf "seed %d: the compiler ends with %s\n  the program is in %s\n%!" seed (Printexc.to_string e) kept;
    1

let () =
  if words.(1) = "text" then (Random.init (int_of_string words.(2)); print_string (program functions); exit 0);
  let before = Build.cores () in
  let first = int_of_string words.(1) and count = int_of_string words.(2) in
  (* Those about who holds what are longer. *)
  let size = functions in
  let at_once = 16 in
  let failed = ref 0 and same = ref 0 in
  (* Nobody asks for these programs again. 300 of them have 30 MB of code, and the store has 256: a few such runs, and the suite made its own code anew (bn-1yp0). *)
  if count > 60 && Sys.getenv_opt "TESSERA_KEEP_CODE" = None then Unix.putenv "TESSERA_KEEP_CODE" "old";
  (* Here, so that not every process below checks the library again. *)
  ignore (Lazy.force Check.library);
  let wait () = match Unix.wait () with _, Unix.WEXITED 0 -> () | _, Unix.WEXITED 3 -> incr same | _ -> incr failed in
  for i = 0 to count - 1 do
    if i >= at_once then wait ();
    flush_all ();
    if Child.fork () = 0 then Unix._exit (one ~quick:(count <= 60) (first + i) size)
  done;
  for _ = 1 to min count at_once do wait () done;
  Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  Sys.rmdir folder;
  Printf.printf "random programs%s: %d of %d agree, %d functions each; %d unchanged, not run again\n" title (count - !failed) count size !same;
  let quick = Cost.within_limit "random programs" (float_of_int count /. 5.0) in
  let busy () =
    let t = Unix.times () in
    Build.is_busy ~before ~after:(Build.cores ()) ~ours:(t.tms_utime +. t.tms_stime +. t.tms_cutime +. t.tms_cstime)
  in
  (* Bob on 2026-12-28: on a busy machine this limit only warns. *)
  let too_slow = count <= 60 && (not quick) && not (busy () && (print_endline "warning: over the limit, but other programs keep this machine busy; run ./check all again when it is quiet"; true)) in
  if !failed > 0 || too_slow then exit 1
