(* Does a call keep what the function requires? Follows each function from top to bottom with what is known at each place: from its own `requires`
   and `validates`, an `if`, a guard, a pattern, and what the functions that it calls ensure. What it cannot tell becomes a hint of
   `tessera check`. Nothing is left out of the built program because of it: every condition is still checked when the program runs.

   It is no solver. Whole numbers are sums of a few unknown ones, and a condition has to follow from a few comparisons that are added up;
   everything else has to stand there in the same words. notes/hints.md says what that finds, and what it does not. *)

open Types
open Typed
module Names = Map.Make (String)
module Ids = Map.Make (Int)

(* ---- values that are not known, but the same if they look the same ---- *)

(* The same value is the same term, so two are compared by their number, and one that stands in itself 2^45 times is small. *)
type term = { id : int; node : node }

and node =
  | Number of int (* also characters *)
  | Real of float
  | Own of string (* the value of a local, or of something that says nothing *)
  | Op of string * term list

(* a + 2 × b + 3: the number of each term, and how often. 0 times is left out. *)
type sum = { rest : int; parts : int Ids.t }

type looking = {
  find : string -> func;
  constants : (string, expr) Hashtbl.t;
  looked : string -> unit; (* gets the path of each file whose code counts for the answer *)
  has_function : ty -> bool; (* is there a function in such a value? *)
  terms : (string * int list, term) Hashtbl.t;
  numbered : (int, term) Hashtbl.t;
  mutable steps : int; (* that are left for this function *)
}

let intern t name parts node =
  let key = (name, List.map (fun part -> part.id) parts) in
  match Hashtbl.find_opt t.terms key with
  | Some term -> term
  | None ->
      let term = { id = Hashtbl.length t.terms; node } in
      Hashtbl.replace t.terms key term;
      Hashtbl.replace t.numbered term.id term;
      term

let own t name = intern t ("own " ^ name) [] (Own name)
let real t x = intern t (Printf.sprintf "real %h" (x +. 0.0)) [] (Real (x +. 0.0))
let raw t name parts = intern t name parts (Op (name, parts))
let fresh_term t = own t (Printf.sprintf "?%d" (Hashtbl.length t.terms))

(* Larger ones are only equal to themselves, so that nothing here gets too large itself. *)
let most = 1 lsl 40
let number t n = if n > -most && n < most then intern t (string_of_int n) [] (Number n) else raw t (Printf.sprintf "large %d" n) []
let number_of_64 t n = if Int64.compare (Int64.abs n) 1_000_000_000_000L < 0 && n <> Int64.min_int then number t (Int64.to_int n) else raw t (Printf.sprintf "large %Ld" n) []
let yes t = raw t "true" []
let no t = raw t "false" []
let truth t b = if b then yes t else no t

let rec not_ t term =
  match term.node with
  | Op ("true", _) -> no t
  | Op ("false", _) -> yes t
  | Op ("not", [ x ]) -> x
  | Op ("and", [ a; b ]) -> or_ t (not_ t a) (not_ t b)
  | Op ("or", [ a; b ]) -> and_ t (not_ t a) (not_ t b)
  (* Whole numbers and F64, which is never a NaN: there is an order. *)
  | Op ("<", [ a; b ]) -> raw t "≤" [ b; a ]
  | Op ("≤", [ a; b ]) -> raw t "<" [ b; a ]
  | Op ("f<", [ a; b ]) -> raw t "f≤" [ b; a ]
  | Op ("f≤", [ a; b ]) -> raw t "f<" [ b; a ]
  | _ -> raw t "not" [ term ]

and and_ t a b =
  match (a.node, b.node) with
  | Op ("true", _), _ -> b
  | _, Op ("true", _) -> a
  | Op ("false", _), _ | _, Op ("false", _) -> no t
  | _ -> raw t "and" [ a; b ]

and or_ t a b =
  match (a.node, b.node) with
  | Op ("false", _), _ -> b
  | _, Op ("false", _) -> a
  | Op ("true", _), _ | _, Op ("true", _) -> yes t
  | _ -> raw t "or" [ a; b ]

let choice t test a b =
  match test.node with
  | Op ("true", _) -> a
  | Op ("false", _) -> b
  | _ -> if a.id = b.id then a else raw t "if" [ test; a; b ]

let equal t ~whole a b =
  if a.id = b.id then yes t
  else
    match (a.node, b.node) with
    | Number a, Number b -> truth t (a = b)
    | Real a, Real b -> truth t (a = b)
    | _ -> raw t (if whole then "i=" else "=") (if a.id < b.id then [ a; b ] else [ b; a ])

let plus t a b = match (a.node, b.node) with Number a, Number b -> number t (a + b) | Number 0, _ -> b | _, Number 0 -> a | _ -> raw t "+" [ a; b ]
let minus t a b = match (a.node, b.node) with Number a, Number b -> number t (a - b) | _, Number 0 -> a | _ -> raw t "-" [ a; b ]

let characters text =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) text;
  !n

let same_length = [ "Array.map"; "Array.eachItem"; "Array.sort"; "Array.sortBy"; "Array.sortWith"; "Array.reverse"; "Array.enumerate"; "Array.swap"; "Array.scan"; "Array.update"; "Array.stencil"; "Array.gridStencil"; "Array.zipWith"; "Array.table" ]
let not_longer = [ "Array.filter"; "Array.filterMap"; "Array.distinct"; "Array.distinctBy"; "Array.takeWhile"; "Array.dropWhile"; "Array.slice" ]

(* Of an Array, a text, a Dict or a Set. *)
let rec length t x =
  match x.node with
  | Op ("array", items) ->
      let one sum item = plus t sum (match item.node with Op ("spread", [ xs ]) -> length t xs | _ -> number t 1) in
      (* All that are one item first, so that this is one number. *)
      let single, others = List.partition (fun item -> match item.node with Op ("spread", _) -> false | _ -> true) items in
      List.fold_left one (number t (List.length single)) others
  (* Not just the difference: the name also stands in terms for places where the pattern does not fit, and there nothing may follow from it. *)
  | Op ("rest", [ xs; behind ]) -> raw t "max" [ number t 0; minus t (length t xs) behind ]
  | Op ("if", [ test; a; b ]) -> choice t test (length t a) (length t b)
  | Op ("call Array.repeat", [ n; _ ]) -> raw t "max" [ number t 0; n ]
  | Op ("call Array.range", [ low; high ]) -> raw t "max" [ number t 0; minus t high low ]
  | Op ("call Array.through", [ { node = Number low; _ }; high ]) -> raw t "max" [ number t 0; minus t high (number t (low - 1)) ]
  | Op ("call Array.through", [ low; high ]) -> raw t "max" [ number t 0; plus t (minus t high low) (number t 1) ]
  | Op ("call Array.reshape", [ _; { node = Op ("array", { node = Op ("one", [ rows ]); _ } :: _); _ } ]) -> rows
  | Op ("payload 0 0", [ { node = Op ("call Array.toGrid", [ rows ]); _ } ]) -> length t rows
  | Op (("call Array.take" | "call Array.takeLast"), [ xs; n ]) -> raw t "min" [ n; length t xs ]
  | Op (("call Array.drop" | "call Array.dropLast"), [ xs; n ]) -> raw t "max" [ number t 0; minus t (length t xs) n ]
  | Op ("call Array.pairs", [ xs ]) -> raw t "max" [ number t 0; minus t (length t xs) (number t 1) ]
  | Op ("call Array.zip", [ a; b ]) -> if (length t a).id = (length t b).id then length t a else raw t "min" [ length t a; length t b ]
  | Op ("payload 0 0", [ { node = Op ("call Array.tryMap", [ xs; _ ]); _ } ]) | Op ("payload 1 0", [ { node = Op ("call Array.set", [ xs; _; _ ]); _ } ]) -> length t xs
  | Op (name, xs :: _) when String.starts_with ~prefix:"call " name && List.mem (String.sub name 5 (String.length name - 5)) same_length -> length t xs
  | Op (name, []) when String.starts_with ~prefix:"text " name -> number t (characters (String.sub name 5 (String.length name - 5)))
  | _ -> raw t "length" [ x ]

(* A part of a tuple or a record. *)
let part t whole i = match whole.node with Op ("tuple", parts) -> List.nth parts i | _ -> raw t (Printf.sprintf "part %d" i) [ whole ]

(* What a case holds. Ok is 0 and Err 1, None 0 and Some 1. *)
let rec payload t tag i x =
  match x.node with
  | Op (name, parts) when name = Printf.sprintf "case %d" tag -> List.nth parts i
  | Op (("call Result.mapErr" | "call Result.context"), x :: _) when tag = 0 -> payload t 0 i x
  | Op ("call Option.okOr", x :: _) when tag = 0 -> payload t 1 i x
  | Op ("call Result.toOption", x :: _) when tag = 1 -> payload t 0 i x
  | _ -> raw t (Printf.sprintf "payload %d %d" tag i) [ x ]

(* Is this key in the Dict? *)
let rec has_key t dict key =
  match dict.node with
  | Op ("call Dict.insert", [ dict; other; _ ]) -> or_ t (equal t ~whole:false key other) (has_key t dict key)
  | _ -> raw t "call Dict.contains" [ dict; key ]

(* Is it this case? `two`: there is only one other. *)
let rec tagged t ~two tag x =
  if two && tag = 1 then not_ t (tagged t ~two 0 x)
  else
    let filled xs = equal t ~whole:true (length t xs) (number t 0) in
    match x.node with
    | Op (name, _) when String.starts_with ~prefix:"case " name -> truth t (name = Printf.sprintf "case %d" tag)
    | Op (("call Result.mapErr" | "call Result.context"), x :: _) -> tagged t ~two:true 0 x
    | Op (("call Option.okOr"), x :: _) -> tagged t ~two:true 1 x
    | Op ("call Result.toOption", x :: _) -> tagged t ~two:true 1 x
    | Op (("call Array.first" | "call Array.last" | "call Array.min" | "call Array.max" | "call Array.minBy" | "call Array.maxBy"), xs :: _) -> filled xs
    | Op (("call Array.get" | "call Array.set"), xs :: i :: _) -> or_ t (raw t "<" [ i; number t 0 ]) (raw t "≤" [ length t xs; i ])
    | Op ("call Dict.get", [ dict; key ]) -> not_ t (has_key t dict key)
    | _ -> raw t (Printf.sprintf "is %d" tag) [ x ]

(* ---- from the checked program to terms ---- *)

let has_two ty = match look ty with Con (("Option" | "Result"), _) -> true | _ -> false
let is_whole ty = match look ty with Con (("I64" | "Rune"), _) -> true | _ -> false
let is_float ty = look ty = f64

(* The names of a pattern, with their values if it fits. *)
let rec bind t env pattern value =
  match pattern.p with
  | PName name -> Names.add name value env
  | PProduct parts -> List.fold_left (fun (env, i) p -> (bind t env p (part t value i), i + 1)) (env, 0) parts |> fst
  | PCase (tag, parts) -> List.fold_left (fun (env, i) p -> (bind t env p (payload t tag i value), i + 1)) (env, 0) parts |> fst
  | PArray (first, rest, last) ->
      let at i = raw t "at" [ value; i ] in
      let env, _ = List.fold_left (fun (env, i) p -> (bind t env p (at (number t i)), i + 1)) (env, 0) first in
      let env = match rest with Some p -> bind t env p (raw t "rest" [ value; number t (List.length first + List.length last) ]) | None -> env in
      let env, _ = List.fold_left (fun (env, i) p -> (bind t env p (at (minus t (length t value) (number t i))), i - 1)) (env, List.length last) last in
      env
  | POr _ -> List.fold_left (fun env (name, _) -> Names.add name (fresh_term t) env) env (bound pattern)
  | PAny | PInt _ | PText _ | PRange _ -> env

(* Whether a pattern fits. *)
let rec fits t pattern value =
  let all parts = List.fold_left (and_ t) (yes t) parts in
  match pattern.p with
  | PAny | PName _ -> yes t
  | PInt n -> equal t ~whole:true value (number_of_64 t n)
  | PRange (low, high) ->
      let from = if low = Int64.min_int then yes t else raw t "≤" [ number_of_64 t low; value ] in
      and_ t from (if high = Int64.max_int then yes t else raw t "≤" [ value; number_of_64 t high ])
  | PText text -> equal t ~whole:false value (raw t ("text " ^ text) [])
  | PCase (tag, []) when look pattern.pty = bool -> if tag = 1 then value else not_ t value
  | PCase (tag, parts) -> and_ t (tagged t ~two:(has_two pattern.pty) tag value) (all (List.mapi (fun i p -> fits t p (payload t tag i value)) parts))
  | PProduct parts -> all (List.mapi (fun i p -> fits t p (part t value i)) parts)
  | PArray (first, rest, last) ->
      let n = number t (List.length first + List.length last) and size = length t value in
      let at i = raw t "at" [ value; i ] in
      let items = List.mapi (fun i p -> fits t p (at (number t i))) first @ List.mapi (fun i p -> fits t p (at (minus t size (number t (List.length last - i))))) last in
      and_ t (if rest = None then equal t ~whole:true size n else raw t "≤" [ n; size ]) (all items)
  | POr parts -> List.fold_left (fun found p -> or_ t found (fits t p value)) (no t) parts

(* `depth`: how many lambdas are around it, so that two that say the same get the same names. *)
let rec term ?(depth = 0) t env (e : expr) =
  let go = term ~depth t env in
  t.steps <- t.steps - 1;
  if t.steps < 0 then fresh_term t
  else
    match e.e with
    | Int n -> if is_whole e.ty then number_of_64 t n else if is_float e.ty then real t (Int64.to_float n) else raw t (Printf.sprintf "any %Ld" n) []
    | Float x -> real t x
    | Text text -> raw t ("text " ^ text) []
    | Rune r -> number t r
    | Bool b -> truth t b
    | Unit -> raw t "tuple" []
    | Local name -> (
        let found = match Names.find_opt name env with Some found -> found | None -> own t name in
        match found.node with
        (* A function from outside may give another answer each time. *)
        | Own _ when t.has_function e.ty -> fresh_term t
        | _ -> found)
    | Constant name -> (
        match Hashtbl.find_opt t.constants name with
        | Some ({ e = Int _ | Float _ | Text _ | Bool _ | Negative { e = Int _ | Float _; _ } | Array _; _ } as found) ->
            t.looked found.pos.file;
            term t Names.empty found
        | _ -> raw t ("constant " ^ name) [])
    | Global (id, _) -> if (t.find id).uses = [] then raw t ("function " ^ id) [] else fresh_term t
    | Case (tag, parts) -> raw t (Printf.sprintf "case %d" tag) (List.map go parts)
    | Product parts -> raw t "tuple" (List.map go parts)
    | Part (whole, i) ->
        let found = part t (go whole) i in
        if t.has_function e.ty then fresh_term t else found
    | Array items -> raw t "array" (List.map (function One x -> raw t "one" [ go x ] | Spread xs -> raw t "spread" [ go xs ]) items)
    | Index (xs, i) -> (
        let xs = go xs and i = go i in
        let is_one item = match item.node with Op ("one", _) -> true | _ -> false in
        match (xs.node, i.node) with
        (* [rows, 3][1] *)
        | Op ("array", items), Number n when 0 <= n && n < List.length items && List.for_all is_one items -> (match (List.nth items n).node with Op (_, [ item ]) -> item | _ -> assert false)
        | _ -> raw t "at" [ xs; i ])
    | Let (pattern, value, body) -> term ~depth t (bind t env pattern (go value)) body
    (* A guard that is not in the last place: whoever has the value is behind it. *)
    | If (test, a, { e = Return _; _ }) -> term ~depth t (names_if_true ~depth t env test) a
    | If (test, a, b) -> (
        let test' = go test in
        let a = term ~depth t (names_if_true ~depth t env test) a and b = go b in
        if look e.ty <> bool then choice t test' a b
        else
          match (a.node, b.node) with
          | _, Op ("false", _) -> and_ t test' a
          | Op ("true", _), _ -> or_ t test' b
          | Op ("false", _), _ -> and_ t (not_ t test') b
          | _ -> and_ t (or_ t (not_ t test') a) (or_ t test' b))
    | Is (value, pattern) -> fits t pattern (go value)
    | Compare (op, a, b) -> compared t op a.ty (go a) (go b)
    | Arithmetic (op, a, b) ->
        let whole = is_whole e.ty in
        let a = go a and b = go b in
        let times a b = raw t "*" (if a.id < b.id then [ a; b ] else [ b; a ]) in
        if not whole then raw t (match op with Add -> "any +" | Sub -> "any -" | Mul -> "any ×" | Div -> "any ÷" | FloorDiv -> "any //") [ a; b ]
        else ( match op with Add -> plus t a b | Sub -> minus t a b | Mul -> times a b | FloorDiv -> raw t "//" [ a; b ] | Div -> raw t "÷" [ a; b ])
    | Negative a -> ( 
        let a' = go a in
        match a'.node with
        | Real x -> real t (-.x)
        | _ when is_whole a.ty -> minus t (number t 0) a'
        | _ -> raw t "any 0-" [ a' ])
    | ToFloat a -> ( match go a with { node = Number n; _ } -> real t (float_of_int n) | a -> raw t "float" [ a ])
    | Join parts -> raw t "join" (List.map go parts)
    | Show value -> raw t "show" [ go value ]
    | Try value -> payload t 0 0 (go value)
    | Lambda (params, body) ->
        let count = List.length params in
        let env, _ = List.fold_left (fun (env, i) (p, _) -> (bind t env p (own t (Printf.sprintf "%d of %d" i depth)), i + 1)) (env, 0) params in
        raw t (Printf.sprintf "↦ %d" count) [ term ~depth:(depth + 1) t env body ]
    | Call ({ e = Global (id, _); _ }, arguments) ->
        let f = t.find id in
        let values = List.map go arguments in
        if f.uses <> [] then fresh_term t else called t id ~whole:(is_whole e.ty) values
    (* A ? whose error becomes one of several kinds: see Fit.result_into_kinds. *)
    | Match (value, [ { pattern = { p = PCase (0, [ { p = PName own; _ } ]); _ }; guard = None; body = { e = Local same; _ }; _ }; { guard = None; body = { e = Try { e = Case (1, _); _ } | Return _; _ }; _ } ]) when own = same ->
        payload t 0 0 (go value)
    | Call _ | Itself _ | Match _ | Return _ -> fresh_term t

(* The names that patterns behind `is` bind where the whole is true. *)
and names_if_true ?(depth = 0) t env (e : expr) =
  match e.e with
  | Is (value, pattern) -> bind t env pattern (term ~depth t env value)
  | If (a, b, { e = Bool false; _ }) -> names_if_true ~depth t (names_if_true ~depth t env a) b
  | _ -> env

and compared t op ty a b =
  let whole = is_whole ty in
  let less = if whole then "<" else if is_float ty then "f<" else "any <" and at_most = if whole then "≤" else if is_float ty then "f≤" else "any ≤" in
  match (op : Syntax.compare) with
  | Eq -> (
      match (look ty, a.node, b.node) with
      (* size(a) = size(b) *)
      | Tuple types, Op ("tuple", xs), Op ("tuple", ys) when List.for_all is_whole types -> List.fold_left2 (fun all x y -> and_ t all (equal t ~whole:true x y)) (yes t) xs ys
      | _ -> equal t ~whole a b)
  | Ne -> not_ t (equal t ~whole a b)
  | Lt -> raw t less [ a; b ]
  | Gt -> raw t less [ b; a ]
  | Le -> raw t at_most [ a; b ]
  | Ge -> raw t at_most [ b; a ]

(* A call of a function without effects, which gives the same for the same. *)
and called t id ~whole values =
  let is_empty xs = equal t ~whole:true (length t xs) (number t 0) in
  match (id, values) with
  | ("Array.length" | "String.length" | "Dict.length" | "Set.length"), [ x ] -> length t x
  | ("Array.isEmpty" | "String.isEmpty" | "Dict.isEmpty" | "Set.isEmpty"), [ x ] -> is_empty x
  | "Dict.contains", [ dict; key ] -> has_key t dict key
  | "Option.isSome", [ x ] -> tagged t ~two:true 1 x
  | "Option.isNone", [ x ] | "Result.isOk", [ x ] -> tagged t ~two:true 0 x
  | "Option.must", [ x ] -> payload t 1 0 x
  | "Result.must", [ x ] -> payload t 0 0 x
  | "Array.size", [ grid ] -> raw t "tuple" [ length t grid; raw t "columns" [ grid ] ]
  | (".min" | ".max"), [ a; b ] when whole -> raw t (String.sub id 1 3) [ a; b ]
  | "F64.isWhole", [ { node = Real x; _ } ] -> truth t (Float.is_integer x)
  | _ -> raw t ("call " ^ id) values

(* ---- what is known at a place ---- *)

type facts = {
  sums : sum list Ids.t; (* for each term in it: at most 0 *)
  apart : sum list; (* not 0 *)
  known : bool Ids.t; (* of terms that are true or false *)
  floats : (term * term * bool) list; (* a ≤ b; true: a < b *)
  either : (term * term * bool) list; (* at least one is true. Has the program worked them out, or does it only follow from arithmetic? *)
  learned : unit Ids.t; (* terms of which everything has been said that is always true *)
  ran : unit Ids.t; (* and what is true because the program has worked them out *)
  never : bool; (* this place is not reached *)
}

let nothing = { sums = Ids.empty; apart = []; known = Ids.empty; floats = []; either = []; learned = Ids.empty; ran = Ids.empty; never = false }

let scaled k sum = { rest = k * sum.rest; parts = Ids.map (fun n -> k * n) sum.parts }
let added a b = { rest = a.rest + b.rest; parts = Ids.union (fun _ a b -> if a + b = 0 then None else Some (a + b)) a.parts b.parts }
let less_by a b = added a (scaled (-1) b)
let more n sum = { sum with rest = sum.rest + n }
let is_small sum = abs sum.rest < most * 16 && Ids.for_all (fun _ n -> abs n < 1 lsl 20) sum.parts

let rec sum_of t term =
  let alone = { rest = 0; parts = Ids.singleton term.id 1 } in
  t.steps <- t.steps - 1;
  if t.steps < 0 then alone
  else
    let small sum = if is_small sum then sum else alone in
    match term.node with
    | Number n -> { rest = n; parts = Ids.empty }
    | Op ("+", [ a; b ]) -> small (added (sum_of t a) (sum_of t b))
    | Op ("-", [ a; b ]) -> small (less_by (sum_of t a) (sum_of t b))
    | Op ("*", [ a; b ]) ->
        let a = sum_of t a and b = sum_of t b in
        let times n sum = if n = 0 then { rest = 0; parts = Ids.empty } else if abs n < 1 lsl 20 then small (scaled n sum) else alone in
        if Ids.is_empty a.parts then times a.rest b else if Ids.is_empty b.parts then times b.rest a else alone
    | _ -> alone

(* Is the sum at most 0? Takes a term out of it by adding a multiple of something known, again and again. The sum is a whole number: if it were
   more than 0, m times the sum would be at least m. So it is enough that m times the sum is at most m - 1. *)
let follows t facts sum =
  let rec go left sum =
    t.steps <- t.steps - 1;
    if Ids.is_empty sum.parts then sum.rest <= 0
    else if left = 0 || t.steps < 0 || not (is_small sum) then false
    else
      (* Each one that is looked at counts, so that a long function does not cost more for each call. *)
      let is_useful id n fact = t.steps <- t.steps - 1; Ids.find id fact.parts > 0 = (n > 0) in
      let useful id n = if t.steps < 0 then [] else List.filter (is_useful id n) (Option.value ~default:[] (Ids.find_opt id facts.sums)) in
      (* The term with the fewest ways out. One has to go, whichever it is, so the others need not be tried. *)
      let choose id n best =
        let ways = useful id n in
        match best with Some (_, _, others) when List.compare_lengths others ways <= 0 -> best | _ -> Some (id, n, ways)
      in
      match Ids.fold choose sum.parts None with
      | None -> false
      | Some (id, n, ways) ->
          let take fact =
            let m = Ids.find id fact.parts in
            go (left - 1) (more (1 - abs m) (less_by (scaled (abs m) sum) (scaled (abs n) fact)))
          in
          List.exists take ways
  in
  go 6 sum

(* Is there a way from a to b over things known? *)
let float_follows facts ~strict a b =
  let rec go seen strict from =
    let is_there = if from.id = b.id then not strict else match (from.node, b.node) with Real x, Real y -> x < y || ((not strict) && x <= y) | _ -> false in
    is_there
    || List.exists
         (fun (low, high, less) ->
           let next, less = match (from.node, low.node) with Real x, Real y when x <= y -> (true, less || x < y) | _ -> (from.id = low.id, less) in
           next && (not (List.mem (high.id, strict && not less) seen)) && go ((high.id, strict && not less) :: seen) (strict && not less) high)
         facts.floats
  in
  go [] strict a

let add_sum facts sum =
  if Ids.is_empty sum.parts then if sum.rest > 0 then { facts with never = true } else facts
  else { facts with sums = Ids.fold (fun id _ sums -> Ids.update id (fun old -> Some (sum :: Option.value ~default:[] old)) sums) sum.parts facts.sums }

(* All terms in it, the inner ones first, each with: is it new, and has the program worked it out for certain? If n > 0 ∧ half(n) > 3 is false, nobody
   knows whether half was called, so what it ensures says nothing. `ran`: the whole was worked out. *)
let inside facts ~ran term =
  let rec go ran (facts, found) term =
    if Ids.mem term.id (if ran then facts.ran else facts.learned) then (facts, found)
    else
      let is_new = not (Ids.mem term.id facts.learned) in
      let facts = { facts with learned = Ids.add term.id () facts.learned; ran = (if ran then Ids.add term.id () facts.ran else facts.ran) } in
      match term.node with
      | Op (name, _) when String.starts_with ~prefix:"↦" name -> (facts, found)
      | Op (("and" | "or" | "if"), first :: others) ->
          let state = List.fold_left (go false) (go ran (facts, found) first) others in
          (fst state, (term, is_new, ran) :: snd state)
      | Op (_, parts) ->
          let facts, found = List.fold_left (go ran) (facts, found) parts in
          (facts, (term, is_new, ran) :: found)
      | _ -> (facts, found)
  in
  let facts, found = go ran (facts, []) term in
  (facts, List.rev found)

let rec assume ?(depth = 0) ?(ran = true) t facts term =
  t.steps <- t.steps - 1;
  if t.steps < 0 then facts
  else
    let facts = learn ~depth ~ran t facts term in
    let assume = assume ~depth ~ran t in
    let known facts truth term = { facts with known = Ids.add term.id truth facts.known; never = facts.never || Ids.find_opt term.id facts.known = Some (not truth) } in
    let sum = sum_of t in
    match term.node with
    | Op ("true", _) -> facts
    | Op ("false", _) -> { facts with never = true }
    | Op ("and", [ a; b ]) -> assume (assume facts a) b
    | Op ("or", [ a; b ]) -> { facts with either = (a, b, ran) :: facts.either }
    | Op ("≤", [ a; b ]) -> add_sum facts (less_by (sum a) (sum b))
    | Op ("<", [ a; b ]) -> add_sum facts (more 1 (less_by (sum a) (sum b)))
    | Op ("i=", [ a; b ]) -> known (add_sum (add_sum facts (less_by (sum a) (sum b))) (less_by (sum b) (sum a))) true term
    | Op ("not", [ ({ node = Op ("i=", [ a; b ]); _ } as same) ]) -> known { facts with apart = less_by (sum a) (sum b) :: facts.apart } false same
    | Op ("f≤", [ a; b ]) -> { facts with floats = (a, b, false) :: facts.floats }
    | Op ("f<", [ a; b ]) -> { facts with floats = (a, b, true) :: facts.floats }
    | Op ("=", [ a; b ]) ->
        let facts = known facts true term in
        let la = length t a and lb = length t b in
        let floats = (a, b, false) :: (b, a, false) :: facts.floats in
        (* Two arrays or texts; for anything else its length is a word without a meaning. *)
        let has_length x = match x.node with Op ("length", _) -> false | _ -> true in
        if has_length la || has_length lb then assume { facts with floats } (equal t ~whole:true la lb) else { facts with floats }
    | Op ("not", [ term ]) -> known facts false term
    | _ -> known facts true term

(* What is true of the terms in it, whatever else is known. *)
and learn ?(ran = true) ~depth t facts term =
  let facts, found = inside facts ~ran term in
  let one facts (term, is_new, ran) =
    let facts = if is_new then List.fold_left (assume ~depth:(depth + 1) ~ran t) facts (always t term) else facts in
    if ran then List.fold_left (assume ~depth:(depth + 1) t) facts (if_it_ran t term) else facts
  in
  if depth > 3 then facts else List.fold_left one facts found

(* What a number in this range is like. *)
and between t range x =
  match range.node with
  | Op ("call Array.range", [ low; high ]) -> [ raw t "≤" [ low; x ]; raw t "<" [ x; high ] ]
  | Op ("call Array.through", [ low; high ]) -> [ raw t "≤" [ low; x ]; raw t "≤" [ x; high ] ]
  | _ -> []

and always t term =
  let zero = number t 0 in
  let le a b = raw t "≤" [ a; b ] and lt a b = raw t "<" [ a; b ] in
  let unless tests fact = List.fold_left (fun fact test -> or_ t test fact) fact tests in
  match term.node with
  | Op ("length", [ x ]) -> (
      le zero term
      ::
      (match x.node with
      | Op ("call String.split", _) -> [ lt zero term ]
      | Op (name, xs :: _) when String.starts_with ~prefix:"call " name && List.mem (String.sub name 5 (String.length name - 5)) not_longer -> [ le term (length t xs) ]
      | _ -> []))
  | Op ("//", [ a; { node = Number n; _ } ]) when n > 0 && n < 1 lsl 20 ->
      let floor = raw t "*" [ number t n; term ] in
      [ le floor a; le a (plus t floor (number t (n - 1))) ]
  | Op ("//", [ a; b ]) -> [ unless [ lt a zero; lt b (number t 1) ] (le zero term); unless [ lt a zero; lt b (number t 1) ] (le term a) ]
  | Op ("call I64.quotient", [ a; b ]) -> [ unless [ lt a zero; lt b (number t 1) ] (le zero term); unless [ lt a zero; lt b (number t 1) ] (le term a) ]
  | Op ("call I64.modulo", [ _; { node = Number n; _ } ]) when n > 0 -> [ le zero term; lt term (number t n) ]
  | Op ("call I64.modulo", [ _; b ]) -> [ unless [ lt b (number t 1) ] (le zero term); unless [ lt b (number t 1) ] (lt term b) ]
  | Op ("call I64.remainder", [ a; b ]) -> [ unless [ lt a zero ] (le zero term); unless [ lt b (number t 1) ] (lt term b) ]
  | Op ("*", [ a; b ]) when a.id = b.id -> [ le zero term ]
  | Op ("*", [ a; b ]) ->
      let one = number t 1 in
      [ unless [ lt a zero; lt b zero ] (le zero term); unless [ lt a zero; lt b one ] (le a term); unless [ lt a one; lt b zero ] (le b term) ]
  | Op ("call I64.abs", [ a ]) -> [ le zero term; le a term; le (minus t zero a) term ]
  | Op ("min", [ a; b ]) -> [ le term a; le term b; unless [ lt b a ] (le a term); unless [ lt a b ] (le b term) ]
  | Op ("max", [ a; b ]) -> [ le a term; le b term; unless [ lt a b ] (le term a); unless [ lt b a ] (le term b) ]
  | Op ("float", [ a ]) -> [ unless [ lt a zero ] (raw t "f≤" [ real t 0.0; term ]); unless [ lt a (number t 1) ] (raw t "f<" [ real t 0.0; term ]) ]
  | Op ("call F64.abs", [ a ]) -> [ raw t "f≤" [ real t 0.0; term ]; raw t "f≤" [ a; term ] ]
  | Op ("call Array.count", [ xs; _ ]) -> [ le zero term; le term (length t xs) ]
  | Op ("call Array.contains", [ ({ node = Op (("call Array.range" | "call Array.through"), _); _ } as range); x ]) -> List.map (or_ t (not_ t term)) (between t range x)
  | Op ("call Array.contains", [ { node = Op ("array", items); _ }; x ]) when List.length items <= 20 && List.for_all (fun item -> match item.node with Op ("one", [ { node = Number _; _ } ]) -> true | _ -> false) items ->
      let one item = match item.node with Op (_, [ item ]) -> equal t ~whole:true x item | _ -> no t in
      let any = List.fold_left (fun all item -> or_ t all (one item)) (no t) items in
      [ or_ t (not_ t term) any ]
  | _ -> []

and if_it_ran t term =
  match term.node with
  (* Only a Some has this. *)
  | Op ("payload 1 0", [ { node = Op (("call Array.indexOf" | "call Array.findIndex"), xs :: _); _ } ]) -> [ raw t "≤" [ number t 0; term ]; raw t "<" [ term; length t xs ] ]
  | Op (name, values) when String.starts_with ~prefix:"call " name -> ensured t term (t.find (String.sub name 5 (String.length name - 5))) values
  | _ -> []

and is_about t promise result =
  let fitting = List.fold_left (fun all pattern -> and_ t all (fits t pattern result)) (yes t) promise.fits in
  List.fold_left (fun all pattern -> and_ t all (not_ t (fits t pattern result))) fitting promise.unless

(* What the function ensures of this result. It is checked in each call, so behind the call it is true. *)
and ensured t result f values =
  if f.ensures = [] || List.compare_lengths f.params values <> 0 then []
  else (
    t.looked f.at.file;
    let env = List.fold_left2 (fun env (pattern, _) value -> bind t env pattern value) Names.empty f.params values in
    let one (promise : promise) =
      let env = List.fold_left (fun env pattern -> bind t env pattern result) env promise.fits in
      or_ t (not_ t (is_about t promise result)) (term t env promise.holds.test)
    in
    List.map one f.ensures)

(* What an item of this array is like. *)
let rec about_item t xs item =
  let one = number t 1 in
  let filled x = raw t "≤" [ one; length t x ] in
  match xs.node with
  | Op (("call Array.filter" | "call Array.reverse" | "call Array.sort" | "call Array.sortBy" | "call Array.sortWith" | "call Array.take" | "call Array.drop" | "call Array.takeLast"
        | "call Array.dropLast" | "call Array.distinct" | "call Array.takeWhile" | "call Array.dropWhile" | "call Array.slice" | "rest"), source :: _) ->
      about_item t source item
  | Op (("call Array.range" | "call Array.through"), _) -> between t xs item
  | Op ("call Array.enumerate", [ source ]) ->
      let index = part t item 0 in
      raw t "≤" [ number t 0; index ] :: raw t "<" [ index; length t source ] :: about_item t source (part t item 1)
  | Op ("call Dict.entries", [ { node = Op ("call Array.groupBy", _); _ } ]) | Op ("call Array.chunkBy", _) -> [ filled (part t item 1) ]
  | Op ("call Dict.values", [ { node = Op ("call Array.groupBy", _); _ } ]) -> [ filled item ]
  | Op ("call Dict.entries", [ { node = Op ("call Array.frequencies", _); _ } ]) -> [ raw t "≤" [ one; part t item 1 ] ]
  | Op ("call Dict.values", [ { node = Op ("call Array.frequencies", _); _ } ]) -> [ raw t "≤" [ one; item ] ]
  | Op ("call Array.splitWhen", _) -> [ filled item ]
  | Op ("call Array.chunks", [ _; width ]) -> [ filled item; raw t "≤" [ length t item; width ] ]
  | Op ("call Array.windows", [ _; width ]) -> [ equal t ~whole:true (length t item) width ]
  | Op ("array", items) when items <> [] && List.length items <= 20 && List.for_all (fun x -> match x.node with Op ("one", [ { node = Number _; _ } ]) -> true | _ -> false) items ->
      let value x = match x.node with Op (_, [ { node = Number n; _ } ]) -> n | _ -> 0 in
      let all = List.map value items in
      [ raw t "≤" [ number t (List.fold_left min max_int all); item ]; raw t "≤" [ item; number t (List.fold_left max min_int all) ] ]
  | _ -> []

(* ---- does it follow? ---- *)

let rec holds ?(splits = 4) ?(ran = true) t facts goal =
  facts.never
  || Ids.find_opt goal.id facts.known = Some true
  ||
  let sum = sum_of t in
  match goal.node with
  | Op ("true", _) -> true
  (* The second one is only worked out behind the first. *)
  | Op ("and", [ a; b ]) -> holds ~splits ~ran t facts a && holds ~splits ~ran t (behind ~splits t (assume ~ran t facts a) b) b
  | Op ("or", [ a; b ]) -> holds ~splits ~ran t facts a || holds ~splits ~ran t (behind ~splits t (assume ~ran t facts (not_ t a)) b) b
  | Op ("≤", [ a; b ]) -> at_most ~splits t facts (less_by (sum a) (sum b))
  | Op ("<", [ a; b ]) -> at_most ~splits t facts (more 1 (less_by (sum a) (sum b)))
  | Op ("i=", [ a; b ]) -> at_most ~splits t facts (less_by (sum a) (sum b)) && at_most ~splits t facts (less_by (sum b) (sum a))
  | Op ("f≤", [ a; b ]) -> float_follows facts ~strict:false a b
  | Op ("f<", [ a; b ]) -> float_follows facts ~strict:true a b || (float_follows facts ~strict:false a b && Ids.find_opt (equal t ~whole:false a b).id facts.known = Some false)
  | Op ("not", [ x ]) -> (
      Ids.find_opt x.id facts.known = Some false
      || match x.node with
         | Op ("i=", [ a; b ]) -> at_most ~splits t facts (more 1 (less_by (sum a) (sum b))) || at_most ~splits t facts (more 1 (less_by (sum b) (sum a)))
         | Op ("=", [ a; b ]) -> float_follows facts ~strict:true a b || float_follows facts ~strict:true b a
         | _ -> false)
  | _ -> false

(* `settle` asks too often for this. *)
and behind ~splits t facts b = if splits = 0 then facts else learn ~depth:0 t facts b

(* min(a, b) is one of the two, and so is the value of an `if`: then it has to be true for both. *)
and at_most ~splits t facts sum =
  follows t facts sum
  || splits > 0
     &&
     let two id n =
       match (Hashtbl.find t.numbered id).node with
       | Op ("if", [ test; a; b ]) -> Some (id, n, test, a, b)
       | Op ("min", [ a; b ]) when n < 0 -> Some (id, n, raw t "≤" [ a; b ], a, b)
       | Op ("max", [ a; b ]) when n > 0 -> Some (id, n, raw t "≤" [ b; a ], a, b)
       | _ -> None
     in
     match Seq.find_map (fun (id, n) -> two id n) (Ids.to_seq sum.parts) with
     | None -> false
     | Some (id, n, test, a, b) ->
         let instead x = added { sum with parts = Ids.remove id sum.parts } (scaled n (sum_of t x)) in
         let one test x =
           let facts = assume t facts test in
           facts.never || at_most ~splits:(splits - 1) t (learn ~depth:0 t facts x) (instead x)
         in
         one test a && one (not_ t test) b

(* Says what follows from several things together: a ≠ b and a ≤ b make a < b; and of two one remains if the other one is false. *)
let settle t facts =
  let rec go left facts =
    if left = 0 || facts.never || t.steps < 0 then facts
    else
      let changed = ref false in
      let different facts sum =
        let less sum = changed := true; add_sum facts (more 1 sum) in
        let turned = scaled (-1) sum in
        if follows t facts sum then less sum else if follows t facts turned then less turned else { facts with apart = sum :: facts.apart }
      in
      let facts = List.fold_left different { facts with apart = [] } facts.apart in
      let one facts (a, b, ran) =
        let is_false x = holds ~splits:0 ~ran t facts (not_ t x) in
        let take x = changed := true; assume ~ran t facts x in
        if holds ~splits:0 ~ran t facts a || holds ~splits:0 ~ran t facts b then facts
        else if is_false a then take b
        else if is_false b then take a
        else { facts with either = (a, b, ran) :: facts.either }
      in
      let facts = List.fold_left one { facts with either = [] } (List.rev facts.either) in
      if !changed then go (left - 1) facts else facts
  in
  go 4 facts

(* First without what follows from several things together: 20 lines with a max about something else used up all steps, and then not even what stands
   in the function's own `requires` was proven. It is also cheaper. *)
let proven t facts goal =
  let steps = t.steps in
  (holds ~splits:0 t (learn ~depth:0 t facts goal) goal && t.steps >= 0)
  ||
  (t.steps <- steps;
   let facts = settle t (learn ~depth:0 t facts goal) in
   holds t facts goal && t.steps >= 0)

(* ---- through a function ---- *)

type call = { at : Syntax.pos; callee : string; words : string (* average requires ¬isEmpty(scores) *); is_proven : bool }

(* What must(x) requires is what it is for: it says that somebody knows better. *)
let is_asked id = not (List.mem id [ "Option.must"; "Result.must" ])

(* Does this condition of a function of the library ask only that there is such a place: 0 ≤ i < length(xs), of two parameters? That is what xs[i] asks,
   and it gives no hint either: update(xs, i, f). Whoever writes such a line in a program wants to be told.
   And all(grid, row ↦ …), as gridStencil, transpose, size and @ ask it: nearly no caller can prove that, since a grid comes out of a fold or is a
   parameter. Lengths in types will (bn-221). *)
let is_place (f : func) (c : condition) =
  let is_param e = match e.e with Local name -> List.exists (fun (pattern, _) -> pattern.p = PName name) f.params | _ -> false in
  f.at.file = "library"
  &&
  match c.test.e with
  | Let ({ p = PName own; _ }, i, { e = If ({ e = Compare (Syntax.Le, { e = Int 0L; _ }, _); _ }, { e = Compare (Syntax.Lt, { e = Local j; _ }, length); _ }, _); _ }) ->
      is_param i && own = j && (match length.e with Call ({ e = Global ("Array.length", _); _ }, [ xs ]) -> is_param xs | _ -> false)
  | Call ({ e = Global ("Array.all", _); _ }, _) -> true
  | _ -> false

(* Which argument of a function of the library is called with an item of its first one, and as which of its own arguments. *)
let gets_item id =
  match id with
  | "Array.map" | "Array.filter" | "Array.filterMap" | "Array.flatMap" | "Array.tryMap" | "Array.each" | "Array.tryEach" | "Array.any" | "Array.all" | "Array.count" | "Array.find" | "Array.findIndex"
  | "Array.sortBy" | "Array.groupBy" | "Array.partition" | "Array.minBy" | "Array.maxBy" | "Array.distinctBy" | "Array.takeWhile" | "Array.dropWhile" | "Array.chunkBy"
  | "Array.partitionPoint" | "Array.stencil" | "Array.zipWith" | "Array.table" ->
      Some 0
  | "Array.fold" | "Array.tryFold" | "Array.foldWhile" | "Array.scan" | "Array.mapFold" | "Array.eachItem" | "I64.sumItems" | "F64.sumItems" -> Some 1
  | _ -> None

(* Is there a function in such a value? It may have effects that nobody sees here. *)
let holds_function table =
  let known = Hashtbl.create 16 in
  fun ty ->
    let seen = Hashtbl.create 8 in
    let rec go ty =
      match look ty with
      | Fun _ -> true
      | Tuple parts -> List.exists go parts
      | Con (name, parts) -> List.exists go parts || ((not (Hashtbl.mem seen name)) && (Hashtbl.replace seen name (); inside name))
      | Var _ | Unknown _ -> false
    and inside name =
      match Hashtbl.find_opt table name with
      | Some { shape = Record fields; _ } -> List.exists (fun (_, ty) -> go ty) fields
      | Some { shape = Cases cases; _ } -> List.exists (fun (_, parts) -> List.exists go parts) cases
      | _ -> false
    in
    match look ty with
    | Con (name, []) -> (
        match Hashtbl.find_opt known name with
        | Some found -> found
        | None ->
            let found = go ty in
            Hashtbl.replace known name found;
            found)
    | ty -> go ty

(* All conditions at the calls of these functions. *)
let calls ~find ~looked ~table constants (functions : func list) =
  let has_function = holds_function table in
  let found = ref [] in
  let through (f : func) =
    let t = { find; constants; looked; has_function; terms = Hashtbl.create 256; numbered = Hashtbl.create 256; steps = 0 } in
    let term env e = t.steps <- max t.steps 20_000; term t env e in
    let assume facts x = t.steps <- max t.steps 20_000; assume t facts x in
    (* Gives what is known behind it: also that the condition was true, since otherwise the program has stopped. *)
    let required facts at callee values =
      let g = find callee in
      if g.requires = [] || List.compare_lengths g.params values <> 0 then facts
      else (
        looked g.at.file;
        let env = List.fold_left2 (fun env (pattern, _) value -> bind t env pattern value) Names.empty g.params values in
        let one facts (condition : condition) =
          let goal = term env condition.test in
          t.steps <- 20_000;
          let is_proven = is_asked callee && proven t facts goal in
          (* A place that is surely none is a mistake, and no question: update(xs, length(xs), f). *)
          let is_wrong () = t.steps <- 20_000; proven t facts (not_ t goal) in
          if is_asked callee && ((not (is_place g condition)) || ((not is_proven) && is_wrong ())) then found := { at; callee; words = condition.words; is_proven } :: !found;
          t.steps <- 20_000;
          assume facts goal
        in
        List.fold_left one facts g.requires)
    in
    let rec go env facts (e : expr) =
      match e.e with
      | If (test, yes, no) ->
          let facts = go env facts test in
          let known = term env test in
          let after_yes = go (names_if_true t env test) (assume facts known) yes in
          let after_no = go env (assume facts (not_ t known)) no in
          (* If one of them never comes back, the other one was taken. *)
          if after_no.never then after_yes else if after_yes.never then after_no else facts
      | Let (pattern, value, body) ->
          let facts = go env facts value in
          go (bind t env pattern (term env value)) facts body
      | Match (value, arms) ->
          let facts = go env facts value in
          let value = term env value in
          let arm (before, after) (arm : arm) =
            let inner = bind t env arm.pattern value in
            let fitting = fits t arm.pattern value in
            let here = assume before fitting in
            let here, inner, whole =
              match arm.guard with
              | None -> (here, inner, fitting)
              | Some guard ->
                  let here = go inner here guard in
                  let known = term inner guard in
                  (assume here known, names_if_true t inner guard, and_ t fitting known)
            in
            let behind = go inner here arm.body in
            (assume before (not_ t whole), if behind.never then after else behind :: after)
          in
          let _, after = List.fold_left arm (facts, []) arms in
          (match after with [ only ] -> only | [] -> { facts with never = true } | _ -> facts)
      | Try value ->
          let facts = go env facts value in
          assume facts (tagged t ~two:true 0 (term env value))
      | Return value -> { (go env facts value) with never = true }
      | Call ({ e = Global (id, _); _ }, arguments) ->
          let position = gets_item id in
          let first = match arguments with first :: _ -> Some (term env first) | [] -> None in
          let argument facts (x : expr) =
            match (x.e, position, first) with
            | Lambda (params, body), Some i, Some xs when i < List.length params -> ignore (lambda env facts params body (Some (i, xs))); facts
            | Global (g, _), Some i, Some xs -> handed_on facts x.pos g (Some (i, xs)); facts
            | _ -> go env facts x
          in
          let facts = List.fold_left argument facts arguments in
          if id = ".stop" || id = ".impossible" then { facts with never = true }
          else if (find id).requires = [] then facts
          else required facts e.pos id (List.map (term env) arguments)
      | Global (id, _) -> handed_on facts e.pos id None; facts
      | Lambda (params, body) -> ignore (lambda env facts params body None); facts
      | Itself (_, inner) -> ignore (go env facts inner); facts
      | _ -> List.fold_left (go env) facts (children e)
    and lambda env facts params body item =
      let one (env, facts, i) (pattern, _) =
        let value = fresh_term t in
        let facts = match item with Some (at, xs) when at = i -> List.fold_left assume facts (about_item t xs value) | _ -> facts in
        (bind t env pattern value, facts, i + 1)
      in
      let env, facts, _ = List.fold_left one (env, facts, 0) params in
      go env facts body
    (* A function that is called by somebody else, with whatever that has. *)
    and handed_on facts at id item =
      let g = find id in
      if g.requires <> [] then (
        let values = List.map (fun _ -> fresh_term t) g.params in
        let facts = match item with Some (i, xs) when i < List.length values -> List.fold_left assume facts (about_item t xs (List.nth values i)) | _ -> facts in
        ignore (required facts at id values))
    in
    let condition (facts : facts) (c : condition) = assume (go Names.empty facts c.test) (term Names.empty c.test) in
    let facts = List.fold_left condition nothing f.requires in
    Option.iter (fun body -> ignore (go Names.empty facts (whole f body))) (the_body f);
    (* What `ensures` says about an Ok is only checked if the body has run, so everything that `validates` names was true. An Err may come from there. *)
    let valid = List.fold_left (fun facts (test, _) -> assume facts (term Names.empty test)) facts f.validates in
    let result = match the_body f with Some body -> term Names.empty body | None -> fresh_term t in
    let rec ends_early how (e : expr) = how e.e || List.exists (ends_early how) (children e) in
    let may how = Option.fold ~none:false ~some:(ends_early how) (the_body f) in
    let may_hand_on = may (function Try _ -> true | _ -> false) and may_return = may (function Return _ -> true | _ -> false) in
    let promise ({ fits = patterns; holds = c; _ } as promise) =
      let is_good = List.exists (fun pattern -> match pattern.p with PCase (0, _) -> true | _ -> false) patterns in
      (* An Err that a ? has handed on is not what stands at the end of the body, nor is what a guard gives in the middle of it. *)
      let result = if may_return || (may_hand_on && not is_good) then fresh_term t else result in
      let has_run = f.validates = [] || is_good in
      let result = if has_run then result else fresh_term t in
      let here = assume (if has_run then valid else facts) (is_about t promise result) in
      ignore (go (List.fold_left (fun env pattern -> bind t env pattern result) Names.empty patterns) here c.test)
    in
    List.iter promise f.ensures
  in
  (* Most functions call nothing that requires something. *)
  let rec asks (e : expr) = (match e.e with Global (id, _) -> (find id).requires <> [] && is_asked id | _ -> false) || List.exists asks (children e) in
  List.iter (fun f -> if List.exists asks (conditions f @ Option.to_list (the_body f)) then through f) functions;
  List.sort_uniq compare !found
