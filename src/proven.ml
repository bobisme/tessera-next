(* Does a call keep what the function requires? Follows each function from top to bottom with what is known at each place: from its own `requires`
   and `validates`, an `if`, a guard, a pattern, and what the functions that it calls ensure. What it cannot tell becomes a hint of
   `tessera check`. Every `requires` and `ensures` is still checked when the program runs, proven or not. A length or limit in a type
   is not: what is not proven is refused (Typed.requires_when_built).

   It is no solver. Whole numbers are sums of a few unknown ones, and a condition has to follow from a few comparisons that are added up;
   everything else has to stand there in the same words. notes/hints.md says what that finds, and what it does not.

   The same question gets the same answer whatever else stands in the program: a proof starts at the question and only takes what shares a number with
   it, each question has its own steps, and terms are ordered by what they are, not by when they were first seen. test/steady.ml looks after that. *)

open Types
open Typed
open Small
module Names = Map.Make (String)
module Ids = Map.Make (Int)

(* ---- values that are not known, but the same if they look the same ---- *)

(* The same value is the same term, so two are compared by their number, and one that stands in itself 2^45 times is small. `rank` puts terms in an order
   that depends neither on what else stands in the function, as the numbers do, nor on names. `types`, and `once`, which
   is equal to nothing but itself: see `same`. *)
type term = { id : int; rank : int; node : node; types : term list; once : bool }

and node =
  | Number of int (* also characters *)
  | Real of float
  | Own of string (* the value of a local, or of something that says nothing *)
  | Op of string * term list
  | Type (* only in `types` *)

(* a + 2 × b + 3: the number of each term, and how often. 0 times is left out. *)
type sum = { rest : int; parts : int Ids.t }

(* A function: what it takes and gives back, and its value for these arguments. *)
type given = { takes : ty list; result : ty; of_these : term list -> term }

(* One that is written in the program. `place` is its body, compared with ==, and `itself` stands for it. `locals`: all in it, also its own; no two have one name. *)
type lambda = { itself : term; place : expr; locals : string list }

type looking = {
  find : string -> func;
  constants : (string, expr) Hashtbl.t;
  looked : string -> unit; (* gets the path of each file whose signatures or constants count for the answer; bodies in other files never do *)
  has_function : ty -> bool; (* is there a function in such a value? *)
  table : table;
  stands_for : (int, ty) Hashtbl.t; (* the type that the term of a type is, for a type parameter in a call: see `real_type` *)
  has_rules : bool; (* is there a type with lengths or limits at all? Most programs have none *)
  rules : (int, term list Lazy.t) Hashtbl.t; (* for a term of such a type: what its rule says about this value *)
  quiet : (int, unit) Hashtbl.t; (* the terms of functions, and of what has some in it, that surely do nothing outside of the program: see `same` *)
  gives : (int, given) Hashtbl.t; (* for the term of a function that is written there or has a name *)
  mutable lambdas : lambda list; (* those that were seen, the last one first *)
  mutable about_loop : term -> (term list * term) list; (* see `about_loop` *)
  field : ty -> int -> string option; (* the name of this part of a record or a tuple, but only if messages need it *)
  fields : (int, term * string) Hashtbl.t; (* and that of the terms that are such a part *)
  terms : (string * int list * int list, term) Hashtbl.t;
  numbered : (int, term) Hashtbl.t;
  (* Of each term that was asked for it. Without them, 40 lines that each use the one before twice would be 2^40 terms to look at. *)
  sums : (int, sum) Hashtbl.t;
  lengths : (int, term) Hashtbl.t;
  held : (string * int, term) Hashtbl.t; (* what `part`, `payload` and `tagged` give *)
  opposites : (int, term) Hashtbl.t;
  mutable places : (int, int) Hashtbl.t Lazy.t; (* at which place in the question each term stands first *)
  mutable longest : int; (* so many facts may be added up *)
  mutable is_cut : bool; (* a limit was the reason for a no *)
  mutable steps : int; (* that are left for this term, this fact or this question. Each has its own, so that no line uses up those of another one *)
}

exception Too_much_work

let spend t steps =
  t.steps <- t.steps - steps;
  if t.steps < 0 then raise Too_much_work

let intern t ?(types = []) ?(once = false) name parts node =
  let ids = List.map (fun part -> part.id) and ranks = List.map (fun part -> part.rank) in
  let key = (name, ids parts, if once then [ -1 - Hashtbl.length t.terms ] else ids types) in
  match Hashtbl.find_opt t.terms key with
  | Some term -> term
  | None ->
      let rank = match node with Own _ -> 0 | _ when types = [] -> Hashtbl.hash (name, ranks parts) | _ -> Hashtbl.hash (name, ranks parts, ranks types) in
      let term = { id = Hashtbl.length t.terms; rank; node; types; once } in
      (* It is not there yet: `replace` would look for it once more. *)
      Hashtbl.add t.terms key term;
      Hashtbl.add t.numbered term.id term;
      term

let own t name = intern t ("own " ^ name) [] (Own name)
(* 0.0 = -0.0, which `equal` says, but their texts are two, and so are they. *)
let real t x = intern t (Printf.sprintf "real %h" x) [] (Real x)
let raw ?types ?once t name parts = intern t ?types ?once name parts (Op (name, parts))
let in_order a b = if (a.rank, a.id) <= (b.rank, b.id) then [ a; b ] else [ b; a ]
let fresh_term t = own t (Printf.sprintf "?%d" (Hashtbl.length t.terms))

(* Larger ones are only equal to themselves, so that nothing here gets too large itself. *)
let most = 1 lsl 40
let number t n = if n > -most && n < most then intern t (string_of_int n) [] (Number n) else raw t (Printf.sprintf "large %d" n) []
let far = 1_000_000_000_000 (* below `most`: each large number is at least so far from zero *)
let number_of_64 t n = if Int64.compare (Int64.abs n) (Int64.of_int far) < 0 && n <> Int64.min_int then number t (Int64.to_int n) else raw t (Printf.sprintf "large %Ld" n) []
let yes t = raw t "true" []
let no t = raw t "false" []
let truth t b = if b then yes t else no t

let kept table term work =
  match Hashtbl.find_opt table term.id with
  | Some found -> found
  | None ->
      let found = work () in
      Hashtbl.add table term.id found;
      found

let rec not_ t term =
  kept t.opposites term @@ fun () ->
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
    | _ -> raw t (if whole then "i=" else "=") (in_order a b)

let plus t a b = match (a.node, b.node) with Number a, Number b -> number t (a + b) | Number 0, _ -> b | _, Number 0 -> a | _ -> raw t "+" [ a; b ]
let minus t a b = match (a.node, b.node) with Number a, Number b -> number t (a - b) | _, Number 0 -> a | _ -> raw t "-" [ a; b ]

(* An item of an array that is written out as a number. *)
let is_number item = match item.node with Op ("one", [ { node = Number _; _ } ]) -> true | _ -> false

let characters text =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) text;
  !n

let same_length = [ "Array.map"; "Array.eachItem"; "Array.sort"; "Array.sortBy"; "Array.sortWith"; "Array.reverse"; "Array.enumerate"; "Array.swap"; "Array.scan"; "Array.update"; "Array.stencil"; "Array.gridStencil"; "Array.zipWith"; "Array.table" ]
let not_longer = [ "Array.filter"; "Array.filterMap"; "Array.distinct"; "Array.distinctBy"; "Array.takeWhile"; "Array.dropWhile"; "Array.slice" ]

(* This number, or 0. *)
let rec is_no_less term =
  match term.node with
  | Number n -> n >= 0
  | Op (("length" | "columns"), _) | Op ("max", [ { node = Number 0; _ }; _ ]) -> true
  | Op ("max", [ a; b ]) -> is_no_less a || is_no_less b
  | Op (("min" | "+" | "*" | "if"), ([ a; b ] | [ _; a; b ])) -> is_no_less a && is_no_less b
  | Op ("//", [ a; { node = Number n; _ } ]) -> n > 0 && is_no_less a
  | Op (("call Array.count" | "call I64.abs"), _) -> true
  | _ -> false

let at_least_zero t term = match term.node with Number n -> number t (max 0 n) | _ -> if is_no_less term then term else raw t "max" [ number t 0; term ]

(* Of an Array, a text, a Dict or a Set. Never below zero, not even for take(xs, -3), which stops: such a term also stands for places that are never reached, and there count(…) ≤ length(…)
   is known all the same. If the length could be -3, everything would follow from it. *)
let rec length t x =
  kept t.lengths x @@ fun () ->
  match x.node with
  | Op ("array", items) ->
      let one sum item = plus t sum (match item.node with Op ("spread", [ xs ]) -> length t xs | _ -> number t 1) in
      (* All that are one item first, so that this is one number. *)
      let single, others = List.partition (fun item -> match item.node with Op ("spread", _) -> false | _ -> true) items in
      List.fold_left one (number t (List.length single)) others
  | Op ("rest", [ xs; missing; _ ]) -> raw t "max" [ number t 0; minus t (length t xs) missing ]
  | Op ("if", [ test; a; b ]) -> choice t test (length t a) (length t b)
  | Op ("call Array.repeat", [ n; _ ]) -> raw t "max" [ number t 0; n ]
  | Op ("call Array.range", [ low; high ]) -> raw t "max" [ number t 0; minus t high low ]
  | Op ("call Array.through", [ { node = Number low; _ }; high ]) -> raw t "max" [ number t 0; minus t high (number t (low - 1)) ]
  | Op ("call Array.through", [ low; high ]) -> raw t "max" [ number t 0; plus t (minus t high low) (number t 1) ]
  | Op ("call Array.reshape", [ _; { node = Op ("array", { node = Op ("one", [ rows ]); _ } :: _); _ } ]) -> at_least_zero t rows
  | Op ("payload 0 0", [ { node = Op ("call Array.toGrid", [ rows ]); _ } ]) -> length t rows
  | Op (("call Array.take" | "call Array.takeLast"), [ xs; n ]) -> raw t "min" [ at_least_zero t n; length t xs ]
  | Op (("call Array.drop" | "call Array.dropLast"), [ xs; n ]) -> raw t "max" [ number t 0; minus t (length t xs) n ]
  | Op ("call Array.pairs", [ xs ]) -> raw t "max" [ number t 0; minus t (length t xs) (number t 1) ]
  | Op ("call Array.windows", [ xs; width ]) -> raw t "max" [ number t 0; plus t (minus t (length t xs) width) (number t 1) ]
  | Op (("call Dict.keys" | "call Dict.values" | "call Dict.entries"), [ dict ]) -> length t dict
  | Op ("call Array.zip", [ a; b ]) -> if (length t a).id = (length t b).id then length t a else raw t "min" [ length t a; length t b ]
  | Op ("payload 0 0", [ { node = Op ("call Array.tryMap", [ xs; _ ]); _ } ]) | Op ("payload 1 0", [ { node = Op ("call Array.set", [ xs; _; _ ]); _ } ]) -> length t xs
  | Op (name, xs :: _) when String.starts_with ~prefix:"call " name && List.mem (String.sub name 5 (String.length name - 5)) same_length -> length t xs
  | Op (name, []) when String.starts_with ~prefix:"text " name -> number t (characters (String.sub name 5 (String.length name - 5)))
  | _ -> raw t "length" [ x ]

let kept_as t name term work =
  match Hashtbl.find_opt t.held (name, term.id) with
  | Some found -> found
  | None ->
      let found = work () in
      Hashtbl.add t.held (name, term.id) found;
      found

(* A part of a tuple or a record. *)
let rec part t whole i =
  match whole.node with
  | Op ("tuple", parts) -> List.nth parts i
  | Op ("if", [ test; a; b ]) -> kept_as t (Printf.sprintf "part %d" i) whole (fun () -> choice t test (part t a i) (part t b i))
  | _ -> raw t (Printf.sprintf "part %d" i) [ whole ]

let is_case name tag = name = Printf.sprintf "case %d" tag

(* What this function gives for this value, if it is one that is written there or has a name, and nothing can be another way each time. *)
let given t f value = match Hashtbl.find_opt t.gives f.id with Some f' when Hashtbl.mem t.quiet f.id && List.compare_length_with f'.takes 1 = 0 -> Some (f'.of_these [ value ]) | _ -> None

(* Is this key in the Dict? *)
let rec has_key t dict key =
  match dict.node with
  | Op ("call Dict.insert", [ dict; other; _ ]) -> or_ t (equal t ~whole:false key other) (has_key t dict key)
  | _ -> raw t "call Dict.contains" [ dict; key ]

(* What a case holds, and is it this case? Ok is 0 and Err 1, None 0 and Some 1. `two`: there is only one other. *)
let rec payload t tag i x =
  let inside = payload t tag i and unknown () = raw t (Printf.sprintf "payload %d %d" tag i) [ x ] in
  match x.node with
  | Op (name, parts) when is_case name tag -> List.nth parts i
  | Op ("if", [ test; a; b ]) ->
      let is_other x = match x.node with Op (name, _) -> String.starts_with ~prefix:"case " name && not (is_case name tag) | _ -> false in
      kept_as t (Printf.sprintf "payload %d %d" tag i) x (fun () -> if is_other a then inside b else if is_other b then inside a else choice t test (inside a) (inside b))
  | Op (("call Result.mapErr" | "call Result.context"), x :: _) when tag = 0 -> payload t 0 i x
  | Op ("call Option.okOr", x :: _) when tag = 0 -> payload t 1 i x
  | Op ("call Result.toOption", x :: _) when tag = 1 -> payload t 0 i x
  | Op ("call Option.filter", x :: _) when tag = 1 -> payload t 1 i x
  | Op ("call Result.map", [ x; _ ]) when tag = 1 -> payload t 1 i x
  | Op ("call Option.map", [ x; f ]) when tag = 1 -> of_given t f (payload t 1 0 x) ~unknown Fun.id
  | Op ("call Result.map", [ x; f ]) when tag = 0 -> of_given t f (payload t 0 0 x) ~unknown Fun.id
  | Op ("call Result.mapErr", [ x; f ]) when tag = 1 -> of_given t f (payload t 1 0 x) ~unknown Fun.id
  | Op ("call Option.andThen", [ x; f ]) when tag = 1 -> of_given t f (payload t 1 0 x) ~unknown inside
  | Op ("call Result.andThen", [ x; f ]) when tag = 0 -> of_given t f (payload t 0 0 x) ~unknown inside
  | Op ("call Option.orElse", [ a; b ]) when tag = 1 -> choice t (tagged t ~two:true 1 a) (inside a) (inside b)
  | _ -> unknown ()

and of_given t f value ~unknown work = match given t f value with Some found -> work found | None -> unknown ()

and tagged t ~two tag x =
  if two && tag = 1 then not_ t (tagged t ~two 0 x)
  else
    let filled xs = equal t ~whole:true (length t xs) (number t 0) in
    let unknown () = raw t (Printf.sprintf "is %d" tag) [ x ] in
    match x.node with
    | Op (name, _) when String.starts_with ~prefix:"case " name -> truth t (is_case name tag)
    | Op ("if", [ test; a; b ]) ->
        kept_as t (Printf.sprintf "is %d" tag) x (fun () ->
            let a = tagged t ~two tag a and b = tagged t ~two tag b in
            match (a.node, b.node) with
            | Op ("false", _), _ -> and_ t (not_ t test) b
            | _, Op ("false", _) -> and_ t test a
            | Op ("true", _), _ -> or_ t test b
            | _, Op ("true", _) -> or_ t (not_ t test) a
            | _ -> and_ t (or_ t (not_ t test) a) (or_ t test b))
    | Op (("call Result.mapErr" | "call Result.context" | "call Option.map" | "call Result.map"), x :: _) -> tagged t ~two:true 0 x
    | Op (("call Option.okOr"), x :: _) -> tagged t ~two:true 1 x
    | Op ("call Result.toOption", x :: _) -> tagged t ~two:true 1 x
    | Op ("call Option.filter", [ x; f ]) -> of_given t f (payload t 1 0 x) ~unknown (fun kept -> or_ t (tagged t ~two:true 0 x) (not_ t kept))
    | Op ("call Option.andThen", [ x; f ]) -> of_given t f (payload t 1 0 x) ~unknown (fun next -> or_ t (tagged t ~two:true 0 x) (tagged t ~two:true 0 next))
    | Op ("call Result.andThen", [ x; f ]) -> of_given t f (payload t 0 0 x) ~unknown (fun next -> and_ t (tagged t ~two:true 0 x) (tagged t ~two:true 0 next))
    | Op ("call Option.orElse", [ a; b ]) -> and_ t (tagged t ~two:true 0 a) (tagged t ~two:true 0 b)
    | Op (("call Array.first" | "call Array.last" | "call Array.min" | "call Array.max" | "call Array.minBy" | "call Array.maxBy"), xs :: _) -> filled xs
    | Op (("call Array.get" | "call Array.set"), xs :: i :: _) -> or_ t (raw t "<" [ i; number t 0 ]) (raw t "≤" [ length t xs; i ])
    | Op ("call Dict.get", [ dict; key ]) -> not_ t (has_key t dict key)
    | _ -> unknown ()

(* ---- from the checked program to terms ---- *)

let has_two ty = match look ty with Con (("Option" | "Result"), _) -> true | _ -> false
let is_whole ty = match look ty with Con (("I64" | "Rune"), _) -> true | _ -> false
let is_float ty = look ty = f64

(* The order of this type is that of its parts, and nobody has written a < for one of them, which could be anything. *)
let is_ordered (table : Types.table) ty =
  let seen = Hashtbl.create 8 in
  let rec go ty =
    match look ty with
    | Tuple parts -> List.for_all go parts
    | Con (("I64" | "F64" | "Rune" | "Bool" | "String"), []) -> true
    | Con (("Array" | "Option"), [ item ]) -> go item
    | Con (key, []) when Hashtbl.mem seen key -> true
    | Con (key, []) -> (
        Hashtbl.replace seen key ();
        match Hashtbl.find_opt table key with
        | Some { own; shape = Record _; _ } -> not (List.mem_assoc "<" own) (* only a Date: a record of a program has no order but its own *)
        | Some { own; shape = Cases cases; _ } -> (not (List.mem_assoc "<" own)) && List.for_all (fun (_, parts) -> List.for_all go parts) cases
        | _ -> false)
    | _ -> false
  in
  go ty

(* The parameters of the function itself stand for themselves. *)
let local t env name = match Names.find_opt name env with Some found -> found | None -> own t name

(* What a type parameter of a function that is called stands for, among the names of its signature. No name of a program has a space. *)
let type_named name = "type " ^ name

(* This type with what its parameters are here: x ≤ y in a function for any `a` is a comparison of whole numbers, if the call hands it some. *)
let rec real_type t env ty =
  match look ty with
  | Con (_, []) as same -> same
  | Con (name, parts) -> Con (name, List.map (real_type t env) parts)
  | Tuple parts -> Tuple (List.map (real_type t env) parts)
  | Var name as same -> ( match Names.find_opt (type_named name) env with Some found -> Option.value ~default:same (Hashtbl.find_opt t.stands_for found.id) | None -> same)
  | other -> other

let rec type_term t env ty =
  let one name parts =
    let found = intern t ~types:(List.map (type_term t env) parts) (type_named name) [] Type in
    if not (Hashtbl.mem t.stands_for found.id) then Hashtbl.replace t.stands_for found.id (real_type t env ty);
    found
  in
  match look ty with
  | Con (name, parts) -> one name parts
  | Tuple parts -> one "," parts
  | Fun (params, result) -> one "→" (result :: params)
  | Var name -> ( match Names.find_opt (type_named name) env with Some found -> found | None -> one ("parameter " ^ name) [])
  | Unknown _ -> one "?" []

(* When are two values the same? If they come from the same operation on the same parts: the name of the term and its parts say so, and `types_of` has everything that these do
   not say, which is what types there are. A number is the same term as an I64 and as a character, but f"{97}" and f"{'a'}" are two texts. fromJson gives another
   value for each type, called or handed on by its name; a generic function may do for each type what somebody has written for it: 0, <, toJson, random; and
   ⟨x: 7⟩ is a value of a type with a limit, or of one without. So whatever an operation gives is made by `same`. What only looks at a value (`at`, `part`, `payload`,
   `length`, comparisons of whole numbers) says nothing of types, since other parts of this file make it too: it looks at a value that is made in this way.
   `takes`: the types of the parts, `ty` that of the value. *)
let types_of op takes ty =
  match op with
  (* The types of its arguments and of its result follow from these. *)
  | Named (_, types) | Call (_, types) -> types
  (* And here those of the parts. *)
  | Whole _ | Constant _ | Case _ | Product | Array _ -> [ ty ]
  | Real _ | Words _ | Letter _ | Truth _ | Nothing | Part _ | Payload _ | Index | Join | Show | Arithmetic _ | Compare _ | Negative | ToFloat -> ty :: takes

(* Does this function, or what holds some, surely do nothing outside of the program? Only then does it give the same for the same. Those with `uses` do, and so may
   those that come from outside: as a parameter, in a field, a case or an array of one. *)
let rec is_quiet t env (c : code) =
  match c.it with
  | Does ((Named (id, _) | Call (id, _)), parts) -> (t.find id).uses = [] && List.for_all (is_quiet t env) parts
  | Name name when t.has_function c.ty -> ( match Names.find_opt name env with Some found -> Hashtbl.mem t.quiet found.id | None -> false)
  | Name _ | Never -> true
  | Does (_, parts) | Unknown parts -> List.for_all (is_quiet t env) parts
  | Function { body; _ } | Itself body | Ends { value = body; _ } | Fits (body, _) | Kept (body, _, _) -> is_quiet t env body
  | Bind (_, a, b) | Each (a, _, b) -> is_quiet t env a && is_quiet t env b
  | Branch (a, b, c) -> is_quiet t env a && is_quiet t env b && is_quiet t env c

(* Here, and only here, it is decided what comes from something with an effect: a file that is read twice can have two texts. That is a call of a function with `uses`,
   and one that gets a function which is not quiet, by itself or in a record: map(paths, read), ask(r). f"{r}", r < s and r + s are none, whatever the type of r has written
   for them: Effects refuses it there if it calls a function that r holds.
   Each time that such a call is worked out it gives another value, `once`. The functions themselves are values like any others: r is r, and so is r.size.
   A lambda is equal only to itself: see `lambda`.
   A call of a function without a name of its own, r.read(path), is never followed: `Unknown`. *)
let same t env op takes ty parts name shown =
  let may_act ty (value : term) = t.has_function ty && not (Hashtbl.mem t.quiet value.id) in
  let once = match op with
    | Call (id, _) -> (t.find id).uses <> [] || List.exists2 may_act takes parts
    | Named _ | Whole _ | Constant _ | Case _ | Product | Array _ | Real _ | Words _ | Letter _ | Truth _ | Nothing | Part _ | Payload _ | Index | Join | Show | Arithmetic _ | Compare _
    | Negative | ToFloat -> false
  in
  raw t ~once ~types:(List.map (type_term t env) (types_of op takes ty)) name shown

(* A function that is written there is the same as another one if both are this place in the program, and all that it takes along from outside is the same: the locals in it, and what
   the types in it stand for. What it does is not compared, so nothing can be forgotten there. x ↦ x > 0 written twice are two functions; one with a name is one.
   Only a column has no place: items[].stock, .stock, rows[][0] and orders[].items[].price read something, and what they read is all that there is to say about them. *)
let lambda t env ty params (body : code) =
  let place = body.from and types = type_term t env ty in
  let rec path own (e : expr) =
    match e.e with
    | Local name when name = own -> Some ""
    | Part (whole, i) -> Option.map (fun before -> Printf.sprintf "%s.%d" before i) (path own whole)
    | Index (whole, { e = Int i; _ }) -> Option.map (fun before -> Printf.sprintf "%s[%Ld]" before i) (path own whole)
    | Call ({ e = Global ("Array.map", _); _ }, [ whole; { e = Lambda ([ ({ p = PName inner; _ }, _) ], read); _ } ]) -> (
        match (path own whole, path inner read) with Some before, Some behind -> Some (before ^ "[]" ^ behind) | _ -> None)
    | _ -> None
  in
  match match params with [ ({ p = PName own; _ }, _) ] -> path own place | _ -> None with
  | Some path -> raw t ~types:[ types ] ("↦ " ^ path) []
  | None ->
      let found =
        match List.find_opt (fun one -> one.place == place) t.lambdas with
        | Some one -> one
        | None ->
            let rec all found (e : expr) = match e.e with Local name when not (List.mem name found) -> name :: found | _ -> List.fold_left all found (children e) in
            let one = { itself = fresh_term t; place; locals = List.rev (all [] place) } in
            t.lambdas <- one :: t.lambdas;
            one
      in
      (* They stand one behind the other. A walk through all names, for each lambda, was half of the work for a function with 3,000 of them. *)
      let their_types = List.of_seq (Seq.map snd (Seq.take_while (fun (name, _) -> String.starts_with ~prefix:"type " name) (Names.to_seq_from (type_named "") env))) in
      raw t ~types:(types :: their_types) "↦" (found.itself :: List.map (local t env) found.locals)

(* The names in the signature of f where it is called with these arguments. *)
let of_types (f : func) types = if List.compare_lengths f.types types = 0 then List.fold_left2 (fun env name ty -> Names.add (type_named name) ty env) Names.empty f.types types else Names.empty

(* The values of the parts of an operation. Of a comparison, the right one first: which of two was there first decides about their order in a message, and
   length(ys) = length(xs) is what people say if ys has to be as long as xs. *)
let of_parts op work parts =
  match (op, parts) with
  | Compare _, [ a; b ] -> let b = work b in let a = work a in [ a; b ]
  | _ -> List.map work parts

(* The names of a pattern, with their values if it fits. *)
let rec bind t env pattern value =
  has_type t value pattern.pty;
  match pattern.p with
  | PName name -> Names.add name value env
  | PProduct parts -> List.fold_left (fun (env, i) p -> (bind t env p (part t value i), i + 1)) (env, 0) parts |> fst
  | PCase (tag, parts) -> List.fold_left (fun (env, i) p -> (bind t env p (payload t tag i value), i + 1)) (env, 0) parts |> fst
  | PArray (first, rest, last) ->
      let at i = raw t "at" [ value; i ] in
      let env, _ = List.fold_left (fun (env, i) p -> (bind t env p (at (number t i)), i + 1)) (env, 0) first in
      (* How many are missing, and how many of them in front: [..a, _] and [_, ..b] are two arrays. *)
      let env = match rest with Some p -> bind t env p (raw t "rest" [ value; number t (List.length first + List.length last); number t (List.length first) ]) | None -> env in
      let env, _ = List.fold_left (fun (env, i) p -> (bind t env p (at (minus t (length t value) (number t i))), i - 1)) (env, List.length last) last in
      env
  | POr _ -> List.fold_left (fun env (name, ty) -> let value = fresh_term t in has_type t value ty; Names.add name value env) env (bound pattern)
  | PAny | PInt _ | PText _ | PRange _ -> env

(* This term is a value of this type, so it keeps the rule of the type wherever the program has it: if_it_ran. What is written out here is asked for where it
   stands, and its parts are known. *)
and has_type t value ty =
  if t.has_rules && (not (Hashtbl.mem t.rules value.id)) && Rules.has_rules t.table ty then
    match value.node with
    | Op (name, _) when name = "tuple" || String.starts_with ~prefix:"case " name -> ()
    | _ -> Hashtbl.replace t.rules value.id (lazy (rule_of t value ty))

(* What stands behind `requires` below this type, about a value with these parts. *)
and own_rule t ty (part : int -> term) =
  match look ty with
  | Con (key, types) when is_ruled t.table key ->
      let f = t.find (rule_id key) in
      t.looked f.at.file;
      let env = of_types f (List.map (type_term t Names.empty) types) in
      let env, _ = List.fold_left (fun (env, i) (pattern, _) -> (bind t env pattern (part i), i + 1)) (env, 0) f.params in
      List.filter_map (fun (c : condition) -> if c.limit = None then Some (c, term t env c.test) else None) f.requires
  | _ -> []

(* A case says something only if the value is this one. *)
and rule_of t value ty =
  let left = t.steps in
  t.steps <- 20_000;
  let one tag unless (part : int -> term) =
    let of_part env (rule : Rules.rule) = List.fold_left (fun env i -> Names.add (Rules.numbered i) (part i) env) env (rule.part :: rule.needs) in
    let rules = Rules.of_type t.table ty tag in
    List.map
      (fun (rule : Rules.rule) ->
        t.looked rule.holds.test.pos.file;
        (* The length n of the type itself comes from one more field. *)
        let env = match look ty with Con (key, _) -> ( match Rules.measured t.table key with Some (i, _) -> Names.add (Rules.numbered i) (part i) Names.empty | None -> Names.empty) | _ -> Names.empty in
        or_ t unless (term t (of_part env rule) rule.holds.test))
      rules
  in
  let found =
    match look ty with
    | Con (key, _) -> (
        match Hashtbl.find t.table key with
        | { shape = Record _; _ } -> one 0 (no t) (part t value) @ List.map snd (own_rule t ty (part t value))
        | { shape = Cases cases; _ } -> List.concat (List.mapi (fun tag _ -> one tag (not_ t (tagged t ~two:false tag value)) (fun i -> payload t tag i value)) cases)
        | _ -> [])
    | _ -> []
  in
  t.steps <- left;
  found

(* Whether a pattern fits. *)
and fits t pattern value =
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

(* An expression that is worked out by itself: a condition, a constant. *)
and term t env (e : expr) = value_of t env (expression ~asks:(fun _ -> false) e)

(* The value of this, where nobody asks for anything in it. *)
and value_of t env (c : code) =
  t.steps <- t.steps - 1;
  settled t env c
    (if t.steps < 0 then fresh_term t
     else
       match c.it with
       | Does (op, parts) -> does t env op (List.map (fun (part : code) -> part.ty) parts) c.ty (of_parts op (value_of t env) parts)
       | Name name -> local t env name
       | Function { params; body; early } ->
           let found = lambda t env c.ty params body in
           (* If it can end in the middle, what stands at its end is not always what it gives, and nobody follows it. *)
           if not (early || Hashtbl.mem t.gives found.id) then (
             let of_these values = value_of t (List.fold_left2 (fun env (p, _) value -> bind t env p value) env params values) body in
             Hashtbl.add t.gives found.id { takes = List.map (fun ((p : pattern), _) -> p.pty) params; result = body.ty; of_these });
           found
       | Bind (pattern, first, rest) -> value_of t (bind t env pattern (value_of t env first)) rest
       | Fits (whole, pattern) -> fits t pattern (value_of t env whole)
       | Kept (value, _, _) -> value_of t env value
       (* Whoever has the value is behind the other one. *)
       | Branch (test, yes, no) when is_gone no -> value_of t (snd (tested t env test)) yes
       | Branch (_, yes, no) when is_gone yes -> value_of t env no
       | Branch (test, yes, no) ->
           let test, names = tested t env test in
           let yes = value_of t names yes in
           joined t c.ty test yes (value_of t env no)
       (* In a: E ← Err(x)? nobody gets an E: Err(x) is a value of the function, and of its type. *)
       | Ends { early = true; _ } -> fresh_term t
       | Ends { value = last; _ } -> value_of t env last
       | Unknown _ | Itself _ | Each _ | Never -> fresh_term t)

(* What is noted of each value where it is worked out. *)
and settled t env (c : code) found =
  if t.has_function c.ty && (not (Hashtbl.mem t.quiet found.id)) && is_quiet t env c then Hashtbl.add t.quiet found.id ();
  has_type t found c.ty;
  found

(* What an operation gives for these parts. *)
and does t env op takes ty parts =
  (* `env` knows the names of `takes`, and not those of the caller that stand in the real types. *)
  let same = same t env op takes ty parts in
  let takes, ty = match op with Compare _ | Arithmetic _ | Negative | Whole _ -> (List.map (real_type t env) takes, real_type t env ty) | _ -> (takes, ty) in
  let one () = match parts with [ a ] -> a | _ -> invalid_arg "Proven.does: one part" in
  let two () = match parts with [ a; b ] -> (a, b) | _ -> invalid_arg "Proven.does: two parts" in
  match op with
  | Whole n -> if is_whole ty then number_of_64 t n else if is_float ty then real t (Int64.to_float n) else same (Printf.sprintf "any %Ld" n) []
  | Real x -> real t x
  | Words text -> raw t ("text " ^ text) []
  | Letter r -> number t r
  | Truth b -> truth t b
  | Nothing -> raw t "tuple" []
  | Constant name -> (
      match Option.map unkept (Hashtbl.find_opt t.constants name) with
      | Some ({ e = Int _ | Float _ | Text _ | Bool _ | Negative { e = Int _ | Float _; _ } | Array _ | Arithmetic _; _ } as found) ->
          t.looked found.pos.file;
          term t Names.empty found
      | _ -> same ("constant " ^ name) [])
  | Named (id, types) ->
      let found = same ("function " ^ id) [] in
      (match look ty with
      | Fun (takes, result) when not (Hashtbl.mem t.gives found.id) ->
          (* As it would stand there with its arguments. *)
          let of_these values = does t env (Call (id, types)) takes result values in
          Hashtbl.add t.gives found.id { takes; result; of_these }
      | _ -> ());
      found
  | Case tag -> same (Printf.sprintf "case %d" tag) parts
  | Product -> same "tuple" parts
  | Part i ->
      let found = part t (one ()) i in
      (match (found.node, t.field (List.hd takes) i) with (Op (_, [ _ ]) | Op ("if", _)), Some name -> Hashtbl.replace t.fields found.id (one (), name) | _ -> ());
      found
  | Payload (tag, i) -> payload t tag i (one ())
  | Array spread -> same "array" (List.map2 (fun is_spread x -> raw t (if is_spread then "spread" else "one") [ x ]) spread parts)
  | Index -> (
      let xs, i = two () in
      let is_one item = match item.node with Op ("one", _) -> true | _ -> false in
      match (xs.node, i.node) with
      (* [rows, 3][1] *)
      | Op ("array", items), Number n when 0 <= n && n < List.length items && List.for_all is_one items -> (match (List.nth items n).node with Op (_, [ item ]) -> item | _ -> assert false)
      | _ -> raw t "at" [ xs; i ])
  | Compare op -> let a, b = two () in compared t ~same op (List.hd takes) a b
  | Arithmetic op ->
      let a, b = two () in
      if not (is_whole ty) then same (match op with Add -> "any +" | Sub -> "any -" | Mul -> "any ×" | Div -> "any ÷" | FloorDiv -> "any //") [ a; b ]
      else (match op with Add -> plus t a b | Sub -> minus t a b | Mul -> raw t "*" (in_order a b) | FloorDiv -> raw t "//" [ a; b ] | Div -> raw t "÷" [ a; b ])
  | Negative -> (
      let a = one () in
      match a.node with
      | Real x -> real t (-.x)
      | _ when is_whole (List.hd takes) -> minus t (number t 0) a
      | _ -> same "any 0-" [ a ])
  | ToFloat -> ( match one () with { node = Number n; _ } -> real t (float_of_int n) | a -> raw t "float" [ a ])
  | Join -> same "join" parts
  | Show -> same "show" parts
  (* It gives the record itself. *)
  | Call (id, _) when is_rule id -> raw t ~types:[ type_term t env ty ] "tuple" parts
  | Call (id, _) -> called t ~same id ~whole:(is_whole ty) parts

(* The value behind a branch. *)
and joined t ty test yes no =
  if look ty <> bool then choice t test yes no
  else
    match (yes.node, no.node) with
    | _, Op ("false", _) -> and_ t test yes
    | Op ("true", _), _ -> or_ t test no
    | Op ("false", _), _ -> and_ t (not_ t test) no
    | _ -> and_ t (or_ t (not_ t test) yes) (or_ t test no)

(* What a number in this range is like. *)
and between t range x =
  match range.node with
  | Op ("call Array.range", [ low; high ]) -> [ raw t "≤" [ low; x ]; raw t "<" [ x; high ] ]
  | Op ("call Array.through", [ low; high ]) -> [ raw t "≤" [ low; x ]; raw t "≤" [ x; high ] ]
  | _ -> []

(* A test, and the names that patterns behind `is` bind where it is true. Both at once: if fs.readText(p) is Ok(x), then x stands in the text that was read here. *)
and tested t env (c : code) =
  match c.it with
  | Fits (whole, pattern) ->
      let whole = value_of t env whole in
      (fits t pattern whole, bind t env pattern whole)
  | Branch (a, b, { it = Does (Truth false, _); _ }) ->
      let a, names = tested t env a in
      let b, names = tested t names b in
      (and_ t a b, names)
  | _ -> (value_of t env c, env)

(* `same`: for what only says something if it stands somewhere else as well. An order that the program does not say itself is one like that of F64: dates, texts, tuples. *)
and compared t ~same op ty a b =
  let whole = is_whole ty in
  let order whole_numbers floats others = if whole then raw t whole_numbers else if is_float ty || is_ordered t.table ty then raw t floats else same others in
  let less = order "<" "f<" "any <" and at_most = order "≤" "f≤" "any ≤" in
  match (op : Syntax.compare) with
  | Eq -> (
      match (look ty, a.node, b.node) with
      (* size(a) = size(b) *)
      | Tuple types, Op ("tuple", xs), Op ("tuple", ys) when List.for_all is_whole types -> List.fold_left2 (fun all x y -> and_ t all (equal t ~whole:true x y)) (yes t) xs ys
      (* sales ≠ [] *)
      | _, _, Op (("array" | "text "), []) -> equal t ~whole:true (length t a) (number t 0)
      | _, Op (("array" | "text "), []), _ -> equal t ~whole:true (length t b) (number t 0)
      | _ -> equal t ~whole a b)
  | Ne -> not_ t (compared t ~same Eq ty a b)
  | Lt -> less [ a; b ]
  | Gt -> less [ b; a ]
  | Le -> at_most [ a; b ]
  | Ge -> at_most [ b; a ]

(* A call. What it has to say itself is about its arguments as they are, whatever a function in them does. *)
and called t ~same id ~whole values =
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
  (* x ∈ 0..<n and x ∈ [1, 3] *)
  | "Array.contains", [ ({ node = Op (("call Array.range" | "call Array.through"), _); _ } as range); x ] -> List.fold_left (and_ t) (yes t) (between t range x)
  | "Array.contains", [ { node = Op ("array", items); _ }; x ] when List.compare_length_with items 20 <= 0 && List.for_all is_number items ->
      List.fold_left (fun any item -> or_ t any (match item.node with Op (_, [ item ]) -> equal t ~whole:true x item | _ -> no t)) (no t) items
  | _ -> same ("call " ^ id) values

(* ---- the items of an array ---- *)

(* What is known of a value because it has this type. `has_type` keeps that for what has a name or comes from a call; for what is put together it is said here. *)
let typed t value ty =
  has_type t value ty;
  match value.node with
  | Op (name, _) when t.has_rules && (name = "tuple" || String.starts_with ~prefix:"case " name) && Rules.has_rules t.table ty -> rule_of t value ty
  | _ -> []

(* What an item of this array is like, if it is made of numbers. *)
let about_item t xs item =
  match xs.node with
  | Op (("call Array.range" | "call Array.through"), _) -> between t xs item
  | Op ("array", items) when items <> [] && List.for_all is_number items ->
      let value x = match x.node with Op (_, [ { node = Number n; _ } ]) -> n | _ -> 0 in
      let all = List.map value items in
      [ raw t "≤" [ number t (List.fold_left min max_int all); item ]; raw t "≤" [ item; number t (List.fold_left max min_int all) ] ]
  | _ -> []

(* One of the things that an item can be, and what is true then. *)
type way = { item : term; known : term list }

(* Which item of an array is meant. Two items of one array with the same place are the same value, so a place that is taken for the same without being it is a wrong proof, and one that
   is taken for another only a proof less. That is why nothing here can be the same by accident: whoever goes on with the place that they got says that the item stands there too. *)
module Place : sig
  type t

  val any : t

  (* Where the item that stands at this place of xs comes from, in something else that xs was made of: that depends on xs and on the place, and on nothing else.
     `nth`: the same thing can stand several times in it, as in [..a, 0, ..a]. *)
  val inside : ?nth:int -> term -> t -> t
end = struct
  type t = (int * int) list

  let any = []
  let inside ?(nth = 0) xs at = (xs.id, nth) :: at
end

(* So many items that are written there are looked at one by one, and so many arrays on the way to them. And so many ways are kept of one array: update(xs, 0, f) has twice as many as xs,
   so 20 lines with one each, one behind the other, would have a million. *)
let most_items = 50 and most_arrays = 100 and most_ways = 500

(* xs[0], and what first(xs) or get(dict, key) holds, are items: what is known of all of them is known of this one. *)
let is_item term =
  match term.node with
  | Op ("at", _)
  | Op ("payload 1 0", [ { node = Op (("call Array.first" | "call Array.last" | "call Array.min" | "call Array.max" | "call Array.minBy" | "call Array.maxBy" | "call Array.get" | "call Array.find" | "call Dict.get"), _); _ } ]) -> true
  | _ -> false

(* The array that it is an item of, and what has to be true for that. *)
let array_of t term =
  match term.node with
  | Op ("at", [ xs; _ ]) -> Some (xs, yes t)
  | Op ("payload 1 0", [ ({ node = Op (name, xs :: others); types; _ } as held) ]) when is_item term ->
      let source = match (name, others) with
        | "call Array.find", [ f ] -> raw t "call Array.filter" [ xs; f ]
        | "call Dict.get", _ -> raw t ~types "call Dict.values" [ xs ]
        | _ -> xs
      in
      Some (source, tagged t ~two:true 1 held)
  | _ -> None

(* All that an item of this array can be: each one that is written there, and one that stands for any other. No way: it has no items. One of map(items, i ↦ i.stock) is the stock of an
   item, what a filter has asked is true, and of `if c then a else b` it is one of a, where c is true, or of b. Where nothing is known of an array there is one way, a new term.
   `at` is its place: zip(a, b) takes both from the same one, so in zip(xs[].stock, xs[].price) they come from the same item; but where an array is sorted or
   shorter, the item had another place before. `every`: the functions that are true for each item of an array.
   `one`: a term that surely is an item, such as xs[0]. Then the ways say what is known of it, and nothing new stands for it. *)
let ways t ~every ?one xs =
  let left = ref most_arrays and found = Hashtbl.create 8 and places = Hashtbl.create 4 and items = Hashtbl.create 8 in
  let given f values =
    match Hashtbl.find_opt t.gives f.id with
    | Some f when List.compare_lengths f.takes values = 0 ->
        let types = List.concat (List.map2 (typed t) values f.takes) in
        let result = f.of_these values in
        Some (result, f.result, types @ typed t result f.result)
    | _ -> None
  in
  let also known way = { way with known = known @ way.known } in
  let unknown ?one known = [ { item = (match one with Some one -> one | None -> fresh_term t); known } ] in
  (* The item that stands there, whatever it is. It is the same one on both sides of an `if`, only what is known of it differs. *)
  let whatever ?one at xs =
    let item () = match Hashtbl.find_opt items (at, xs.id) with Some item -> item | None -> let item = fresh_term t in Hashtbl.replace items (at, xs.id) item; item in
    [ { item = (match one with Some one -> one | None -> item ()); known = [] } ]
  in
  let too_many ?one at xs = t.is_cut <- true; whatever ?one at xs in
  (* It is this value. Of a number that says something also if the item has a term already. *)
  let is ?one ~whole value known = match one with None -> { item = value; known } | Some one -> { item = one; known = (if whole then equal t ~whole:true one value :: known else known) } in
  (* The same for a value of this type. A tuple says it of each number in it: (i × 15, "x"). *)
  let is_of ?one ty value known =
    (* x ↦ (x, x) fifteen times has 32,768 of them. *)
    let left = ref 100 in
    let rec parts one ty value =
      decr left;
      match (look ty, value.node) with
      | _ when !left < 0 -> []
      | _ when is_whole ty -> [ equal t ~whole:true one value ]
      | Tuple types, Op ("tuple", values) when List.compare_lengths types values = 0 -> List.concat (List.mapi (fun i (ty, value) -> parts (part t one i) ty value) (List.combine types values))
      | _ -> []
    in
    match one with None -> { item = value; known } | Some one -> { item = one; known = parts one ty value @ known }
  in
  let is_written ?one value = is ?one ~whole:(match value.node with Number _ -> true | _ -> false) value [] in
  let part_of one i = Option.map (fun one -> part t one i) one in
  (* Each once: in b ∧ b, with the b of the line before, there are 2^n. *)
  let conjuncts facts =
    let seen = Hashtbl.create 8 in
    let rec go all fact =
      if Hashtbl.mem seen fact.id then all
      else (
        Hashtbl.add seen fact.id ();
        match fact.node with Op ("and", [ a; b ]) -> go (go all a) b | _ -> fact :: all)
    in
    List.rev (List.fold_left go [] facts)
  in
  (* Is it true for each item of xs? Somebody has said so, or it came out on the way here: a row of rows, where all(row, …) is true for each. *)
  let true_for known xs =
    let known = conjuncts known in
    every ~known xs @ List.filter_map (fun fact -> match fact.node with Op ("call Array.all", [ ys; f ]) when ys.id = xs.id -> Some f | _ -> None) known
  in
  let rec go ?one ~known at xs =
    let work () =
      decr left;
      let all = if !left < 0 then too_many ?one at xs else made ?one ~known at xs in
      let all = if List.compare_length_with all most_ways > 0 then too_many ?one at xs else all in
      let keeps way f = match given f [ way.item ] with Some (fact, _, types) -> { way with known = way.known @ (fact :: types) } | None -> way in
      List.map (fun way -> List.fold_left keeps way (true_for known xs)) all
    in
    if one <> None then work ()
    else
      (* All that the answer depends on. What is known on one side of an `if` is not known on the other. *)
      let key = (at, xs.id, List.sort_uniq Int.compare (List.map (fun fact -> fact.id) known)) in
      match Hashtbl.find_opt found key with
      | Some all -> all
      | None ->
          let all = work () in
          Hashtbl.replace found key all;
          all
  (* All ways as one: if there are several, it is one of them, and nobody knows which. *)
  and single ?one ~known at xs =
    let rec either a b =
      match (a.node, b.node) with
      | Op ("tuple", xs), Op ("tuple", ys) when a.types = b.types && List.compare_lengths xs ys = 0 -> fun test -> raw t ~types:a.types "tuple" (List.map2 (fun x y -> either x y test) xs ys)
      | _ -> fun test -> choice t test a b
    in
    let both way other =
      let test = fresh_term t in
      { item = either way.item other.item test; known = List.map (or_ t (not_ t test)) way.known @ List.map (or_ t test) other.known }
    in
    match go ?one ~known at xs with
    | [] -> { item = Option.value one ~default:(fresh_term t); known = [ no t ] }
    | [ way ] -> way
    | way :: others when one = None && List.compare_length_with others 4 <= 0 -> List.fold_left both way others
    | _ -> List.hd (whatever ?one at xs)
  and made ?one ~known at xs =
    (* Only these three go on to other arrays. The item of `source` that stands at the same place: only for what leaves each item where it is, and none out. *)
    let same ?one ?(known = known) source = go ?one ~known at source in
    (* The item of `source` that this one comes from, wherever it stands there: right for everything. *)
    let inside ?one ?nth source = go ?one ~known (Place.inside ?nth xs at) source in
    (* One of a row, which is an item itself. *)
    let in_row ~known row = go ?one ~known (Place.inside row (Place.inside xs at)) row in
    let elsewhere ?(more = fun _ -> []) source = List.map (fun way -> { way with known = way.known @ more way.item }) (inside ?one source) in
    let each source work =
      let rec all so_far count = function
        | way :: others when count <= most_ways -> let found = work way.item (known @ way.known) in all (List.rev_append (List.map (also way.known) found) so_far) (count + List.length found) others
        | _ -> List.rev so_far
      in
      all [] 0 source
    in
    let filled x = raw t "≤" [ number t 1; length t x ] in
    (* An array of items of this one: `f` is true for each of them if it is for all here. *)
    let some_of ?one source more =
      let some = match one with Some one -> one | None -> raw t "some of" [ source; fresh_term t ] in
      let all = List.map (fun f -> raw t "call Array.all" [ some; f ]) (true_for known source) in
      { item = some; known = (if one = None then [] else all) @ more some }
    in
    let side test xs = List.map (also [ test ]) (same ?one ~known:(test :: known) xs) in
    let held_or tag m other = let test = tagged t ~two:true tag m in side test (payload t tag 0 m) @ side (not_ t test) other in
    match xs.node with
    | Op ("array", items) when items <> [] && List.for_all is_number items && List.compare_length_with items 3 > 0 -> List.map (fun way -> { way with known = about_item t xs way.item }) (whatever ?one at xs)
    | Op ("array", items) when List.compare_length_with items most_items <= 0 ->
        List.concat (List.mapi (fun i item -> match item.node with Op ("spread", [ ys ]) -> inside ?one ~nth:i ys | Op (_, [ x ]) -> [ is_written ?one x ] | _ -> assert false) items)
    | Op ("if", [ test; a; b ]) ->
        side test a @ side (not_ t test) b
    | Op ("call Option.getOr", [ m; other ]) -> held_or 1 m other
    | Op ("call Result.getOr", [ m; other ]) -> held_or 0 m other
    | _ when is_item xs ->
        let rows = match array_of t xs with Some (rows, _) -> rows | None -> assert false in
        each (inside rows) (fun row known -> in_row ~known row)
    | Op ("call Array.map", [ source; f ]) ->
        each (same source) (fun item _ -> match given f [ item ] with Some (value, ty, types) -> [ is_of ?one ty value types ] | None -> unknown ?one [])
    | Op ("call Array.filterMap", [ source; f ]) ->
        (* 25 lines that each have the one before on two sides of an `if` are 2^25 ways to a Some, or to none. *)
        let steps = ref (2 * most_ways) in
        let rec held value known =
          decr steps;
          match value.node with
          | _ when !steps < 0 -> []
          | Op ("if", [ test; a; b ]) -> held a (test :: known) @ held b (not_ t test :: known)
          | Op ("case 0", _) -> []
          | _ -> [ (payload t 1 0 value, tagged t ~two:true 1 value :: known) ]
        in
        let all = each (inside source) (fun item _ ->
            match given f [ item ] with
            | Some (value, ty, types) ->
                let of_item = match look ty with Con (_, [ ty ]) -> ty | _ -> ty in
                List.map (fun (value, known) -> is_of ?one of_item value (known @ types)) (held value [])
            | None -> unknown ?one [])
        in
        if !steps < 0 then too_many ?one at xs else all
    | Op ("call Array.flatten", [ rows ]) -> each (inside rows) (fun row known -> in_row ~known row)
    | Op ("call Array.flatMap", [ source; f ]) ->
        each (inside source) (fun item known ->
            match given f [ item ] with Some (row, _, types) -> List.map (also types) (in_row ~known:(known @ types) row) | None -> unknown ?one [])
    | Op ("call Array.zip", [ a; b ]) ->
        let a = single ?one:(part_of one 0) ~known at a and b = single ?one:(part_of one 1) ~known at b in
        [ is ?one ~whole:false (raw t "tuple" [ a.item; b.item ]) (a.known @ b.known) ]
    | Op ("call Array.enumerate", [ source ]) ->
        let place = match part_of one 0 with Some place -> place | None -> (
          match Hashtbl.find_opt places at with Some place -> place | None -> let place = fresh_term t in Hashtbl.replace places at place; place)
        in
        let known_of_place = [ raw t "≤" [ number t 0; place ]; raw t "<" [ place; length t source ] ] in
        List.map (fun way -> is ?one ~whole:false (raw t "tuple" [ place; way.item ]) (known_of_place @ way.known)) (same ?one:(part_of one 1) source)
    | Op ("call Array.pairs", [ source ]) ->
        let a = single ?one:(part_of one 0) ~known (Place.inside ~nth:0 xs at) source and b = single ?one:(part_of one 1) ~known (Place.inside ~nth:1 xs at) source in
        [ is ?one ~whole:false (raw t "tuple" [ a.item; b.item ]) (a.known @ b.known) ]
    | Op (("call Array.filter" | "call Array.takeWhile"), [ source; f ]) -> elsewhere source ~more:(fun item -> match given f [ item ] with Some (fact, _, types) -> fact :: types | None -> [])
    | Op ("part 0", [ { node = Op ("call Array.partition", [ source; f ]); _ } ]) -> elsewhere source ~more:(fun item -> match given f [ item ] with Some (fact, _, types) -> fact :: types | None -> [])
    | Op ("part 1", [ { node = Op ("call Array.partition", [ source; f ]); _ } ]) -> elsewhere source ~more:(fun item -> match given f [ item ] with Some (fact, _, types) -> not_ t fact :: types | None -> [])
    | Op (("call Array.reverse" | "call Array.sort" | "call Array.sortBy" | "call Array.sortWith" | "call Array.take" | "call Array.drop" | "call Array.takeLast" | "call Array.dropLast"
          | "call Array.distinct" | "call Array.distinctBy" | "call Array.dropWhile" | "call Array.slice" | "call Array.swap" | "rest" | "some of"), source :: _) ->
        elsewhere source
    | Op ("call Array.repeat", [ _; item ]) -> [ is_written ?one item ]
    | Op ("call Array.update", [ source; _; f ]) ->
        let changed item = match given f [ item ] with Some (value, ty, types) -> [ is_of ?one ty value types ] | None -> unknown ?one [] in
        same ?one source @ each (same source) (fun item _ -> changed item)
    | Op ("payload 1 0", [ { node = Op ("call Array.set", [ source; _; item ]); _ } ]) -> same ?one source @ [ is_written ?one item ]
    | Op ("payload 0 0", [ { node = Op ("call Array.tryMap", [ source; f ]); _ } ]) ->
        each (same source) (fun item _ ->
            match given f [ item ] with
            | Some (value, ty, types) -> [ is_of ?one (match look ty with Con (_, ty :: _) -> ty | _ -> ty) (payload t 0 0 value) (tagged t ~two:true 0 value :: types) ]
            | None -> unknown ?one [])
    | Op ("call Array.chunks", [ source; width ]) -> [ some_of ?one source (fun some -> [ filled some; raw t "≤" [ length t some; width ] ]) ]
    | Op ("call Array.windows", [ source; width ]) -> [ some_of ?one source (fun some -> [ equal t ~whole:true (length t some) width ]) ]
    | Op ("call Array.splitWhen", source :: _) -> [ some_of ?one source (fun some -> [ filled some ]) ]
    | Op ("call Array.chunkBy", [ source; key ]) -> grouped ?one ~known at xs source key
    | Op ("call Dict.entries", [ dict ]) -> pairs ?one ~known at ~types:xs.types dict
    (* For `one` the pair that it is a part of: what is known is then known of it, and not only of an item like it. *)
    | Op ("call Dict.keys", [ dict ]) when is_made dict ->
        let one = Option.map (fun key -> raw t "tuple" [ key; fresh_term t ]) one in
        List.map (fun way -> { way with item = part t way.item 0 }) (pairs ?one ~known at ~types:xs.types dict)
    | Op ("call Dict.values", [ dict ]) when is_made dict ->
        let one = Option.map (fun value -> raw t "tuple" [ fresh_term t; value ]) one in
        List.map (fun way -> { way with item = part t way.item 1 }) (pairs ?one ~known at ~types:xs.types dict)
    | Op ("call Set.items", [ set ]) -> of_set ?one ~known at ~types:xs.types set
    | _ -> List.map (fun way -> { way with known = about_item t xs way.item }) (whatever ?one at xs)
  (* The key of an item, and the items that have it: one at least. *)
  and grouped ?one ~known at xs source key =
    let some = some_of_group ?one:(part_of one 1) ~known source in
    let of_key way = match given key [ way.item ] with Some (value, ty, types) -> is ?one:(part_of one 0) ~whole:(is_whole ty) value (way.known @ types) | None -> List.hd (unknown ?one:(part_of one 0) way.known) in
    List.map (fun way -> let key = of_key way in is ?one ~whole:false (raw t "tuple" [ key.item; some.item ]) (key.known @ some.known)) (go ~known (Place.inside xs at) source)
  and some_of_group ?one ~known source =
    let some = match one with Some one -> one | None -> raw t "some of" [ source; fresh_term t ] in
    let all = List.map (fun f -> raw t "call Array.all" [ some; f ]) (true_for known source) in
    { item = some; known = raw t "≤" [ number t 1; length t some ] :: (if one = None then [] else all) }
  (* Was it put together here, so that its keys and values are those of something else? *)
  and is_made dict = match dict.node with
    | Op (("if" | "call Dict.from" | "call Dict.insert" | "call Dict.remove" | "call Dict.mapValues" | "call Dict.merge" | "call Dict.zip" | "call Array.groupBy" | "call Array.frequencies"), _) -> true
    | _ -> false
  (* The entries of a Dict. Two keys that are equal are the same value, since neither F64 nor a type with its own = can be one. Else insert, which keeps the old key with the new value, would
     need a way of its own, and so would from, merge and zip. *)
  and pairs ?one ~known at ~types dict =
    let own_types = List.filteri (fun i _ -> i < 2) (if dict.types = [] || not (is_made dict) then types else dict.types) in
    let tuple a b known = is ?one ~whole:false (raw t "tuple" [ a; b ]) known in
    (* As in `made`. Of what changes a Dict nobody asks at which place an entry stood before. *)
    let below = Place.inside dict at in
    (* These two have two Dicts in them, each of which can have two again. *)
    let has_two = match dict.node with Op (("if" | "call Dict.merge"), _) -> decr left; true | _ -> false in
    match dict.node with
    | _ when has_two && !left < 0 -> List.map (fun way -> tuple (part t way.item 0) (part t way.item 1) []) (too_many ?one at dict)
    | Op ("if", [ test; a; b ]) ->
        let side test dict = List.map (also [ test ]) (pairs ?one ~known:(test :: known) at ~types dict) in
        side test a @ side (not_ t test) b
    | Op ("call Dict.from", [ source ]) -> go ?one ~known below source
    | Op ("call Dict.insert", [ dict; key; value ]) -> pairs ?one ~known below ~types:own_types dict @ [ tuple key value [] ]
    | Op ("call Dict.remove", [ dict; _ ]) -> pairs ?one ~known below ~types:own_types dict
    | Op ("call Dict.merge", [ a; b ]) -> pairs ?one ~known below ~types:own_types a @ pairs ?one ~known (Place.inside ~nth:1 dict at) ~types:own_types b
    | Op ("call Dict.mapValues", [ dict; f ]) ->
        let one_of way =
          let value = match given f [ part t way.item 1 ] with
            | Some (value, ty, types) -> is ?one:(part_of one 1) ~whole:(is_whole ty) value types
            | None -> List.hd (unknown ?one:(part_of one 1) []) in
          tuple (part t way.item 0) value.item (way.known @ value.known)
        in
        List.map one_of (pairs ?one:None ~known at ~types:own_types dict)
    | Op ("call Dict.zip", [ keys; values ]) ->
        let a = single ?one:(part_of one 0) ~known below keys and b = single ?one:(part_of one 1) ~known below values in
        [ tuple a.item b.item (a.known @ b.known) ]
    | Op ("call Array.groupBy", [ source; key ]) -> grouped ?one ~known at dict source key
    | Op ("call Array.frequencies", [ source ]) ->
        let count = match part_of one 1 with Some count -> count | None -> fresh_term t in
        List.map (fun way -> tuple way.item count (raw t "≤" [ number t 1; count ] :: way.known)) (go ?one:(part_of one 0) ~known below source)
    | _ ->
        (* Whatever is known of its keys, and of its values. *)
        let column name i =
          let one = match part_of one i with Some one -> one | None -> fresh_term t in
          let facts f = match given f [ one ] with Some (fact, _, types) -> fact :: types | None -> [] in
          (one, List.concat_map facts (true_for known (raw t ~types:own_types ("call Dict." ^ name) [ dict ])))
        in
        let key, of_key = column "keys" 0 and value, of_value = column "values" 1 in
        [ tuple key value (of_key @ of_value) ]
  and of_set ?one ~known at ~types set =
    let below nth = Place.inside ~nth set at in
    let part_of_it nth set = of_set ?one ~known (below nth) ~types set in
    match set.node with
    | Op ("call Set.from", [ source ]) -> go ?one ~known (below 0) source
    | Op ("call Set.insert", [ set; item ]) -> part_of_it 0 set @ [ is_written ?one item ]
    | Op (("call Set.remove" | "call Set.intersection" | "call Set.difference"), set :: _) -> part_of_it 0 set
    | Op ("call Set.union", _) when decr left; !left < 0 -> too_many ?one at set
    | Op ("call Set.union", [ a; b ]) -> part_of_it 0 a @ part_of_it 1 b
    | _ ->
        let all = whatever ?one at set and facts = true_for known (raw t ~types "call Set.items" [ set ]) in
        List.map (fun way -> { way with known = List.concat_map (fun f -> match given f [ way.item ] with Some (fact, _, types) -> fact :: types | None -> []) facts }) all
  in
  (go ?one ~known:[] Place.any xs, fun () -> single ?one ~known:[] Place.any xs)

(* An item of this array, whichever it is, and what is known of it. *)
let any_item t ~every xs = let way = snd (ways t ~every xs) () in (way.item, way.known)

(* ---- what is known at a place ---- *)

(* The sum is at most 0, if all of `unless` is false. *)
type fact = { sum : sum; unless : term list }

and bound = { near : term; far : term; less : bool; only_if_not : term list }

module Runs = Map.Make (struct type t = int list let compare = List.compare Int.compare end)

type facts = {
  low : int Ids.t; (* 3 ≤ n, whatever else is true *)
  high : int Ids.t;
  over : fact list Ids.t; (* all others, for each term that they have a positive number of times *)
  under : fact list Ids.t; (* and a negative one *)
  closest : fact Runs.t; (* of those without a condition, for each a - b that they are about *)
  known : (bool * term list) list Ids.t; (* of terms that are true or false, unless one of these is true *)
  (* a ≤ b, or a < b if `less`, for a and for b. All numbers that are written out stand under -1. *)
  above : bound list Ids.t;
  below : bound list Ids.t;
  (* Of which terms everything has been said that is always true, and how deep in others they stood then: see `learn`. *)
  learned : int Ids.t;
  ran : int Ids.t; (* and what is true because the program has worked them out *)
  perhaps : int Runs.t; (* and only if others are false: the term, then those *)
  noted : int Runs.t; (* what is true only if others are false: the term, then those *)
  every : (term * term list) list Ids.t; (* for an array: the functions that are true for each item, unless one of these is true *)
  skipped : term list; (* these are true as well, but were too much to take in *)
  passed : (term * int) list; (* what had to be true to come by each exit on the way here, the last one first, and out of how many branches: see `behind_both` *)
  never : bool; (* this place is not reached *)
}

let nothing = { low = Ids.empty; high = Ids.empty; over = Ids.empty; under = Ids.empty; closest = Runs.empty; known = Ids.empty; above = Ids.empty; below = Ids.empty; learned = Ids.empty; ran = Ids.empty; perhaps = Runs.empty; noted = Runs.empty; every = Ids.empty; skipped = []; passed = []; never = false }

(* `known`: what is true there as well. *)
let every_of t facts ~known xs =
  let has truth term = match Ids.find_opt term.id facts.known with Some found -> List.mem (truth, []) found | None -> false in
  let seen = Hashtbl.create 8 in
  let rec is_false term =
    kept seen term @@ fun () ->
    has false term
    || (match term.node with Op ("not", [ x ]) -> has true x | Op ("or", [ a; b ]) -> is_false a && is_false b | Op ("false", _) -> true | _ -> false)
    || (known <> [] && let other = not_ t term in List.exists (fun fact -> fact.id = other.id) known)
  in
  List.filter_map (fun (f, unless) -> if List.for_all is_false unless then Some f else None) (Option.value ~default:[] (Ids.find_opt xs.id facts.every))

let of_item t ~every term =
  match array_of t term with
  | Some (xs, only_if) when is_item term -> ( match fst (ways t ~every ~one:term xs) with [ way ] -> List.map (or_ t (not_ t only_if)) way.known | _ -> [])
  | _ -> []

let scaled k sum = { rest = k * sum.rest; parts = Ids.map (fun n -> k * n) sum.parts }
let added a b = { rest = a.rest + b.rest; parts = Ids.union (fun _ a b -> if a + b = 0 then None else Some (a + b)) a.parts b.parts }

(* m × a - n × b *)
let combined m a n b =
  let one _ x y = match (m * Option.value ~default:0 x) - (n * Option.value ~default:0 y) with 0 -> None | k -> Some k in
  { rest = (m * a.rest) - (n * b.rest); parts = Ids.merge one a.parts b.parts }

let less_by a b = combined 1 a 1 b
let more n sum = { sum with rest = sum.rest + n }

(* Two such numbers multiplied, and two of those added, still fit into 63 bits. So a sum has to be small before it is multiplied or compared. *)
let is_small sum = abs sum.rest < most && Ids.for_all (fun _ n -> abs n < 1 lsl 20) sum.parts

let width sum = Ids.cardinal sum.parts

let rec sum_of t term =
  kept t.sums term @@ fun () ->
  let alone = { rest = 0; parts = Ids.singleton term.id 1 } in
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

let having facts id n = Option.value ~default:[] (Ids.find_opt id (if n > 0 then facts.over else facts.under))

let rec gcd a b = if b = 0 then abs a else gcd b (a mod b)

let add_fact facts fact =
  let sum = fact.sum in
  if not (is_small sum) then facts
  else if Ids.is_empty sum.parts then if sum.rest > 0 && fact.unless = [] then { facts with never = true } else facts
  else
    (* 2 × n + 3 ≤ 0 is n + 2 ≤ 0 for whole numbers. *)
    let by = Ids.fold (fun _ n by -> gcd n by) sum.parts 0 in
    let sum = if by = 1 then sum else { rest = -(if sum.rest <= 0 then -sum.rest / by else -((sum.rest + by - 1) / by)); parts = Ids.map (fun n -> n / by) sum.parts } in
    match if fact.unless = [] && width sum = 1 then Some (Ids.choose sum.parts) else None with
    | Some (id, n) ->
        let best choose all bound = Ids.update id (function Some old -> Some (choose old bound) | None -> Some bound) all in
        let facts = if n > 0 then { facts with high = best min facts.high (-sum.rest) } else { facts with low = best max facts.low sum.rest } in
        let is_empty = match (Ids.find_opt id facts.low, Ids.find_opt id facts.high) with Some low, Some high -> low > high | _ -> false in
        if is_empty then { facts with never = true } else facts
    | None -> (
        (* a + 1 ≤ b takes the place of a ≤ b, or a function that asks for the same again and again would have ever more to look at. *)
        let about = if fact.unless = [] then Ids.fold (fun id n about -> id :: n :: about) sum.parts [] else [] in
        let old = Runs.find_opt about facts.closest and fact = { fact with sum } in
        match old with
        | Some old when old.sum.rest >= sum.rest -> facts
        | _ ->
            let put id n (over, under) =
              let others all = let others = Option.value ~default:[] all in match old with Some old -> List.filter (( != ) old) others | None -> others in
              let change = Ids.update id (fun all -> Some (fact :: others all)) in
              if n > 0 then (change over, under) else (over, change under)
            in
            let over, under = Ids.fold put sum.parts (facts.over, facts.under) in
            { facts with over; under; closest = (if about = [] then facts.closest else Runs.add about fact facts.closest) })

let key term = match term.node with Real _ -> -1 | _ -> term.id

let add_float facts ~less only_if_not a b =
  let put near far all = Ids.update (key near) (fun others -> Some ({ near; far; less; only_if_not } :: Option.value ~default:[] others)) all in
  { facts with above = put a b facts.above; below = put b a facts.below }

(* All terms in it, the inner ones first, each with: is it new, and when has the program worked it out? If n > 0 ∧ half(n) > 3 is false, half was only called
   if n > 0, so what it ensures says nothing otherwise. `ran`: None if nobody knows, or what has to be false. *)
let inside t facts ~depth ~ran term =
  let is_said found = match found with Some before -> before <= depth | None -> false in
  let rec go ran (facts, found) term =
    let is_new = not (is_said (Ids.find_opt term.id facts.learned)) in
    let run unless = term.id :: List.map (fun one -> one.id) unless in
    let ran = match ran with Some unless when is_said (Ids.find_opt term.id facts.ran) || (unless <> [] && is_said (Runs.find_opt (run unless) facts.perhaps)) -> None | _ -> ran in
    spend t 1;
    if ran = None && not is_new then (facts, found)
    else
      let facts = if is_new then { facts with learned = Ids.add term.id depth facts.learned } else facts in
      let facts =
        match ran with
        | None -> facts
        | Some [] -> { facts with ran = Ids.add term.id depth facts.ran }
        | Some unless -> { facts with perhaps = Runs.add (run unless) depth facts.perhaps }
      in
      (* More than three around it: then it counts as not worked out. 40 lines with an `if` are 2^40 ways to get there, and would use up the steps. *)
      let only_if test = match ran with Some unless when List.compare_length_with unless 3 < 0 -> Some (not_ t test :: unless) | _ -> None in
      let all parts = let facts, found = List.fold_left (fun state (ran, part) -> go ran state part) (facts, found) parts in (facts, (term, is_new, ran) :: found) in
      match term.node with
      (* What it takes along was worked out in front of it, but its parts are no values that somebody asked for. *)
      | Op (name, _) when String.starts_with ~prefix:"↦" name -> (facts, found)
      | Op ("and", [ a; b ]) -> all [ (ran, a); (only_if a, b) ]
      | Op ("or", [ a; b ]) -> all [ (ran, a); (only_if (not_ t a), b) ]
      | Op ("if", [ test; a; b ]) -> all [ (ran, test); (only_if test, a); (only_if (not_ t test), b) ]
      (* A table can have 10,000 items. One that matters stands in the question as well, and is looked at there. *)
      | Op ("array", items) when List.compare_length_with items 100 > 0 -> all []
      | Op (_, parts) -> all (List.map (fun part -> (ran, part)) parts)
      (* Nothing is known of a name but the rule of its type. *)
      | Own _ when Hashtbl.mem t.rules term.id -> all []
      | _ -> (facts, found)
  in
  let facts, found = go ran (facts, []) term in
  (facts, List.rev found)

(* i = 0 ∨ i = 2 ∨ i = 3: i, 0 and 3. *)
let rec smallest_and_largest term =
  match term.node with
  | Op ("i=", ([ { node = Number n; _ }; x ] | [ x; { node = Number n; _ } ])) -> Some (x, n, n)
  | Op ("or", [ a; b ]) -> (
      match smallest_and_largest b with
      | Some (x, n, m) when n = m -> ( match smallest_and_largest a with Some (y, low, high) when x.id = y.id -> Some (x, min low n, max high n) | _ -> None)
      | _ -> None)
  | _ -> None

(* The term is true, unless one of these is. `ran`: the program has worked it out; else it only follows from arithmetic. *)
let rec assume ?(depth = 0) ?(ran = true) ?(unless = []) t facts term =
  note ~depth ~ran t unless (learn ~depth ~ran:(if ran then Some unless else None) t facts term) term

(* The terms in it are known already. *)
and note ~depth ~ran t unless facts term =
  spend t (1 + List.length unless);
  let key = if unless = [] then [] else term.id :: List.map (fun one -> one.id) unless in
  if key <> [] && Runs.mem key facts.noted then facts
  else
    let facts = if key = [] then facts else { facts with noted = Runs.add key 0 facts.noted } in
    let note = note ~depth ~ran t in
    let known facts truth term =
      let others = Option.value ~default:[] (Ids.find_opt term.id facts.known) in
      if unless = [] && List.mem (truth, []) others then facts
      else { facts with known = Ids.add term.id ((truth, unless) :: others) facts.known; never = facts.never || (unless = [] && List.mem (not truth, []) others) }
    in
    let rec at_most facts sum =
      spend t (width sum);
      if not (is_small sum) then facts
      else
      (* 1 ≤ max(0, n) is 1 ≤ n: so much is known of n if drop(xs, n) has an item. *)
      let other id n facts =
        match (Hashtbl.find t.numbered id).node with
        | Op (name, [ a; b ]) when (name = "max" && n < 0) || (name = "min" && n > 0) ->
            let instead x = added { sum with parts = Ids.remove id sum.parts } (scaled n (sum_of t x)) in
            let is_wrong sum = Ids.is_empty sum.parts && sum.rest > 0 in
            if is_wrong (instead a) then at_most facts (instead b) else if is_wrong (instead b) then at_most facts (instead a) else facts
        | _ -> facts
      in
      Ids.fold other sum.parts (add_fact facts { sum; unless })
    in
    let sum = sum_of t in
    match term.node with
    | Op ("true", _) -> facts
    | Op ("false", _) -> if unless = [] then { facts with never = true } else facts
    | Op ("and", [ a; b ]) -> note unless (note unless facts a) b
    | Op ("or", [ a; b ]) ->
        let facts = match smallest_and_largest term with Some (x, low, high) -> at_most (at_most facts (less_by (sum (number t low)) (sum x))) (less_by (sum x) (sum (number t high))) | None -> facts in
        note (a :: unless) (note (b :: unless) facts a) b
    | Op ("≤", [ a; b ]) -> at_most facts (less_by (sum a) (sum b))
    | Op ("<", [ a; b ]) -> at_most facts (more 1 (less_by (sum a) (sum b)))
    | Op ("i=", [ a; b ]) -> known (at_most (at_most facts (less_by (sum a) (sum b))) (less_by (sum b) (sum a))) true term
    (* a < b or b < a *)
    | Op ("not", [ ({ node = Op ("i=", [ a; b ]); _ } as same) ]) ->
        let less a b facts = add_fact facts { sum = more 1 (less_by (sum a) (sum b)); unless = raw t "<" [ b; a ] :: unless } in
        known (less a b (less b a facts)) false same
    | Op ("f≤", [ a; b ]) -> add_float facts ~less:false unless a b
    | Op ("f<", [ a; b ]) -> add_float facts ~less:true unless a b
    | Op ("=", [ a; b ]) ->
        let facts = known facts true term in
        let la = length t a and lb = length t b in
        let facts = add_float (add_float facts ~less:false unless a b) ~less:false unless b a in
        (* Two arrays or texts; for anything else its length is a word without a meaning. *)
        let has_length x = match x.node with Op ("length", _) -> false | _ -> true in
        if has_length la || has_length lb then assume ~depth ~ran ~unless t facts (equal t ~whole:true la lb) else facts
    | Op ("not", [ term ]) -> known facts false term
    | Op ("call Array.all", [ xs; f ]) when not (List.exists (fun (g, others) -> g == f && (others = [] || List.equal ( == ) others unless)) (Option.value ~default:[] (Ids.find_opt xs.id facts.every))) ->
        let facts = known { facts with every = Ids.update xs.id (fun others -> Some ((f, unless) :: Option.value ~default:[] others)) facts.every } true term in
        (* An item may have been taken in front of this. *)
        let again id _ facts =
          let item = Hashtbl.find t.numbered id in
          if is_item item then List.fold_left (assume ~depth:(depth + 1) t) facts (of_item t ~every:(every_of t facts) item) else facts
        in
        if depth > 3 || unless <> [] then facts else Ids.fold again facts.ran facts
    | _ -> known facts true term

(* What is true of the terms in it, whatever else is known. `depth`: what is said about a term has other terms in it, and so on, but not without an end.
   A term that has only been met deep in others is looked at again where it stands alone, or an earlier line would decide what is known of it here. *)
and learn ?(ran = Some []) ~depth t facts term =
  if depth > 3 then facts
  else
    let facts, found = inside t facts ~depth ~ran term in
    let one facts (term, is_new, ran) =
      let facts = if is_new then List.fold_left (fun facts (unless, fact) -> assume ~depth:(depth + 1) ~ran:false ~unless t facts fact) facts (always t term @ t.about_loop term) else facts in
      match ran with Some unless -> List.fold_left (assume ~depth:(depth + 1) ~unless t) facts (if_it_ran t term @ of_item t ~every:(every_of t facts) term) | None -> facts
    in
    List.fold_left one facts found

(* Each with what has to be false for it. The other way round, that a < b if max(a, b) is not a, is left out: it says something about a and b, and
   160 lines with a max(i, …) would be 160 ways to begin a proof about i. *)
and always t term =
  let zero = number t 0 in
  let is_false test = match test.node with Op ("<", [ { node = Number a; _ }; { node = Number b; _ } ]) -> a >= b | _ -> false in
  let unless tests fact = (List.filter (fun test -> not (is_false test)) tests, fact) in
  let le a b = raw t "≤" [ a; b ] and lt a b = raw t "<" [ a; b ] in
  let all = List.map (fun fact -> ([], fact)) in
  match term.node with
  (* `number` and `number_of_64` make these. How large it is nobody knows any more. *)
  | Op (name, []) when String.starts_with ~prefix:"large " name ->
      all [ (if name.[6] = '-' then le term (number t (-far)) else le (number t far) term) ]
  | Op ("length", [ x ]) -> (
      all @@ le zero term
      ::
      (match x.node with
      | Op ("call String.split", _) -> [ lt zero term ]
      | Op (name, xs :: _) when String.starts_with ~prefix:"call " name && List.mem (String.sub name 5 (String.length name - 5)) not_longer -> [ le term (length t xs) ]
      | _ -> []))
  | Op ("//", [ a; { node = Number n; _ } ]) when n > 0 && n < 1 lsl 20 ->
      let floor = raw t "*" [ number t n; term ] in
      all [ le floor a; le a (plus t floor (number t (n - 1))) ]
  | Op ("//", [ a; b ]) -> [ unless [ lt a zero; lt b (number t 1) ] (le zero term); unless [ lt a zero; lt b (number t 1) ] (le term a) ]
  | Op ("call I64.quotient", [ a; b ]) -> [ unless [ lt a zero; lt b (number t 1) ] (le zero term); unless [ lt a zero; lt b (number t 1) ] (le term a) ]
  | Op ("call I64.modulo", [ _; { node = Number n; _ } ]) when n > 0 -> all [ le zero term; lt term (number t n) ]
  | Op ("call I64.modulo", [ _; b ]) -> [ unless [ lt b (number t 1) ] (le zero term); unless [ lt b (number t 1) ] (lt term b) ]
  | Op ("call I64.remainder", [ a; b ]) -> [ unless [ lt a zero ] (le zero term); unless [ lt b (number t 1) ] (lt term b) ]
  | Op ("*", [ a; b ]) when a.id = b.id -> all [ le zero term ]
  | Op ("*", [ a; b ]) ->
      let one = number t 1 in
      [ unless [ lt a zero; lt b zero ] (le zero term); unless [ lt a zero; lt b one ] (le a term); unless [ lt a one; lt b zero ] (le b term) ]
  | Op ("columns", _) -> all [ le zero term ]
  | Op ("call I64.abs", [ a ]) -> all [ le zero term; le a term; le (minus t zero a) term ]
  | Op ("min", [ a; b ]) -> all [ le term a; le term b ] @ [ unless [ lt b a ] (le a term); unless [ lt a b ] (le b term) ]
  | Op ("max", [ a; b ]) -> all [ le a term; le b term ] @ [ unless [ lt a b ] (le term a); unless [ lt b a ] (le term b) ]
  | Op ("float", [ a ]) -> [ unless [ lt a zero ] (raw t "f≤" [ real t 0.0; term ]); unless [ lt a (number t 1) ] (raw t "f<" [ real t 0.0; term ]) ]
  | Op ("call F64.abs", [ a ]) -> all [ raw t "f≤" [ real t 0.0; term ]; raw t "f≤" [ a; term ] ]
  | Op ("any ×", [ a; b ]) when a.id = b.id -> all [ raw t "f≤" [ real t 0.0; term ] ]
  (* Of two F64 that are not below zero; of a type with a × of its own it says that 0.0 is below a record, and no record is ever compared with that. What gets too large stops, and a division by zero too. *)
  | Op (("any +" | "any ×" | "any ÷"), [ a; b ]) -> let below x = raw t "f<" [ x; real t 0.0 ] in [ unless [ below a; below b ] (raw t "f≤" [ real t 0.0; term ]) ]
  | Op ("call Array.count", [ xs; _ ]) -> all [ le zero term; le term (length t xs) ]
  | _ -> []

and if_it_ran t term =
  let own = match Hashtbl.find_opt t.rules term.id with Some rules -> Lazy.force rules | None -> [] in
  own
  @
  match term.node with
  (* Only a Some has this. *)
  | Op ("payload 1 0", [ { node = Op (("call Array.indexOf" | "call Array.findIndex"), xs :: _); _ } ]) -> [ raw t "≤" [ number t 0; term ]; raw t "<" [ term; length t xs ] ]
  | Op (name, values) when String.starts_with ~prefix:"call " name -> ensured t term (t.find (String.sub name 5 (String.length name - 5))) values
  (* days: Array Day ← …, at the left edge of a file. *)
  | Op (name, []) when String.starts_with ~prefix:"constant " name -> (
      match Hashtbl.find_opt t.constants (String.sub name 9 (String.length name - 9)) with
      | Some { e = Keeps { own; limits; _ }; pos; _ } ->
          t.looked pos.file;
          List.map (fun (c : condition) -> value_of t (Names.singleton own term) (expression ~asks:(fun _ -> false) c.test)) limits
      | _ -> [])
  | _ -> []

and is_about t promise result =
  let fitting = List.fold_left (fun all pattern -> and_ t all (fits t pattern result)) (yes t) promise.fits in
  List.fold_left (fun all pattern -> and_ t all (not_ t (fits t pattern result))) fitting promise.unless

(* What the function ensures of this result. An ensures is checked in each call, and a length or limit is proven at each end of the function, so behind the call it is true. *)
and ensured t result f values =
  if f.ensures = [] || List.compare_lengths f.params values <> 0 then []
  else (
    t.looked f.at.file;
    let env = List.fold_left2 (fun env (pattern, _) value -> bind t env pattern value) (of_types f result.types) f.params values in
    let one (promise : promise) =
      let env = List.fold_left (fun env pattern -> bind t env pattern result) env promise.fits in
      or_ t (not_ t (is_about t promise result)) (term t env promise.holds.test)
    in
    List.map one f.ensures)

(* ---- does it follow? ---- *)

(* What is known, and what was asked there already: is this false, with so many others behind it, and with so many facts added up? *)
type place = { facts : facts; asked : (int * int * int, bool) Hashtbl.t }

(* fold(xs, start, f) and iterate(start, n, f), or a part of what they give: what the state is at first, what makes the next one of it, and of what it gets an item each time. *)
let rec loop_in ?(parts = []) whole =
  match whole.node with
  | Op ("call Array.fold", [ xs; start; f ]) -> Some (start, f, [ xs ], parts)
  | Op ("call .iterate", [ start; _; f ]) -> Some (start, f, [], parts)
  | Op (name, [ whole ]) when String.starts_with ~prefix:"part " name -> loop_in whole ~parts:(int_of_string (String.sub name 5 (String.length name - 5)) :: parts)
  | _ -> None

(* One step of it, from this state on: the next one, and what is known then. *)
let step_of t ~every f xs state =
  match Hashtbl.find_opt t.gives f.id with
  | Some f when List.compare_length_with f.takes (1 + List.length xs) = 0 ->
      let items, known = List.split (List.map (any_item t ~every) xs) in
      let values = state :: items in
      let types = List.concat (List.map2 (typed t) values f.takes) in
      let next = f.of_these values in
      Some (next, List.concat known @ types @ typed t next f.result)
  | _ -> None

let at facts = { facts; asked = Hashtbl.create 8 }

let places_in t goal =
  let places = Hashtbl.create 64 in
  let rec go term =
    if not (Hashtbl.mem places term.id) then (
      spend t 1;
      Hashtbl.add places term.id (Hashtbl.length places);
      match term.node with Op (_, parts) -> List.iter go parts | _ -> ())
  in
  go goal;
  places

(* The one first that stands first in the question. *)
let as_asked t found =
  if List.compare_length_with found 2 < 0 then found
  else
    let places = Lazy.force t.places in
    let place (term, _, _, _, _) = (Option.value ~default:max_int (Hashtbl.find_opt places term.id), term.rank, term.id) in
    List.sort (fun a b -> compare (place a) (place b)) found

(* A proof starts at the question and looks only at facts that share a number with what is left of it. So it does not matter how much else is known.
   `depth`: how often a fact may count only because something else was shown to be false. *)
let rec holds ~splits ~depth ~ran t place goal =
  let facts = place.facts in
  spend t 1;
  facts.never
  || is_known ~depth t place goal true
  ||
  let sum = sum_of t in
  let at_most = at_most ~splits ~depth t place and holds = holds ~splits ~depth ~ran t in
  (* The second one is only worked out behind the first. *)
  let behind first b = let facts = assume ~ran t facts first in at (if splits = 0 then facts else learn ~ran:(if ran then Some [] else None) ~depth:0 t facts b) in
  match goal.node with
  | Op ("true", _) -> true
  | Op ("and", [ a; b ]) -> holds place a && holds (behind a b) b
  | Op ("or", [ a; b ]) -> holds place a || holds (behind (not_ t a) b) b
  | Op ("≤", [ a; b ]) -> at_most (less_by (sum a) (sum b))
  | Op ("<", [ a; b ]) -> at_most (more 1 (less_by (sum a) (sum b)))
  | Op ("i=", [ a; b ]) -> at_most (less_by (sum a) (sum b)) && at_most (less_by (sum b) (sum a))
  | Op ("f≤", [ a; b ]) -> float_follows ~depth t place ~strict:false a b
  | Op ("f<", [ a; b ]) -> float_follows ~depth t place ~strict:true a b || (float_follows ~depth t place ~strict:false a b && is_known ~depth t place (equal t ~whole:false a b) false)
  | Op ("not", [ x ]) -> (
      is_known ~depth t place x false
      || match x.node with
         | Op ("i=", [ a; b ]) -> at_most (more 1 (less_by (sum a) (sum b))) || at_most (more 1 (less_by (sum b) (sum a)))
         | Op ("=", [ a; b ]) -> float_follows ~depth t place ~strict:true a b || float_follows ~depth t place ~strict:true b a
         | _ -> false)
  (* Is it true for an item, whichever that is? What is known of the items comes from another function, x ↦ x > 0 or .isGood, and that this one looks like it says nothing. *)
  | Op ("call Array.all", [ xs; f' ]) -> (
      match Hashtbl.find_opt t.gives f'.id with
      | Some f ->
          let good way =
            let goal = f.of_these [ way.item ] in
            let facts = List.fold_left (assume ~ran t) facts way.known in
            holds (at (learn ~ran:(if ran then Some [] else None) ~depth:0 t facts goal)) goal
          in
          let every = every_of t facts in
          let all value = raw t ~types:goal.types "call Array.all" [ value; f' ] in
          (* fold(xs, [], (kept, x) ↦ …): it is true of the first state, and if it is true of a state then of the next one too. *)
          let by_loop () =
            match loop_in xs with
            | Some (start, step, sources, parts) -> (
                let along value = List.fold_left (part t) value parts and state = fresh_term t in
                holds place (all (along start))
                && match step_of t ~every step sources state with
                   | Some (next, known) ->
                       let goal = all (along next) in
                       holds (at (learn ~ran:(if ran then Some [] else None) ~depth:0 t (List.fold_left (assume ~ran t) facts (known @ [ all (along state) ])) goal)) goal
                   | None -> false)
            | None -> false
          in
          by_loop () || List.for_all good (fst (ways t ~every xs))
      | None -> false)
  | _ -> false

and is_known ~depth t place term truth =
  List.exists (fun (found, unless) -> found = truth && all_false ~depth t place unless) (Option.value ~default:[] (Ids.find_opt term.id place.facts.known))

and all_false ~depth t place terms =
  let is_false term =
    spend t 1;
    let key = (term.id, depth, t.longest) in
    match Hashtbl.find_opt place.asked key with
    | Some found -> found
    | None ->
        let found = holds ~splits:0 ~depth:(depth - 1) ~ran:false t place (not_ t term) in
        Hashtbl.replace place.asked key found;
        found
  in
  terms = [] || (depth > 0 && List.for_all is_false terms)

(* Is the sum at most 0? Takes a term out of it by adding a multiple of something known, again and again. The sum is a whole number: if it were
   more than 0, m times the sum would be at least m. So it is enough that m times the sum is at most m - 1. *)
and follows ~depth t place sum =
  let cut = ref false in
  (* Sums from which nothing was found, with so many facts more. *)
  let tried = Hashtbl.create 16 in
  let facts = place.facts in
  let limit id n = Ids.find_opt id (if n > 0 then facts.high else facts.low) in
  (* The largest that it can be if only one number is looked at at a time: 3 - length(a) is at most 3. That needs no search. *)
  let largest sum =
    let one id n rest = match (rest, limit id n) with Some rest, Some bound when abs (rest + (n * bound)) < 1 lsl 60 -> Some (rest + (n * bound)) | _ -> None in
    Ids.fold one sum.parts (Some sum.rest)
  in
  (* `unless`: what the last fact needs to be false. *)
  let rec go left unless sum =
    spend t (1 + width sum);
    if not (is_small sum) then false
    else if match largest sum with Some n -> n <= 0 | None -> false then all_false ~depth t place unless
    else if Ids.is_empty sum.parts then false
    else if left = 0 then (cut := true; false)
    else
      let key = (sum.rest, Ids.bindings sum.parts) in
      match Hashtbl.find_opt tried key with
      | Some more when more >= left -> false
      | _ ->
          let all = List.map (fun (id, n) -> (id, n, having facts id n)) (Ids.bindings sum.parts) in
          (* Each without a limit has to go some time, and the one with the fewest ways first is mostly right. But 2q ≤ a + b and a < b show q < b only if
             q goes first: half of a whole number is lost otherwise. *)
          let first (a, n, xs) (b, m, ys) =
            let or_ other order = if order <> 0 then order else other () in
            let rank id = (Hashtbl.find t.numbered id).rank in
            Bool.compare (limit a n <> None) (limit b m <> None)
            |> or_ (fun () -> List.compare_lengths xs ys)
            |> or_ (fun () -> Int.compare (rank a) (rank b))
            |> or_ (fun () -> Int.compare a b)
          in
          let take (id, n, _) fact =
            (fact.unless = [] || depth > 0)
            &&
            let m = Ids.find id fact.sum.parts in
            let by = gcd n m in
            let n = abs n / by and m = abs m / by in
            spend t (width fact.sum);
            go (left - 1) fact.unless (more (1 - m) (combined m sum n fact.sum))
          in
          List.for_all (fun (id, n, ways) -> ways <> [] || limit id n <> None) all
          && all_false ~depth t place unless
          && (List.exists (fun ((_, _, ways) as one) -> List.exists (take one) ways) (List.sort first all) || (Hashtbl.replace tried key left; false))
  in
  (* The short proofs first, or one that needs two facts could come behind thousands that lead nowhere. *)
  let rec with_at_most n =
    cut := false;
    go n [] sum || (if !cut && n = 6 then t.is_cut <- true; !cut && n < t.longest && with_at_most (n + 1))
  in
  with_at_most 1

(* min(a, b) is one of the two, and so is the value of an `if`: then it has to be true for both. *)
and at_most ~splits ~depth t place sum =
  let two (id, n) =
    let term = Hashtbl.find t.numbered id in
    match term.node with
    | Op ("if", [ test; a; b ]) -> Some (term, n, test, a, b)
    | Op ("min", [ a; b ]) when n < 0 -> Some (term, n, raw t "≤" [ a; b ], a, b)
    | Op ("max", [ a; b ]) when n > 0 -> Some (term, n, raw t "≤" [ b; a ], a, b)
    | Op ("call Option.getOr", [ x; other ]) -> Some (term, n, tagged t ~two:true 1 x, payload t 1 0 x, other)
    | Op ("call Result.getOr", [ x; other ]) -> Some (term, n, tagged t ~two:true 0 x, payload t 0 0 x, other)
    | _ -> None
  in
  match if splits = 0 || not (is_small sum) then [] else as_asked t (List.filter_map two (Ids.bindings sum.parts)) with
  | [] -> follows ~depth t place sum
  | (term, n, test, a, b) :: _ ->
      let instead x = added { sum with parts = Ids.remove term.id sum.parts } (scaled n (sum_of t x)) in
      let one test x =
        let facts = assume t place.facts test and sum = instead x in
        if splits = 1 && List.exists (fun part -> two part <> None) (Ids.bindings sum.parts) then t.is_cut <- true;
        facts.never || at_most ~splits:(splits - 1) ~depth t (at (learn ~depth:0 t facts x)) sum
      in
      one test a && one (not_ t test) b

(* Is there a way from a to b over things known? It starts at the end that is no number written out: about 0.0 something is known of everything. *)
and float_follows ~depth t place ~strict a b =
  let up = match a.node with Real _ -> false | _ -> true in
  let start, goal, facts = if up then (a, b, place.facts.above) else (b, a, place.facts.below) in
  let on_the_way x y = if up then x <= y else y <= x in
  let seen = Hashtbl.create 16 in
  let rec go strict from =
    Hashtbl.replace seen (from.id, strict) ();
    let is_there = if from.id = goal.id then not strict else match (from.node, goal.node) with Real x, Real y -> on_the_way x y (* and not the same *) | _ -> false in
    let over one =
      spend t 1;
      let is_next, less = match (from.node, one.near.node) with Real x, Real y -> (on_the_way x y, one.less || x <> y) | _ -> (true, one.less) in
      let strict = strict && not less in
      is_next && (not (Hashtbl.mem seen (one.far.id, strict))) && all_false ~depth t place one.only_if_not && go strict one.far
    in
    is_there || List.exists over (Option.value ~default:[] (Ids.find_opt (key from) facts))
  in
  go strict start

type verdict = Proven | Unsaid (* by anything that is known here *) | Too_much (* to work out, so nobody knows *)

(* For a term or a fact, and for a question. *)
let enough = 20_000

(* Do they have a name or a call in common? *)
let share a b =
  let rec go seen term = if Hashtbl.mem seen term.id then () else (Hashtbl.replace seen term.id (); match term.node with Op (_, parts) -> List.iter (go seen) parts | _ -> ()) in
  let inside terms = let seen = Hashtbl.create 64 in List.iter (go seen) terms; seen in
  let is_unknown term = match term.node with Number _ | Real _ | Op (_, []) -> false | _ -> true in
  let rec any seen others term = is_unknown term && Hashtbl.mem others term.id || (not (Hashtbl.mem seen term.id)) && (Hashtbl.replace seen term.id (); match term.node with Op (_, parts) -> List.exists (any seen others) parts | _ -> false) in
  any (Hashtbl.create 64) (inside b) a

(* First what is cheap, and mostly enough: few facts, and none that has a condition. The second one without splitting: length(take(xs, k)) ≤ k needs max(0, k) = k, and a k that is an `if` is lost
   as soon as it is split. Each try has its own steps, so that one that leads nowhere
   does not use up those of the next one. *)
let proven t facts goal =
  t.places <- lazy (places_in t goal);
  t.is_cut <- false;
  let within otherwise work =
    t.steps <- enough;
    try work () with Too_much_work -> t.is_cut <- true; otherwise
  in
  let place = at (within facts (fun () -> learn ~depth:0 t facts goal)) in
  let ask (splits, depth, longest) =
    t.longest <- longest;
    within false (fun () -> holds ~splits ~depth ~ran:true t place goal)
  in
  if List.exists ask [ (0, 0, 2); (0, 1, 3); (4, 1, 2); (4, 0, 6); (4, 2, 6) ] then Proven else if t.is_cut || (facts.skipped <> [] && share goal facts.skipped) then Too_much else Unsaid

(* What a loop keeps: fold(ks, xs, (ys, k) ↦ update(ys, …)) is as long as xs, and fold(xs, 0, (n, x) ↦ n + x.stock) is not below 0. As one would show it by hand: what is
   true of the state before a step is true behind it. It can be a part of the state as well, a field or one of a tuple. And a sum of what is not below 0 is not either.
   `start`: what is known in the whole function. What an `if` around the loop says is not among it, since the same loop can stand somewhere else as well. *)
let about_loop t ~start:known term =
  let zero = number t 0 and every = every_of t known in
  let follows facts goal =
    t.steps <- enough;
    match List.fold_left (assume t) known facts with facts -> proven t facts goal = Proven | exception Too_much_work -> false
  in
  let along parts value = List.fold_left (part t) value parts in
  (* `before` and `behind`: of the state in front of a step and behind it. *)
  let keeps f xs parts ~before ~behind =
    let state = fresh_term t in
    match step_of t ~every f xs state with
    | Some (next, facts) -> follows (facts @ before (along parts state)) (behind (along parts state) (along parts next))
    | None -> false
  in
  let rec is_number ty parts =
    match (look ty, parts) with
    | _, [] -> is_whole ty
    | Tuple types, i :: parts -> is_number (List.nth types i) parts
    | Con (name, []), i :: parts -> ( match Hashtbl.find_opt t.table name with Some { shape = Record fields; _ } -> is_number (snd (List.nth fields i)) parts | _ -> false)
    | _ -> false
  in
  match term.node with
  | Op ("length", [ x ]) -> (
      match loop_in x with
      | Some (start, f, xs, parts) when keeps f xs parts ~before:(fun _ -> []) ~behind:(fun old next -> equal t ~whole:true (length t next) (length t old)) ->
          [ ([], equal t ~whole:true term (length t (along parts start))) ]
      | _ -> [])
  | Op ("call Array.sum", [ xs ]) when List.memq (type_term t Names.empty i64) term.types ->
      let item, facts = any_item t ~every xs in
      if follows facts (raw t "≤" [ zero; item ]) then [ ([], raw t "≤" [ zero; term ]) ] else []
  | _ -> (
      match loop_in term with
      | Some (start, f, xs, parts) when match Hashtbl.find_opt t.gives f.id with Some { takes = ty :: _; _ } -> is_number ty parts | _ -> false ->
          let first = along parts start in
          let at_least low = keeps f xs parts ~before:(fun old -> [ raw t "≤" [ low; old ] ]) ~behind:(fun _ next -> raw t "≤" [ low; next ]) in
          (match first.node with
          | Number n when n <> 0 && at_least first -> [ ([], raw t "≤" [ first; term ]) ]
          | Number n when n < 0 -> []
          | _ -> if at_least zero then [ ([ raw t "<" [ first; zero ] ], raw t "≤" [ zero; term ]) ] else [])
      | _ -> [])

(* The same for each place in the function, whichever asks first: so it has its own steps, and is worked out once. Loops in loops, but not without an end. *)
let with_loops t ~start =
  let known = Hashtbl.create 8 and deep = ref 0 in
  t.about_loop <-
    (fun term ->
      match term.node with
      (* What `about_loop` looks at. For any other term it would only cost time. *)
      | Op ("length", [ { node = Op _; _ } ]) | Op (("call Array.sum" | "call Array.fold" | "call .iterate"), _) | Op (_, [ { node = Op _; _ } ]) when !deep < 3 -> (
          match Hashtbl.find_opt known term.id with
          | Some found -> found
          | None ->
              let steps, places, is_cut, longest = (t.steps, t.places, t.is_cut, t.longest) in
              incr deep;
              let found = about_loop t ~start term in
              decr deep;
              t.steps <- steps;
              t.places <- places;
              t.is_cut <- is_cut;
              t.longest <- longest;
              if !deep = 0 then Hashtbl.replace known term.id found;
              found)
      | _ -> [])

(* ---- through a function ---- *)

type call = { at : Syntax.pos; callee : string; words : string (* average requires ¬isEmpty(scores) *); is_proven : bool; is_too_much : bool (* to work out *) }

(* line.3 is line, and 3 grows from binding to binding. *)
let written name = match String.rindex_opt name '.' with Some i when name.[0] <> '?' -> Some (String.sub name 0 i, Option.value ~default:0 (int_of_string_opt (String.sub name (i + 1) (String.length name - i - 1)))) | _ -> None

(* The names of a place, for messages: which name does each term have there? If xs is bound twice, the first one has none any more. *)
let names_in env =
  let newest = Hashtbl.create 16 in
  let add own term =
    match written own with
    | Some (name, n) when (match Hashtbl.find_opt newest name with Some (m, _) -> m < n | None -> true) -> Hashtbl.replace newest name (n, term)
    | _ -> ()
  in
  Names.iter add env;
  let names = Hashtbl.create 16 in
  Hashtbl.iter (fun name (_, term) -> match term.node with Number _ | Real _ -> () | _ -> Hashtbl.replace names term.id name) newest;
  (names, newest)

(* As a program would write it in the file `here`, if it can: length(xs) = n + 1. Not what is long: 40 lines that each use the one before twice are one
   term with 2^40 parts. *)
let text_of t ~here (names, newest) term =
  let exception No_words in
  let left = ref 40 in
  let own name = match written name with Some (name, n) when (match Hashtbl.find_opt newest name with Some (m, _) -> m <= n | None -> true) -> name | _ -> raise No_words in
  (* take(xs, 2), but Day.from(n): the name alone is enough where the first argument has the type in front. Only the file itself knows how it writes the
     functions of other files. *)
  let function_name id =
    let f = t.find id in
    if f.at.file <> "library" && f.at.file <> here then raise No_words;
    let id = match String.index_opt id '/' with Some i -> String.sub id (i + 1) (String.length id - i - 1) | None -> id in
    match String.rindex_opt id '.' with
    | None -> id
    | Some i ->
        let owner = String.sub id 0 i and own = String.sub id (i + 1) (String.length id - i - 1) in
        if Syntax.is_unnamed own then raise No_words;
        let is_there = match f.params with (_, ty) :: _ -> ( match look ty with Con (name, _) -> plain name = owner | _ -> false) | [] -> false in
        if is_there || owner = "" then own else id
  in
  (* fromJson(text): the type of the result stands in front of it, and not in the arguments. *)
  let is_open id =
    let f = t.find id in
    let rec has var ty = match look ty with Var name -> name = var | Con (_, parts) | Tuple parts -> List.exists (has var) parts | Fun (params, result) -> List.exists (has var) (result :: params) | Unknown _ -> false in
    List.exists (fun var -> not (List.exists (fun (_, ty) -> has var ty) f.params)) f.types
  in
  (* 97 or 'a'? *)
  let has_character (term : term) = List.exists (fun part -> match part.node with Number _ -> true | _ -> false) (match term.node with Op (_, parts) -> parts | _ -> []) && List.memq (type_term t Names.empty (Con ("Rune", []))) term.types in
  let rec go around term =
    decr left;
    if !left < 0 then raise No_words;
    (* To read the file once more would give another text. *)
    match Hashtbl.find_opt names term.id with Some name -> name | None -> if term.once then raise No_words else made around term
  and made around term =
    let between level a sign b = let text = go level a ^ sign ^ go (level + 1) b in if around > level then "(" ^ text ^ ")" else text in
    match term.node with
    | Number n -> if n < 0 && around > 0 then Printf.sprintf "(%d)" n else string_of_int n
    | Own name -> own name
    | Op ("length", [ x ]) -> "length(" ^ go 0 x ^ ")"
    | Op ("+", [ a; b ]) -> between 2 a " + " b
    | Op ("-", [ a; b ]) -> between 2 a " - " b
    | Op ("*", [ a; b ]) -> between 3 a " × " b
    | Op ("//", [ a; b ]) -> between 3 a " // " b
    | Op ("i=", [ ({ node = Number _; _ } as a); b ]) -> between 1 b " = " a
    | Op ("i=", [ a; b ]) -> between 1 a " = " b
    | Op ("<", [ a; b ]) -> between 1 a " < " b
    | Op ("≤", [ a; b ]) -> between 1 a " ≤ " b
    | Op ("and", [ { node = Op ((("<" | "≤") as first), [ a; b ]); _ }; { node = Op ((("<" | "≤") as second), [ c; d ]); _ } ]) when b.id = c.id && around = 0 ->
        go 2 a ^ " " ^ first ^ " " ^ go 2 b ^ " " ^ second ^ " " ^ go 2 d
    | Op ("and", [ a; b ]) when around = 0 -> go 0 a ^ " ∧ " ^ go 0 b
    | Op ((("min" | "max") as name), all) -> name ^ "(" ^ String.concat ", " (List.map (go 0) all) ^ ")"
    | Op ("at", [ xs; i ]) -> go 9 xs ^ "[" ^ go 0 i ^ "]"
    | _ when Hashtbl.mem t.fields term.id -> let whole, name = Hashtbl.find t.fields term.id in go 9 whole ^ "." ^ name
    | Op (name, all) when String.starts_with ~prefix:"call " name && not (is_open (String.sub name 5 (String.length name - 5)) || has_character term) ->
        function_name (String.sub name 5 (String.length name - 5)) ^ "(" ^ String.concat ", " (List.map (go 0) all) ^ ")"
    | _ -> raise No_words
  in
  try Some (go 0 term) with No_words -> None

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

(* Which argument of a function of the library is called with an item of its first one, and as which of its own arguments. Or with what an Option or a Result holds, if it is this case. *)
let gets_item id =
  match id with
  | "Option.map" | "Option.andThen" | "Option.filter" | "Result.mapErr" -> Some (0, `Held 1)
  | "Result.map" | "Result.andThen" -> Some (0, `Held 0)
  | "Dict.mapValues" -> Some (0, `Values)
  | "Array.map" | "Array.filter" | "Array.filterMap" | "Array.flatMap" | "Array.tryMap" | "Array.each" | "Array.tryEach" | "Array.any" | "Array.all" | "Array.count" | "Array.find" | "Array.findIndex"
  | "Array.sortBy" | "Array.groupBy" | "Array.partition" | "Array.minBy" | "Array.maxBy" | "Array.distinctBy" | "Array.takeWhile" | "Array.dropWhile" | "Array.chunkBy"
  | "Array.partitionPoint" | "Array.stencil" | "Array.zipWith" | "Array.table" | "Array.update" ->
      Some (0, `Item)
  | "Array.fold" | "Array.tryFold" | "Array.foldWhile" | "Array.scan" | "Array.mapFold" | "Array.eachItem" | "I64.sumItems" | "F64.sumItems" -> Some (1, `Item)
  | _ -> None

(* A constant or a test, as a function that nobody calls. Behind an assert it is true. *)
let a_test = "a test" and a_constant = "a constant"

let as_function id (body : expr) =
  { id; types = []; params = []; result = body.ty; uses = []; requires = []; validates = []; ensures = []; body = Some (Here body); at = body.pos }

let of_test at test =
  let make e = { e; ty = unit; pos = at } in
  let one statement rest = match statement with Assert (e, _) -> make (If (e, rest, make (Return (make Unit)))) | Bind (p, e) -> make (Let (p, e, rest)) in
  match test with
  (* Nothing can stand in front of a row, and an assert would be a failure of the property. *)
  | Row { actual; expected; _ } -> List.map (as_function a_constant) [ actual; expected ]
  | Block { body; _ } -> [ as_function a_test (List.fold_right one body (make Unit)) ]
  (* What stands behind its `for` is true in it, as what a function requires is. *)
  | Property { draws; fitting; body; _ } ->
      let params = List.map (fun (_, own, ty) -> ({ p = PName own; pty = ty }, ty)) draws and requires = Option.fold ~none:[] ~some:(fun fitting -> fitting.conditions) fitting in
      [ { (as_function a_constant (List.fold_right one body (make Unit))) with params; requires } ]

(* `env` in this file has no parameters of the function itself: they stand for themselves. *)
let is_parameter (f : func) name =
  let is_it (own, _) = match written own with Some (own, _) -> own = name | None -> own = name in
  List.exists (fun (pattern, _) -> List.exists is_it (bound pattern)) f.params

(* What of this is not proven: of all(xs, f) for one item that xs can have, of `if m is Some(d) then … else true` for what it holds. `value` is that item. *)
type lack = { goal : term; value : term option; of_items : bool }

let rec lacking t facts lack =
  let under known goal = List.fold_left (fun facts x -> t.steps <- enough; try assume t facts x with Too_much_work -> facts) facts known |> fun facts -> (facts, proven t facts goal = Proven) in
  match lack.goal.node with
  | Op ("call Array.all", [ xs; f ]) when Hashtbl.mem t.gives f.id -> (
      let f = Hashtbl.find t.gives f.id in
      t.steps <- enough;
      let bad way = let goal = f.of_these [ way.item ] in let facts, is_good = under way.known goal in if is_good then None else Some (facts, { goal; value = Some way.item; of_items = true }) in
      match List.find_map bad (try fst (ways t ~every:(every_of t facts) xs) with Too_much_work -> []) with Some (facts, next) -> lacking t facts next | None -> lack)
  | Op ("or", [ test; goal ]) -> lacking t (fst (under [ not_ t test ] goal)) { lack with goal }
  | Op ("if", [ test; a; b ]) ->
      let facts, is_good = under [ test ] a in
      if is_good then lacking t (fst (under [ not_ t test ] b)) { lack with goal = b } else lacking t facts { lack with goal = a }
  | _ -> lack

(* What it says of a length or limit that is not proven. `goal`: what would have to be true; `value`: of what; `taken`: is there a parameter of this name? `is_constant`: it is
   the value of the constant with the name in the limit, late: Array I64 [9] ← … *)
let refused t facts env verdict (condition : condition) (limit : limit) goal value ~here ~taken ~is_constant ~by_name ~inside =
  let names = names_in env in
  let text_of_with names = text_of t ~here names in
  let text_of = text_of_with names in
  let words = condition.words ^ Rules.range_in_words limit in
  let sum = sum_of t value in
  (* From 2 to 8, if every number in it has such limits. *)
  let edge up =
    let one id n rest = match (rest, Ids.find_opt id (if n > 0 = up then facts.high else facts.low)) with Some rest, Some bound when abs (rest + (n * bound)) < most -> Some (rest + (n * bound)) | _ -> None in
    Ids.fold one sum.parts (Some sum.rest)
  in
  let is_what =
    match (edge false, edge true, text_of value) with
    | _ when (not limit.is_length) && verdict = `Unsaid && Ids.is_empty sum.parts -> "" (* A number that is written there. *)
    | Some low, Some high, _ when low = high -> Printf.sprintf "it %s %d" (if limit.is_length then "has the length" else "is") low
    | Some low, Some high, Some text -> Printf.sprintf "%s is %d to %d" text low high
    | Some low, None, Some text when low > 0 -> Printf.sprintf "%s is at least %d" text low
    | None, Some high, Some text -> Printf.sprintf "%s is at most %d" text high
    | _ -> ""
  in
  (* n = max(0, n): that is all that nobody knows of n. *)
  let goal =
    let is_max_of x y = match y.node with Op ("max", [ { node = Number 0; _ }; y ]) -> x.id = y.id | _ -> false in
    match goal.node with
    | Op ("i=", [ x; y ]) when is_max_of x y -> raw t "≤" [ number t 0; x ]
    | Op ("i=", [ y; x ]) when is_max_of x y -> raw t "≤" [ number t 0; x ]
    (* 0 ≤ 0 < length(xs) *)
    | Op ("and", [ { node = Op ("≤", [ { node = Number a; _ }; { node = Number b; _ } ]); _ }; rest ]) when a <= b -> rest
    | _ -> goal
  in
  let seen = Hashtbl.create 16 in
  (* What has a name is written with it. *)
  let rec is_easy term = Hashtbl.mem seen term.id || Hashtbl.mem (fst names) term.id || Hashtbl.mem t.fields term.id || (Hashtbl.replace seen term.id (); match term.node with Op (("min" | "max" | "if"), _) -> false | Op (_, parts) -> List.for_all is_easy parts | _ -> true) in
  let seen = Hashtbl.create 16 in
  let rec is_filtered term =
    (not (Hashtbl.mem seen term.id))
    && (Hashtbl.replace seen term.id ();
        match term.node with Op ("length", [ { node = Op ("call Array.filter", _); _ } ]) -> true | Op (_, parts) -> List.exists is_filtered parts | _ -> false)
  in
  (* What stands there has no name yet, or cannot be written once more: the name that it has in the signature will do, if nothing else is called so. *)
  let named_text () =
    let is_free name = name <> "" && (not (String.contains name ' ')) && not (taken name || Hashtbl.mem (snd names) name || (Hashtbl.mem t.constants name && not (is_constant && name = limit.name))) in
    let whole = if limit.is_length then match value.node with Op ("length", [ x ]) -> Some x | _ -> None else match value.node with Number _ -> None | _ -> Some value in
    match (List.find_opt is_free [ limit.name; "value"; "found"; "checked" ], whole) with
    | Some name, Some whole ->
        let added = Hashtbl.copy (fst names) in
        Hashtbl.replace added whole.id name;
        Option.map (fun text -> (name, text)) (text_of_with (added, snd names) goal)
    | _ -> None
  in
  let say text =
    if not (is_easy goal) then "Compare first, with an if or a guard, or make it so that it is true for every input"
    else match inside with `Body -> Printf.sprintf "Say it in front of this, as in: guard %s else …" text | `Test -> Printf.sprintf "Say it in front of this: assert %s" text | `Expression -> Printf.sprintf "Compare first, as in: if %s then … else …" text
  in
  if by_name then
    let what = match named_text () with Some (_, text) -> text | None -> "this is so" in
    Printf.sprintf "%s; handed on by its name, and nothing says that %s for all that it gets. Write a lambda that compares first" words what
  else
    match (verdict, text_of goal) with
    | (`Wrong | `Unsaid), None when limit.inside <> None -> (
        let lack = lacking t facts { goal; value = None; of_items = false } in
        (* The number that is in the range or not: that of 1 ≤ v ≤ 7, or the length of something. *)
        let rec measured goal =
          match goal.node with
          | Op ("and", [ a; _ ]) -> measured a
          | Op (("≤" | "<" | "i="), [ { node = Number _; _ }; x ]) | Op (("≤" | "<" | "i="), [ x; _ ]) -> Some x
          | _ -> Option.map (fun value -> if limit.is_length then length t value else value) lack.value
        in
        let measured = measured lack.goal in
        let constant = Option.bind measured (fun x -> let sum = sum_of t x in if Ids.is_empty sum.parts then Some sum.rest else None) in
        let one = if lack.of_items then "one item" else "the value in it" in
        match (constant, lack.goal.node, text_of lack.goal) with
        | Some n, _, _ -> Printf.sprintf "%s, but %s %s %d" words one (if limit.is_length then "has the length" else "is") n
        | None, Op ("false", _), _ -> Printf.sprintf "%s, but %s does not fit" words one
        (* It is about something that has a name here. *)
        | None, _, Some text -> Printf.sprintf "%s; nothing says that %s. Compare in front of this, with an if or a guard" words text
        | None, _, None -> (
            let is_free name = not (taken name || Hashtbl.mem (snd names) name) in
            let own = if lack.of_items && is_free "item" then "item" else if is_free "value" then "value" else "one" in
            let named = match (lack.value, measured) with Some value, _ -> Some value | None, Some { node = Op ("length", [ x ]); _ } -> Some x | None, found -> found in
            let added = Hashtbl.copy (fst names) in
            Option.iter (fun value -> Hashtbl.replace added value.id own) named;
            match text_of_with (added, snd names) lack.goal with
            | Some text when lack.of_items -> Printf.sprintf "%s; nothing says that %s for each item. Ask first, as in: if all(…, %s ↦ %s) then … else …, or keep only those with filter" words text own text
            (* It has no name here, so nobody can compare it here. *)
            | Some text -> Printf.sprintf "%s; nothing says that %s. Give the name that it comes from its type, as in days: Array Day ← …, or compare first, with an if or a guard" words text
            | None -> Printf.sprintf "%s; nothing says that this is so%s. Compare in front of this, with an if or a guard" words (if lack.of_items then " for each item" else "")))
    | `Wrong, _ -> words ^ if is_what <> "" then ", but " ^ is_what else "; here that is never so"
    | `Too_much, Some text -> Printf.sprintf "%s; whether %s is too much to work out. %s" words text (say text)
    | `Too_much, None -> words ^ "; whether that is so is too much to work out, so compare in front of this, with an if or a guard"
    | `Unsaid, _ when limit.is_length && is_filtered goal ->
        words ^ "; how many items a filter keeps nobody knows. To keep arrays equally long, filter their places, once for all: keep ← filter(0..<length(xs), i ↦ …), then map(keep, i ↦ xs[i]) for each"
    | `Unsaid, Some text ->
        Printf.sprintf "%s; nothing says that %s%s. %s" words text (if is_what = "" then "" else ", and " ^ is_what) (say text)
    | `Unsaid, None -> (
        match named_text () with
        | Some (name, text) ->
            let test = match inside with `Body -> Printf.sprintf "guard %s else …" text | `Test -> "assert " ^ text | `Expression -> Printf.sprintf "if %s then … else …" text in
            Printf.sprintf "%s; nothing says that %s%s. Give it a name and compare first: %s ← …, then %s" words text (if is_what = "" then "" else ", and " ^ is_what) name test
        | None -> Printf.sprintf "%s; nothing says that this is so%s. Give the value a name and compare it first, with an if or a guard" words (if is_what = "" then "" else ", and " ^ is_what))

(* For test/one_value.ml: what the prover takes an expression for. `term`: a number, for this function; expressions with one number have one value: they have the same term, or
   the same sum, as a + b - b and a. That holds as long as nothing changes that nobody knows: `within` says how many of the lambdas `around` it, and of the arms as in `is_tried_again`, have to be the
   same call of it, 0 if only the function has to. `exactly`: the value itself, if it is written there. `shows`: does it prove this where the expression stands, of the value or of
   its length? *)
type taken_for = {
  term : int;
  around : int;
  within : int;
  exactly : [ `Whole of int | `Real of float | `Text of string | `Truth of bool ] option;
  shows : [ `At_most of int | `At_least of int | `Shorter of int | `Longer of int | `Is of bool ] -> bool;
}

(* `around`: for each lambda around it, the last one first, how many terms there were in front of it. *)
let taken_for t ~newest ~sums facts around (term : term) =
  let rec last (term : term) =
    match Hashtbl.find_opt newest term.id with
    | Some id -> id
    | None ->
        let found =
          match term.node with
          | Own name when name.[0] = '?' -> term.id
          (* `itself` stands for a place in the program, which is the same in each call. *)
          | Op ("↦", _ :: outside) -> List.fold_left (fun id part -> max id (last part)) (-1) outside
          | Op (_, parts) -> List.fold_left (fun id part -> max id (last part)) (if term.once then term.id else -1) parts
          | _ -> -1
        in
        Hashtbl.replace newest term.id found;
        found
  in
  let shows what =
    let at_most n value = raw t "≤" [ value; number t n ] and at_least n value = raw t "≤" [ number t n; value ] in
    let goal = match what with
      | `At_most n -> at_most n term
      | `At_least n -> at_least n term
      | `Shorter n -> at_most (n - 1) (length t term)
      | `Longer n -> at_least (n + 1) (length t term)
      | `Is truth -> if truth then term else not_ t term
    in
    proven t facts goal = Proven
  in
  let sum = sum_of t term in
  let parts = Ids.bindings sum.parts in
  let number = match parts with
    | [ (id, 1) ] when sum.rest = 0 -> id
    | _ -> let key = (sum.rest, parts) in ( match Hashtbl.find_opt sums key with Some id -> id | None -> let id = -1 - Hashtbl.length sums in Hashtbl.replace sums key id; id)
  in
  let id = List.fold_left (fun id (part, _) -> max id (last (Hashtbl.find t.numbered part))) (-1) parts in
  let exactly =
    match term.node with
    | _ when parts = [] -> Some (`Whole sum.rest)
    | Real x -> Some (`Real x)
    | Op ((("true" | "false") as name), []) -> Some (`Truth (name = "true"))
    | Op (name, []) when String.starts_with ~prefix:"text " name -> Some (`Text (String.sub name 5 (String.length name - 5)))
    | _ -> None
  in
  { term = number; around = List.length around; within = List.length (List.filter (fun before -> before <= id) around); exactly; shows }

(* This value as a program writes it, if it is written out there. *)
let rec literal table ~at ty (term : term) : expr option =
  let make e = Some { e; ty; pos = at } in
  let all types parts = if List.compare_lengths types parts <> 0 then None else let found = List.map2 (literal table ~at) types parts in if List.mem None found then None else Some (List.map Option.get found) in
  match (look ty, term.node) with
  | Con ("I64", _), Number n -> make (Int (Int64.of_int n))
  | Con ("I64", _), Op (name, []) when String.starts_with ~prefix:"large " name -> make (Int (Int64.of_string (String.sub name 6 (String.length name - 6))))
  | Con ("Rune", _), Number n -> make (Rune n)
  | Con ("F64", _), Real x -> make (Float x)
  | Con ("Bool", _), Op ((("true" | "false") as word), []) -> make (Bool (word = "true"))
  | Con ("String", _), Op (name, []) when String.starts_with ~prefix:"text " name -> make (Text (String.sub name 5 (String.length name - 5)))
  | Con ("Array", [ item ]), Op ("array", items) ->
      let one (x : term) = match x.node with Op ("one", [ x ]) -> literal table ~at item x | _ -> None in
      let found = List.map one items in
      if List.mem None found then None else make (Array (List.map (fun x -> One (Option.get x)) found))
  | Tuple types, Op ("tuple", parts) -> Option.bind (all types parts) (fun parts -> make (Product parts))
  | Con (key, types), Op (name, parts) -> (
      match shape table key types with
      | Types.Record fields when name = "tuple" -> Option.bind (all (List.map snd fields) parts) (fun parts -> make (Product parts))
      | Cases cases -> List.find_mapi (fun tag (_, types) -> if is_case name tag then Option.bind (all types parts) (fun parts -> make (Case (tag, parts))) else None) cases
      | _ -> None)
  | _ -> None

(* So many lengths and limits were asked for. Only the tests look at it. *)
let limits_asked = ref 0

(* All conditions at the calls of these functions. `on_limit`: instead, lengths and limits in types, also at the results of these functions, and it gets
   those that are not proven; the rule of a type as well, where a value is made outside of the functions below it. `works_out`: does this rule hold for these values, which
   are written out? `watch`: nothing is asked, but it gets each expression of these functions. `has_rules`: Rules.any_rules of the table. *)
let calls ?(file = "") ?on_limit ?(works_out = fun _ _ _ -> `Unknown) ?(watch : (expr -> taken_for -> unit) option) ~find ~looked ~table ~has_rules constants (functions : func list) =
  let is_wanted (condition : condition) = (condition.limit <> None) = (on_limit <> None) in
  let has_function = Effects.holds_function table in
  let field ty i =
    if on_limit = None then None
    else match look ty with
      | Con (name, _) -> ( match Hashtbl.find_opt table name with Some { shape = Record fields; _ } -> Option.map fst (List.nth_opt fields i) | _ -> None)
      | Tuple _ -> Some (string_of_int i)
      | _ -> None
  in
  let found = ref [] in
  let through (f : func) =
    let t = { find; constants; looked; has_function; table; stands_for = Hashtbl.create 16; has_rules; rules = Hashtbl.create 16; quiet = Hashtbl.create 8; gives = Hashtbl.create 8; lambdas = []; about_loop = (fun _ -> []); field; fields = Hashtbl.create 8; terms = Hashtbl.create 256; numbered = Hashtbl.create 256; sums = Hashtbl.create 256; lengths = Hashtbl.create 64; held = Hashtbl.create 64; opposites = Hashtbl.create 64; places = lazy (Hashtbl.create 1); longest = 0; is_cut = false; steps = 0 } in
    let steps work = t.steps <- 10 * enough; work () in
    let term env e = steps (fun () -> term t env e) and value env c = steps (fun () -> value_of t env c) in
    (* All of it or nothing: with half of it, what is known of a term would depend on which line was the first to need it. *)
    let assume facts x =
      let whole facts x = t.steps <- enough; try Some (assume t facts x) with Too_much_work -> None in
      let skip facts x = { facts with skipped = x :: facts.skipped } in
      (* Each part of a ∧ b ∧ c by itself, so that one that is too much, as the value of a long match, takes no other one with it. Not more than 20: b ∧ b of the line before,
         again and again, has no end. *)
      let left = ref 20 in
      let rec parts x all = decr left; match x.node with Op ("and", [ a; b ]) when !left > 0 -> parts a (parts b all) | _ -> x :: all in
      match (whole facts x, x.node) with
      | Some facts, _ -> facts
      | None, Op ("and", _) -> List.fold_left (fun facts x -> Option.value (whole facts x) ~default:(skip facts x)) facts (parts x [])
      | None, _ -> skip facts x
    in
    (* On the way here there was an exit, and this was the way that does not take it. *)
    let passes ?(out = 0) facts x = { facts with passed = (x, out) :: facts.passed } in
    (* Behind a branch of which both sides can come back: what was true at the end of a side is true, or the other side was taken. Of all that is known there only
       what an exit in it has asked: seed ← match choice … Drawn → draw()?. Through four branches: `proven` splits no more, and 300 arms with a ? each took 35 s. *)
    let behind_both facts test after_yes after_no =
      let rec since found passed = if passed == facts.passed then found else match passed with one :: before -> since (one :: found) before | [] -> found in
      let one unless facts (x, out) = if out = 4 then facts else let x = or_ t unless x in passes ~out:(out + 1) (assume facts x) x in
      List.fold_left (one test) (List.fold_left (one (not_ t test)) facts (since [] after_yes.passed)) (since [] after_no.passed)
    in
    (* What can stand in front of a line there? *)
    let where = ref (if f.id = a_test then `Test else `Expression) in
    let ask env facts (condition : condition) goal ~at ~callee ~value ~by_name ~is_place = if watch = None then
      let verdict = proven t facts goal in
      let is_wrong () = proven t facts (not_ t goal) = Proven in
      match (on_limit, condition.limit) with
      | Some refuse, Some limit ->
          incr limits_asked;
          if verdict <> Proven then
            let verdict = if is_wrong () then `Wrong else if verdict = Too_much then `Too_much else `Unsaid in
            (* p.age is 0 to 150: also what is always known of the parts of the question. *)
            let facts = if verdict = `Wrong then facts else (t.steps <- enough; try learn ~depth:0 t facts goal with Too_much_work -> facts) in
            refuse (at, refused t facts env verdict condition limit goal (value ()) ~here:f.at.file ~taken:(is_parameter f) ~is_constant:(f.id = a_constant && callee = f.id) ~by_name ~inside:!where)
      | _ ->
          (* A place that is surely none is a mistake, and no question: update(xs, length(xs), f). *)
          if (not is_place) || (verdict <> Proven && is_wrong ()) then
            found := { at; callee; words = condition.words; is_proven = verdict = Proven; is_too_much = verdict = Too_much } :: !found
    in
    (* The value or the length that has the limit: it stands in `shown`. *)
    let limited env (condition : condition) () = match condition.shown with (_, e) :: _ -> term env e | [] -> fresh_term t in
    (* Gives what is known behind it: also that the condition was true, since otherwise the program has stopped. *)
    let required ?(places = []) ?(by_name = false) ~names ~types facts at callee values =
      let g = find callee in
      if g.requires = [] || List.compare_lengths g.params values <> 0 then facts
      else (
        looked g.at.file;
        let env = List.fold_left2 (fun env (pattern, _) value -> bind t env pattern value) (of_types g types) g.params values in
        let one facts (condition : condition) =
          let condition = { condition with words = Scope.seen_from ~file callee condition.words } in
          let goal = term env condition.test in
          (* At the argument, if it is about one. *)
          let at = match condition.limit with Some { name; _ } -> Option.value ~default:at (List.assoc_opt name places) | None -> at in
          let is_refused = match on_limit with
            | Some refuse when is_smaller callee && proven t facts goal <> Proven && proven t facts (not_ t goal) = Proven ->
                refuse (at, condition.words ^ ", but in this call it gets no smaller");
                true
            | _ -> false
          in
          if is_asked callee && is_wanted condition then ask names facts condition goal ~at ~callee ~value:(limited env condition) ~by_name ~is_place:(is_place g condition);
          (* What is not so says nothing about the next call. *)
          if is_refused then facts else assume facts goal
        in
        List.fold_left one facts g.requires)
    in
    (* What stands behind `requires` below the type of a value made here. Not in the rule itself and in Score.make, which ask it before they make one. They can make one of
       another type, though. *)
    let is_made_for ty = match (made_for table f.id, look ty) with Some (key, _), Con (other, _) -> key = other | _ -> false in
    let keeps_own_rule refuse facts at ty parts own =
      incr limits_asked;
      let key, types = match look ty with Con (key, types) -> (key, types) | _ -> assert false in
      let written = lazy (match shape table key types with Types.Record fields -> List.map2 (fun (_, ty) part -> literal table ~at ty part) fields parts | _ -> [ None ]) in
      let rec first facts = function
        | [] -> ()
        | (_, goal) :: rest when proven t facts goal = Proven -> first (assume facts goal) rest
        | ((c : condition), goal) :: _ -> (
            match if List.mem None (Lazy.force written) then `Unknown else works_out (rule_id key) types (List.map Option.get (Lazy.force written)) with
            | `Holds -> ()
            | `Breaks why -> refuse (at, why)
            | `Unknown ->
                let how = if proven t facts (not_ t goal) = Proven then "here that is never so" else "nothing says that this is so here" in
                refuse (at, Printf.sprintf "%s; %s. Write %s.make(⟨…⟩), which gives a Result, or compare in front of this, with an if or a guard" c.words how (told key)))
      in
      first facts own
    in
    (* A value of a type with a rule, made here out of these parts. *)
    let made_here env facts (e : expr) tag (parts : code list) known_parts =
      if not (has_rules && Rules.has_rule table e.ty tag) then facts
      else
        let values, _ = List.fold_left (fun (values, i) part -> (Names.add (Rules.numbered i) part values, i + 1)) (Names.empty, 0) (Lazy.force known_parts) in
        let one facts (rule : Rules.rule) =
          let condition = rule.holds in
          looked condition.test.pos.file;
          let goal = term values condition.test in
          (* map(counts, Sale.Sold): Calls has made a lambda of it. *)
          let by_name = match (List.nth parts rule.part).it with Name own -> String.starts_with ~prefix:of_case own | _ -> false in
          if is_wanted condition then ask env facts condition goal ~at:(List.nth parts rule.part).from.pos ~callee:f.id ~value:(limited values condition) ~by_name ~is_place:false;
          assume facts goal
        in
        let facts = List.fold_left one facts (Rules.of_type table e.ty tag) in
        let parts = Lazy.force known_parts in
        let own = own_rule t e.ty (List.nth parts) in
        if own <> [] && watch = None && not (is_made_for e.ty) then Option.iter (fun refuse -> keeps_own_rule refuse facts e.pos e.ty parts own) on_limit;
        List.fold_left (fun facts (_, goal) -> assume facts goal) facts own
    in
    let own_limits = if on_limit = None then [] else List.filter (fun (promise : promise) -> promise.holds.limit <> None) f.ensures in
    (* In a lambda or a local function: it ends with a value of its own. *)
    let inside = ref 0 in
    (* The function ends here with this value. *)
    let ends env facts at found =
      let one (promise : promise) =
        let inner = List.fold_left (fun env pattern -> bind t env pattern found) env promise.fits in
        ask env facts promise.holds (term inner promise.holds.test) ~at ~callee:f.id ~value:(limited inner promise.holds) ~by_name:false ~is_place:false
      in
      List.iter one own_limits
    in
    let asks = function
      | Call_of id | Handed_on id -> id = ".stop" || id = ".impossible" || (find id).requires <> []
      | Made (ty, tag) -> has_rules && Rules.has_rule table ty tag
    in
    let newest = Hashtbl.create 16 and sums = Hashtbl.create 16 and around = ref [] in
    (* Its value, worked out once at most and only if somebody needs it, and what is known behind it. *)
    let is_never (c : code) = match c.it with Never -> true | _ -> false in
    let rec go env facts (c : code) : term Lazy.t * facts =
      let found, behind =
        (* Nothing is asked in it, and it does not leave. Then it does not matter what is known there: it is forgotten behind it. *)
        if c.busy || watch <> None then walk env facts c else (lazy (value env c), if is_never c then { facts with never = true } else facts)
      in
      (* Both ways to its value: this one, and the one without questions. *)
      Option.iter (fun watch -> if not (is_gone c) then List.iter (fun value -> watch c.from (taken_for t ~newest ~sums facts !around value)) [ Lazy.force found; value env c ]) watch;
      (found, behind)
    and walk env facts (c : code) =
      let settled value = lazy (steps (fun () -> settled t env c (value ()))) in
      let all facts parts = let facts, found = List.fold_left (fun (facts, found) part -> let one, facts = go env facts part in (facts, one :: found)) (facts, []) parts in (List.rev found, facts) in
      let types parts = List.map (fun (part : code) -> part.ty) parts in
      match c.it with
      | Does (op, parts) -> (
          let found, behind = match op with Call (id, types) -> arguments env facts id types parts | _ -> all facts parts in
          let values = lazy (of_parts op Lazy.force found) in
          let whole = settled (fun () -> does t env op (types parts) c.ty (Lazy.force values)) in
          match op with
          | Call ((".stop" | ".impossible"), _) -> (whole, { behind with never = true })
          | Call (id, types) when (find id).requires <> [] ->
              let places = List.concat (List.map2 (fun ((pattern : pattern), _) (x : code) -> match pattern.p with PName own -> [ (List.hd (String.split_on_char '.' own), x.from.pos) ] | _ -> []) (find id).params parts) in
              (whole, required ~places ~names:env ~types:(List.map (type_term t env) types) behind c.from.pos id (Lazy.force values))
          | Named (id, types) -> handed_on env behind c.from.pos id types None; (whole, behind)
          | Case tag -> (whole, made_here env behind c.from tag parts values)
          | Product -> (whole, made_here env behind c.from 0 parts values)
          | Call _ | Whole _ | Constant _ | Array _ | Real _ | Words _ | Letter _ | Truth _ | Nothing | Part _ | Payload _ | Index | Join | Show | Arithmetic _ | Compare _ | Negative | ToFloat ->
              (whole, behind))
      | Name _ -> (lazy (value env c), facts)
      | Never -> (lazy (value env c), { facts with never = true })
      | Unknown parts -> let _, behind = all facts parts in (settled (fun () -> fresh_term t), behind)
      | Function { params; body; _ } -> lambda env facts params body None; (lazy (value env c), facts)
      | Itself inner -> ignore (go env facts inner); (settled (fun () -> fresh_term t), facts)
      | Bind (pattern, first, rest) ->
          let first, facts = go env facts first in
          let found, behind = go (bind t env pattern (Lazy.force first)) facts rest in
          (settled (fun () -> Lazy.force found), behind)
      | Fits (whole, pattern) ->
          let whole, behind = go env facts whole in
          (settled (fun () -> fits t pattern (Lazy.force whole)), behind)
      | Kept (value, own, limits) ->
          let found, behind = go env facts value in
          let inner = Names.add own (Lazy.force found) env in
          let one facts (condition : condition) =
            let goal = term inner condition.test in
            if is_wanted condition then ask env facts condition goal ~at:value.from.pos ~callee:f.id ~value:(limited inner condition) ~by_name:false ~is_place:false;
            assume facts goal
          in
          (settled (fun () -> Lazy.force found), List.fold_left one behind limits)
      | Branch (test, yes, no) ->
          let outside = !around in
          if watch <> None && is_tried_again test then around := Hashtbl.length t.terms :: outside;
          let known, names, if_true, facts = test_of env facts test in
          let first, after_yes = go names (assume if_true known) yes in
          around := outside;
          let second, after_no = go env (assume facts (not_ t known)) no in
          let found = if is_gone no then first else if is_gone yes then second else lazy (joined t c.ty known (Lazy.force first) (Lazy.force second)) in
          (* If one of them never comes back, the other one was taken. *)
          let behind = match (after_yes.never, after_no.never) with
            | _, true -> if is_never no then after_yes else passes after_yes known
            | true, false -> passes after_no (not_ t known)
            | false, false -> behind_both facts known after_yes after_no
          in
          (settled (fun () -> Lazy.force found), behind)
      | Each (list, params, body) ->
          let list, facts = go env facts list in
          lambda ~is_round:true env facts params body (Some (0, `Item, Lazy.force list));
          (settled (fun () -> fresh_term t), facts)
      | Ends { value = last; early } ->
          let found, behind = go env facts last in
          if own_limits <> [] && !inside = 0 then ends env behind last.from.pos (Lazy.force found);
          ((if early then settled (fun () -> fresh_term t) else found), { behind with never = true })
    (* As `tested`, and what is known behind it if it is true, and in any case. *)
    and test_of env facts (c : code) =
      match c.it with
      | Fits (whole, pattern) ->
          let whole, facts = go env facts whole in
          let whole = Lazy.force whole in
          (steps (fun () -> fits t pattern whole), bind t env pattern whole, facts, facts)
      | Branch (a, b, { it = Does (Truth false, _); _ }) ->
          let a, names, if_true, facts = test_of env facts a in
          let b, names, if_true, behind = test_of names (assume if_true a) b in
          (* If b never comes back, whoever is behind it has not come to b. *)
          (and_ t a b, names, if_true, if behind.never then assume facts (not_ t a) else facts)
      | _ ->
          let found, facts = go env facts c in
          (Lazy.force found, env, facts, facts)
    (* The last one gets the items. In fold(xs, start, f) the value at the start can be a function as well. *)
    and arguments env facts id types parts =
      let position = gets_item id and the_last = List.length parts - 1 in
      let argument (facts, found) (x : code) =
        let item = match (position, List.rev found) with Some (i, what), first :: _ when List.length found = the_last -> Some (i, what, first) | _ -> None in
        let force (i, what, first) =
          match what with
          | `Values -> (i, `Item, raw t ~types:(List.map (type_term t env) (List.filteri (fun i _ -> i < 2) types)) "call Dict.values" [ Lazy.force first ])
          | (`Item | `Held _) as what -> (i, what, Lazy.force first)
        in
        match (x.it, item) with
        | Function { params; body; _ }, Some ((i, _, _) as item) when i < List.length params ->
            if x.busy || watch <> None then lambda env facts params body (Some (force item));
            (facts, lazy (value env x) :: found)
        | Does (Named (g, types), _), Some item ->
            if x.busy then handed_on env facts x.from.pos g types (Some (force item));
            (facts, lazy (value env x) :: found)
        | _ -> let one, facts = go env facts x in (facts, one :: found)
      in
      let facts, found = List.fold_left argument (facts, []) parts in
      (List.rev found, facts)
    and lambda ?(is_round = false) env facts params body item =
      let one (env, facts, i) ((pattern : pattern), _) =
        let value, known = item_of facts item i in
        (bind t env pattern value, List.fold_left assume facts (known @ typed t value pattern.pty), i + 1)
      in
      around := Hashtbl.length t.terms :: !around;
      let env, facts, _ = List.fold_left one (env, facts, 0) params in
      if not is_round then incr inside;
      ignore (go env facts body);
      if not is_round then decr inside;
      around := List.tl !around
    (* The argument at i of a function that gets the items of an array as its argument `at`. *)
    and item_of facts item i =
      t.steps <- 10 * enough;
      match item with
      (* It has run, so what it promises is true: weekend() → Array Day, or a constant with this type. *)
      | Some (at, `Item, xs) when at = i -> let facts = try learn ~depth:0 t facts xs with Too_much_work -> facts in any_item t ~every:(every_of t facts) xs
      | Some (at, `Held tag, x) when at = i -> (payload t tag 0 x, [ tagged t ~two:true tag x ])
      | _ -> (fresh_term t, [])
    (* A function that is called by somebody else, with whatever that has. *)
    and handed_on env facts at id types item =
      let g = find id in
      if g.requires <> [] then (
        let values, known = List.split (List.mapi (fun i _ -> item_of facts item i) g.params) in
        let facts = List.fold_left assume facts (List.concat known) in
        ignore (required ~by_name:true ~names:Names.empty ~types:(List.map (type_term t env) types) facts at id values))
    in
    let condition (facts : facts) (c : condition) =
      let found, facts = go Names.empty facts (expression ~asks c.test) in
      assume facts (Lazy.force found)
    in
    let facts = List.fold_left condition nothing f.requires in
    with_loops t ~start:facts;
    if f.id <> a_test && f.id <> a_constant then where := `Body;
    let body = Option.map (fun body -> Small.body ~asks ~asked:(own_limits <> []) (whole f body)) (the_body f) in
    Option.iter (fun body -> ignore (go Names.empty facts body.code)) body;
    if f.id <> a_test then where := `Expression;
    (* What `ensures` says about an Ok is only checked if the body has run, so everything that `validates` names was true. An Err may come from there. *)
    let valid = lazy (List.fold_left (fun facts (test, _) -> assume facts (term Names.empty test)) facts f.validates) in
    (* As a body and not as an expression: an Err(x)? in a last place is a value of the function like any other. *)
    let result = lazy (match the_body f with Some body -> value Names.empty (Small.body ~asks ~asked:false body).code | None -> fresh_term t) in
    let promise ({ fits = patterns; holds = c; _ } as promise) =
      (* Case 0 is Ok, but also None: that one a ? can hand on. *)
      let is_good = List.exists (fun pattern -> match (pattern.p, look pattern.pty) with PCase (0, _), Con ("Result", _) -> true | _ -> false) patterns in
      (* An Err that a ? has handed on is not what stands at the end of the body, nor is what a guard gives in the middle of it. *)
      let result = match body with Some { returns; hands_on; _ } when returns || (hands_on && not is_good) -> fresh_term t | _ -> Lazy.force result in
      let has_run = f.validates = [] || is_good in
      let result = if has_run then result else fresh_term t in
      let here = assume (if has_run then Lazy.force valid else facts) (is_about t promise result) in
      ignore (go (List.fold_left (fun env pattern -> bind t env pattern result) Names.empty patterns) here (expression ~asks c.test))
    in
    List.iter promise f.ensures
  in
  (* Most functions call nothing that requires something. *)
  let is_made (e : expr) tag = on_limit <> None && has_rules && Rules.has_rule table e.ty tag in
  let rec asks (e : expr) =
    (match e.e with Global (id, _) -> (List.exists is_wanted (find id).requires && is_asked id) || (on_limit <> None && is_smaller id) | Product _ -> is_made e 0 | Case (tag, _) -> is_made e tag | Keeps _ -> on_limit <> None | _ -> false) || List.exists asks (children e)
  in
  let has_limit (f : func) = on_limit <> None && List.exists (fun (promise : promise) -> promise.holds.limit <> None) f.ensures in
  List.iter (fun f -> if watch <> None || has_limit f || List.exists asks (conditions f @ Option.to_list (the_body f)) then through f) functions;
  List.sort_uniq compare !found
