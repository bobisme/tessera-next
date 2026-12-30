(* The small form of an expression, for the prover (proven.ml). A checked program has thirty kinds of expressions; here are the few that the prover needs rules for:
   operations that work out a value from others, names, branches, and exits.

   - No kind of expression is forgotten: there is no `_ ->` in `code`. A new one in typed.ml does not compile here before somebody has said what it is.
   - A `match` is a chain of branches. So are `and`, a guard and `?`.
   - Where a function can end, there is `Ends`: at each of its last places, behind the else of a guard, and at a `?`. Whoever wants to know something of its result asks there. *)

open Typed

(* What works out a value from its parts and nothing else. Two of these are the same only if all is the same that stands here, the types too: see `Proven.same`. *)
type op =
  | Whole of int64 (* also of a type of one's own that has numbers, or F64 *)
  | Real of float
  | Words of string
  | Letter of int
  | Truth of bool
  | Nothing
  | Constant of string
  | Named of string * Types.ty list (* a function by its name *)
  | Call of string * Types.ty list (* and called. It is no other one each time only if it has no effect *)
  | Case of int
  | Product
  | Part of int
  | Payload of int * int (* what a case holds: the tag, and which part *)
  | Array of bool list (* for each item: is it spread? *)
  | Index
  | Join
  | Show
  | Arithmetic of Syntax.arithmetic
  | Compare of Syntax.compare
  | Negative
  | ToFloat

(* `busy`: something in it is asked, or it ends the function in the middle. Of all else only the value matters, and only if somebody needs it. *)
type code = { it : it; ty : Types.ty; from : expr; busy : bool }

and it =
  | Does of op * code list
  | Name of string
  | Unknown of code list (* a call of a function that is a value: nobody knows what it does, so each time it is another value *)
  | Function of { params : (pattern * Types.ty) list; body : code; early : bool (* it can end in the middle of a value *) }
  | Itself of code (* a local function that can call itself. Its name has no value in there *)
  | Bind of pattern * code * code
  | Fits of code * pattern (* its names have a value where it is true *)
  | Branch of code * code * code
  | Kept of code * string * condition list (* the value, which has this name in what is asked of it here *)
  | Each of code * (pattern * Types.ty) list * code (* a `for` with a guard in it: an `Ends` in there ends the function around it *)
  | Ends of { value : code; early : bool (* not in a last place *) }
  | Never (* no case fits *)

(* The body of a function. `hands_on`: it can end at a ?, `returns`: behind the else of a guard, both in the middle. *)
type body = { code : code; hands_on : bool; returns : bool }

(* The value that a match looks at. A match in one of its arms has its own. *)
let subject = "the value"

type asked = Call_of of string | Handed_on of string | Made of Types.ty * int
type leaving = By_question | By_guard

(* Where an expression stands. `Middle`: something else goes on with its value. `Last`: the function or lambda ends with it, and `Early`: before its last place.
   `asked`: is something asked where it ends? `round`: in a `for` with a guard in it. `note`: how it ends early. *)
type place = { is : [ `Middle | `Last | `Early ]; asked : bool; round : bool; note : leaving -> unit }

(* `asks`: is anything asked where this stands? *)
let rec code ~asks place (e : expr) =
  let middle = code ~asks { place with is = `Middle } and same_place = code ~asks place in
  let at ?(busy = false) it parts = { it; ty = e.ty; from = e; busy = busy || List.exists (fun part -> part.busy) parts } in
  (* It is no value of the program by itself, so nobody may take it for that of e: see `Proven.taken_for`. *)
  let made ?(busy = false) ty it parts = { it; ty; from = { e with ty }; busy = busy || List.exists (fun part -> part.busy) parts } in
  let last value = match place.is with
    | `Middle -> value
    | `Last -> at ~busy:place.asked (Ends { value; early = false }) [ value ]
    | `Early -> at ~busy:true (Ends { value; early = true }) []
  in
  let does ?(busy = false) op parts =
    let parts = List.map middle parts in
    last (at ~busy (Does (op, parts)) parts)
  in
  let leaves how value = if place.is <> `Middle then same_place value else (place.note how; code ~asks { place with is = `Early } value) in
  match e.e with
  | Int n -> does (Whole n) []
  | Float x -> does (Real x) []
  | Text text -> does (Words text) []
  | Rune r -> does (Letter r) []
  | Bool b -> does (Truth b) []
  | Unit -> does Nothing []
  | Local name -> last (at (Name name) [])
  | Constant name -> does (Constant name) []
  | Global (id, types) -> does ~busy:(asks (Handed_on id)) (Named (id, types)) []
  | Call ({ e = Global (id, types); _ }, arguments) -> does ~busy:(asks (Call_of id)) (Call (id, types)) arguments
  | Call (f, arguments) ->
      let parts = List.map middle (f :: arguments) in
      last (at (Unknown parts) parts)
  | Case (tag, parts) -> does ~busy:(asks (Made (e.ty, tag))) (Case tag) parts
  | Product parts -> does ~busy:(asks (Made (e.ty, 0))) Product parts
  | Part (whole, i) -> does (Part i) [ whole ]
  | Array items -> does (Array (List.map (function One _ -> false | Spread _ -> true) items)) (List.map (function One x | Spread x -> x) items)
  | Index (xs, i) -> does Index [ xs; i ]
  | Join parts -> does Join parts
  | Show value -> does Show [ value ]
  | Arithmetic (op, a, b) -> does (Arithmetic op) [ a; b ]
  | Compare (op, a, b) -> does (Compare op) [ a; b ]
  | Negative a -> does Negative [ a ]
  | ToFloat a -> does ToFloat [ a ]
  | Lambda (params, body) ->
      let early = ref false in
      let body = code ~asks { is = `Last; asked = false; round = false; note = (fun _ -> early := true) } body in
      last (at (Function { params; body; early = !early }) [ body ])
  | Itself (_, f) ->
      let f = middle f in
      last (at (Itself f) [ f ])
  | Let (pattern, value, rest) ->
      let value = middle value and rest = same_place rest in
      at (Bind (pattern, value, rest)) [ value; rest ]
  | Is (value, pattern) ->
      let value = middle value in
      last (at (Fits (value, pattern)) [ value ])
  (* Busy also where nobody asks: what the type says is known behind it. *)
  | Keeps { value; own; limits } ->
      let value = middle value in
      last (at ~busy:true (Kept (value, own, limits)) [ value ])
  (* a and b: one value also in the last place. *)
  | If (_, _, { e = Bool false; _ }) when place.is <> `Middle -> last (middle e)
  | If (test, yes, no) ->
      let test = middle test and yes = same_place yes and no = same_place no in
      at (Branch (test, yes, no)) [ test; yes; no ]
  (* A `for` with a guard in it (Expressions.for_each). What stands behind its else is a value of this function, and comes out of the loop as an Err: so it ends the function where
     it stands, and not behind the loop. *)
  | Match
      ( { e = Call ({ e = Global ("Array.tryEach", _); _ }, [ list; { e = Lambda (params, body); _ } ]); _ },
        [ _; { pattern = { p = PCase (1, [ { p = PName own; _ } ]); _ }; body = { e = Return _; _ }; guard = None; _ } ] )
    when own.[0] = '?' ->
      let list = middle list and body = code ~asks { place with is = `Middle; round = true } body in
      last (at ~busy:true (Each (list, params, body)) [])
  | Return { e = Case (1, [ value ]); _ } when place.round -> leaves By_guard value
  | Return value -> leaves By_guard value
  | Match (value, arms) ->
      let value = middle value in
      let the_value = made value.ty (Name subject) [] in
      let arm (arm : arm) others =
        let fits = made Types.bool (Fits (the_value, arm.pattern)) [] in
        let test =
          match Option.map middle arm.guard with
          | None -> fits
          | Some guard -> made Types.bool (Branch (fits, guard, made Types.bool (Does (Truth false, [])) [])) [ guard ]
        in
        let body = same_place arm.body in
        made e.ty (Branch (test, body, others)) [ test; body; others ]
      in
      let arms = List.fold_right arm arms (made e.ty Never []) in
      at (Bind ({ p = PName subject; pty = value.ty }, value, arms)) [ value; arms ]
  (* Err(x)? only ends the function. *)
  | Try ({ e = Case (1, _); ty; _ } as bad) when (match Types.look ty with Con ("Result", _) -> true | _ -> false) -> leaves By_question bad
  | Try value ->
      let whole = middle value in
      let the_value = made whole.ty (Name subject) [] in
      let payload tag ty = made ty (Does (Payload (tag, 0), [ the_value ])) [] in
      let good, bad = match Types.look whole.ty with
        | Con ("Result", [ _; error ]) -> (0, Does (Case 1, [ payload 1 error ]))
        | Con ("Option", _) -> (1, Does (Case 0, []))
        | _ -> invalid_arg "Small: ? behind what is no Result and no Option"
      in
      place.note By_question;
      let test = made Types.bool (Fits (the_value, { p = PCase (good, [ { p = PAny; pty = e.ty } ]); pty = whole.ty })) [] in
      let bad = made ~busy:true whole.ty (Ends { value = made whole.ty bad []; early = true }) [] in
      last (at (Bind ({ p = PName subject; pty = whole.ty }, whole, made e.ty (Branch (test, payload good e.ty, bad)) [ bad ])) [ whole; bad ])

let nowhere = { is = `Middle; asked = false; round = false; note = (fun _ -> invalid_arg "Small.expression: this ends a function, so it needs Small.body") }

(* A condition, or something else that is worked out by itself. Never the body of a function: what stands in its last places is another thing there. *)
let expression ~asks e = code ~asks nowhere e

let body ~asks ~asked e =
  let hands_on = ref false and returns = ref false in
  let note = function By_question -> hands_on := true | By_guard -> returns := true in
  let code = code ~asks { is = `Last; asked; round = false; note } e in
  { code; hands_on = !hands_on; returns = !returns }

(* An arm with a guard and alternatives: (x, _) | (_, x) if x > 0 is tried again with the other x. So its names have more than one value, as if somebody called it twice. *)
let is_tried_again test =
  match test.it with
  | Branch ({ it = Fits ({ it = Name name; _ }, pattern); _ }, _, { it = Does (Truth false, _); _ }) -> name == subject && combinations pattern > 1
  | _ -> false

(* Does whoever wants the value of this get none, since the function ends there or the program stops? *)
let rec is_gone c =
  match c.it with
  | Ends { early; _ } -> early
  | Never -> true
  | Does (Call ((".stop" | ".impossible"), _), _) -> true
  | Bind (_, value, rest) -> is_gone value || is_gone rest
  | Branch (test, yes, no) -> is_gone test || (is_gone yes && is_gone no)
  | Does (_, parts) | Unknown parts -> List.exists is_gone parts
  | Fits (value, _) | Each (value, _, _) | Kept (value, _, _) -> is_gone value
  | Name _ | Function _ | Itself _ -> false
