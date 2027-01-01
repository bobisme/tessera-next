(* A checked program: every name is found, every value has a type. The evaluator and the native code both start here. *)

open Types

type expr = { e : desc; ty : ty; pos : Place.pos }

and desc =
  | Int of int64
  | Float of float
  | Text of string
  | Rune of int
  | Bool of bool
  | Unit
  | Join of expr list (* texts, one behind the other *)
  | Show of expr (* the text of a value *)
  | Local of string (* each has a name of its own: line.3 *)
  | Global of string * ty list (* a function, and what its type parameters stand for *)
  | Constant of string
  | Case of int * expr list
  | Product of expr list (* a tuple, or a record with the fields in the order of its type *)
  | Part of expr * int
  | Array of item list
  | Index of expr * expr
  | Call of expr * expr list
  | Lambda of (pattern * ty) list * expr
  | Itself of string * expr (* a local function that can call itself: its name in there, and the Lambda *)
  | If of expr * expr * expr
  | Match of expr * arm list
  | Is of expr * pattern (* binds the names of the pattern where it is true: see Lower.bound_by *)
  | Let of pattern * expr * expr
  | Arithmetic of Common.arithmetic * expr * expr
  | Compare of Common.compare * expr * expr
  | Negative of expr
  | ToFloat of expr
  | Try of expr
  | Return of expr (* the function or lambda around it ends with this value; its type is the one that is wanted at this place *)
  (* days: Array Day ← …: the value of a binding or a constant that has lengths or limits in its type, and what they say of it. `own`: its name in there. A built program
     knows nothing of it: see `built`. *)
  | Keeps of { value : expr; own : string; limits : condition list }

and item = One of expr | Spread of expr
and arm = { pattern : pattern; guard : expr option; body : expr; at : Place.pos (* of the pattern *) }
and pattern = { p : pattern_desc; pty : ty }

and pattern_desc =
  | PAny
  | PName of string
  | PInt of int64 (* also characters *)
  | PText of string
  | PCase of int * pattern list (* also Bool: 0 and 1 *)
  | PProduct of pattern list
  | PArray of pattern list * pattern option * pattern list
  | PRange of int64 * int64
  | POr of pattern list

(* `words`: take requires 0 ≤ n. `shown`: the names in it, for a message, or length(xs) if it asks only how long xs is. `advice`: a text that stands
   behind them, "" if there is none for these values. `limit`: it stands in the type of this parameter, of the result or of a binding, so it has to be proven. *)
and condition = { test : expr; words : string; shown : (string * expr) list; advice : expr option; limit : limit option }

(* `inside`: the name, or "", of a type inside of this one, if the limit belongs to that: Day for Option Day. *)
and limit = { name : string; wants : string (* Array F64 [n], or Day *); range : string (* 1..=7 if it is a Day *); is_length : bool (* and not a number *); inside : string option }

(* What a function ensures of its result: `holds`, but only if all patterns of `fits` fit it, which give the names, and none of `unless`: those
   are the lines above it, if it is a line for one case. *)
type promise = { fits : pattern list; unless : pattern list; holds : condition; line : int option (* 0 for the first one of its ensures *) }

(* Of a function in the library, the compiler reads the body only if somebody asks for it: they are three quarters of what Check.snapshot writes, and a
   program needs few of them. `Stored`: where it stands there. A number never changes, so the checked library stays as it is, whoever has read what. *)
type body = Here of expr | Stored of int

type func = {
  id : string; (* parseLine, Array.map, .descending for a library function without a type *)
  types : string list; (* its type parameters *)
  params : (pattern * ty) list;
  result : ty;
  uses : string list; (* its effects: fs.read *)
  requires : condition list; (* the caller checks them *)
  validates : (expr * expr) list; (* a condition, and the Err if it is false *)
  ensures : promise list;
  body : body option; (* None: the runtime has it. To read it: `the_body` *)
  at : Place.pos;
}

(* What Check.snapshot has written, and what was read of it so far. *)
let stored = ref ""
let read : (int, expr) Hashtbl.t = Hashtbl.create 64

let the_body f =
  match f.body with
  | None -> None
  | Some (Here body) -> Some body
  | Some (Stored at) -> (
      match Hashtbl.find_opt read at with
      | Some _ as body -> body
      | None ->
          let body : expr = Marshal.from_string !stored at in
          Hashtbl.replace read at body;
          Some body)

(* The body, behind what the function validates. *)
let whole f body =
  List.fold_right (fun (test, bad) rest -> { rest with e = If (test, rest, bad) }) f.validates body

(* For Tried. *)
let has_promises f = f.requires <> [] || f.validates <> [] || f.ensures <> []
let can_be_wanted (f : func) = f.at.file <> "library" && package_of f.id = "" && f.body <> None && not (is_rule f.id || is_smaller f.id)

(* A body. In the last place the function ends anyway, so a Return there is its value: a guard costs no more than an `if`, and a call below it is
   still in the last place. *)
let rec body_of e =
  match e.e with
  | Return value -> body_of value
  | Let (p, a, b) -> { e with e = Let (p, a, body_of b) }
  | If (a, b, c) -> { e with e = If (a, body_of b, body_of c) }
  | Match (a, arms) -> { e with e = Match (a, List.map (fun (arm : arm) -> { arm with body = body_of arm.body }) arms) }
  | _ -> e

(* What stands directly in an expression. *)
let children e =
  match e.e with
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Global _ | Constant _ -> []
  | Join all | Case (_, all) | Product all -> all
  | Show a | Part (a, _) | Lambda (_, a) | Itself (_, a) | Negative a | ToFloat a | Try a | Return a | Is (a, _) -> [ a ]
  | Array items -> List.map (function One a | Spread a -> a) items
  | Index (a, b) | Let (_, a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> [ a; b ]
  | Call (f, all) -> f :: all
  | If (a, b, c) -> [ a; b; c ]
  | Match (a, arms) -> a :: List.concat_map (fun (arm : arm) -> Option.to_list arm.guard @ [ arm.body ]) arms
  | Keeps { value; limits; _ } -> value :: List.map (fun c -> c.test) limits

(* The value itself. *)
let unkept e = match e.e with Keeps { value; _ } -> value | _ -> e

let rec has_kept e = (match e.e with Keeps _ -> true | _ -> false) || List.exists has_kept (children e)

(* Has a `Keeps` been made since somebody set this back? Most programs have none, and then nobody has to look for one. *)
let some_kept = ref false

(* The parameters of the lambda that a case is where it stands as a function: map(counts, Sale.Sold). *)
let of_case = "part "

(* The places where this local stands. *)
let rec places_of own e = (match e.e with Local name when name = own -> [ e.pos ] | _ -> []) @ List.concat_map (places_of own) (children e)

(* It only compares what is there: it cannot stop, and calls no function of the program. F64 stops too: 1.0 ÷ 0.0, 1e200 × 1e200. *)
let rec is_quiet e =
  let all = List.for_all is_quiet in
  match e.e with
  | Call ({ e = Global (("Array.length" | "Array.isEmpty" | "String.length" | "String.isEmpty" | "Option.isSome" | "Option.isNone"), _); _ }, parts) -> all parts
  | Compare ((Lt | Le | Gt | Ge), a, _) when not (List.mem (look a.ty) [ i64; f64; rune; string ]) -> false
  | Negative _ -> look e.ty = f64 && all (children e)
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Part _ | If _ | Let _ | Is _ | Compare _ | ToFloat _ | Case _ -> all (children e)
  | _ -> false

(* The same with `change` made of each part that stands directly in it. *)
let with_parts change e =
  let all = List.map change in
  let desc = match e.e with
    | (Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Global _ | Constant _) as same -> same
    | Join parts -> Join (all parts)
    | Show a -> Show (change a)
    | Case (tag, parts) -> Case (tag, all parts)
    | Product parts -> Product (all parts)
    | Part (a, i) -> Part (change a, i)
    | Array items -> Array (List.map (function One a -> One (change a) | Spread a -> Spread (change a)) items)
    | Index (a, b) -> let a = change a in Index (a, change b)
    | Call (f, parts) -> let f = change f in Call (f, all parts)
    | Lambda (params, a) -> Lambda (params, change a)
    | Itself (name, a) -> Itself (name, change a)
    | If (a, b, c) -> let a = change a in let b = change b in If (a, b, change c)
    | Match (a, arms) ->
        let a = change a in
        Match (a, List.map (fun (arm : arm) -> let guard = Option.map change arm.guard in { arm with guard; body = change arm.body }) arms)
    | Is (a, p) -> Is (change a, p)
    | Let (p, a, b) -> let a = change a in Let (p, a, change b)
    | Arithmetic (op, a, b) -> let a = change a in Arithmetic (op, a, change b)
    | Compare (op, a, b) -> let a = change a in Compare (op, a, change b)
    | Negative a -> Negative (change a)
    | ToFloat a -> ToFloat (change a)
    | Try a -> Try (change a)
    | Return a -> Return (change a)
    | Keeps kept -> Keeps { kept with value = change kept.value }
  in
  { e with e = desc }

(* What a built program has of it: the values alone, without the `Keeps` around them. So it is the same program with and without lengths and limits.
   `rule`: what has to be called in place of a plain record of this type, see `built_program`. *)
let rec built ?(rule = fun _ -> None) e =
  let built = built ~rule in
  match e.e with
  | Let (p, a, b) -> (
      let b = built b in
      match (p.p, a.e) with
      (* The n of [n], if only the brackets of a binding named it. *)
      | PName n, Call ({ e = Global ("Array.length", _); _ }, [ { e = Local _; _ } ]) when places_of n b = [] -> { e with e = b.e }
      | _ -> { e with e = Let (p, built a, b) })
  | Product parts -> (
      match rule e.ty with
      | Some (id, types) -> { e with e = Call ({ e with e = Global (id, types); ty = Fun (List.map (fun part -> part.ty) parts, e.ty) }, List.map built parts) }
      | None -> with_parts built e)
  | Keeps { value; _ } -> { e with e = (built value).e }
  | _ -> with_parts built e

(* The names that a pattern binds, with their types. *)
let rec bound pattern =
  match pattern.p with
  | PName name -> [ (name, pattern.pty) ]
  | PCase (_, parts) | PProduct parts -> List.concat_map bound parts
  | PArray (a, rest, b) -> List.concat_map bound (a @ Option.to_list rest @ b)
  | POr parts -> bound (List.hd parts) (* all have the same *)
  | PAny | PInt _ | PText _ | PRange _ -> []

(* For how many patterns without alternatives does this one stand, if those that bind no name count as one? (A(x) | B(x), C(y) | D(y)): 4 *)
let rec combinations pattern =
  let many = 1_000_000 in
  let product = List.fold_left (fun n p -> min many (n * combinations p)) 1 in
  match pattern.p with
  | _ when bound pattern = [] -> 1
  | POr parts -> List.fold_left (fun n p -> min many (n + combinations p)) 0 parts
  | PCase (_, parts) | PProduct parts -> product parts
  | PArray (a, rest, b) -> product (a @ Option.to_list rest @ b)
  | PName _ | PAny | PInt _ | PText _ | PRange _ -> 1

(* All expressions in the signature of a function. They have no effects. *)
let conditions f =
  List.concat_map (fun c -> c.test :: Option.to_list c.advice) f.requires @ List.concat_map (fun (test, bad) -> [ test; bad ]) f.validates @ List.map (fun one -> one.holds.test) f.ensures

(* What a built program looks at when it calls f, and at its result. A length or limit in a type is not among it: Check refuses it wherever it is not proven,
   which is at each call, wherever the function is handed on as a value, and at each end of the function itself. That a function which calls itself takes
   its own promise for true is no gap: a promise counts only behind a call that has come back. The evaluator looks at all of them, so that random
   programs find a wrong proof (test/proven_random.ml). *)
let requires_when_built f = List.filter (fun c -> c.limit = None) f.requires
let ensures_when_built f = List.filter (fun one -> one.holds.limit = None) f.ensures

(* The lines below each ensures, as a match on the result that says nothing about what a line promises. *)
let cases_of (f : func) =
  let at e ty pos = { e; ty; pos } in
  let add one groups =
    match (one.line, groups) with
    | None, _ -> groups
    | Some line, _ ->
        let pos = one.holds.test.pos in
        let arm = { pattern = List.hd one.fits; guard = None; body = at Unit unit pos; at = pos } in
        let below, others = match groups with (0, _) :: _ | [] -> ([], groups) | (_, arms) :: others -> (arms, others) in
        (line, arm :: below) :: others
  in
  List.map (fun (_, arms) -> let pos = (List.hd arms : arm).at in at (Match (at (Local "the result") f.result pos, arms)) unit pos) (List.fold_right add f.ensures [])

type statement =
  | Assert of expr * Place.pos
  | Bind of pattern * expr

(* a = b ± tolerance, as Operators.near makes it: these three, each with a name, and the same test of these names. So a test that fails works none of them out
   again to show it: with files they could give something else then. *)
let tolerated e =
  match e.e with
  | Call (({ e = Global (("F64.isWithin" | "Array.isWithin"), _); _ } as within), a :: b :: tolerance :: rest) ->
      let given = [ ("the left side", a); ("the right side", b); ("the tolerance", tolerance) ] in
      Some (given, { e with e = Call (within, List.map (fun (name, (value : expr)) -> { value with e = Local name }) given @ rest) })
  | _ -> None

(* A for in a test: `.failed` has said in there what does not hold. *)
let has_said e = match e.e with Call ({ e = Global (".said", _); _ }, _) -> true | _ -> false

type test =
  | Row of { name : string; actual : expr; expected : expr }
  | Block of { name : string; body : statement list }
  | Property of { name : string; draws : (string * string * ty) list; fitting : fitting option; body : statement list } (* name, local, type *)

(* Lengths and limits behind the `for` of a property. `bounds`: of each value that is drawn; `conditions`: what is true of all together. *)
and fitting = { bounds : bounds list; conditions : condition list }

(* `between`: the least and the most that a number or a length can be. `parts`: the same for the types inside of this one, each with its number, as in Common.limits. *)
and bounds = { between : (expr * expr option) option; parts : (int * bounds) list }

type program = {
  types : Types.table;
  functions : (string, func) Hashtbl.t;
  constants : (string, expr) Hashtbl.t;
  tests : test list;
  file : string; (* the one that the compiler was given, as in the positions *)
  hides : bool; (* some opaque type has no text of its own. Asked of all files, also if `functions` lacks some: see Check.wanted *)
  packages : (string * string) list; (* those that it uses, each with the folder of its files, as in the positions *)
}

(* Is there one among these types whose own text is not among these functions? *)
let is_silent functions name (d : declared) = d.opaque && not (Hashtbl.mem functions (below_id name Common.own_look))

(* The same as a built program has it: see `built`. A plain record outside of its type was proven to keep the rule. But where the rule calls a function, or can stop, the proof
   takes for true what is only true behind a call that has come back: place(names, now) < length(names) says that there is a name. So the rule is asked there all the same.
   And what stops in the evaluator stops here. *)
let built_program program =
  let asked = Hashtbl.create 8 in
  let rule ty = match look ty with
    | Con (key, types) when is_ruled program.types key ->
        if not (Hashtbl.mem asked key) then
          Hashtbl.replace asked key
            (match Hashtbl.find_opt program.functions (rule_id key) with
            | Some rule -> not (List.for_all (fun c -> is_quiet c.test) (requires_when_built rule))
            (* Its file was not read, so nobody gets to this code: see Reach. If somebody does all the same, Lower finds no such function. *)
            | None -> true);
        if Hashtbl.find asked key then Some (rule_id key, types) else None
    | _ -> None
  in
  let any = Hashtbl.fold (fun _ d found -> found || d.ruled) program.types false in
  let rec has_kept rule e = (match e.e with Keeps _ -> true | Product _ -> any && rule e.ty <> None | _ -> false) || List.exists (has_kept rule) (children e) in
  let of_function _ f all =
    (* The rule of a type and its `make` ask before they make the record. One of another type they make like anybody else. *)
    let own = if any then Option.map fst (made_for program.types f.id) else None in
    let rule = if own = None then rule else fun ty -> match look ty with Con (key, _) when own = Some key -> None | _ -> rule ty in
    let has_kept = has_kept rule in
    let in_body = match f.body with Some (Here body) -> has_kept body | _ -> false in
    let promises_nothing = f.requires = [] && f.validates = [] && f.ensures = [] in
    if not (in_body || ((not promises_nothing) && List.exists has_kept (conditions f))) then all
    else
      let built = built ~rule in
      let one (c : condition) = { c with test = built c.test } in
      {
        f with
        body = (match f.body with Some (Here body) -> Some (Here (built body)) | other -> other);
        requires = List.map one f.requires;
        validates = List.map (fun (test, bad) -> (built test, built bad)) f.validates;
        ensures = List.map (fun promise -> { promise with holds = one promise.holds }) f.ensures;
      }
      :: all
  in
  let functions = Hashtbl.fold of_function program.functions [] in
  let has_kept = has_kept rule and built = built ~rule in
  let constants = Hashtbl.fold (fun name value all -> if has_kept value then (name, built value) :: all else all) program.constants [] in
  let statement = function Assert (test, pos) -> Assert (built test, pos) | Bind (pattern, value) -> Bind (pattern, built value) in
  let test = function
    | (Block { body; _ } | Property { body; _ }) as same when not (List.exists (function Assert (e, _) | Bind (_, e) -> has_kept e) body) -> same
    | Block block -> Block { block with body = List.map statement block.body }
    | Property property -> Property { property with body = List.map statement property.body }
    | Row row -> Row { row with actual = built row.actual; expected = built row.expected }
  in
  let changed table key all = if all = [] then table else let table = Hashtbl.copy table in List.iter (fun one -> let name, value = key one in Hashtbl.replace table name value) all; table in
  { program with functions = changed program.functions (fun f -> (f.id, f)) functions; constants = changed program.constants Fun.id constants; tests = List.map test program.tests }

(* Below a type of the program can stand a function with any name, which means nothing here. *)
let of_library functions id = match Hashtbl.find_opt functions id with Some (f : func) -> f.at.file = "library" | None -> false

(* Functions of the library that stop in the name of their caller: `line 3: division by zero`, where 3 is the line of the program that calls them or hands
   them on. There is one of each, and it gets the place as an argument behind the others; it hands that on to those of these that it calls itself.
   Any other function of the library hands them its own name, `in gcd: `, since nobody told it a line. *)
let in_name_of_caller = function
  | ".stop" | ".impossible" | ".failed" | "I64.quotient" | "I64.remainder" | "I64.floorDiv" | "I64.modulo" | "I64.abs" | "F64.truncate" | "F64.floor" | "F64.ceiling"
  | "F64.round" | "Array.sum" | "F64.sumOf" | "F64.sumFrom" | "F64.sumItems" | "F64.sumItemsFrom" | "F64.timesLines" | "I64.sumItems" | "I64.sumItemsFrom" | "I64.sumEach" | "I64.sumEachFrom" | "I64.sumOfHalves" | "date.Date.addDays"
  | "I64.sumOfRange" | "Array.product" | "Array.productOf" | "I64.productOf" | "I64.noProduct" | "Array.range" | "Array.through" | "Array.numbers"
  | "I64.countBelow" | "I64.countThrough" | "F64.exp" | "F64.pow" | "I64.pow" -> true
  | _ -> false

(* Functions of the library in which no sum, difference or product can get too large, whatever they are given: notes/math.md shows it for each. Compiled, they
   do not look after each step; the evaluator does, and ÷ always does. exp and pow look at their result. No program can say this of its own functions. *)
let stays_finite = function
  | "F64.abs" | "F64.scaled" | "F64.exponential" | "F64.logarithm" | "F64.sumOfThree" | "F64.power" | "F64.positivePower" | "F64.twoTo" | "F64.wave" | "F64.nearSin" | "F64.nearCos"
  | "F64.nearTan" | "F64.farWave" | "F64.sumOfPlaces" | "F64.lostBySum" | "F64.asinOf" | "F64.arcRatio" | "F64.acos" | "F64.atanOf" | "F64.nearAtan" | "F64.angle" -> true
  | _ -> false

(* What a stop in a function of the library names if nobody told it a line: `in gcd: `. For a sign below a type, the type. *)
let within id =
  match List.rev (String.split_on_char '.' id) with own :: owner :: _ when Common.is_unnamed own -> Printf.sprintf "in %s: " owner | own :: _ -> Printf.sprintf "in %s: " own | [] -> ""

(* What stands below a type for a sign, for 0 or for its look, and what its type parameters stand for. *)
let own_function program ty name =
  match look ty with Con (key, parts) when Hashtbl.mem program.functions (below_id key name) -> Some (below_id key name, parts) | _ -> None

(* What is taken for a value of this type, or for the parts of it: its <, its look or its toJson. `find` gives that of one type; the parts of such a type
   do not count. Some None: neither do these, but there is nothing to find. *)
let below_parts program find ty =
  let seen = Hashtbl.create 8 and within = limit () in
  let rec go ty =
    let ty = look ty in
    match find ty with
    | Some found -> Option.to_list found
    | None -> (
        match ty with
        | Tuple parts -> List.concat_map go parts
        | Con (name, parts) when (not (Hashtbl.mem seen ty)) && within ty -> (
            Hashtbl.replace seen ty ();
            let all = List.concat_map go in
            match shape program.types name parts with Basic -> all parts | Record fields -> all (List.map snd fields) | Cases cases -> all (List.concat_map snd cases))
        | _ -> [])
  in
  go ty

let orders program = below_parts program (fun ty -> Option.map Option.some (own_function program ty "<"))

(* The function for the text of a type, and what its type parameters stand for, if the text is not that of its parts: WordError.shown in the
   library, and what stands below a type of the program as f"{Cents(n)}" ← … *)
let own_text program ty =
  match look ty with
  | Con _ when own_function program ty Common.own_look <> None -> own_function program ty Common.own_look
  | Con (name, []) when of_library program.functions (name ^ ".shown") -> Some (name ^ ".shown", [])
  | _ -> None

(* A library type that is a text to the world outside has both of these functions: date.Date.parse and date.Date.shown. *)
let is_text functions name = of_library functions (name ^ ".parse") && of_library functions (name ^ ".shown")

(* What stands around such a text where a value is shown as a program makes it: must(std.date.Date.parse("2024-02-29")). *)
let around_text program ty =
  match look ty with
  | Con (name, []) when is_text program.functions name -> Some (Printf.sprintf "must(%s.parse(\"" (in_std name), "\"))")
  | _ -> None

(* The file of this place as it stands in the names of types: "" for the one that the compiler was given. *)
let file_of (program : program) (pos : Place.pos) =
  if pos.file = program.file then "" else if pos.file = "library" then "the library"
  else
    let own = Filename.remove_extension (Filename.basename pos.file) in
    match if program.packages = [] then None else List.find_opt (fun (_, folder) -> String.starts_with ~prefix:folder pos.file) program.packages with
    | Some (package, _) -> in_package package own
    | None -> own

(* An opaque type without a text of its own shows only its name in other files. `from`: the file with the f-string, None: somebody who may see all. *)
let hides_text program from ty =
  match (look ty, from) with
  | Con (name, _), Some file -> is_opaque program.types name && fst (split_file name) <> file && own_text program ty = None
  | _ -> false

(* A value of the program, so nobody's package stands in it: the tests of a package have to hold for those who use it. *)
let hidden_text ty = match look ty with Con (name, _) -> plain name ^ "(…)" | _ -> ""

(* The same for its random values: a Date has to be a day that exists. *)
let own_random program ty =
  match look ty with
  | Con (name, []) when of_library program.functions (name ^ ".random") -> Some (name ^ ".random")
  | _ -> None
