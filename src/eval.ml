(* A second answer for tests: works out a checked program step by step, without the native code or the runtime.

   It shares the front of the compiler and the library with the native programs, and nothing behind that. It is slow and
   simple on purpose. *)

open Types
open Typed

type value =
  | I of int64 (* also Bool, Rune and Unit *)
  | F of float
  | S of string
  | A of value array
  | P of value list (* a tuple or a record *)
  | C of int * value list
  | Func of (value list -> value)

exception Stop of string
exception Return of value
exception Went of int64 (* how a primitive ended, as a number of io.error *)

(* What the program prints, the words it was started with, and what waits between two primitives. *)
let printed = Buffer.create 256
let words = ref []
let loaded = ref ""
let reason = ref ""

module Names = Map.Make (String)

type env = { program : program; vars : (string * ty) list; locals : value Names.t }

let stop format = Printf.ksprintf (fun message -> raise (Stop message)) format

let place (program : program) pos = Syntax.place ~main:program.file pos

let truth b = I (if b then 1L else 0L)
let int = function I n -> n | _ -> failwith "expected an I64"
let float = function F x -> x | _ -> failwith "expected an F64"
let text = function S s -> s | _ -> failwith "expected a text"
let items = function A a -> a | _ -> failwith "expected an array"
let apply f arguments = match f with Func f -> f arguments | _ -> failwith "expected a function"

(* ---- numbers ---- *)

let arithmetic program pos op a b =
  let too_large sign = stop "%s%Ld %s %Ld does not fit into 64 bits" (place program pos) a sign b in
  let open Int64 in
  match (op : Syntax.arithmetic) with
  | Add ->
      let r = add a b in
      if compare a 0L >= 0 = (compare b 0L >= 0) && compare r 0L >= 0 <> (compare a 0L >= 0) then too_large "+" else r
  | Sub ->
      let r = sub a b in
      if compare a 0L >= 0 <> (compare b 0L >= 0) && compare r 0L >= 0 <> (compare a 0L >= 0) then too_large "-" else r
  | Mul ->
      let r = mul a b in
      if a <> 0L && ((a = -1L && b = min_int) || (b = -1L && a = min_int) || div r a <> b) then too_large "×" else r
  | Div | FloorDiv -> failwith "handled elsewhere"

let float_arithmetic program pos op a b =
  let r =
    match (op : Syntax.arithmetic) with
    | Add -> a +. b
    | Sub -> a -. b
    | Mul -> a *. b
    | Div -> if b = 0.0 then stop "%sdivision by zero" (place program pos) else a /. b
    | FloorDiv -> failwith "handled elsewhere"
  in
  if Float.is_finite r then r else stop "%sthe result is too large for an F64" (place program pos)

(* As Rust writes it with {:?}: the shortest text that reads back as the same number. *)
let float_text x =
  let rec shortest n =
    let s = Printf.sprintf "%.*e" n x in
    if n >= 17 || float_of_string s = x then s else shortest (n + 1)
  in
  if x = 0.0 then if 1.0 /. x < 0.0 then "-0.0" else "0.0"
  else
    let s = shortest 0 in
    let e = String.index s 'e' in
    let exponent = int_of_string (String.sub s (e + 1) (String.length s - e - 1) |> fun t -> if t.[0] = '+' then String.sub t 1 (String.length t - 1) else t) in
    let negative = s.[0] = '-' in
    let digits = String.concat "" (String.split_on_char '.' (String.sub s (Bool.to_int negative) (e - Bool.to_int negative))) in
    let n = String.length digits in
    let body =
      if exponent < -4 || exponent >= 16 then
        String.sub digits 0 1 ^ (if n > 1 then "." ^ String.sub digits 1 (n - 1) else "") ^ "e" ^ string_of_int exponent
      else if exponent < 0 then "0." ^ String.make (-exponent - 1) '0' ^ digits
      else if n <= exponent + 1 then digits ^ String.make (exponent + 1 - n) '0' ^ ".0"
      else String.sub digits 0 (exponent + 1) ^ "." ^ String.sub digits (exponent + 1) (n - exponent - 1)
    in
    (if negative then "-" else "") ^ body

(* ---- what a type brings along ---- *)

let parts_of program ty =
  match look ty with
  | Tuple parts -> `Product (List.map (fun ty -> ("", ty)) parts)
  | Con ("Dict", [ key; value ]) -> `Dict (key, value)
  | Con (name, arguments) -> (
      match shape program.types name arguments with
      | Record fields -> `Product fields
      | Cases cases -> `Cases (name, cases)
      | Basic -> ( match arguments with [ item ] when name = "Array" -> `Array item | _ -> `Basic name))
  | Fun _ -> `Basic "function"
  | _ -> `Basic "Unit"

(* The entries of a Dict: key and value. *)
let pairs = function
  | P (A entries :: _) -> List.filter_map (function C (_, [ _; key; value ]) -> Some (key, value) | _ -> None) (Array.to_list entries)
  | _ -> failwith "expected a Dict"

(* `func`, which stands further down. *)
let run_function : (program -> string -> value list -> value) ref = ref (fun _ _ _ -> failwith "run_function")

(* `sorted`: the items of a Set in an order that does not depend on how it was made, for its hash. *)
let rec show ?(sorted = false) program ty value =
  let show = show ~sorted in
  match (parts_of program ty, value) with
  | _ when own_text program ty <> None -> (
      match !run_function program (Option.get (own_text program ty)) [ value ] with S text -> text | _ -> failwith "shown")
  | `Basic "Bool", I n -> if n = 0L then "false" else "true"
  | `Basic "Rune", I n -> Syntax.quoted ~mark:'\'' (Syntax.utf8 (Int64.to_int n))
  | `Basic "Unit", _ -> "()"
  | `Basic "function", _ -> "function"
  | _, I n -> Int64.to_string n
  | _, F x -> float_text x
  | _, S s -> Syntax.quoted s
  | `Dict (k, v), dict ->
      let one (key, value) = "(" ^ show program k key ^ ", " ^ show program v value ^ ")" in
      "Dict.from([" ^ String.concat ", " (List.map one (pairs dict)) ^ "])"
  | _, P [ dict ] when (match look ty with Con ("Set", _) -> true | _ -> false) ->
      let item = match look ty with Con (_, [ item ]) -> item | _ -> assert false in
      let all = List.map (fun (key, _) -> show program item key) (pairs dict) in
      "Set.from([" ^ String.concat ", " (if sorted then List.sort compare all else all) ^ "])"
  | `Array item, A a -> "[" ^ String.concat ", " (List.map (show program item) (Array.to_list a)) ^ "]"
  | `Product fields, P parts ->
      let named = List.exists (fun (name, _) -> name <> "") fields in
      let one (name, ty) part = (if named then name ^ ": " else "") ^ show program ty part in
      let inside = String.concat ", " (List.map2 one fields parts) in
      if named then "⟨" ^ inside ^ "⟩" else "(" ^ inside ^ ")"
  | `Cases (name, cases), C (tag, [ one ]) when is_kinds name -> show program (List.hd (snd (List.nth cases tag))) one
  | `Cases (type_name, cases), C (tag, parts) ->
      let name, types = List.nth cases tag in
      let name = word_of program.types type_name tag name in
      if parts = [] then name else name ^ "(" ^ String.concat ", " (List.map2 (show program) types parts) ^ ")"
  | _ -> failwith "show"

(* As in f"{value}": a text or a character as it is. *)
let rec top_text program ty value =
  match (look ty, parts_of program ty, value) with
  | _, _, S s -> s
  | Con ("Rune", _), _, I r -> Syntax.utf8 (Int64.to_int r)
  | _, `Cases (name, cases), C (tag, [ one ]) when is_kinds name -> top_text program (List.hd (snd (List.nth cases tag))) one
  | _ -> show program ty value

let rec equal program ty a b =
  let all types a b = List.for_all2 (fun ty (a, b) -> equal program ty a b) types (List.combine a b) in
  match (parts_of program ty, a, b) with
  | _, I a, I b -> a = b
  | _, F a, F b -> a = b
  | _, S a, S b -> a = b
  | `Dict (k, v), a, b ->
      let a = pairs a and b = pairs b in
      let there (key, value) = List.exists (fun (other, found) -> equal program k key other && equal program v value found) b in
      List.length a = List.length b && List.for_all there a
  | `Array item, A a, A b -> Array.length a = Array.length b && Array.for_all2 (equal program item) a b
  | `Product fields, P a, P b -> all (List.map snd fields) a b
  | `Cases (_, cases), C (i, a), C (j, b) -> i = j && all (snd (List.nth cases i)) a b
  | _ -> failwith "equal"

let rec order program ty a b =
  let rec all types a b =
    match (types, a, b) with
    | ty :: types, x :: a, y :: b ->
        let found = order program ty x y in
        if found <> 0 then found else all types a b
    | _ -> 0
  in
  match (parts_of program ty, a, b) with
  | _, I a, I b -> Int64.compare a b
  | _, F a, F b -> compare a b
  | _, S a, S b -> compare a b
  | `Cases ("Descending", [ (_, [ item ]) ]), C (_, [ a ]), C (_, [ b ]) -> order program item b a
  | `Product fields, P a, P b -> all (List.map snd fields) a b
  | `Cases (_, cases), C (i, a), C (j, b) -> if i = j then all (snd (List.nth cases i)) a b else Int.compare i j
  | _ -> failwith "order"

(* The same generator as in the runtime, so that properties see the same values. *)
let seed = ref 1L

let mix value =
  let open Int64 in
  let value = mul (logxor value (shift_right_logical value 30)) 0xbf58476d1ce4e5b9L in
  let value = mul (logxor value (shift_right_logical value 27)) 0x94d049bb133111ebL in
  logxor value (shift_right_logical value 31)

let random_below limit =
  seed := Int64.add !seed 0x9e3779b97f4a7c15L;
  let value = mix !seed in
  if limit = 0L then value else Int64.rem (Int64.shift_right_logical value 1) limit

(* ---- programs ---- *)

let rec tries e = has_try e.e

and has_try = function
  | Try _ -> true
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Global _ | Constant _ | Lambda _ | Itself _ -> false
  | Join all | Case (_, all) | Product all -> List.exists tries all
  | Show a | Part (a, _) | Negative a | ToFloat a | Is (a, _) -> tries a
  | Array items -> List.exists (function One a | Spread a -> tries a) items
  | Index (a, b) | Let (_, a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> tries a || tries b
  | Call (f, all) -> List.exists tries (f :: all)
  | If (a, b, c) -> tries a || tries b || tries c
  | Match (a, arms) ->
      tries a || List.exists (fun (arm : arm) -> tries arm.body || Option.fold ~none:false ~some:tries arm.guard) arms

(* The same for a function, looked up only once: calls are frequent. *)
let known_tries : (string, bool) Hashtbl.t = Hashtbl.create 64

let returns_early id body =
  match Hashtbl.find_opt known_tries id with
  | Some found -> found
  | None ->
      let found = tries body in
      Hashtbl.replace known_tries id found;
      found

(* Goes on with `next` and the names of the pattern if it fits. If `next` gives None, the other alternatives are tried. *)
let rec fits_and : 'a. value Names.t -> pattern -> value -> (value Names.t -> 'a option) -> 'a option =
 fun locals pattern value next ->
  let rec all locals patterns values next =
    match (patterns, values) with
    | p :: patterns, v :: values -> fits_and locals p v (fun locals -> all locals patterns values next)
    | _ -> next locals
  in
  let test b = if b then next locals else None in
  match (pattern.p, value) with
  | PAny, _ -> next locals
  | PName name, _ -> next (Names.add name value locals)
  | PInt n, I m -> test (n = m)
  | PRange (a, b), I n -> test (a <= n && n <= b)
  | PText t, S s -> test (t = s)
  | PCase (tag, _), I n -> test (Int64.of_int tag = n)
  | PCase (tag, parts), C (other, values) -> if tag = other then all locals parts values next else None
  | PProduct parts, P values -> all locals parts values next
  | POr parts, _ when bound pattern = [] -> test (List.exists (fun p -> fits_and locals p value Option.some <> None) parts)
  | POr parts, _ -> List.find_map (fun p -> fits_and locals p value next) parts
  | PArray (before, rest, after), A values ->
      let n = Array.length values and b = List.length before and a = List.length after in
      let part from size = Array.to_list (Array.sub values from size) in
      if n < b + a || (rest = None && n > b + a) then None
      else
        let middle = if rest = None then [] else [ A (Array.sub values b (n - a - b)) ] in
        all locals (before @ Option.to_list rest @ after) (part 0 b @ middle @ part (n - a) a) next
  | _ -> failwith "pattern"

let fits locals pattern value = fits_and locals pattern value Option.some

let constants : (string, value) Hashtbl.t = Hashtbl.create 16

let rec eval env e =
  match e.e with
  | Int n -> if e.ty != i64 && look (substitute env.vars e.ty) = f64 then F (Int64.to_float n) else I n
  | Float x -> F x
  | Text t -> S t
  | Rune r -> I (Int64.of_int r)
  | Bool b -> truth b
  | Unit -> I 0L
  | Join pieces -> S (String.concat "" (List.map (fun e -> text (eval env e)) pieces))
  | Show value -> S (top_text env.program (substitute env.vars value.ty) (eval env value))
  | Local name -> Names.find name env.locals
  | Global (id, types) ->
      (* A call has the same place as the name in it. *)
      let types = List.map (substitute env.vars) types in
      let f = Hashtbl.find env.program.functions id in
      if f.requires = [] then Func (func env.program id types)
      else
        Func (fun arguments ->
            let own = inside env.program f types arguments in
            List.iter (fun c -> need own c (place env.program e.pos)) f.requires;
            func env.program id types arguments)
  | Constant name -> (
      match Hashtbl.find_opt constants name with
      | Some value -> value
      | None ->
          let value = eval { env with vars = []; locals = Names.empty } (Hashtbl.find env.program.constants name) in
          Hashtbl.replace constants name value;
          value)
  | Case (tag, parts) -> C (tag, List.map (eval env) parts)
  | Product parts -> P (List.map (eval env) parts)
  | Part (value, i) -> ( match eval env value with P parts -> List.nth parts i | _ -> failwith "part")
  | Array all ->
      A (Array.concat (List.map (function One x -> [| eval env x |] | Spread xs -> items (eval env xs)) all))
  | Index (xs, i) ->
      let xs = items (eval env xs) in
      let i = int (eval env i) in
      if i < 0L || i >= Int64.of_int (Array.length xs) then
        stop "%sindex %Ld is out of bounds, the length is %d" (place env.program e.pos) i (Array.length xs)
      else xs.(Int64.to_int i)
  | Call ({ e = Global ((("I64.quotient" | "I64.remainder") as id), _); _ }, arguments) when e.pos.file <> "library" ->
      (* So that a stop names the line of the caller. *)
      primitive env.program e.pos id [] (List.map (eval env) arguments)
  | Call (f, arguments) ->
      let f = eval env f in
      let arguments = List.map (eval env) arguments in
      apply f arguments
  | Lambda (params, body) ->
      let run arguments =
        let locals = List.fold_left2 (fun locals (p, _) v -> Option.get (fits locals p v)) env.locals params arguments in
        eval { env with locals } body
      in
      Func (if tries body then fun arguments -> try run arguments with Return value -> value else run)
  | Itself (name, lambda) ->
      let made = ref (Func (fun _ -> assert false)) in
      let itself = Func (fun arguments -> apply !made arguments) in
      made := eval { env with locals = Names.add name itself env.locals } lambda;
      !made
  | Is _ -> truth (holds env e <> None)
  | If (test, yes, no) -> ( match holds env test with Some env -> eval env yes | None -> eval env no)
  | Match (value, arms) ->
      let value = eval env value in
      let rec go = function
        | [] -> failwith "no case fits"
        | arm :: rest -> (
            let guarded locals =
              let env = { env with locals } in
              match arm.guard with None -> Some env | Some guard -> holds env guard
            in
            match fits_and env.locals arm.pattern value guarded with Some env -> eval env arm.body | None -> go rest)
      in
      go arms
  | Let (pattern, value, body) ->
      let value = eval env value in
      eval { env with locals = Option.get (fits env.locals pattern value) } body
  | Arithmetic (FloorDiv, a, b) ->
      let a = eval env a in
      let b = eval env b in
      func env.program "I64.floorDiv" [] [ a; b ]
  | Arithmetic (op, a, b) -> (
      let a = eval env a in
      let b = eval env b in
      match (a, b) with
      | I a, I b -> I (arithmetic env.program e.pos op a b)
      | a, b -> F (float_arithmetic env.program e.pos op (float a) (float b)))
  | Compare (op, a, b) -> (
      let ty = substitute env.vars a.ty in
      let a = eval env a in
      let b = eval env b in
      let order () = order env.program ty a b in
      match op with
      | Eq -> truth (equal env.program ty a b)
      | Ne -> truth (not (equal env.program ty a b))
      | Lt -> truth (order () < 0)
      | Le -> truth (order () <= 0)
      | Gt -> truth (order () > 0)
      | Ge -> truth (order () >= 0))
  | Negative a -> ( match eval env a with I n -> I (arithmetic env.program e.pos Sub 0L n) | a -> F (-.float a))
  | ToFloat a -> F (Int64.to_float (int (eval env a)))
  | Try value -> ( match eval env value with C (0, [ value ]) -> value | bad -> raise (Return bad))

(* With the names that the condition binds; None if it is false. *)
and holds env test =
  match test.e with
  | Is (value, pattern) -> Option.map (fun locals -> { env with locals }) (fits env.locals pattern (eval env value))
  | If (a, b, { e = Bool false; _ }) -> Option.bind (holds env a) (fun env -> holds env b)
  | _ -> if int (eval env test) <> 0L then Some env else None

and func program id types arguments =
  let f = Hashtbl.find program.functions id in
  match f.body with
  | None -> primitive program f.at id types arguments
  | Some body ->
      let env = inside program f types arguments in
      let run () = if returns_early id body then try eval env (whole f body) with Return value -> value else eval env (whole f body) in
      if f.ensures = [] then run ()
      else
        let value = run () in
        let one (patterns, (c : condition)) =
          let locals = List.fold_left (fun locals p -> Option.bind locals (fun locals -> fits locals p value)) (Some env.locals) patterns in
          Option.iter (fun locals -> need { env with locals } c (place program c.test.pos)) locals
        in
        List.iter one f.ensures;
        value

(* What the body and the conditions of a function see. *)
and inside program f types arguments =
  let locals = List.fold_left2 (fun locals (p, _) v -> Option.get (fits locals p v)) Names.empty f.params arguments in
  { program; vars = List.combine f.types types; locals }

and need env (c : condition) at =
  if int (eval env c.test) = 0L then
    let one (name, (e : expr)) =
      let ty = look (substitute env.vars e.ty) and value = eval env e in
      let size, what =
        match (ty, value) with
        | Con ("Array", _), A items -> (I (Int64.of_int (Array.length items)), "items")
        | Con ("String", _), text -> (func env.program "String.length" [] [ text ], "characters")
        | _ -> (I 0L, "")
      in
      name ^ " = " ^ text (func env.program "String.shortened" [] [ S (show env.program ty value); size; S what ])
    in
    stop "%s%s%s" at c.words (if c.shown = [] then "" else ", but " ^ String.concat ", " (List.map one c.shown))

(* What the runtime or the compiler has. *)
and primitive program pos id types arguments =
  let went_well work =
    I (try work (); 0L with
      | Unix.Unix_error (error, _, _) -> (
          match error with
          | ENOENT | ENOTDIR -> 1L
          | EACCES | EPERM | EROFS -> 2L
          | ENOSPC -> 3L
          | EPIPE -> 6L
          | _ -> reason := Unix.error_message error; 7L)
      | Went number -> number)
  in
  let part s from until =
    if from < 0L || until < from || until > Int64.of_int (String.length s) then stop "a text ends before this place"
    else String.sub s (Int64.to_int from) (Int64.to_int (Int64.sub until from))
  in
  match (id, arguments) with
  | ".compare", [ a; b ] -> I (Int64.of_int (compare (order program (List.hd types) a b) 0))
  | ".hash", [ value ] -> I (Int64.of_int (Hashtbl.hash (show ~sorted:true program (List.hd types) value)))
  | ".randomBelow", [ I limit ] -> I (random_below limit)
  | ".stop", [ S why ] -> stop "%s" why
  | "F64.from", [ I n ] -> F (Int64.to_float n)
  | "F64.whole", [ F x ] -> I (Int64.of_float x)
  | "F64.root", [ F x ] -> F (sqrt x)
  | "F64.read", [ S s ] -> F (float_of_string s)
  | "Rune.isLetter", [ I r ] -> truth (Letters.is_letter (Int64.to_int r))
  | "Rune.isUpper", [ I r ] -> truth (Letters.is_upper (Int64.to_int r))
  | "Rune.isLower", [ I r ] -> truth (Letters.is_lower (Int64.to_int r))
  | "String.upper", [ S s ] -> S (Letters.upper s)
  | "String.lower", [ S s ] -> S (Letters.lower s)
  | "F64.formatFixed", [ F x; I places ] ->
      if places < 0L || places > 1000L then stop "formatFixed takes 0 to 1000 places"
      else S (Printf.sprintf "%.*f" (Int64.to_int places) x)
  | ("I64.quotient" | "I64.remainder"), [ I a; I b ] ->
      let name = String.sub id 4 (String.length id - 4) in
      if b = 0L then stop "%sdivision by zero" (place program pos)
      else if name = "quotient" then
        if b = -1L then I (arithmetic program pos Sub 0L a) else I (Int64.div a b)
      else I (if b = -1L then 0L else Int64.rem a b)
  | "Array.length", [ A a ] -> I (Int64.of_int (Array.length a))
  | "Array.withRoom", _ -> A [||]
  | "Array.push", [ A a; item ] -> A (Array.append a [| item |])
  | "Array.append", [ A a; A b ] -> A (Array.append a b)
  | "Array.slice", [ A a; I from; I until ] ->
      if from < 0L || until < from || until > Int64.of_int (Array.length a) then
        stop "slice: %Ld to %Ld is not in an array of length %d" from until (Array.length a);
      A (Array.sub a (Int64.to_int from) (Int64.to_int (Int64.sub until from)))
  | "Array.at", [ A a; I i ] -> a.(Int64.to_int i)
  | "Array.repeat", [ I n; item ] -> A (Array.make (Int64.to_int (max 0L n)) item)
  | "I64.bitAnd", [ I a; I b ] -> I (Int64.logand a b)
  | "I64.shiftRight", [ I a; I b ] -> I (Int64.shift_right_logical a (Int64.to_int b))
  | "Array.exchange", [ A a; I i; _ ] -> P [ a.(Int64.to_int i); primitive program pos "Array.put" types arguments ]
  | "Array.put", [ A a; I i; item ] ->
      let new_ = Array.copy a in
      new_.(Int64.to_int i) <- item;
      A new_
  | "Array.join", [ A pieces; S separator ] -> S (String.concat separator (List.map text (Array.to_list pieces)))
  | "Array.sum", [ A a ] when look (List.hd types) = i64 ->
      (* Two halves, since a total in between may need more than 64 bits. *)
      let split n = (Int64.shift_right n 32, Int64.logand n 0xFFFFFFFFL) in
      let high, low =
        Array.fold_left (fun (h, l) n -> let a, b = split (int n) in (Int64.add h a, Int64.add l b)) (0L, 0L) a
      in
      let carry, low = split low in
      let high = Int64.add high carry in
      if high < -0x80000000L || high > 0x7FFFFFFFL then stop "the sum does not fit into 64 bits"
      else I (Int64.logor (Int64.shift_left high 32) low)
  | "Array.sum", [ a ] -> func program "F64.sumOf" [] [ a ]
  | "String.byteLength", [ S s ] -> I (Int64.of_int (String.length s))
  | "String.byteAt", [ S s; I i ] -> I (Int64.of_int (Char.code (part s i (Int64.succ i)).[0]))
  | "String.byteSlice", [ S s; I from; I until ] -> S (part s from until)
  | "String.runeAtByte", [ S s; I i ] ->
      I (Int64.of_int (Uchar.to_int (Uchar.utf_decode_uchar (String.get_utf_8_uchar s (Int64.to_int i)))))
  | "Rune.codePoint", [ rune ] -> rune
  | "cli.args", [] ->
      let valid i word = if String.is_valid_utf_8 word then S word else stop "word %d behind the name of the program is not valid UTF-8" (i + 1) in
      A (Array.of_list (List.mapi valid !words))
  | "io.write", [ S line ] -> Buffer.add_string printed (line ^ "\n"); I 0L
  | "io.reason", [] -> S !reason
  | "fs.loaded", [] -> S !loaded
  | "fs.load", [ S path ] ->
      went_well (fun () ->
          if String.contains path '\000' then raise (Went 1L);
          let file = Unix.openfile path [ Unix.O_RDONLY ] 0 in
          Fun.protect ~finally:(fun () -> Unix.close file) (fun () ->
              let most = 8 * 1024 * 1024 in
              let bytes = Bytes.create (most + 1) in
              let rec go used =
                let count = Unix.read file bytes used (most + 1 - used) in
                if used + count > most then raise (Went 4L) else if count = 0 then used else go (used + count)
              in
              let text = Bytes.sub_string bytes 0 (go 0) in
              if not (String.is_valid_utf_8 text) then raise (Went 5L);
              loaded := text))
  | "Rune.text", [ I r ] -> S (Syntax.utf8 (Int64.to_int r))
  | _ -> failwith ("the evaluator has no " ^ id)

let () = run_function := fun program id arguments -> func program id [] arguments

(* ---- values for properties ---- *)

let rec random program ty =
  match parts_of program ty with
  | `Basic "I64" -> func program "I64.random" [] []
  | `Basic "String" -> func program "String.random" [] []
  | `Basic "Bool" -> I (random_below 2L)
  | `Basic "Rune" -> I (Int64.add 32L (random_below 95L))
  | `Basic "F64" -> F (Int64.to_float (int (random program i64)) /. 8.0)
  | `Basic _ -> I 0L
  | `Dict (k, v) -> func program "Dict.from" [ k; v ] [ random program (Types.array (Tuple [ k; v ])) ]
  | `Array item -> func program "Array.randomWith" [ item ] [ Func (fun _ -> random program item) ]
  | `Product fields -> P (List.map (fun (_, ty) -> random program ty) fields)
  | `Cases (_, cases) ->
      let tag = Int64.to_int (random_below (Int64.of_int (List.length cases))) in
      C (tag, List.map (random program) (snd (List.nth cases tag)))

(* ---- the same surface as a native program: what it prints, and how it ends ---- *)

type outcome = { out : string; err : string; code : int }

let run_main ?(arguments = []) program input =
  Hashtbl.reset constants;
  Hashtbl.reset known_tries;
  Buffer.clear printed;
  words := arguments;
  let main = Hashtbl.find program.functions "main" in
  let ended err code = { out = Buffer.contents printed; err; code } in
  let rec failed ty value =
    let line text = if text = "" then "" else text ^ "\n" in
    match (look ty, parts_of program ty, value) with
    | Con ("cli.Exit", _), _, P [ I code; S message ] ->
        if code < 1L || code > 125L then stop "cli.exit takes a code from 1 to 125, not %Ld" code;
        ended (line message) (Int64.to_int code)
    | _, `Cases (name, cases), C (tag, [ one ]) when is_kinds name -> failed (List.hd (snd (List.nth cases tag))) one
    | _ -> ended (line (top_text program ty value)) 1
  in
  try
    if arguments <> [] && not (List.mem "args" main.uses) then ended (Printf.sprintf "this program takes no words, but got %s\n" (Syntax.quoted (List.hd arguments))) 2
    else
      match (main.params, look main.result) with
      | [], result -> (
          match (result, func program "main" (List.map (fun _ -> unit) main.types) []) with
          | Con ("Result", [ _; bad ]), C (1, [ error ]) -> failed bad error
          | _ -> ended "" 0)
      | _ -> Buffer.add_string printed (text (func program "main" [] [ S input ])); ended "" 0
  with Stop message -> ended ("stopped: " ^ message ^ "\n") 101

exception Failed of string list

let run_tests program =
  Hashtbl.reset constants;
  Hashtbl.reset known_tries;
  let out = Buffer.create 256 in
  let show ty value = show program ty value in
  let statement env = function
    | Bind (pattern, value) ->
        let value = eval env value in
        { env with locals = Option.get (fits env.locals pattern value) }
    | Assert (test, pos) ->
        let failed why = raise (Failed [ Printf.sprintf "%sthis does not hold%s" (place program pos) why ]) in
        (match test.e with
        | Compare (Eq, a, b) ->
            let left = eval env a in
            let right = eval env b in
            if not (equal program a.ty left right) then failed (Printf.sprintf ": %s = %s" (show a.ty left) (show b.ty right))
        | _ -> if int (eval env test) = 0L then failed "");
        env
  in
  let empty = { program; vars = []; locals = Names.empty } in
  let run = function
    | Row { actual; expected; _ } ->
        let got = eval empty actual in
        let wanted = eval empty expected in
        if not (equal program actual.ty got wanted) then
          raise (Failed [ Printf.sprintf "got %s, expected %s" (show actual.ty got) (show expected.ty wanted) ])
    | Block { body; _ } -> ignore (List.fold_left statement empty body)
    | Property { draws; body; _ } ->
        seed := 1L;
        for _ = 1 to 100 do
          let values = List.map (fun (name, own, ty) -> (name, own, ty, random program ty)) draws in
          let locals = List.fold_left (fun locals (_, own, _, value) -> Names.add own value locals) Names.empty values in
          try ignore (List.fold_left statement { empty with locals } body)
          with Failed reasons ->
            raise (Failed (reasons @ List.map (fun (name, _, ty, value) -> Printf.sprintf "with %s = %s" name (show ty value)) values))
        done
  in
  let name = function Row { name; _ } | Block { name; _ } | Property { name; _ } -> name in
  let failed = ref 0 in
  let total = List.length program.tests in
  try
    List.iter
      (fun test ->
        try run test with
        | Failed reasons ->
            incr failed;
            Buffer.add_string out (Printf.sprintf "FAILED %s\n" (name test));
            List.iter (fun reason -> Buffer.add_string out ("  " ^ reason ^ "\n")) reasons
        | Stop message -> raise (Stop (Printf.sprintf " in the test %s: %s" (name test) message)))
      program.tests;
    Buffer.add_string out (Printf.sprintf "%d tests, %d failed\n" total !failed);
    { out = Buffer.contents out; err = ""; code = (if !failed = 0 then 0 else 1) }
  with Stop message -> { out = Buffer.contents out; err = "stopped" ^ message ^ "\n"; code = 101 }
