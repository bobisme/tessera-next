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
  | R of int64 * int64 (* the first number of a range and how many there are; only as the first argument of a function that goes through it: Ranges *)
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

(* The names in a function, the last one first. There are few, so a list is quicker than a table. *)
module Names = struct
  type 'a t = (string * 'a) list

  let empty = []
  let add name value names = (name, value) :: names
  let rec find name = function (other, value) :: rest -> if String.equal name other then value else find name rest | [] -> raise Not_found
end

(* Without the compare and the hash that work for all types, which cost more than the rest of a call. The first and the last eight bytes of a
   name and its length are enough. A table looks at the lowest bits, and a product carries nothing down: so its upper half is laid over the lower
   one, twice. Otherwise all names that differ only in their last letters would stand in one place. *)
let hash_of_name name =
  let n = String.length name in
  if n >= 8 then
    let eight from = Int64.to_int (String.get_int64_le name from) in
    let mixed = (eight 0 * 0x1E3779B97F4A7C15) lxor eight (n - 8) in
    let mixed = (mixed lxor (mixed lsr 32)) * 0x2545F4914F6CDD1D in
    (mixed lxor (mixed lsr 32)) + n
  else String.fold_left (fun sum c -> (sum * 31) + Char.code c) n name

module Known = Hashtbl.Make (struct
  type t = string

  let equal = String.equal
  let hash = hash_of_name
end)

(* `Within`: a function of the library that stops itself, and `Asked_by`: one that has called a function that stops in the name of its caller. *)
type named = At of Syntax.pos | Within of string | Asked_by of string

type env = { program : program; vars : (string * ty) list; locals : value Names.t; stops_as : named option (* the place that a stop names, if not its own, as in Lower *) }

let stop format = Printf.ksprintf (fun message -> raise (Stop message)) format

let place (program : program) pos = Syntax.place ~main:program.file pos
let at env (e : expr) = match env.stops_as with Some place -> place | None -> At e.pos
let say program = function At pos -> place program pos | Within id | Asked_by id -> Typed.within id

let truth b = I (if b then 1L else 0L)
let int = function I n -> n | _ -> failwith "expected an I64"
let float = function F x -> x | _ -> failwith "expected an F64"
let text = function S s -> s | _ -> failwith "expected a text"
let items = function A a -> a | R _ -> failwith "a range is no array here" | _ -> failwith "expected an array"
let apply f arguments = match f with Func f -> f arguments | _ -> failwith "expected a function"

(* ---- numbers ---- *)

let does_not_fit program at a sign b = stop "%s%Ld %s %Ld does not fit into 64 bits" (say program at) a sign b

let arithmetic program at op a b =
  let open Int64 in
  match (op : Syntax.arithmetic) with
  | Add ->
      let r = add a b in
      if compare a 0L >= 0 = (compare b 0L >= 0) && compare r 0L >= 0 <> (compare a 0L >= 0) then does_not_fit program at a "+" b else r
  | Sub ->
      let r = sub a b in
      if compare a 0L >= 0 <> (compare b 0L >= 0) && compare r 0L >= 0 <> (compare a 0L >= 0) then does_not_fit program at a "-" b else r
  | Mul ->
      let r = mul a b in
      if a <> 0L && ((a = -1L && b = min_int) || (b = -1L && a = min_int) || div r a <> b) then does_not_fit program at a "×" b else r
  | Div | FloorDiv -> failwith "handled elsewhere"

let float_arithmetic program at op a b =
  let r =
    match (op : Syntax.arithmetic) with
    | Add -> a +. b
    | Sub -> a -. b
    | Mul -> a *. b
    | Div -> if b = 0.0 then stop "%sdivision by zero" (say program at) else a /. b
    | FloorDiv -> failwith "handled elsewhere"
  in
  if Float.is_finite r then r else stop "%sthe result is too large for an F64" (say program at)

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
let run_function : (program -> string -> ty list -> value list -> value) ref = ref (fun _ _ _ _ -> failwith "run_function")

(* `from`: see hides_text. `sorted`: for a hash. The items of a Set in an order that does not depend on how it was made, and no texts of the
   program's own, since two that are = could have different ones. `made`: cases as a program makes them, State.Open and not Open or a word. *)
let rec show ?(sorted = false) ?(made = false) ?from program ty value =
  let show = show ~sorted ~made ?from in
  match (parts_of program ty, value) with
  | _ when hides_text program from ty -> hidden_text ty
  | _ when own_text program ty <> None && not sorted -> (
      let id, types = Option.get (own_text program ty) in
      match !run_function program id types [ value ] with
      | S text -> ( match around_text program ty with Some (front, behind) when made -> front ^ text ^ behind | _ -> text)
      | _ -> failwith "shown")
  | `Basic "Bool", I n -> if n = 0L then "false" else "true"
  | `Basic "Rune", I n -> Syntax.quoted ~mark:'\'' (Syntax.utf8 (Int64.to_int n))
  | `Basic "Unit", _ -> "()"
  | `Basic "function", _ -> "function"
  | _, I n -> Int64.to_string n
  | _, F x -> Syntax.float_text x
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
      let one (name, ty) part = (if named then field_text name ^ ": " else "") ^ show program ty part in
      let inside = String.concat ", " (List.map2 one fields parts) in
      if named then "⟨" ^ inside ^ "⟩" else "(" ^ inside ^ ")"
  | `Cases (name, cases), C (tag, [ one ]) when is_kinds name -> show program (List.hd (snd (List.nth cases tag))) one
  | `Cases (type_name, cases), C (tag, parts) ->
      let name, types = List.nth cases tag in
      let name = if made then made_text program.types type_name name else word_of program.types type_name tag name in
      if parts = [] then name else name ^ "(" ^ String.concat ", " (List.map2 (show program) types parts) ^ ")"
  | _ -> failwith "show"

(* As in f"{value}": a text or a character as it is. *)
let rec top_text ?from program ty value =
  match (look ty, parts_of program ty, value) with
  | _, _, S s -> s
  | Con ("Rune", _), _, I r -> Syntax.utf8 (Int64.to_int r)
  | _, `Cases (name, cases), C (tag, [ one ]) when is_kinds name -> top_text ?from program (List.hd (snd (List.nth cases tag))) one
  | _ -> show ?from program ty value

let rec equal program ty a b =
  match (a, b) with
  | I a, I b -> Int64.equal a b
  | F a, F b -> a = b
  | S a, S b -> String.equal a b
  | _ -> equal_parts program ty a b

and equal_parts program ty a b =
  let all types a b = List.for_all2 (fun ty (a, b) -> equal program ty a b) types (List.combine a b) in
  match (parts_of program ty, a, b) with
  | `Dict (k, v), a, b ->
      let a = pairs a and b = pairs b in
      let there (key, value) = List.exists (fun (other, found) -> equal program k key other && equal program v value found) b in
      List.length a = List.length b && List.for_all there a
  | `Array item, A a, A b -> Array.length a = Array.length b && Array.for_all2 (equal program item) a b
  | `Product fields, P a, P b -> all (List.map snd fields) a b
  | `Cases (_, cases), C (i, a), C (j, b) -> i = j && all (snd (List.nth cases i)) a b
  | _ -> failwith "equal"

(* The < below a type. Numbers go first, since loops compare them most of all. *)
let own_order program ty value = match value with C _ | P _ -> own_function program ty "<" | _ -> None

let rec order program ty a b =
  match (a, b) with
  | I a, I b -> Int64.compare a b
  | F a, F b -> Float.compare a b
  | S a, S b -> String.compare a b
  | _ -> order_parts program ty a b

and order_parts program ty a b =
  let rec all types a b =
    match (types, a, b) with
    | ty :: types, x :: a, y :: b ->
        let found = order program ty x y in
        if found <> 0 then found else all types a b
    | _ -> 0
  in
  let own = own_order program ty a in
  match (parts_of program ty, a, b) with
  | _ when own <> None ->
      let id, types = Option.get own in
      let less a b = !run_function program id types [ a; b ] = I 1L in
      if less a b then -1 else if less b a then 1 else 0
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
  | Try _ | Return _ -> true
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Global _ | Constant _ | Lambda _ | Itself _ -> false
  | Join all | Case (_, all) | Product all -> List.exists tries all
  | Show a | Part (a, _) | Negative a | ToFloat a | Is (a, _) -> tries a
  | Array items -> List.exists (function One a | Spread a -> tries a) items
  | Index (a, b) | Let (_, a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> tries a || tries b
  | Call (f, all) -> List.exists tries (f :: all)
  | If (a, b, c) -> tries a || tries b || tries c
  | Match (a, arms) ->
      tries a || List.exists (fun (arm : arm) -> tries arm.body || Option.fold ~none:false ~some:tries arm.guard) arms

(* A function as a call needs it, looked up only once for each: calls are frequent. `code`: its body behind what it validates. *)
type ready = { f : func; code : expr option; early : bool; (* a ? or a guard in it can end it *) named : bool; (* in_name_of_caller *) within : named option (* if not *) }

let within (f : func) = if f.at.file = "library" then Some (Within f.id) else None

let known : ready Known.t ref = ref (Known.create 64)

let constants : value Known.t ref = ref (Known.create 16)

(* For compare.ml: each expression before it is worked out, and each call of a function with its name. *)
let step : (expr -> unit) ref = ref ignore
let called : (string -> value list -> unit) ref = ref (fun _ _ -> ())

let ready program id types =
  match Known.find !known id with
  | found -> found
  | exception Not_found -> (
      (* A function that is derived for these types has a name of its own, and stands below that. *)
      let f = Derived.find program id types in
      match Known.find !known f.id with
      | found -> found
      | exception Not_found ->
          let body = the_body f in
          let found = { f; code = Option.map (whole f) body; early = Option.fold ~none:false ~some:tries body; named = in_name_of_caller id; within = within f } in
          Known.replace !known f.id found;
          found)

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

(* A pattern that fits every value of its type. Nearly always it is a name. *)
let bind locals pattern value = match pattern.p with PName name -> Names.add name value locals | PAny -> locals | _ -> Option.get (fits locals pattern value)

let rec bind_all locals params values =
  match (params, values) with
  | (pattern, _) :: params, value :: values -> bind_all (bind locals pattern value) params values
  | [], [] -> locals
  | _ -> failwith "arguments"

(* How a primitive that asks the system ended. *)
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

let part s from until =
  if from < 0L || until < from || until > Int64.of_int (String.length s) then stop "a text ends before this place"
  else String.sub s (Int64.to_int from) (Int64.to_int (Int64.sub until from))

(* Asked for each call, so the last program is remembered. *)
let through = ref (Hashtbl.create 1, fun _ -> false)

let goes_through (program : program) id =
  if fst !through != program.functions then through := (program.functions, Ranges.goes_through program.functions);
  snd !through id

let compared (op : Syntax.compare) c = truth (match op with Eq -> c = 0 | Ne -> c <> 0 | Lt -> c < 0 | Le -> c <= 0 | Gt -> c > 0 | Ge -> c >= 0)

let rec eval env e =
  !step e;
  match e.e with
  | Int n -> (
      match e.ty with
      | Con ("I64", _) -> I n
      | _ -> (
          match look (substitute env.vars e.ty) with
          | Con ("F64", _) -> F (Int64.to_float n)
          | ty -> Option.value (own env.program ty (Int64.to_string n) []) ~default:(I n)))
  | Float x -> F x
  | Text t -> S t
  | Rune r -> I (Int64.of_int r)
  | Bool b -> truth b
  | Unit -> I 0L
  | Join [ piece ] -> eval env piece (* f"{f(x)}" is a call in the last place *)
  | Join pieces -> S (String.concat "" (List.map (fun e -> text (eval env e)) pieces))
  | Show value when (match look value.ty with Con ("String", _) -> true | _ -> false) -> eval env value
  | Show value -> S (top_text ~from:(file_of env.program e.pos) env.program (substitute env.vars value.ty) (eval env value))
  | Local name -> Names.find name env.locals
  | Global (id, types) ->
      (* A call has the same place as the name in it. *)
      let types = List.map (substitute env.vars) types in
      let ({ f; _ } as found) = ready env.program id types in
      if f.requires = [] then Func (call env.program (caller env e found) found id types)
      else
        Func (fun arguments ->
            let own = inside env.program f types arguments in
            List.iter (fun c -> need own c (say env.program (at env e))) f.requires;
            call env.program (caller env e found) found id types arguments)
  | Constant name -> (
      match Known.find_opt !constants name with
      | Some value -> value
      | None ->
          let value = eval { env with vars = []; locals = Names.empty; stops_as = None } (Hashtbl.find env.program.constants name) in
          Known.replace !constants name value;
          value)
  | Case (tag, parts) -> C (tag, eval_all env parts)
  | Product parts -> P (eval_all env parts)
  | Part (value, i) -> ( match eval env value with P parts -> List.nth parts i | _ -> failwith "part")
  | Array all ->
      A (Array.concat (List.map (function One x -> [| eval env x |] | Spread xs -> items (eval env xs)) all))
  | Index (xs, i) ->
      let xs = eval env xs in
      let i = int (eval env i) in
      let length = match xs with R (_, count) -> count | xs -> Int64.of_int (Array.length (items xs)) in
      if i < 0L || i >= length then stop "%sindex %Ld is out of bounds, the length is %Ld" (place env.program e.pos) i length
      else (match xs with R (low, _) -> I (Int64.add low i) | xs -> (items xs).(Int64.to_int i))
  | Call (({ e = Global (id, types); _ } as f), arguments) -> (
      let types = if types = [] then [] else List.map (substitute env.vars) types in
      match ready env.program id types with
      (* The same as below, without a value for the function. *)
      | { f = { requires = []; _ }; _ } as found ->
          !step f;
          let given =
            match arguments with
            | first :: rest when Ranges.ends first <> None && (Ranges.is_known id || goes_through env.program id) ->
                let which, low, high = Option.get (Ranges.ends first) in
                let low = eval env low in
                let id = Ranges.count which in
                let found = ready env.program id [] in
                let count = call env.program (caller env first found) found id [] [ low; eval env high ] in
                R (int low, int count) :: eval_all env rest
            | _ -> eval_all env arguments
          in
          (match (id, given) with
          | "Array.contains", [ R (low, count); x ] -> func env.program "I64.isWithin" [] [ I low; I count; x ]
          | _ -> call env.program (caller env e found) found id types given)
      | _ -> call_value env f arguments)
  | Call (f, arguments) -> call_value env f arguments
  | Lambda (params, body) ->
      let run arguments =
        let locals = bind_all env.locals params arguments in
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
      eval { env with locals = bind env.locals pattern value } body
  | Arithmetic (FloorDiv, a, b) ->
      let a = eval env a in
      let b = eval env b in
      let found = ready env.program "I64.floorDiv" [] in
      call env.program (caller env e found) found "I64.floorDiv" [] [ a; b ]
  | Arithmetic (op, a, b) -> (
      let a = eval env a in
      let b = eval env b in
      match (a, b) with
      | I a, I b -> I (arithmetic env.program (at env e) op a b)
      | (C _ | P _), _ -> Option.get (own env.program (substitute env.vars e.ty) (Syntax.operator op) [ a; b ])
      | a, b -> F (float_arithmetic env.program (at env e) op (float a) (float b)))
  | Compare (op, one, other) -> (
      let a = eval env one in
      let b = eval env other in
      match (a, b) with
      | I a, I b -> compared op (Int64.compare a b)
      (* As in `equal`: a NaN is not even equal to itself. *)
      | F a, F b when op = Eq || op = Ne -> truth (a = b = (op = Eq))
      | F a, F b -> compared op (Float.compare a b)
      | S a, S b -> compared op (String.compare a b)
      | _ -> (
          let ty = substitute env.vars one.ty in
          (* a > b is b < a, as in lower.ml: with a < that is no proper order inside of a tuple it is not the same as: not a ≤ b. *)
          let order a b = order env.program ty a b in
          let less a b = Option.get (own env.program ty "<" [ a; b ]) and has_own = own_order env.program ty a <> None in
          let negate value = truth (value = I 0L) in
          match op with
          | Lt when has_own -> less a b
          | Gt when has_own -> less b a
          | Le when has_own -> negate (less b a)
          | Ge when has_own -> negate (less a b)
          | Eq -> truth (equal env.program ty a b)
          | Ne -> truth (not (equal env.program ty a b))
          | Lt -> truth (order a b < 0)
          | Le -> truth (order a b <= 0)
          | Gt -> truth (order b a < 0)
          | Ge -> truth (order b a <= 0)))
  | Negative a -> (
      match eval env a with
      | I n -> I (arithmetic env.program (at env e) Sub 0L n)
      | F x -> F (-.x)
      | value -> (
          let own = own env.program (substitute env.vars a.ty) in
          match own Syntax.own_negative [ value ] with Some found -> found | None -> Option.get (own "-" [ Option.get (own "0" []); value ])))
  | ToFloat a -> F (Int64.to_float (int (eval env a)))
  | Try value -> ( match eval env value with C (0, [ value ]) -> value | bad -> raise (Return bad))
  | Return value -> raise (Return (eval env value))

and call_value env f arguments =
  let f = eval env f in
  let arguments = eval_all env arguments in
  apply f arguments

and eval_all env = function
  | [] -> []
  | [ a ] -> [ eval env a ]
  | a :: rest ->
      let a = eval env a in
      a :: eval_all env rest

(* With the names that the condition binds; None if it is false. *)
and holds env test =
  match test.e with
  | Is (value, pattern) -> Option.map (fun locals -> { env with locals }) (fits env.locals pattern (eval env value))
  | If (a, b, { e = Bool false; _ }) -> Option.bind (holds env a) (fun env -> holds env b)
  | _ -> if int (eval env test) <> 0L then Some env else None

(* In whose name this function stops when `e` calls it. *)
and caller env (e : expr) found =
  if not found.named then found.within else match env.stops_as with None -> Some (At e.pos) | Some (Within id) when found.f.id <> ".stop" -> Some (Asked_by id) | place -> place

and func program id types arguments = let found = ready program id types in call program found.within found id types arguments

and call program stops_as { f; code; early; _ } id types arguments =
  !called id arguments;
  match code with
  | None -> primitive program (Option.value stops_as ~default:(At f.at)) id types arguments
  | Some code ->
      let env = { program; vars = List.combine f.types types; locals = bind_all Names.empty f.params arguments; stops_as } in
      let run () = if early then try eval env code with Return value -> value else eval env code in
      if f.ensures = [] then run ()
      else
        let value = run () in
        let one (promise : promise) = Option.iter (fun env -> need env promise.holds (place program promise.holds.test.pos)) (is_about env promise value) in
        List.iter one f.ensures;
        value

and own program ty name arguments = Option.map (fun (id, types) -> func program id types arguments) (own_function program ty name)

(* With the names of the result, if the promise says something about this one. *)
and is_about env promise value =
  let both locals p = Option.bind locals (fun locals -> fits locals p value) in
  if List.exists (fun p -> fits env.locals p value <> None) promise.unless then None
  else Option.map (fun locals -> { env with locals }) (List.fold_left both (Some env.locals) promise.fits)

(* What the body and the conditions of a function see. *)
and inside program f types arguments =
  let locals = bind_all Names.empty f.params arguments in
  { program; vars = List.combine f.types types; locals; stops_as = within f }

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
      name ^ " = " ^ text (func env.program "String.shortened" [] [ S (show ~made:true ~from:(file_of env.program c.test.pos) env.program ty value); size; S what ])
    in
    let advice = match Option.map (eval env) c.advice with Some (S text) -> text | _ -> "" in
    stop "%s%s%s%s" at c.words (if c.shown = [] then "" else ", but " ^ String.concat ", " (List.map one c.shown)) advice

(* What the runtime or the compiler has. *)
and primitive program at id types arguments =
  let also id types arguments = call program (Some at) (ready program id types) id types arguments in
  match (id, arguments) with
  | ".compare", [ a; b ] -> I (Int64.of_int (compare (order program (List.hd types) a b) 0))
  (* Not Hashtbl.hash: it lays the upper half over the lower one, so all multiples of 2^32 + 1 have the same, and n always that of -n - 1. *)
  | ".hash", [ I n ] -> I (Int64.shift_right_logical (mix n) 34)
  | ".hash", [ S text ] -> I (Int64.of_int (Hashtbl.hash text))
  | ".hash", [ value ] -> I (Int64.of_int (Hashtbl.hash (show ~sorted:true program (List.hd types) value)))
  | ".randomBelow", [ I limit ] -> I (random_below limit)
  | ".stop", [ S why ] -> (match at with Within _ -> stop "%s" why | _ -> stop "%s%s" (say program at) why)
  | ".impossible", [ S why ] -> stop "%sthis cannot happen: %s" (say program at) why
  | "F64.from", [ I n ] -> F (Int64.to_float n)
  | "F64.whole", [ F x ] -> I (Int64.of_float x)
  | "F64.root", [ F x ] -> F (sqrt x)
  | "F64.bits", [ F x ] -> I (Int64.bits_of_float x)
  | "F64.ofBits", [ I n ] -> F (Int64.float_of_bits n)
  | ("F64.exp" | "F64.pow"), _ ->
      let r = float (func program (if id = "F64.exp" then "F64.exponential" else "F64.power") [] arguments) in
      if Float.is_finite r then F r else stop "%sthe result is too large for an F64" (say program at)
  | "I64.pow", [ I a; I n ] ->
      if int (func program "I64.powerFits" [] arguments) = 0L then does_not_fit program at a "to the power of" n else func program "I64.power" [] arguments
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
      if b = 0L then stop "%sdivision by zero" (say program at)
      else if name = "quotient" then
        if b = -1L then I (arithmetic program at Sub 0L a) else I (Int64.div a b)
      else I (if b = -1L then 0L else Int64.rem a b)
  | "Array.length", [ R (_, count) ] -> I count
  | "Array.sum", [ R (low, count) ] -> also "I64.sumOfRange" [] [ I low; I count ]
  | "Array.product", [ a ] -> if look (List.hd types) = i64 then also "I64.productOf" [] [ a ] else also "Array.productOf" types [ a ]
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
  | "Array.exchange", [ A a; I i; _ ] -> P [ a.(Int64.to_int i); primitive program at "Array.put" types arguments ]
  | "Array.put", [ A a; I i; item ] ->
      let new_ = Array.copy a in
      new_.(Int64.to_int i) <- item;
      A new_
  | "Array.isPlain", _ -> I 1L
  | "Array.join", [ A pieces; S separator ] -> S (String.concat separator (List.map text (Array.to_list pieces)))
  | "Array.sum", [ A a ] when look (List.hd types) = i64 ->
      (* Two halves, since a total in between may need more than 64 bits. *)
      let split n = (Int64.shift_right n 32, Int64.logand n 0xFFFFFFFFL) in
      let high, low =
        Array.fold_left (fun (h, l) n -> let a, b = split (int n) in (Int64.add h a, Int64.add l b)) (0L, 0L) a
      in
      let carry, low = split low in
      let high = Int64.add high carry in
      if high < -0x80000000L || high > 0x7FFFFFFFL then stop "%sthe sum does not fit into 64 bits" (say program at)
      else I (Int64.logor (Int64.shift_left high 32) low)
  | "Array.sum", [ a ] when look (List.hd types) = f64 -> also "F64.sumOf" [] [ a ]
  | "Array.sum", [ A a ] ->
      let own name values = Option.get (own program (List.hd types) name values) in
      Array.fold_left (fun total item -> own "+" [ total; item ]) (own "0" []) a
  | "String.byteLength", [ S s ] -> I (Int64.of_int (String.length s))
  | "String.byteAt", [ S s; I i ] -> I (Int64.of_int (Char.code (part s i (Int64.succ i)).[0]))
  | "String.byteSlice", [ S s; I from; I until ] -> S (part s from until)
  | "String.runeAtByte", [ S s; I i ] ->
      I (Int64.of_int (Uchar.to_int (Uchar.utf_decode_uchar (String.get_utf_8_uchar s (Int64.to_int i)))))
  | ("Rune.codePoint" | "Rune.of"), [ rune ] -> rune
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

let () = run_function := func

(* ---- values for properties ---- *)

(* One expression for all rounds, so that the way through the type is gone only once. *)
let random program ty =
  let value = Drawn.draw program (Derived.local "size" i64) ty in
  fun round -> eval { program; vars = []; locals = Names.add "size" (I (Int64.of_int (Drawn.size_in round))) Names.empty; stops_as = None } value

(* ---- the same surface as a native program: what it prints, and how it ends ---- *)

type outcome = { out : string; err : string; code : int }

let run_main ?(arguments = []) program input =
  Known.reset !constants;
  Known.reset !known;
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
    | _ -> ended (line (top_text ~from:"" program ty value)) 1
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

let show_from program pos ty value = show ~made:true ~from:(file_of program pos) program ty value

let statement program env =
  let show = show_from program in
  function
    | Bind (pattern, value) ->
        let value = eval env value in
        { env with locals = Option.get (fits env.locals pattern value) }
    | Assert (test, pos) ->
        let failed why = raise (Failed [ Printf.sprintf "%sthis does not hold%s" (place program pos) why ]) in
        (match test.e with
        | Compare (Eq, a, b) ->
            let left = eval env a in
            let right = eval env b in
            if not (equal program a.ty left right) then failed (Printf.sprintf ": %s = %s" (show pos a.ty left) (show pos b.ty right))
        | _ -> if int (eval env test) = 0L then failed "");
        env

let no_names program = { program; vars = []; locals = Names.empty; stops_as = None }

(* ---- one property: smaller.ml ---- *)

let draw_values program ~round draws = List.map (fun (_, _, ty) -> random program ty round) draws

(* What does not hold with these values: nothing if all does. *)
let try_property program ~draws ~body values =
  let locals = List.fold_left2 (fun locals (_, own, _) value -> Names.add own value locals) Names.empty draws values in
  match List.fold_left (statement program) { (no_names program) with locals } body with _ -> [] | exception Failed reasons -> reasons

(* with n = 3 *)
let with_values program ~draws ~body values =
  let pos = match body with (Assert (_, pos) | Bind (_, { pos; _ })) :: _ -> pos | [] -> { Syntax.file = ""; line = 0; col = 0 } in
  List.map2 (fun (name, _, ty) value -> Printf.sprintf "with %s = %s" name (show_from program pos ty value)) draws values

(* For each test its name, and why it failed: nothing if it passed. `better`: what to say of a property that failed or stopped in this round. *)
let test_results ?(better = fun _ ~round:_ ~seed:_ said -> said) program =
  Known.reset !constants;
  Known.reset !known;
  let show = show_from program and statement = statement program and empty = no_names program in
  let run test = match test with
    | Row { actual; expected; _ } ->
        let got = eval empty actual in
        let wanted = eval empty expected in
        if not (equal program actual.ty got wanted) then
          raise (Failed [ Printf.sprintf "got %s, expected %s" (show actual.pos actual.ty got) (show actual.pos expected.ty wanted) ])
    | Block { body; _ } -> ignore (List.fold_left statement empty body)
    | Property { draws; body; _ } ->
        let draw = List.map (fun (_, _, ty) -> random program ty) draws in
        for round = 0 to Drawn.rounds - 1 do
          let before = !seed in
          let values = List.map (fun draw -> draw round) draw in
          let said = match try_property program ~draws ~body values with [] -> [] | reasons -> reasons @ with_values program ~draws ~body values | exception Stop why -> [ "stopped: " ^ why ] in
          if said <> [] then raise (Failed (better test ~round ~seed:before said))
        done
  in
  let name = function Row { name; _ } | Block { name; _ } | Property { name; _ } -> name in
  List.map
    (fun test ->
      seed := 1L;
      (name test, try run test; [] with Failed reasons -> reasons | Stop message -> [ "stopped: " ^ message ]))
    program.tests

let run_tests ?better program =
  let results = test_results ?better program in
  let failed = List.filter (fun (_, reasons) -> reasons <> []) results in
  let one (name, reasons) = String.concat "\n  " (("FAILED " ^ name) :: reasons) ^ "\n" in
  let last = Printf.sprintf "%d tests run, %d failed\n" (List.length results) (List.length failed) in
  { out = String.concat "" (List.map one failed) ^ last; err = ""; code = (if failed = [] then 0 else 1) }
