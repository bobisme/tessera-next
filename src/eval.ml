(* A second answer for tests: works out a checked program step by step, without the native code or the runtime.

   It shares the front of the compiler and the library with the native programs, and nothing behind that. It is simple on
   purpose: it moves nothing and leaves nothing out. *)

open Types
open Typed

type value =
  | I of int64 (* also Bool, Rune and Unit *)
  | F of float
  | S of string
  | A of value array
  | G of grown (* an array too, that is getting longer; only behind Array.push and the like, and never outside of this file: see `extended` *)
  | R of int64 * int64 (* the first number of a range and how many there are; only as the first argument of a function that goes through it: Ranges *)
  | P of value list (* a tuple or a record *)
  | C of int * value list
  | Func of (value list -> value)

(* The first `count` of `store`. `taken`: how many of its places have a value, for whoever shares it. *)
and grown = { store : value array; taken : int ref; count : int }

exception Stop of string

(* What a test says that does not hold. *)
exception Failed of string list
exception Return of value

(* What the program prints, and the words it was started with. *)
let printed = Buffer.create 256
let words = ref []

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
  else
    let rec go sum i = if i = n then sum else go ((sum * 31) + Char.code (String.unsafe_get name i)) (i + 1) in
    go n 0

module Known = Hashtbl.Make (struct
  type t = string

  let equal = String.equal
  let hash = hash_of_name
end)

(* `Within`: a function of the library that stops itself, and `Asked_by`: one that has called a function that stops in the name of its caller. *)
type named = At of Place.pos | Within of string | Asked_by of string

type env = { program : program; vars : (string * ty) list; locals : (string * value) list; stops_as : named option (* the place that a stop names, if not its own, as in Lower *) }

(* ---- task.bracket: as backend/runtime/src/task.rs, but for signals, which only a native program hears ---- *)

type bracket = { undo : value; mutable is_releasing : bool }

let brackets : bracket list ref = ref []
let now = ref 0.0

let close_bracket () =
  brackets := List.tl !brackets;
  Process.depth := List.length !brackets

let forget_brackets () =
  brackets := [];
  Process.depth := 0;
  Process.end_all 0

(* A stop: whatever is open is released, the innermost first. Gives the message, and those of releases that stopped too. *)
let rec release_all message =
  let rec go () =
    match !brackets with
    | [] -> []
    | { is_releasing = true; _ } :: _ -> close_bracket (); go ()
    | one :: rest -> (
        one.is_releasing <- true;
        Process.end_all (List.length rest + 1);
        match one.undo with
        | Func undo -> (
            match undo [ I 0L ] with
            | _ -> close_bracket (); go ()
            | exception Stop message -> release_all message)
        | _ -> failwith "expected a function")
  in
  let others = go () in
  Process.end_all 0;
  message :: others

let stop format = Printf.ksprintf (fun message -> raise (Stop message)) format

let place (program : program) pos = Place.place ~main:program.file pos
let at stops_as (e : expr) = match stops_as with Some place -> place | None -> At e.pos
let say program = function At pos -> place program pos | Within id | Asked_by id -> Typed.within id

let yes = I 1L and no = I 0L
let truth b = if b then yes else no
let int = function I n -> n | _ -> failwith "expected an I64"
let float = function F x -> x | _ -> failwith "expected an F64"
let text = function S s -> s | _ -> failwith "expected a text"
let rec texts words = List.map text (Array.to_list (items words))
and items = function A a -> a | G g -> Array.sub g.store 0 g.count | R _ -> failwith "a range is no array here" | _ -> failwith "expected an array"

(* Its items without a copy, perhaps with others behind them, and how many there are. *)
let view = function G g -> (g.store, g.count) | value -> let a = items value in (a, Array.length a)

(* With more items at its end. A loop that adds one at a time would copy all of them each time. So a longer array gets room, and the first that adds to
   it takes that room; another one with the same beginning gets a copy. A program sees no difference. compare.ml and tried.ml look at values without
   asking a function here, and also keep them: they get plain arrays. *)
let extended ~plain value more =
  let store, count = view value and m = Array.length more in
  match value with
  | G g when !(g.taken) = count && count + m <= Array.length store ->
      Array.blit more 0 store count m;
      g.taken := count + m;
      G { g with count = count + m }
  | _ when plain || count < 16 -> A (Array.append (items value) more)
  | _ ->
      let larger = Array.make (2 * (count + m)) (I 0L) in
      Array.blit store 0 larger 0 count;
      Array.blit more 0 larger count m;
      G { store = larger; taken = ref (count + m); count = count + m }

let rec settled = function
  | (A _ | G _) as value -> A (Array.map settled (items value))
  | P all -> P (List.map settled all)
  | C (tag, all) -> C (tag, List.map settled all)
  | value -> value
let apply f arguments = match f with Func f -> f arguments | _ -> failwith "expected a function"

(* ---- numbers ---- *)

(* The texts that F64.read of the runtime takes. OCaml knows more of them: 1_000, 5. and nan. *)
let is_number text =
  let at i = if i < String.length text then text.[i] else ' ' in
  let sign i = if at i = '+' || at i = '-' then i + 1 else i in
  let rec digits i = match at i with '0' .. '9' -> digits (i + 1) | _ -> i in
  let start = sign 0 in
  let point = digits start in
  let rest = if at point = '.' then digits (point + 1) else point in
  let ends =
    if at rest = 'e' || at rest = 'E' then
      let power = sign (rest + 1) in
      let after = digits power in
      after > power && after = String.length text
    else rest = String.length text in
  point > start && rest <> point + 1 && ends

let does_not_fit program at a sign b = stop "%s%Ld %s %Ld does not fit into 64 bits" (say program at) a sign b

let arithmetic program at op a b =
  let open Int64 in
  match (op : Common.arithmetic) with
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
    match (op : Common.arithmetic) with
    | Add -> a +. b
    | Sub -> a -. b
    | Mul -> a *. b
    | Div -> if b = 0.0 then stop "%sdivision by zero" (say program at) else a /. b
    | FloorDiv -> failwith "handled elsewhere"
  in
  if Float.is_finite r then r else stop "%sthe result is too large for an F64" (say program at)

(* ---- what a type brings along ---- *)

let find_parts program ty =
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

let hidden_outside program ty = match look ty with Con (name, _) when is_opaque program.types name && own_text program ty = None -> Some (fst (split_file name)) | _ -> None

(* What is asked for each value that is shown or compared, of the types without parameters: looked up only once. *)
type facts = {
  parts : [ `Product of (string * ty) list | `Dict of ty * ty | `Cases of string * (string * ty list) list | `Array of ty | `Basic of string ];
  text : (string * ty list) option; (* own_text *)
  order : (string * ty list) option; (* its own < *)
  hidden : string option; (* hides_text: from all files but this one *)
}

(* Of the last two programs, since compare.ml goes back and forth between two. *)
type of_program = { about : program; table : facts Known.t }

let of_programs = ref []
let forget_facts () = of_programs := []

let rec facts_of (program : program) name ty =
  let same one = one.about.types == program.types && one.about.functions == program.functions in
  match !of_programs with
  | one :: _ when same one -> (
      match Known.find_opt one.table name with
      | Some facts -> facts
      | None ->
          let facts = { parts = find_parts program ty; text = own_text program ty; order = own_function program ty "<"; hidden = hidden_outside program ty } in
          Known.replace one.table name facts;
          facts)
  | all ->
      let new_one () = { about = program; table = Known.create 64 } in
      of_programs := (match all with first :: other :: _ when same other -> [ other; first ] | first :: _ -> [ new_one (); first ] | [] -> [ new_one () ]);
      facts_of program name ty

let parts_of program ty = match look ty with Con (name, []) -> (facts_of program name ty).parts | _ -> find_parts program ty
let text_of program ty = match look ty with Con (name, []) -> (facts_of program name ty).text | _ -> own_text program ty
let order_of program ty = match look ty with Con (name, []) -> (facts_of program name ty).order | _ -> own_function program ty "<"
let hidden_of program ty = match look ty with Con (name, []) -> (facts_of program name ty).hidden | _ -> hidden_outside program ty

(* The entries of a Dict: key and value. *)
let pairs = function
  | P (((A _ | G _) as entries) :: _) -> List.filter_map (function C (_, [ _; key; value ]) -> Some (key, value) | _ -> None) (Array.to_list (items entries))
  | _ -> failwith "expected a Dict"

(* `func`, which stands further down. *)
let run_function : (program -> string -> ty list -> value list -> value) ref = ref (fun _ _ _ _ -> failwith "run_function")

(* `from`: see hides_text. `sorted`: for a hash. The items of a Set in an order that does not depend on how it was made, and no texts of the
   program's own, since two that are = could have different ones. `made`: cases as a program makes them, State.Open and not Open or a word. *)
let rec show ?(sorted = false) ?(made = false) ?from program ty value =
  let show = show ~sorted ~made ?from in
  let own = text_of program ty in
  match (parts_of program ty, value) with
  | _ when from <> None && (match hidden_of program ty with None -> false | file -> file <> from) -> hidden_text ty
  | _ when own <> None && not sorted -> (
      let id, types = Option.get own in
      match !run_function program id types [ value ] with
      | S text -> ( match around_text program ty with Some (front, behind) when made -> front ^ text ^ behind | _ -> text)
      | _ -> failwith "shown")
  | `Basic "Bool", I n -> if n = 0L then "false" else "true"
  | `Basic "Rune", I n -> Place.quoted ~mark:'\'' (Place.utf8 (Int64.to_int n))
  | `Basic "Unit", _ -> "()"
  | `Basic "function", _ -> "function"
  | _, I n -> Int64.to_string n
  | _, F x -> Place.float_text x
  | _, S s -> Place.quoted s
  | `Dict (k, v), dict ->
      let one (key, value) = "(" ^ show program k key ^ ", " ^ show program v value ^ ")" in
      "Dict.from([" ^ String.concat ", " (List.map one (pairs dict)) ^ "])"
  | _, P [ dict ] when (match look ty with Con ("Set", _) -> true | _ -> false) ->
      let item = match look ty with Con (_, [ item ]) -> item | _ -> assert false in
      let all = List.map (fun (key, _) -> show program item key) (pairs dict) in
      "Set.from([" ^ String.concat ", " (if sorted then List.sort compare all else all) ^ "])"
  | `Array item, a -> "[" ^ String.concat ", " (List.map (show program item) (Array.to_list (items a))) ^ "]"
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
  | Con ("Rune", _), _, I r -> Place.utf8 (Int64.to_int r)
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
  | `Array item, a, b -> let a = items a and b = items b in Array.length a = Array.length b && Array.for_all2 (equal program item) a b
  | `Product fields, P a, P b -> all (List.map snd fields) a b
  | `Cases (_, cases), C (i, a), C (j, b) -> i = j && all (snd (List.nth cases i)) a b
  | _ -> failwith "equal"

(* The < below a type. Numbers go first, since loops compare them most of all. *)
let own_order program ty value = match value with C _ | P _ -> order_of program ty | _ -> None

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
  (* Only as a key: Types.belonging. The first item that is different decides, and what is the beginning of the other one is smaller. *)
  | `Array item, a, b ->
      let a = items a and b = items b in
      let rec go i =
        if i = Array.length a || i = Array.length b then Int.compare (Array.length a) (Array.length b)
        else match order program item a.(i) b.(i) with 0 -> go (i + 1) | found -> found
      in
      go 0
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

(* std.random: the same numbers as in the runtime, for ever. *)
let derived state label = mix Int64.(logxor (mul state 0x9e3779b97f4a7c15L) label)
let random_bits state attempt = mix (Int64.add (mix (Int64.logxor state 0x6a09e667f3bcc909L)) (Int64.mul attempt 0x9e3779b97f4a7c15L))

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
  | Show a | Part (a, _) | Negative a | ToFloat a | Is (a, _) | Keeps { value = a; _ } -> tries a
  | Array items -> List.exists (function One a | Spread a -> tries a) items
  | Index (a, b) | Let (_, a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> tries a || tries b
  | Call (f, all) -> List.exists tries (f :: all)
  | If (a, b, c) -> tries a || tries b || tries c
  | Match (a, arms) ->
      tries a || List.exists (fun (arm : arm) -> tries arm.body || Option.fold ~none:false ~some:tries arm.guard) arms

(* A function is prepared when somebody calls it for the first time, once for each list of types: each expression becomes a function of OCaml, and each
   name the place where its value stands. So nothing is looked for while the program runs. What happens is still what stands in the program, step by step. *)
type scope = { program : program; vars : (string * ty) list; names : string list (* the last one first, like their values *) }

(* The first argument is the place that a stop names, if not its own, as in Lower. *)
type code = named option -> value list -> value

(* Works something out when it is asked for, and only once. Unlike a Lazy, it tries again behind an exception: compare.ml goes on after a stack that was full. *)
type 'a once = { mutable made : 'a option; make : unit -> 'a }

let once make = { made = None; make }
let get once = match once.made with Some value -> value | None -> let value = once.make () in once.made <- Some value; value
[@@inline]

(* `named`: in_name_of_caller, and `within`: what it is named if not. `requires` gets the place of the call. *)
type ready = { f : func; direct : (value list -> value option) option; code : code once option; named : bool; within : named option; requires : (named -> value list -> unit) once; ensures : (named option -> value list -> value -> unit) once }

let within (f : func) = if f.at.file = "library" then Some (Within f.id) else None

(* `counted`: for compare.ml, which wants to know of each expression before it is worked out. *)
type known = { ready : ready Known.t; counted : bool }

let nothing_known ~counted = { ready = Known.create 64; counted }
let known = ref (nothing_known ~counted:false)
let constants : value Known.t ref = ref (Known.create 16)

(* For compare.ml: each expression before it is worked out, and each call of a function with its name. *)
let step : (expr -> unit) ref = ref ignore
let called : (string -> value list -> unit) ref = ref (fun _ _ -> ())

(* For test/one_value.ml: what to do with the value of an expression, if anybody wants to know it. It gets the number of the call too, and in front of it that of each call of a lambda around
   it, the last one first; each try of an arm with a guard and alternatives counts as one. They stand among the names, so that a lambda takes along those of where it was made. *)
let watch : (expr -> (int list -> value -> unit) option) option ref = ref None
let a_call = "?call"
let calls = ref 0
let with_call_name names = if !watch = None then names else a_call :: names
let with_call locals = if !watch = None then locals else (incr calls; I (Int64.of_int !calls) :: locals)

(* For way.ml: works out each expression that it wants to know of. It gets what the type parameters stand for, too. *)
let around : (expr -> (string * ty) list -> ((unit -> value) -> value) option) option ref = ref None

let rec nth values n = match values with value :: rest -> if n = 0 then value else nth rest (n - 1) | [] -> failwith "a name without a value"
let place_of names name = match List.find_index (String.equal name) names with Some i -> i | None -> failwith ("no name " ^ name)

(* ---- patterns ---- *)

(* A list of its own, known by its address. *)
let no_fit = List.init 1 (fun _ -> S "no fit")

(* Goes on with `next` and the values of the names if the pattern fits. If `next` gives no_fit, the other alternatives are tried. *)
type matcher = value -> value list -> (value list -> value list) -> value list

let rec pattern names (one : pattern) : string list * matcher =
  match one.p with
  | PAny -> (names, fun _ locals next -> next locals)
  | PName name -> (name :: names, fun value locals next -> next (value :: locals))
  | PInt n -> (names, fun value locals next -> if Int64.equal n (int value) then next locals else no_fit)
  | PRange (a, b) -> (names, fun value locals next -> let n = int value in if a <= n && n <= b then next locals else no_fit)
  | PText t -> (names, fun value locals next -> if String.equal t (text value) then next locals else no_fit)
  | PCase (tag, parts) ->
      let inner, all = patterns names parts in
      ( inner,
        fun value locals next ->
          match value with
          | C (other, values) -> if tag = other then all values locals next else no_fit
          | I n -> if Int64.to_int n = tag then next locals else no_fit
          | _ -> failwith "pattern" )
  | PProduct parts ->
      let inner, all = patterns names parts in
      (inner, fun value locals next -> match value with P values -> all values locals next | _ -> failwith "pattern")
  | POr parts when bound one = [] ->
      let all = List.map (fun one -> snd (pattern names one)) parts in
      (names, fun value locals next -> if List.exists (fun fits -> fits value locals Fun.id != no_fit) all then next locals else no_fit)
  | POr parts ->
      let all = List.map (pattern names) parts in
      (* All bind the same names, but perhaps in another order. Behind the pattern it is that of the first one. *)
      let wanted = fst (List.hd all) in
      let own = List.take (List.length wanted - List.length names) wanted in
      let one (found, fits) =
        if List.equal String.equal found wanted then fits
        else
          let places = List.map (place_of found) own in
          fun value locals next -> fits value locals (fun found -> next (List.map (nth found) places @ locals))
      in
      let rec go all value locals next =
        match all with
        | [] -> no_fit
        | fits :: rest ->
            let found = fits value locals next in
            if found == no_fit then go rest value locals next else found
      in
      (wanted, go (List.map one all))
  | PArray (before, rest, after) ->
      let inner, all = patterns names (before @ Option.to_list rest @ after) in
      let b = List.length before and a = List.length after in
      ( inner,
        fun value locals next ->
          let values = items value in
          let n = Array.length values in
          let part from size = Array.to_list (Array.sub values from size) in
          if n < b + a || (rest = None && n > b + a) then no_fit
          else
            let middle = if rest = None then [] else [ A (Array.sub values b (n - a - b)) ] in
            all (part 0 b @ middle @ part (n - a) a) locals next )

(* One for each value. *)
and patterns names parts : string list * (value list -> value list -> (value list -> value list) -> value list) =
  match parts with
  | [] -> (names, fun _ locals next -> next locals)
  | part :: rest ->
      let names, fits = pattern names part in
      let names, others = patterns names rest in
      let one : value list -> value list -> (value list -> value list) -> value list =
        match part.p with
        (* As the last one, but without a `next` of their own: nearly all are like that. *)
        | PName _ -> fun values locals next -> ( match values with value :: values -> others values (value :: locals) next | [] -> failwith "pattern")
        | PAny -> fun values locals next -> ( match values with _ :: values -> others values locals next | [] -> failwith "pattern")
        | _ -> fun values locals next -> ( match values with value :: values -> fits value locals (fun locals -> others values locals next) | [] -> failwith "pattern")
      in
      (names, one)

(* Behind patterns that fit every value of their type, as those of parameters. *)
let always found = if found == no_fit then failwith "a pattern does not fit" else found

let parameters names params =
  let count = List.length params in
  let names, fits = patterns names (List.map fst params) in
  let wrong () = failwith "arguments" in
  let are_names = List.for_all (fun ((one : pattern), _) -> match one.p with PName _ -> true | _ -> false) params in
  ( names,
    match count with
    | 1 when are_names -> fun arguments locals -> ( match arguments with [ a ] -> a :: locals | _ -> wrong ())
    | 2 when are_names -> fun arguments locals -> ( match arguments with [ a; b ] -> b :: a :: locals | _ -> wrong ())
    | 3 when are_names -> fun arguments locals -> ( match arguments with [ a; b; c ] -> c :: b :: a :: locals | _ -> wrong ())
    | _ -> fun arguments locals -> if List.compare_length_with arguments count <> 0 then wrong () else always (fits arguments locals Fun.id) )

(* ---- expressions ---- *)

let part s from until =
  if from < 0L || until < from || until > Int64.of_int (String.length s) then stop "a text ends before this place"
  else String.sub s (Int64.to_int from) (Int64.to_int (Int64.sub until from))

let byte s i = if i < 0L || i >= Int64.of_int (String.length s) then stop "a text ends before this place" else I (Int64.of_int (Char.code s.[Int64.to_int i]))

(* The part of `primitive` for what programs call most, without a search for the name at each call. None: ask `primitive`. *)
let direct id : (value list -> value option) option =
  match id with
  | "String.byteAt" -> Some (function [ S s; I i ] -> Some (byte s i) | _ -> None)
  | "String.byteLength" -> Some (function [ S s ] -> Some (I (Int64.of_int (String.length s))) | _ -> None)
  | "Array.length" -> Some (function [ A a ] -> Some (I (Int64.of_int (Array.length a))) | [ G g ] -> Some (I (Int64.of_int g.count)) | _ -> None)
  | "Array.at" -> Some (function [ A a; I i ] -> Some a.(Int64.to_int i) | [ G g; I i ] when Int64.to_int i < g.count -> Some g.store.(Int64.to_int i) | _ -> None)
  | _ -> None

(* Asked for each call, so the last program is remembered. *)
let through = ref (Hashtbl.create 1, fun _ -> false)

let goes_through (program : program) id =
  if fst !through != program.functions then through := (program.functions, Ranges.goes_through program.functions);
  snd !through id

let compared (op : Common.compare) c = truth (match op with Eq -> c = 0 | Ne -> c <> 0 | Lt -> c < 0 | Le -> c <= 0 | Gt -> c > 0 | Ge -> c >= 0)

(* The names with their values, for whoever asks for one by its name. *)
let env_of (scope : scope) stops_as locals = { program = scope.program; vars = scope.vars; locals = List.combine scope.names locals; stops_as }

let rec code scope (e : expr) : code =
  let run = plain scope e in
  if !known.counted then fun stops_as locals -> !step e; run stops_as locals
  else
    match Option.bind !watch (fun watch -> watch e) with
    | None when !around <> None -> (
        match (Option.get !around) e scope.vars with None -> run | Some within -> fun stops_as locals -> within (fun () -> run stops_as locals))
    | None -> run
    | Some see ->
        let places = List.filter_map Fun.id (List.mapi (fun i name -> if name = a_call then Some i else None) scope.names) in
        fun stops_as locals ->
          let value = run stops_as locals in
          see (List.map (fun i -> Int64.to_int (int (nth locals i))) places) value;
          value

and plain (scope : scope) e : code =
  let program = scope.program in
  let type_of ty = look (substitute scope.vars ty) in
  let value found : code = fun _ _ -> found in
  match e.e with
  | Int n -> (
      match type_of e.ty with
      | Con ("F64", _) -> value (F (Int64.to_float n))
      | ty -> (
          match own_function program ty (Int64.to_string n) with
          | Some (id, types) -> fun _ _ -> func program id types []
          | None -> value (I n)))
  | Float x -> value (F x)
  | Text t -> value (S t)
  | Rune r -> value (I (Int64.of_int r))
  | Bool b -> value (truth b)
  | Unit -> value (I 0L)
  | Join [ piece ] -> code scope piece (* f"{f(x)}" is a call in the last place *)
  | Join pieces ->
      let all = values scope pieces in
      fun stops_as locals -> S (String.concat "" (List.map text (all stops_as locals)))
  | Show one -> (
      let ty = type_of one.ty and from = file_of program e.pos and one = code scope one in
      match ty with Con ("String", _) -> one | _ -> fun stops_as locals -> S (top_text ~from program ty (one stops_as locals)))
  | Local name -> (
      match place_of scope.names name with
      (* Three names in four are one of the last three. *)
      | 0 -> fun _ locals -> ( match locals with value :: _ -> value | [] -> failwith "a name without a value")
      | 1 -> fun _ locals -> ( match locals with _ :: value :: _ -> value | _ -> failwith "a name without a value")
      | 2 -> fun _ locals -> ( match locals with _ :: _ :: value :: _ -> value | _ -> failwith "a name without a value")
      | n -> fun _ locals -> nth locals n)
  | Global (id, types) ->
      (* A call has the same place as the name in it. *)
      let types = List.map (substitute scope.vars) types in
      let found = once (fun () -> ready program id types) in
      fun stops_as _ ->
        let found = get found in
        if found.f.requires = [] then Func (call program (caller stops_as e found) found id types)
        else
          Func (fun arguments ->
              (get found.requires) (at stops_as e) arguments;
              call program (caller stops_as e found) found id types arguments)
  | Constant name -> (
      fun _ _ ->
        match Known.find_opt !constants name with
        | Some value -> value
        | None ->
            let value = (code { program; vars = []; names = [] } (Hashtbl.find program.constants name)) None [] in
            Known.replace !constants name value;
            value)
  | Case (tag, parts) ->
      let all = keeping_rule scope e tag parts in
      fun stops_as locals -> C (tag, all stops_as locals)
  | Product parts ->
      let all = keeping_rule scope e 0 parts in
      fun stops_as locals -> P (all stops_as locals)
  | Part (one, i) ->
      let one = code scope one in
      fun stops_as locals -> ( match one stops_as locals with P parts -> List.nth parts i | _ -> failwith "part")
  | Array items_of_it -> (
      let one = function
        | One x -> let x = code scope x in fun stops_as locals -> [| x stops_as locals |]
        | Spread xs -> let xs = code scope xs in fun stops_as locals -> items (xs stops_as locals)
      in
      let all = List.map one items_of_it in
      let together stops_as locals all = Array.concat (List.map (fun one -> one stops_as locals) all) in
      match items_of_it with
      | Spread first :: _ :: _ ->
          let first = code scope first and rest = List.tl all in
          fun stops_as locals ->
            let first = first stops_as locals in
            extended ~plain:!known.counted first (together stops_as locals rest)
      | _ -> fun stops_as locals -> A (together stops_as locals all))
  | Index (xs, i) ->
      let xs = code scope xs and i = code scope i in
      fun stops_as locals ->
        let xs = xs stops_as locals in
        let i = int (i stops_as locals) in
        let length = match xs with R (_, count) -> count | xs -> Int64.of_int (snd (view xs)) in
        if i < 0L || i >= length then stop "%sindex %Ld is out of bounds, the length is %Ld" (place program e.pos) i length
        else (match xs with R (low, _) -> I (Int64.add low i) | xs -> (fst (view xs)).(Int64.to_int i))
  | Call (({ e = Global (id, types); _ } as f), arguments) when (Hashtbl.find program.functions id).requires = [] -> (
      (* The same as below, without a value for the function. *)
      let types = List.map (substitute scope.vars) types in
      let found = once (fun () -> ready program id types) in
      let given : named option -> value list -> value list =
        match arguments with
        | first :: rest when Ranges.ends first <> None && (Ranges.is_known id || goes_through program id) ->
            let which, low, high = Option.get (Ranges.ends first) in
            let low = code scope low and high = code scope high and rest = values scope rest in
            let id = Ranges.count which in
            let found = once (fun () -> ready program id []) in
            fun stops_as locals ->
              let low = low stops_as locals in
              let found = get found in
              let count = call program (caller stops_as first found) found id [] [ low; high stops_as locals ] in
              R (int low, int count) :: rest stops_as locals
        | _ -> values scope arguments
      in
      let given = if !known.counted then fun stops_as locals -> !step f; given stops_as locals else given in
      let go stops_as given = let found = get found in call program (caller stops_as e found) found id types given in
      match id with
      | "Array.contains" -> (
          fun stops_as locals ->
            match given stops_as locals with
            | [ R (low, count); x ] -> func program "I64.isWithin" [] [ I low; I count; x ]
            | given -> go stops_as given)
      | _ -> fun stops_as locals -> go stops_as (given stops_as locals))
  | Call (f, arguments) ->
      let f = code scope f and all = values scope arguments in
      fun stops_as locals ->
        let f = f stops_as locals in
        apply f (all stops_as locals)
  | Lambda (params, body) ->
      let names, bind = parameters (with_call_name scope.names) params in
      let bind = if !watch = None then bind else fun arguments locals -> bind arguments (with_call locals) in
      let run = code { scope with names } body in
      if tries body then fun stops_as locals -> Func (fun arguments -> try run stops_as (bind arguments locals) with Return value -> value)
      else fun stops_as locals -> Func (fun arguments -> run stops_as (bind arguments locals))
  | Itself (name, lambda) ->
      let lambda = code { scope with names = name :: scope.names } lambda in
      fun stops_as locals ->
        let made = ref (Func (fun _ -> assert false)) in
        let itself = Func (fun arguments -> apply !made arguments) in
        made := lambda stops_as (itself :: locals);
        !made
  | Is _ ->
      let _, test = holds scope e in
      fun stops_as locals -> truth (test stops_as locals != no_fit)
  | If (test, yes, no) ->
      let inner, test = holds scope test in
      let yes = code inner yes and no = code scope no in
      fun stops_as locals ->
        let found = test stops_as locals in
        if found == no_fit then no stops_as locals else yes stops_as found
  | Match (value, arms) ->
      let value = code scope value in
      let arm (arm : arm) =
        let names, fits = pattern scope.names arm.pattern in
        match arm.guard with
        | None -> (fits, None, code { scope with names } arm.body)
        | Some guard when !watch <> None && combinations arm.pattern > 1 ->
            let inner, guard = holds { scope with names = with_call_name names } guard in
            (fits, Some (fun stops_as locals -> guard stops_as (with_call locals)), code inner arm.body)
        | Some guard ->
            let inner, guard = holds { scope with names } guard in
            (fits, Some guard, code inner arm.body)
      in
      let arms = List.map arm arms in
      let rec go arms value stops_as locals =
        match arms with
        | [] -> failwith "no case fits"
        | (fits, guard, body) :: rest ->
            let found = fits value locals (match guard with None -> Fun.id | Some guard -> guard stops_as) in
            if found == no_fit then go rest value stops_as locals else body stops_as found
      in
      fun stops_as locals -> go arms (value stops_as locals) stops_as locals
  | Let (one, value, body) ->
      let names, fits = pattern scope.names one in
      let value = code scope value and body = code { scope with names } body in
      fun stops_as locals ->
        let value = value stops_as locals in
        body stops_as (always (fits value locals Fun.id))
  (* As in `keeping_rule`: only a wrong proof stops here. *)
  | Keeps { value; own; limits } ->
      let value = code scope value and inner = { scope with names = own :: scope.names } in
      let tests = List.map (fun (c : condition) -> (c, code inner c.test)) limits in
      fun stops_as locals ->
        let found = value stops_as locals in
        let seen = found :: locals in
        List.iter (fun (c, test) -> if not (holds_now c (fun () -> test stops_as seen)) then breaks (env_of inner stops_as seen) c (place program e.pos)) tests;
        found
  | Arithmetic (FloorDiv, a, b) ->
      let both = values scope [ a; b ] and found = once (fun () -> ready program "I64.floorDiv" []) in
      fun stops_as locals ->
        let given = both stops_as locals in
        let found = get found in
        call program (caller stops_as e found) found "I64.floorDiv" [] given
  | Arithmetic (op, a, b) ->
      let ty = type_of e.ty and a = code scope a and b = code scope b in
      fun stops_as locals -> (
        let a = a stops_as locals in
        let b = b stops_as locals in
        match (a, b) with
        | I a, I b -> I (arithmetic program (at stops_as e) op a b)
        | (C _ | P _), _ -> Option.get (own program ty (Common.operator op) [ a; b ])
        | a, b -> F (float_arithmetic program (at stops_as e) op (float a) (float b)))
  | Compare (op, one, other) ->
      let ty = type_of one.ty and one = code scope one and other = code scope other in
      fun stops_as locals -> (
        let a = one stops_as locals in
        let b = other stops_as locals in
        match (a, b) with
        | I a, I b -> compared op (Int64.compare a b)
        (* As in the machine: a NaN is not even equal to itself, and neither smaller nor larger than anything. *)
        | F a, F b -> truth (match op with Eq -> a = b | Ne -> a <> b | Lt -> a < b | Le -> a <= b | Gt -> a > b | Ge -> a >= b)
        | S a, S b -> compared op (String.compare a b)
        | _ -> (
            (* a > b is b < a, as in lower.ml: with a < that is no proper order inside of a tuple it is not the same as: not a ≤ b. *)
            let order a b = order program ty a b in
            let less a b = Option.get (own program ty "<" [ a; b ]) and has_own = own_order program ty a <> None in
            let negate value = truth (value = I 0L) in
            match op with
            | Lt when has_own -> less a b
            | Gt when has_own -> less b a
            | Le when has_own -> negate (less b a)
            | Ge when has_own -> negate (less a b)
            | Eq -> truth (equal program ty a b)
            | Ne -> truth (not (equal program ty a b))
            | Lt -> truth (order a b < 0)
            | Le -> truth (order a b <= 0)
            | Gt -> truth (order b a < 0)
            | Ge -> truth (order b a <= 0)))
  | Negative one ->
      let ty = type_of one.ty and one = code scope one in
      fun stops_as locals -> (
        match one stops_as locals with
        | I n -> I (arithmetic program (at stops_as e) Sub 0L n)
        | F x -> F (-.x)
        | value -> (
            let own = own program ty in
            match own Common.own_negative [ value ] with Some found -> found | None -> Option.get (own "-" [ Option.get (own "0" []); value ])))
  | ToFloat one ->
      let one = code scope one in
      fun stops_as locals -> F (Int64.to_float (int (one stops_as locals)))
  | Try one -> (
      let one = code scope one in
      fun stops_as locals -> match one stops_as locals with C (0, [ value ]) -> value | bad -> raise (Return bad))
  | Return one ->
      let one = code scope one in
      fun stops_as locals -> raise (Return (one stops_as locals))

(* The parts of a new value. If its type has lengths or limits they were proven here, so nothing stops: but a proof can be wrong. *)
and keeping_rule scope (e : expr) tag parts =
  let all = values scope parts and program = scope.program and ty = substitute scope.vars e.ty in
  if not (Rules.has_rule program.types ty tag) then all
  else
    let inner = { program; vars = []; names = List.mapi (fun i _ -> Rules.numbered i) parts } in
    let tests = List.map (fun (rule : Rules.rule) -> (rule.holds, code inner rule.holds.test)) (Rules.of_type program.types ty tag) in
    let rule = match look ty with Con (key, types) when is_ruled program.types key -> Some (rule_id key, types) | _ -> None in
    fun stops_as locals ->
      let found = all stops_as locals in
      List.iter (fun (c, test) -> if not (holds_now c (fun () -> test None found)) then breaks (env_of inner None found) c (place program e.pos)) tests;
      Option.iter (fun (id, types) -> (get (ready program id types).requires) (At e.pos) found) rule;
      found

(* From left to right. *)
and values scope all : named option -> value list -> value list =
  match List.map (code scope) all with
  | [] -> fun _ _ -> []
  | [ a ] -> fun stops_as locals -> [ a stops_as locals ]
  | [ a; b ] ->
      fun stops_as locals ->
        let a = a stops_as locals in
        [ a; b stops_as locals ]
  | all ->
      let rec go all stops_as locals =
        match all with
        | [] -> []
        | one :: rest ->
            let value = one stops_as locals in
            value :: go rest stops_as locals
      in
      go all

(* With the names that the condition binds; no_fit if it is false. *)
and holds scope test : scope * (named option -> value list -> value list) =
  match test.e with
  | Is (value, one) ->
      let names, fits = pattern scope.names one in
      let value = code scope value in
      ({ scope with names }, fun stops_as locals -> fits (value stops_as locals) locals Fun.id)
  | If (a, b, { e = Bool false; _ }) ->
      let inner, a = holds scope a in
      let inner, b = holds inner b in
      ( inner,
        fun stops_as locals ->
          let found = a stops_as locals in
          if found == no_fit then no_fit else b stops_as found )
  | _ ->
      let test = code scope test in
      (scope, fun stops_as locals -> if int (test stops_as locals) <> 0L then locals else no_fit)

(* In whose name this function stops when `e` calls it. *)
and caller stops_as (e : expr) found =
  if not found.named then found.within else match stops_as with None -> Some (At e.pos) | Some (Within id) when found.f.id <> ".stop" -> Some (Asked_by id) | place -> place

and func program id types arguments = let found = ready program id types in call program found.within found id types arguments

and call program stops_as { f; direct; code; ensures; _ } id types arguments =
  !called id arguments;
  match code with
  | None -> (
      let value =
        match match direct with None -> None | Some direct -> direct arguments with
        | Some value -> value
        | None -> primitive program (match stops_as with Some place -> place | None -> At f.at) id types arguments
      in
      if f.ensures <> [] then (get ensures) stops_as arguments value;
      value)
  | Some code when f.ensures = [] -> (get code) stops_as arguments
  | Some code ->
      let value = (get code) stops_as arguments in
      (get ensures) stops_as arguments value;
      value

and ready program id types =
  (* f((x, x)) in f: written out, the type is twice as long at each call, and that of f([x]) is longer each time. Such a function is prepared at each call. *)
  let is_small = List.for_all (Types.is_small ~most:30) types in
  let name = if types = [] || not is_small then id else String.concat " " (id :: List.map (Types.show ~exact:true) types) in
  match if is_small then Known.find_opt !known.ready name else None with
  | Some found -> found
  | None ->
      let f = Derived.find program id types in
      let body = the_body f in
      (* A ? or a guard in it can end it. *)
      let early = Option.fold ~none:false ~some:tries body in
      let start =
        once (fun () ->
           let names, bind = parameters (with_call_name []) f.params in
           ({ program; vars = List.combine f.types types; names }, if !watch = None then bind else fun arguments _ -> bind arguments (with_call [])))
      in
      let prepare body =
        once (fun () ->
           let scope, bind = get start in
           let run = code scope body in
           if early then fun stops_as arguments -> try run stops_as (bind arguments []) with Return value -> value
           else fun stops_as arguments -> run stops_as (bind arguments []))
      in
      let requires =
        once (fun () ->
           let scope, bind = get start in
           let all = List.map (fun (c : condition) -> (c, code scope c.test)) f.requires in
           fun at arguments ->
             let locals = bind arguments [] and own = within f in
             List.iter (fun (c, test) -> if not (holds_now c (fun () -> test own locals)) then breaks (env_of scope own locals) c (say program at)) all)
      in
      let ensures =
        once (fun () ->
           let scope, bind = get start in
           let one (promise : promise) =
             let names, fits = about scope.names promise in
             let inner = { scope with names } in
             let test = code inner promise.holds.test in
             fun stops_as value locals ->
               let found = fits value locals in
               if found != no_fit && not (holds_now promise.holds (fun () -> test stops_as found)) then breaks (env_of inner stops_as found) promise.holds (place program promise.holds.test.pos)
           in
           let all = List.map one f.ensures in
           fun stops_as arguments value ->
             let locals = bind arguments [] in
             List.iter (fun one -> one stops_as value locals) all)
      in
      let found = { f; direct = direct id; code = Option.map (fun body -> prepare (whole f body)) body; named = in_name_of_caller id; within = within f; requires; ensures } in
      if is_small then Known.replace !known.ready name found;
      found

and own program ty name arguments = Option.map (fun (id, types) -> func program id types arguments) (own_function program ty name)

(* Is this condition true? A length or limit in a type counts without bounds, as in its proof: i: I64[0..=2 × n] is good for an n whose double is no I64.
   Such a one is not compared here. A built program never works it out: Typed.requires_when_built. *)
and holds_now (c : condition) test = match test () with value -> int value <> 0L | exception Stop _ when c.limit <> None -> true

(* With the names of the result; no_fit if the promise says nothing about this one. *)
and about names (promise : promise) : string list * (value -> value list -> value list) =
  let unless = List.map (fun one -> snd (pattern names one)) promise.unless in
  let both (names, before) one =
    let names, fits = pattern names one in
    (names, fun value locals -> let found = before value locals in if found == no_fit then no_fit else fits value found Fun.id)
  in
  let names, fits = List.fold_left both (names, fun _ locals -> locals) promise.fits in
  (names, fun value locals -> if List.exists (fun other -> other value locals Fun.id != no_fit) unless then no_fit else fits value locals)

(* An expression for itself, for whoever has the names with their values. *)
and eval (env : env) e =
  let names, locals = List.split env.locals in
  (code { program = env.program; vars = env.vars; names } e) env.stops_as locals

(* The message for a condition that does not hold. *)
and breaks (env : env) (c : condition) at =
  (* Not at the places where they stand: that can be in a lambda of the condition. *)
  let env = { env with locals = List.filter (fun (name, _) -> name <> a_call) env.locals } in
  let one (name, (e : expr)) =
    let ty = look (substitute env.vars e.ty) and value = eval env e in
    let size, what =
      match (ty, value) with
      | Con ("Array", _), (A _ | G _) -> (I (Int64.of_int (snd (view value))), "items")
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
  | ".shown", [ value ] -> S (show ~made:true program (List.hd types) value)
  | ".failed", [ S why ] -> raise (Failed [ say program at ^ "this does not hold" ^ why ])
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
  | "F64.read", [ S s; I start; I ends ] ->
      let s = String.sub s (Int64.to_int start) (Int64.to_int (Int64.sub ends start)) in
      F (if is_number s then float_of_string s else Float.nan)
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
  | "Array.withRoom", _ -> A [||]
  | "Array.slice", [ a; I from; I until ] ->
      let store, count = view a in
      if from < 0L || until < from || until > Int64.of_int count then
        stop "slice: %Ld to %Ld is not in an array of length %d" from until count;
      A (Array.sub store (Int64.to_int from) (Int64.to_int (Int64.sub until from)))
  | "Array.push", [ a; item ] -> extended ~plain:!known.counted a [| item |]
  | "F64.sumsOfLines", [ row; lines ] ->
      let number = function F x -> x | _ -> assert false in
      let lines = Array.map (fun line -> Array.map number (items line)) (items lines) in
      let cells = Array.make (if lines = [||] then 0 else Array.length lines.(0)) 0.0 in
      Array.iteri (fun i x -> Array.iteri (fun at y -> cells.(at) <- cells.(at) +. (number x *. y)) lines.(i)) (items row);
      A (Array.map (fun x -> F x) cells)
  | "Array.append", [ a; more ] -> extended ~plain:!known.counted a (items more)
  | "Array.repeat", [ I n; item ] -> A (Array.make (Int64.to_int (max 0L n)) item)
  | "I64.bitAnd", [ I a; I b ] -> I (Int64.logand a b)
  | "I64.shiftRight", [ I a; I b ] -> I (Int64.shift_right_logical a (Int64.to_int b))
  | "Array.exchange", [ A a; I i; _ ] -> P [ a.(Int64.to_int i); primitive program at "Array.put" types arguments ]
  | "Array.put", [ A a; I i; item ] ->
      let new_ = Array.copy a in
      new_.(Int64.to_int i) <- item;
      A new_
  | "Array.isPlain", _ -> I 1L
  | "Array.hasMadeOrder", _ -> I 0L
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
  | "String.byteSlice", [ S s; I from; I until ] -> S (part s from until)
  | "String.runeAtByte", [ S s; I i ] ->
      I (Int64.of_int (Uchar.to_int (Uchar.utf_decode_uchar (String.get_utf_8_uchar s (Int64.to_int i)))))
  | ("Rune.codePoint" | "Rune.of"), [ rune ] -> rune
  | "cli.args", [] -> A (Array.of_list (List.map (fun word -> S (File_names.of_bytes word)) !words))
  | "io.write", [ S line ] -> Buffer.add_string printed (line ^ "\n"); I 0L
  | "io.reason", [] -> S !Outside.reason
  | "fs.load", [ S path ] -> I (Outside.load path)
  | "fs.loaded", [] -> S !Outside.loaded
  | "fs.open", [ S path ] -> S (Outside.open_lines path)
  | "process.open", [ words; S input; S directory; variables; names ] -> S (Outside.start_program ~names:(names = yes) ~input ~directory ~variables:(texts variables) (texts words))
  | "process.shown", [ words ] -> I (Outside.show (Buffer.add_string printed) (texts words))
  | "process.all", [ S program ] -> I (Outside.all_of program)
  | "process.code", [] -> I !Process.code
  | "process.errors", [] -> S !Process.errors
  | "process.heldBack", [] -> A (Array.map (fun name -> S name) !Process.held_back)
  | "task.all", [ Func work; I count; I _ ] -> A (Array.init (Int64.to_int count) (fun i -> work [ I (Int64.of_int i) ])) (* one after the other: that is allowed *)
  | "task.enter", [ undo ] ->
      brackets := { undo; is_releasing = false } :: !brackets;
      Process.depth := List.length !brackets;
      I 0L
  | "task.leave", [] ->
      (List.hd !brackets).is_releasing <- true;
      Process.move_out (List.length !brackets - 1);
      I 0L
  | "task.left", [] -> close_bracket (); I 0L
  | "time.look", [] ->
      now := Unix.gettimeofday ();
      I (Int64.of_float !now)
  | "time.rest", [] -> I (Int64.of_float ((!now -. Float.of_int (Float.to_int !now)) *. 1e9))
  | "fs.nextLine", [ S file ] -> I (Outside.next_line file)
  | "fs.nextChunk", [ S file; I size ] -> I (Outside.next_chunk file (Int64.to_int size))
  | "fs.line", [] -> S !Outside.line
  (* Neither has a test, natively: backend/runtime/src/web.rs. *)
  | "http.ask", _ -> A [| S "none"; S "a test has no network; std.http.pretend makes a site for it" |]
  | "http.clock", [] -> I 0L
  | "hash.add", [ S state; S part ] -> S (Sha256.add state part)
  | "hash.finish", [ S state ] -> S (Sha256.finish state)
  | "Stream.hide", [ state ] -> P [ state ]
  | "Stream.open", [ P [ state ] ] -> state
  | "fs.look", [ S path ] -> I (Outside.look path)
  | "fs.looked", [ I i ] -> I !Outside.looked.(Int64.to_int i)
  | "fs.enter", [ S path ] -> I (Outside.enter path)
  | "fs.entries", [] -> A (Array.map (fun name -> S name) !Outside.entries)
  | "fs.makeFolder", [ S path ] -> I (Outside.make_folder path)
  | "fs.addText", [ S path; S text ] -> I (Outside.add_text path text)
  | "fs.replaceText", [ S path; S text ] -> I (Outside.replace_text path text)
  | "fs.move", [ S before; S after ] -> I (Outside.move before after)
  | "fs.removeOne", [ S path ] -> I (Outside.remove_one path)
  | "fs.removeTree", [ S path ] -> I (Outside.remove_tree path)
  | "random.derived", [ I state; I label ] -> I (derived state label)
  | "random.bits", [ I state; I attempt ] -> I (random_bits state attempt)
  | "random.system", [] -> Random.self_init (); I (Random.int64 Int64.max_int)
  | "env.values", [ S name ] -> A (match Outside.variable name with None -> [||] | Some value -> [| S value |])
  | "Rune.text", [ I r ] -> S (Place.utf8 (Int64.to_int r))
  | "String.from", [ A runes ] ->
      S (String.concat "" (List.map (function I r -> Place.utf8 (Int64.to_int r) | _ -> failwith "String.from: not a character") (Array.to_list runes)))
  | _ when List.exists (function G _ -> true | _ -> false) arguments ->
      primitive program at id types (List.map (function G _ as value -> A (items value) | value -> value) arguments)
  | _ -> failwith ("the evaluator has no " ^ id)

let () = run_function := func

(* ---- for tried.ml and compare.ml ---- *)

(* What the body and the conditions of a function see. *)
let inside program (f : func) types arguments =
  let names, bind = parameters (with_call_name []) f.params in
  { program; vars = List.combine f.types types; locals = List.combine names (bind arguments (with_call [])); stops_as = within f }

(* An expression of its signature, made ready once for all arguments. *)
let prepared program (f : func) types =
  let names, bind = parameters (with_call_name []) f.params in
  let scope = { program; vars = List.combine f.types types; names } in
  fun e ->
    let run = code scope e in
    fun arguments -> run (within f) (bind arguments (with_call []))

(* May a value be tried for a parameter? Not if its limit is no I64: in high: I64[low + 1..] it could be on either side then. *)
let is_true env (c : condition) = int (eval env c.test) <> 0L
let need env c at = if not (holds_now c (fun () -> eval env c.test)) then breaks env c at

(* With the names of the result, if the promise says something about this one. *)
let is_about (env : env) promise value =
  let names, locals = List.split env.locals in
  let names, fits = about names promise in
  let found = fits value locals in
  if found == no_fit then None else Some { env with locals = List.combine names found }

(* ---- values for properties ---- *)

(* One expression for all rounds, so that the way through the type is gone only once. *)
let random program ty =
  let value = Drawn.draw program (Derived.local "size" i64) ty in
  let run = code { program; vars = []; names = [ "size" ] } value in
  fun round -> settled (run None [ I (Int64.of_int (Drawn.size_in round)) ])

(* ---- the same surface as a native program: what it prints, and how it ends ---- *)

type outcome = { out : string; err : string; code : int }

let run_main ?(arguments = []) program input =
  forget_facts ();
  Known.reset !constants;
  Known.reset !known.ready;
  Buffer.clear printed;
  Buffer.clear Process.heard;
  Process.read_names := [];
  forget_brackets ();
  words := arguments;
  let main = Hashtbl.find program.functions "main" in
  let ended err code = { out = Buffer.contents printed; err = Buffer.contents Process.heard ^ err; code } in
  let rec failed ty value =
    let line text = if text = "" then "" else text ^ "\n" in
    match (look ty, parts_of program ty, value) with
    | Con ("cli.Exit", _), _, P [ I code; S message ] ->
        if code < 1L || code > 125L then stop "cli.exit takes a code from 1 to 125, not %Ld" code;
        ended (line message) (Int64.to_int code)
    | _, `Cases (name, cases), C (tag, [ one ]) when is_kinds name -> failed (List.hd (snd (List.nth cases tag))) one
    | _ -> ended (line (top_text ~from:"" program ty value)) 1
  in
  Disk.with_real @@ fun () ->
  try
    if arguments <> [] && not (List.mem "args" main.uses) then ended (Printf.sprintf "this program takes no words, but got %s\n" (Place.quoted (List.hd arguments))) 2
    else
      match (main.params, look main.result) with
      | [], result -> (
          match (result, func program "main" (List.map (fun _ -> unit) main.types) []) with
          | Con ("Result", [ _; bad ]), C (1, [ error ]) -> failed bad error
          | _ -> ended "" 0)
      | _ -> Buffer.add_string printed (text (func program "main" [] [ S input ])); ended "" 0
  with Stop message -> let all = release_all message in ended (String.concat "" (List.map (fun message -> "stopped: " ^ message ^ "\n") all)) 101

let show_from program pos ty value = show ~made:true ~from:(file_of program pos) program ty value
let no_names program = { program; vars = []; names = with_call_name [] }

let rec statements scope : statement list -> value list -> unit =
  let program = scope.program in
  let show = show_from program in
  function
  | [] -> ignore
  | Bind (one, value) :: rest ->
      let value = code scope value and names, fits = pattern scope.names one in
      let rest = statements { scope with names } rest in
      fun locals -> rest (always (fits (value None locals) locals Fun.id))
  | Assert (test, pos) :: rest -> (
      let failed why = raise (Failed [ Printf.sprintf "%sthis does not hold%s" (place program pos) why ]) in
      let rest = statements scope rest in
      match test.e with
      | _ when has_said test -> let test = code scope test in fun locals -> ignore (test None locals); rest locals
      | Compare (Eq, a, b) ->
          let left = code scope a and right = code scope b in
          fun locals ->
            let left = left None locals in
            let right = right None locals in
            if not (equal program a.ty left right) then failed (Printf.sprintf ": %s = %s" (show pos a.ty left) (show pos b.ty right));
            rest locals
      | _ when tolerated test <> None ->
          let given, test = Option.get (tolerated test) in
          let all = List.map (fun (_, (e : expr)) -> (code scope e, e.ty)) given in
          let run = code { scope with names = List.rev_append (List.map fst given) scope.names } test in
          fun locals ->
            let values = List.map (fun (value, _) -> value None locals) all in
            (if int (run None (List.rev_append values locals)) = 0L then
               match List.map2 (fun (_, ty) value -> show pos ty value) all values with
               | [ a; b; tolerance ] -> failed (Printf.sprintf ": %s = %s ± %s" a b tolerance)
               | _ -> ());
            rest locals
      | _ ->
          let test = code scope test in
          fun locals ->
            if int (test None locals) = 0L then failed "";
            rest locals)

(* ---- one property: smaller.ml ---- *)

let draw_values program draws fitting =
  match fitting with
  | None -> let all = List.map (fun (_, _, ty) -> random program ty) draws in fun round -> List.map (fun draw -> draw round) all
  | Some fitting ->
      let run = code { program; vars = []; names = [ "the size" ] } (Drawn.together program (Derived.local "the size" i64) (List.map (fun (_, own, ty) -> (own, ty)) draws) fitting) in
      fun round ->
        let found = settled (run None [ I (Int64.of_int (Drawn.size_in round)) ]) in
        match (draws, found) with [ _ ], _ -> [ found ] | _, P values -> values | _ -> failwith "a property draws a tuple"

(* Do these values keep the lengths and limits behind the `for`? And what is a number with them that stands in the brackets? *)
let is_fitting program draws (fitting : fitting) =
  let scope = { program; vars = []; names = List.rev_map (fun (_, own, _) -> own) draws } in
  let tests = List.map (fun (c : condition) -> (c, code scope c.test)) fitting.conditions in
  ( (fun values -> let locals = List.rev values in List.for_all (fun (c, test) -> holds_now c (fun () -> test None locals)) tests),
    fun e values -> int (settled (code scope e None (List.rev values))) )

(* What does not hold with these values: nothing if all does. The property is prepared once for all that it is tried with. *)
let try_property program ~draws ~body =
  let run = statements { (no_names program) with names = with_call_name (List.rev_map (fun (_, own, _) -> own) draws) } body in
  fun values -> Disk.empty (); forget_brackets (); match run (with_call (List.rev values)) with () -> [] | exception Failed reasons -> reasons

(* with n = 3 *)
let with_values program ~draws ~body values =
  let pos = match body with (Assert (_, pos) | Bind (_, { pos; _ })) :: _ -> pos | [] -> { Place.file = ""; line = 0; col = 0 } in
  List.map2 (fun (name, _, ty) value -> Printf.sprintf "with %s = %s" name (show_from program pos ty value)) draws values

(* Only one of so many rounds of a property is drawn. More than 1 only in our own tests: see `good_file` in test/harness.ml. *)
let every = ref 1

(* For each test its name, and why it failed: nothing if it passed. `better`: what to say of a property that failed or stopped in this round. *)
let test_results ?(better = fun _ ~round:_ ~seed:_ said -> said) program =
  forget_facts ();
  Known.reset !constants;
  Known.reset !known.ready;
  let show = show_from program and empty = no_names program in
  let run test = match test with
    | Row { actual; expected; _ } ->
        let got = (code empty actual) None (with_call []) in
        let wanted = (code empty expected) None (with_call []) in
        if not (equal program actual.ty got wanted) then
          raise (Failed [ Printf.sprintf "got %s, expected %s" (show actual.pos actual.ty got) (show actual.pos expected.ty wanted) ])
    | Block { body; _ } -> statements empty body (with_call [])
    | Property { draws; fitting; body; _ } ->
        let draw = draw_values program draws fitting and tried = try_property program ~draws ~body in
        for i = 0 to (Drawn.rounds - 1) / !every do
          let round = i * !every and before = !seed in
          let values = draw round in
          let said = match tried values with [] -> [] | reasons -> reasons @ with_values program ~draws ~body values | exception Stop why -> List.map (( ^ ) "stopped: ") (release_all why) in
          if said <> [] then raise (Failed (better test ~round ~seed:before said))
        done
  in
  let name = function Row { name; _ } | Block { name; _ } | Property { name; _ } -> name in
  List.map
    (fun test ->
      seed := 1L;
      Disk.empty ();
      forget_brackets ();
      (name test, try run test; [] with Failed reasons -> reasons | Stop message -> List.map (( ^ ) "stopped: ") (release_all message)))
    program.tests

let run_tests ?better program =
  let results = test_results ?better program in
  let failed = List.filter (fun (_, reasons) -> reasons <> []) results in
  let one (name, reasons) = String.concat "\n  " (("FAILED " ^ name) :: reasons) ^ "\n" in
  let last = Printf.sprintf "%d tests run, %d failed\n" (List.length results) (List.length failed) in
  { out = String.concat "" (List.map one failed) ^ last; err = ""; code = (if failed = [] then 0 else 1) }
