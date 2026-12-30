(* Types, and how two of them are made equal. *)

type ty =
  | Con of string * ty list (* I64, Array a, a type of the program *)
  | Tuple of ty list
  | Fun of ty list * ty
  | Var of string (* the a in a signature: any type, but always the same one *)
  | Unknown of unknown (* to be found out *)

and unknown = { id : int; mutable known : ty option }

let i64 = Con ("I64", [])
let f64 = Con ("F64", [])
let bool = Con ("Bool", [])
let rune = Con ("Rune", [])
let string = Con ("String", [])
let unit = Con ("Unit", [])
let array item = Con ("Array", [ item ])
let result good bad = Con ("Result", [ good; bad ])
let option item = Con ("Option", [ item ])

let count = ref 0

let fresh () =
  incr count;
  Unknown { id = !count; known = None }

(* While something is tried out: how to take back what it did, the last step first. Each step is a swap: done once more, it brings
   back what it took back. *)
let trying = ref false
let undo : (unit -> unit) list ref = ref []
let on_undo swap = if !trying then undo := swap :: !undo

let swap_with get set old =
  let other = ref old in
  fun () ->
    let now = get () in
    set !other;
    other := now

let learn u ty =
  let old = u.known in
  on_undo (swap_with (fun () -> u.known) (fun known -> u.known <- known) old);
  u.known <- Some ty

(* What is known so far, at the top. *)
let rec look ty =
  match ty with
  | Unknown ({ known = Some next; _ } as u) ->
      let ty = look next in
      if ty != next then learn u ty;
      ty
  | _ -> ty

(* If this ends with a mistake, or `keep` says no, it is as if it had never been tried. `steps` gets what it did, for `again`. *)
let attempt ?(keep = fun _ -> true) ?(steps = ref []) work =
  let outer = !trying and before = !undo in
  let back () = List.iter (fun back -> back ()) !undo; undo := before in
  trying := true;
  undo := [];
  let found = match work () with value -> Ok value | exception Syntax.Mistake (pos, message) -> Error (pos, message) in
  trying := outer;
  (match found with
  | Ok value when keep value -> undo := if outer then !undo @ before else []
  | _ ->
      steps := !undo;
      back ());
  found

(* Does the steps of an attempt that was taken back once more, and takes them back again. Nothing else may have changed. *)
let again steps =
  List.iter (fun step -> step ()) (List.rev steps);
  if !trying then undo := steps @ !undo

let not_again steps =
  List.iter (fun step -> step ()) steps;
  if !trying then undo := List.filteri (fun i _ -> i >= List.length steps) !undo

let rec substitute vars ty =
  match look ty with
  | Con (name, parts) -> Con (name, List.map (substitute vars) parts)
  | Tuple parts -> Tuple (List.map (substitute vars) parts)
  | Fun (params, result) -> Fun (List.map (substitute vars) params, substitute vars result)
  | Var name as ty -> ( match List.assoc_opt name vars with Some ty -> ty | None -> ty)
  | Unknown _ as ty -> ty

(* A type of the program with the name of one of the library is another type. Inside of the compiler it has a ' behind it. *)
let without_mark name = String.concat "" (String.split_on_char '\'' name)

(* What stands in report.tes is report/Row inside of the compiler, so two files can use the same name. In the file that the
   compiler was given it is Row alone. *)
let split_file name =
  match String.index_opt name '/' with
  | Some i -> (String.sub name 0 i, String.sub name (i + 1) (String.length name - i - 1))
  | None -> ("", name)

(* The name as its own file writes it. There can be several in it, as in (moves/Problem | IOError). *)
let plain name =
  let rec last_letter part i = if i > 0 && Lexer.is_name part.[i - 1] then last_letter part (i - 1) else i in
  let rec go = function
    | part :: (_ :: _ as rest) -> String.sub part 0 (last_letter part (String.length part)) :: go rest
    | rest -> rest
  in
  String.concat "" (go (String.split_on_char '/' (without_mark name)))

(* report.Row *)
let with_file name = String.map (fun c -> if c = '/' then '.' else c) (without_mark name)

(* (IOError | Problem) is a type of the table with a case for each of them, which holds the error. The program never sees these
   cases: the type checker puts errors in and looks through. *)
let is_kinds name = name.[0] = '('

(* Several kinds of errors have a case for each type: the text of cli.Exit is Exit. *)
let case_text name = snd (Syntax.split_name name)

(* `exact`: for names in the compiler, where two types must never look the same. *)
let rec show ?(exact = false) ty =
  let show = show ~exact and show_part = show_part ~exact in
  let plain name = if exact then name else plain name in
  match look ty with
  | Var name -> name
  | Con (name, []) -> plain name
  | Con (name, parts) -> String.concat " " (plain name :: List.map show_part parts)
  | Tuple parts -> "(" ^ String.concat ", " (List.map show parts) ^ ")"
  | Fun ([ one ], result) when (match look one with Tuple _ | Fun _ -> false | _ -> true) -> show one ^ " → " ^ show_part result
  | Fun (params, result) -> "(" ^ String.concat ", " (List.map show params) ^ ") → " ^ show_part result
  | Unknown _ -> "_"

and show_part ~exact ty =
  let show = show ~exact in
  match look ty with Con (_, _ :: _) | Fun _ -> "(" ^ show ty ^ ")" | _ -> show ty

let rec contains u ty =
  match look ty with
  | Unknown other -> other == u
  | Con (_, parts) | Tuple parts -> List.exists (contains u) parts
  | Fun (params, result) -> List.exists (contains u) (result :: params)
  | Var _ -> false

let rec unify a b =
  match (look a, look b) with
  | Unknown u, Unknown v when u == v -> true
  | Unknown u, other | other, Unknown u ->
      (not (contains u other))
      && (learn u other;
          true)
  | Con (a, xs), Con (b, ys) -> a = b && List.length xs = List.length ys && List.for_all2 unify xs ys
  | Tuple xs, Tuple ys -> List.length xs = List.length ys && List.for_all2 unify xs ys
  | Fun (xs, x), Fun (ys, y) -> List.length xs = List.length ys && List.for_all2 unify xs ys && unify x y
  | Var a, Var b -> a = b
  | _ -> false

(* The types that a program declares, with those of the library. *)
type shape =
  | Record of (string * ty) list
  | Cases of (string * ty list) list
  | Basic (* the runtime knows it *)

type declared = {
  params : string list;
  shape : shape;
  ordered : bool; (* its cases stand with < between them, the smallest first *)
  words : (int * string) list; (* the number of a case and its word: OnHold as "on-hold" *)
  defaults : string list; (* the fields that have one *)
  opaque : bool; (* other files do not see what is in it *)
  own : (string * (string * int) list) list; (* + - × < 0 1 below it, for two of it; and the groups that they ask of its parameters: Ord for the first *)
}

let declared params shape = { params; shape; ordered = false; words = []; defaults = []; opaque = false; own = [] }
type table = (string, declared) Hashtbl.t

let shape (table : table) name arguments =
  match Hashtbl.find_opt table name with
  | None -> Basic
  | Some { params; shape; _ } -> (
      let vars = List.combine params arguments in
      match shape with
      | Basic -> Basic
      | Record fields -> Record (List.map (fun (name, ty) -> (name, substitute vars ty)) fields)
      | Cases cases -> Cases (List.map (fun (name, parts) -> (name, List.map (substitute vars) parts)) cases))

let has_order (table : table) name = match Hashtbl.find_opt table name with Some d -> d.ordered | None -> false
let words (table : table) name = match Hashtbl.find_opt table name with Some d -> d.words | None -> []
let defaults (table : table) name = match Hashtbl.find_opt table name with Some d -> d.defaults | None -> []

(* The default of a field, among the constants, or among the functions if the type has parameters. A function Mark.stars can stand below the
   type, too, so this one is Mark.stars= *)
let default_name type_name field = type_name ^ "." ^ field ^ "="
let is_default name = String.ends_with ~suffix:"=" name

(* The function `name` below a type, among those of all files. *)
let below_id type_name name = type_name ^ "." ^ name
let is_opaque (table : table) name = match Hashtbl.find_opt table name with Some d -> d.opaque | None -> false

(* What stands in a text for a case of this type: its word, or its name. *)
let word_of table type_name tag case = match List.assoc_opt tag (words table type_name) with Some word -> word | None -> case_text case

(* A case as a program makes it: Edge.Skip, but Some and the only case of a type with the same name alone. For what people copy into a test. *)
let made_text (table : table) type_name case =
  match (Hashtbl.find_opt table type_name, type_name) with
  | _, ("Option" | "Result") -> case
  | Some { shape = Cases [ (only, _) ]; _ }, _ when only = plain type_name -> case
  | _ -> plain type_name ^ "." ^ case

(* The name of a field as a program writes it. *)
let field_text name =
  if Lexer.is_lower name.[0] && String.for_all Lexer.is_name name && not (List.mem name Lexer.reserved) then name else Syntax.quoted name

let own_operation (table : table) name sign = match Hashtbl.find_opt table name with Some d -> List.assoc_opt sign d.own | None -> None

(* A type can contain itself with larger and larger parameters. This ends the way through it: too far in, or too large. *)
let has_end ?(most = 1000) depth ty =
  let rec left n ty =
    if n <= 0 then n
    else match look ty with Con (_, parts) | Tuple parts -> List.fold_left left (n - 1) parts | Fun (params, result) -> List.fold_left left (n - 1) (result :: params) | Var _ | Unknown _ -> n - 1
  in
  depth < 100 && left most ty > 0

(* Whether a function that is looked at for each set of types gets larger ones for ever: they are nested very deep, or already deep for very many
   sets, as with f([x]) and f(Some(x)) in f. `deep` counts these for each function. Wide types say nothing. Ask once for each set. *)
let grows deep id types =
  let parts_of ty = match look ty with Con (_, parts) | Tuple parts -> parts | Fun (params, result) -> result :: params | Var _ | Unknown _ -> [] in
  let rec over n ty = n <= 0 || List.exists (over (n - 1)) (parts_of ty) in
  let rec left n ty = if n <= 0 then n else List.fold_left left (n - 1) (parts_of ty) in
  List.exists (over 10) types
  &&
  let count = 1 + Option.value ~default:0 (Hashtbl.find_opt deep id) in
  Hashtbl.replace deep id count;
  count > 200 || List.exists (fun ty -> over 40 ty || left 20_000 ty <= 0) types

(* Does a type belong to a group such as Ord? `given` is what the signature says about its own a, b, ... Sum is only for the library: + and 0. *)
let belongs table given group ty =
  (* Each type once for each group: if one does not belong, the answer is known. So a type that contains itself is no problem, nor one that is in
     many others. All ways share this, also those through what an operator below a type asks of its parameters: they can lead back. *)
  let seen = ref [] in
  let once group depth ty inside = List.mem (group, ty) !seen || (has_end depth ty && (seen := (group, ty) :: !seen; inside (depth + 1))) in
  let rec belongs depth group ty =
    match (group, look ty) with
    | "Eq", ty -> comparable depth ty ~key:false
    | "Key", ty -> comparable depth ty ~key:true
    | "Sum", Var name when List.mem ("Num", name) given -> true
    | _, Var name -> List.mem (group, name) given
    | _, Unknown _ -> true
    | ("Num" | "Sum"), Con (("I64" | "F64"), _) -> true
    | "Num", ty -> has group depth ty [ "+"; "-"; "×"; "0"; "1" ]
    | "Sum", ty -> has group depth ty [ "+"; "0" ]
    | "Ord", ty -> ordered depth ty
    | _ -> false
  (* All these stand below the type, and its parameters are what they ask for. *)
  and has group depth ty signs =
    match ty with
    | Con (name, parts) ->
        let own = List.filter_map (own_operation table name) signs in
        List.length own = List.length signs && once group depth ty (fun depth -> List.for_all (fun (group, i) -> belongs depth group (List.nth parts i)) (List.concat own))
    | _ -> false
  and comparable depth ty ~key =
    let each depth = List.for_all (comparable depth ~key) in
    match look ty with
    | Fun _ -> false
    | Var name -> List.exists (fun (g, v) -> v = name && (g = "Key" || not key)) given
    | Unknown _ -> true
    | Tuple parts -> each depth parts
    | Con ("F64", _) -> not key
    (* A Dict is inside of it, but its order does not count for the hash. *)
    | Con ("Set", parts) -> each depth parts
    | Con ("Dict", parts) -> (not key) && each depth parts
    | Con (name, parts) as ty ->
        once (if key then "Key" else "Eq") depth ty (fun depth ->
            each depth parts
            && match shape table name parts with Basic -> true | Record fields -> each depth (List.map snd fields) | Cases cases -> each depth (List.concat_map snd cases))
  (* Of a type whose cases have an order, all that they hold has one. A type with a < below it has no such cases. *)
  and ordered depth ty =
    match look ty with
    | Con (("I64" | "F64" | "String" | "Rune" | "date.Date"), _) | Unknown _ -> true
    | Var name -> List.mem ("Ord", name) given
    | Con ("Descending", parts) | Tuple parts -> List.for_all (ordered depth) parts
    | Con (name, _) as ty when own_operation table name "<" <> None -> has "Ord" depth ty [ "<" ]
    | Con (name, parts) as ty when has_order table name ->
        once "Ord" depth ty (fun depth -> match shape table name parts with Cases cases -> List.for_all (ordered depth) (List.concat_map snd cases) | _ -> false)
    | _ -> false
  in
  belongs 0 group ty
