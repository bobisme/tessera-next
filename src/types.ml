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
  let found = match work () with value -> Ok value | exception Place.Mistake (pos, message) -> Error (pos, message) in
  trying := outer;
  (match found with
  | Ok value when keep value -> undo := if outer then !undo @ before else []
  | _ ->
      steps := !undo;
      back ());
  found

(* For what stays, although somebody needs it for the first time while he tries something out. *)
let apart work =
  let outer = !trying and before = !undo in
  trying := false;
  undo := [];
  Fun.protect work ~finally:(fun () ->
      trying := outer;
      undo := before)

(* Does the steps of an attempt that was taken back once more, and takes them back again. Nothing else may have changed. *)
let again steps =
  List.iter (fun step -> step ()) (List.rev steps);
  if !trying then undo := steps @ !undo

let not_again steps =
  List.iter (fun step -> step ()) steps;
  if !trying then undo := List.filteri (fun i _ -> i >= List.length steps) !undo

(* As List.map, but the list itself where nothing changes. Types stand in very many places, and most of them hold no a. *)
let rec map_shared f list =
  match list with
  | [] -> list
  | first :: rest ->
      let first' = f first in
      let rest' = map_shared f rest in
      if first' == first && rest' == rest then list else first' :: rest'

(* The type with other parts, or itself if they are the same ones. *)
let with_parts f ty =
  match ty with
  | Con (_, []) | Var _ | Unknown _ -> ty
  | Con (name, parts) -> let parts' = map_shared f parts in if parts' == parts then ty else Con (name, parts')
  | Tuple parts -> let parts' = map_shared f parts in if parts' == parts then ty else Tuple parts'
  | Fun (params, result) ->
      let params' = map_shared f params in
      let result' = f result in
      if params' == params && result' == result then ty else Fun (params', result')

(* As List.assoc_opt, which compares in general, through a call of C for each item. *)
let rec by_name (name : string) = function [] -> None | (own, found) :: rest -> if String.equal own name then Some found else by_name name rest

let rec substitute vars ty =
  match look ty with
  | Var name as ty -> ( match by_name name vars with Some ty -> ty | None -> ty)
  | ty -> with_parts (substitute vars) ty

(* A type of the program with the name of one of the library is another type. Inside of the compiler it has a ' behind it. *)
let without_mark name = String.concat "" (String.split_on_char '\'' name)

(* What stands in report.tes is report/Row inside of the compiler, so two files can use the same name. In the file that the
   compiler was given it is Row alone. *)
let split_file name =
  match String.index_opt name '/' with
  | Some i -> (String.sub name 0 i, String.sub name (i + 1) (String.length name - i - 1))
  | None -> ("", name)

(* The files of a package that the program uses have its name in front, markdown@inline, so that is markdown@inline/Block. *)
let package_sign = '@'
let split_package file =
  match String.index_opt file package_sign with
  | Some i -> (String.sub file 0 i, String.sub file (i + 1) (String.length file - i - 1))
  | None -> ("", file)
let package_of id = fst (split_package (fst (split_file id)))
let in_package package file = if package = "" then file else package ^ String.make 1 package_sign ^ file

(* The name as its own file writes it. There can be several in it, as in (moves/Problem | IOError). `package`: what stands in front of one of another package. *)
let without_files ~package name =
  let rec last_letter part i = if i > 0 && (Spelling.is_name part.[i - 1] || part.[i - 1] = package_sign) then last_letter part (i - 1) else i in
  let rec go = function
    | part :: (_ :: _ as rest) ->
        let i = last_letter part (String.length part) in
        String.sub part 0 i :: package (fst (split_package (String.sub part i (String.length part - i)))) :: go rest
    | rest -> rest
  in
  String.concat "" (go (String.split_on_char '/' (without_mark name)))

let plain name = without_files ~package:(fun _ -> "") name

(* markdown.Block for a type of a package, for messages: another one can have a Block too. *)
let shown name = without_files ~package:(fun package -> if package = "" then "" else package ^ ".") name

(* std.cli.Exit for cli.Exit, as the library and the table call it. *)
let in_std name =
  let one name = if List.mem (fst (Common.split_name name)) Common.modules then "std." ^ name else name in
  (* Several kinds of errors are one name: (IOError | process.Error). *)
  if String.starts_with ~prefix:"(" name then "(" ^ String.concat " " (List.map one (String.split_on_char ' ' (String.sub name 1 (String.length name - 1)))) else one name

let with_file name = String.map (fun c -> if c = '/' || c = package_sign then '.' else c) (without_mark name)

(* For messages. First the library: a package can have the name of a module. *)
let told name = shown (in_std (without_mark name))

(* self.report.Row for report/Row, also inside of others, and markdown.inline.Block for markdown@inline/Block. *)
let in_full name =
  let rec first_letter part i = if i > 0 && (Spelling.is_name part.[i - 1] || part.[i - 1] = package_sign) then first_letter part (i - 1) else i in
  let rec go = function
    | part :: (_ :: _ as rest) ->
        let i = first_letter part (String.length part) in
        let package, file = split_package (String.sub part i (String.length part - i)) in
        String.concat "" [ String.sub part 0 i; (if package = "" then "self" else package); "."; file; "." ] :: go rest
    | rest -> rest
  in
  String.concat "" (go (String.split_on_char '/' (without_mark name)))

(* (IOError | Problem) is a type of the table with a case for each of them, which holds the error. The program never sees these
   cases: the type checker puts errors in and looks through. *)
let is_kinds name = name.[0] = '('

(* Several kinds of errors have a case for each type: the text of cli.Exit is Exit. *)
let case_text name = snd (Common.split_name name)

(* `exact`: for names in the compiler, where two types must never look the same. *)
(* Into one text from left to right: a name in machine code has all types in it, and they can be large. *)
let rec show_into out ~exact ty =
  let add = Buffer.add_string out and show = show_into out ~exact and show_part = show_part_into out ~exact in
  let plain name = if exact then name else told name in
  let all types = List.iteri (fun i ty -> if i > 0 then add ", "; show ty) types in
  match look ty with
  | Var name -> add name
  | Con (name, parts) ->
      add (plain name);
      List.iter (fun part -> add " "; show_part part) parts
  | Tuple parts -> add "("; all parts; add ")"
  | Fun ([ one ], result) when (match look one with Tuple _ | Fun _ -> false | _ -> true) -> show one; add " → "; show_part result
  | Fun (params, result) -> add "("; all params; add ") → "; show_part result
  | Unknown _ -> add "_"

and show_part_into out ~exact ty =
  match look ty with
  | Con (_, _ :: _) | Fun _ -> Buffer.add_char out '('; show_into out ~exact ty; Buffer.add_char out ')'
  | _ -> show_into out ~exact ty

let show ?(exact = false) ty =
  match look ty with
  | Con (name, []) -> if exact then name else told name
  | ty ->
      let out = Buffer.create 64 in
      show_into out ~exact ty;
      Buffer.contents out

let show_part ~exact ty =
  let text = show ~exact ty in
  match look ty with Con (_, _ :: _) | Fun _ -> "(" ^ text ^ ")" | _ -> text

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
  length : (string * int) option; (* type Table [n]: n, and which field has this length or is it; -1 as long as nobody has looked *)
  sizes : Common.sized option list list; (* the lengths and limits of its fields, or of the parts of each case; [] if it has none: rules.ml *)
  ruled : bool; (* a rule stands below it, behind `requires`: rules.ml *)
  makes : bool; (* it has a rule, a length or a limit, and no `make` of its own: then there is Score.make(⟨points, most⟩) *)
  own : (string * (string * int) list) list; (* + - × < 0 1 below it, for two of it; and the groups that they ask of its parameters: Ord for the first *)
}

let declared params shape = { params; shape; ordered = false; words = []; defaults = []; opaque = false; length = None; sizes = []; ruled = false; makes = false; own = [] }
type table = (string, declared) Hashtbl.t

let shape (table : table) name arguments =
  match Hashtbl.find_opt table name with
  | None -> Basic
  | Some { params = []; shape; _ } when arguments = [] -> shape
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

(* The function of the fields that has the rule of the type, and Score.make. No program can write the first name. *)
let rule_id type_name = below_id type_name "(rule)"
let maker_id type_name = below_id type_name "make"
let is_ruled (table : table) name = match Hashtbl.find_opt table name with Some d -> d.ruled | None -> false
let is_rule id = String.ends_with ~suffix:".(rule)" id

(* For a function with shrinks: what each call of itself owes, that the number is smaller than before. No program can write this name either. It begins like that of a
   function, since other names below a type stand for signs, see Common.is_unnamed. *)
let smaller = ".smaller than before"
let smaller_id id = id ^ smaller
let is_smaller id = String.ends_with ~suffix:smaller id
let own_of_smaller id = if is_smaller id then String.sub id 0 (String.length id - String.length smaller) else id

(* The type that this rule or this Score.make belongs to, if nobody has written the function. *)
let made_for (table : table) id =
  match String.rindex_opt id '.' with
  | None -> None
  | Some i ->
      let key = String.sub id 0 i in
      Option.bind (Hashtbl.find_opt table key) (fun d -> if (d.ruled && id = rule_id key) || (d.makes && id = maker_id key) then Some (key, d) else None)
let is_opaque (table : table) name = match Hashtbl.find_opt table name with Some d -> d.opaque | None -> false

(* What stands in a text for a case of this type: its word, or its name. *)
let word_of table type_name tag case = match List.assoc_opt tag (words table type_name) with Some word -> word | None -> case_text case

(* A case as a program makes it: Edge.Skip, but Some and the only case of a type with the same name alone. For what people copy into a test. *)
let made_text (table : table) type_name case =
  match (Hashtbl.find_opt table type_name, type_name) with
  | _, ("Option" | "Result") -> case
  | Some { shape = Cases [ (only, _) ]; _ }, _ when only = plain type_name -> ( match package_of type_name with "" -> case | package -> package ^ "." ^ case)
  | _ -> shown type_name ^ "." ^ case

(* The name of a field as a program writes it. *)
let field_text name =
  if Spelling.is_lower name.[0] && String.for_all Spelling.is_name name && not (List.mem name Spelling.reserved) then name else Place.quoted name

let own_operation (table : table) name sign = match Hashtbl.find_opt table name with Some d -> List.assoc_opt sign d.own | None -> None

(* Is this type written with fewer parts than that, and not nested deeper than anybody writes it? *)
let is_small ?(most = 10_000) ty =
  let rec left deep n ty =
    if n <= 0 || deep = 0 then 0
    else match look ty with Con (_, parts) | Tuple parts -> List.fold_left (left (deep - 1)) (n - 1) parts | Fun (params, result) -> List.fold_left (left (deep - 1)) (n - 1) (result :: params) | Var _ | Unknown _ -> n - 1
  in
  left 40 most ty > 0

(* A type can contain itself with larger and larger parameters, or in so many ways that nobody can look at all of them: T a b ← E | N(T (T a b) b, T b b).
   So whoever looks through a type asks this once for each other type that he meets: false if it is too large, or if there were too many with parameters.
   Those without any have no limit, since a program has only so many; and an Option or an Array is only as many as what is in it. A program with many
   types uses its generic ones for many: 600 records with a Page of each in one type.
   Only the types that stand in those with parameters count, and not all that the program has: while a file is checked nobody can say yet how many these are, and what is kept of the file
   may not hang on it. *)
let limit () =
  let left = ref 1_000 and met = Hashtbl.create 1 in
  let rec meet ty =
    match look ty with
    | Con (name, parts) ->
        if not (Hashtbl.mem met name) then (
          Hashtbl.replace met name ();
          left := !left + 10);
        List.iter meet parts
    | Tuple parts -> List.iter meet parts
    | Fun (params, result) -> List.iter meet (result :: params)
    | Var _ | Unknown _ -> ()
  in
  fun ty ->
    match look ty with
    | Con (_, []) -> true
    | Con (("Array" | "Set" | "Option" | "Result" | "Dict"), _) as ty -> is_small ty
    | ty ->
        is_small ty
        && (meet ty;
            decr left;
            !left >= 0)

(* The first few types that such a type leads to. *)
let leads_to table ty =
  let seen = Hashtbl.create 16 and waiting = Queue.create () in
  let rec go found =
    if List.length found = 3 || Queue.is_empty waiting then List.rev found
    else
      match look (Queue.pop waiting) with
      | Tuple parts -> all parts found
      | Fun (params, result) -> all (params @ [ result ]) found
      | Con (name, parts) as ty when not (Hashtbl.mem seen ty) -> (
          Hashtbl.replace seen ty ();
          match shape table name parts with
          | Basic -> all parts found
          | shape ->
              let inside = match shape with Record fields -> List.map snd fields | Cases cases -> List.concat_map snd cases | Basic -> [] in
              all (parts @ inside) (if parts = [] || List.mem name [ "Option"; "Result" ] || is_kinds name then found else ty :: found))
      | _ -> go found
  and all parts found =
    List.iter (fun part -> Queue.add part waiting) parts;
    go found
  in
  Queue.add ty waiting;
  go []

(* For messages: what to do about it. A text and a toJson can be written by hand for the type that contains itself; an = cannot. *)
let way_out table what ty =
  let rec again = function
    | Con (name, _) :: rest -> if List.exists (function Con (other, _) -> other = name | _ -> false) rest then Some name else again rest
    | _ -> None
  in
  match again (leads_to table ty) with
  | None -> ""
  | Some name -> (
      let own = show (Con (name, List.map (fun param -> Var param) (Hashtbl.find table name : declared).params)) in
      match what with
      | "text" -> Printf.sprintf "; write the text yourself, below type %s: f\"{value}\" ← …" own
      | "toJson" -> Printf.sprintf "; write it yourself, below type %s: toJson(value: %s) → String ← …" own own
      | _ -> Printf.sprintf "; let %s contain itself only as %s, with the same parameters" own own)

let more_and_more table what ty =
  Printf.sprintf "it leads to more and more types, %s, …, and each would need code of its own%s" (String.concat ", " (List.map (fun ty -> show ty) (leads_to table ty))) (way_out table what ty)

let parts_of ty = match look ty with Con (_, parts) | Tuple parts -> parts | Fun (params, result) -> result :: params | Var _ | Unknown _ -> []

(* How many parts a type has, a million at most, and how deep they are nested. *)
let size ty =
  let count = ref 0 and deepest = ref 0 in
  let rec go deep ty =
    if !count < 1_000_000 then (
      incr count;
      deepest := max !deepest deep;
      List.iter (go (deep + 1)) (parts_of ty))
  in
  go 0 ty;
  (!count, !deepest)

(* Does it lead to larger and larger types below the same name? Only for messages. *)
let has_no_end (table : table) ty =
  let seen = Hashtbl.create 16 and met = Hashtbl.create 16 and waiting = Queue.create () in
  let rec go () =
    match Queue.take_opt waiting with
    | None -> false
    | Some ty when Hashtbl.mem seen ty -> go ()
    | Some ty -> (
        Hashtbl.replace seen ty ();
        let add = List.iter (fun part -> Queue.add part waiting) in
        add (parts_of ty);
        match ty with
        | Con (name, (_ :: _ as parts)) -> (
            let own = fst (size ty) in
            let times, first = Option.value (Hashtbl.find_opt met name) ~default:(0, own) in
            Hashtbl.replace met name (times + 1, first);
            match shape table name parts with
            | _ when times >= 10 && own > first -> true
            | Record fields -> add (List.map snd fields); go ()
            | Cases cases -> add (List.concat_map snd cases); go ()
            | Basic -> go ())
        | _ -> go ())
  in
  Queue.add ty waiting;
  go ()

(* The parts of a type that is too large, however flat it is. A test asks for less. With a million, two functions that made a type 30 times as large in turn took 4 GB before they were refused. *)
let most_parts = ref 100_000

(* `n` less the parts of the type, or 0 if it has more. *)
let rec left n ty = if n <= 0 then n else List.fold_left left (n - 1) (parts_of ty)
let is_too_large ty = left !most_parts ty <= 0

(* More types than that do not explain how many sets a function is needed for. Asked when all types are known. *)
let most_types (table : table) = 500 + (10 * Hashtbl.length table)

(* Whether a function that is looked at for each set of types gets larger ones for ever: they are nested very deep, or already deep for very many
   sets, as with f([x]) and f(Some(x)) in f; or there are thousands of sets, more than the types of the program explain. `deep` counts these for each function. Wide types say nothing. Ask once for each set. *)
let grows (table : table) deep id types =
  let rec over n ty = n <= 0 || List.exists (over (n - 1)) (parts_of ty) in
  let count id = let n = 1 + Option.value ~default:0 (Hashtbl.find_opt deep id) in Hashtbl.replace deep id n; n in
  (List.exists (fun ty -> parts_of ty <> []) types && count (id ^ " in all") > 1500 + most_types table)
  (* Ten times as large each time: that is too much long before it is deep. *)
  || List.exists is_too_large types
  || (List.exists (over 10) types && (count id > 200 || List.exists (fun ty -> over 40 ty || left 5_000 ty <= 0) types))

(* Does a type belong to a group such as Ord, or are there too many types in it to say so? `given` is what the signature says about its own a, b, ... Sum is only for the library: + and 0.
   So is OrdKey, what sortBy takes: all with an order, and arrays of it. They have no <, since xs < 2 could be meant item by item. *)
let belonging table given group ty =
  (* Each type once for each group: if one does not belong, the answer is known. So a type that contains itself is no problem, nor one that is in
     many others. All ways share this, also those through what an operator below a type asks of its parameters: they can lead back. *)
  let seen = Hashtbl.create 16 and within = limit () and too_many = ref false in
  let once group ty inside =
    Hashtbl.mem seen (group, ty)
    || (Hashtbl.replace seen (group, ty) ();
        if within ty then inside () else (too_many := true; false))
  in
  let rec belongs group ty =
    match (group, look ty) with
    | "Eq", ty -> comparable ty ~key:false
    | "Key", ty -> comparable ty ~key:true
    | ("Ord" | "OrdKey"), ty -> ordered group ty
    | "Sum", Var name when List.mem ("Num", name) given -> true
    | _, Var name -> List.mem (group, name) given
    | _, Unknown _ -> true
    | ("Num" | "Sum"), Con (("I64" | "F64"), _) -> true
    | "Num", ty -> has group ty [ "+"; "-"; "×"; "0"; "1" ]
    | "Sum", ty -> has group ty [ "+"; "0" ]
    | _ -> false
  (* All these stand below the type, and its parameters are what they ask for. *)
  and has group ty signs =
    match ty with
    | Con (name, parts) ->
        let own = List.filter_map (own_operation table name) signs in
        List.length own = List.length signs && once group ty (fun () -> List.for_all (fun (group, i) -> belongs group (List.nth parts i)) (List.concat own))
    | _ -> false
  and comparable ty ~key =
    let each = List.for_all (comparable ~key) in
    match look ty with
    | Fun _ -> false
    | Var name -> List.exists (fun (g, v) -> v = name && (g = "Key" || not key)) given
    | Unknown _ | Con (("I64" | "String" | "Bool" | "Rune" | "Unit"), []) -> true
    | Tuple parts -> each parts
    | Con ("F64", _) -> not key
    (* A Dict is inside of it, but its order does not count for the hash. *)
    | Con ("Set", parts) -> each parts
    | Con ("Dict", parts) -> (not key) && each parts
    | Con (name, parts) as ty ->
        once (if key then "Key" else "Eq") ty (fun () ->
            each parts
            && match shape table name parts with Basic -> true | Record fields -> each (List.map snd fields) | Cases cases -> each (List.concat_map snd cases))
  (* Of a type whose cases have an order, all that they hold has one. A type with a < below it has no such cases. *)
  and ordered group ty =
    match look ty with
    | Con (("I64" | "F64" | "String" | "Rune" | "date.Date" | "time.Timestamp"), _) | Unknown _ -> true
    (* The library compares its keys with <. *)
    | Var name -> List.mem ("Ord", name) given || List.mem ("OrdKey", name) given
    | Con ("Descending", parts) | Tuple parts -> List.for_all (ordered group) parts
    | Con ("Array", items) -> group = "OrdKey" && List.for_all (ordered group) items
    | Con (name, _) as ty when own_operation table name "<" <> None -> has "Ord" ty [ "<" ]
    | Con (name, parts) as ty when has_order table name ->
        once group ty (fun () -> match shape table name parts with Cases cases -> List.for_all (ordered group) (List.concat_map snd cases) | _ -> false)
    | _ -> false
  in
  if belongs group ty then `Yes else if !too_many then `Too_many else `No

let belongs table given group ty = belonging table given group ty = `Yes
