(* After a change to a function: does it still give the same, and if not, for which inputs? notes/compare.md says why it works like this.

   The program as it is now and that of a commit are both checked, and the evaluator (eval.ml) runs the functions that differ, side by side, in
   one process. So values need no way from one program to another, each step can be counted, and it is known which lines ran. Nothing is
   proven: the same for all inputs that were tried is not the same for all. *)

open Types
open Typed

(* ---- two programs ---- *)

type side = {
  program : program;
  constants : Eval.value Eval.Known.t;
  known : Eval.known;
  about : (ty, bool * Eval.value option) Hashtbl.t; (* does a type contain itself, and its simplest value *)
}

let side program = { program; constants = Eval.Known.create 16; known = Eval.nothing_known ~counted:true; about = Hashtbl.create 16 }

(* An input that takes too much. *)
exception Enough

let steps = ref 0
let most_steps = ref 100_000
let most_items = 100_000

(* `visit` gets each expression that is worked out, `call` each function with its arguments. *)
let within ?(visit = ignore) ?(call = fun _ _ -> ()) { constants; known; _ } work =
  Eval.constants := constants;
  Eval.known := known;
  steps := !most_steps;
  (Eval.step :=
     fun e ->
       decr steps;
       if !steps < 0 then raise Enough;
       visit e);
  (Eval.called :=
     fun id arguments ->
       if Fitting.is_too_large id arguments then raise Enough;
       call id arguments);
  Fun.protect work ~finally:(fun () ->
      Eval.step := ignore;
      Eval.called := fun _ _ -> ())

type outcome = Gave of Eval.value | Stopped of string | Unknown_outcome

let outcome ?visit side id types arguments =
  match within ?visit side (fun () -> Eval.func side.program id types arguments) with
  | value -> Gave value
  | exception Eval.Stop why -> Stopped why
  | exception (Enough | Stack_overflow | Out_of_memory) -> Unknown_outcome

(* Does the caller owe something for these arguments? *)
let is_allowed side id types arguments =
  let f = Hashtbl.find side.program.functions id in
  match
    within side (fun () ->
        let env = Eval.inside side.program f types arguments in
        List.for_all (Eval.is_true env) f.requires)
  with
  | allowed -> Some allowed
  | exception (Eval.Stop _ | Enough | Stack_overflow) -> None

(* ---- which definitions differ ---- *)

let nowhere = { Syntax.file = ""; line = 0; col = 0 }

let rec closed ty =
  match look ty with
  | Con (name, parts) -> Con (name, List.map closed parts)
  | Tuple parts -> Tuple (List.map closed parts)
  | Fun (params, result) -> Fun (List.map closed params, closed result)
  | Var name -> Var name
  | Unknown _ -> unit

(* The same code without places, and with numbers in place of the names of locals. *)
let bare expressions patterns =
  let numbers = Hashtbl.create 16 in
  let number name =
    match Hashtbl.find_opt numbers name with
    | Some n -> n
    | None ->
        let n = string_of_int (Hashtbl.length numbers) in
        Hashtbl.replace numbers name n;
        n
  in
  let rec pattern { p; pty } =
    let all = List.map pattern in
    let p =
      match p with
      | PName name -> PName (number name)
      | PCase (tag, parts) -> PCase (tag, all parts)
      | PProduct parts -> PProduct (all parts)
      | PArray (a, rest, b) -> let a = all a in let rest = Option.map pattern rest in PArray (a, rest, all b)
      | POr parts -> POr (all parts)
      | PAny | PInt _ | PText _ | PRange _ -> p
    in
    { p; pty = closed pty }
  in
  let rec go e = { e = desc e.e; ty = closed e.ty; pos = nowhere }
  and all es = List.map go es
  and desc = function
    | (Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Constant _) as same -> same
    | Join es -> Join (all es)
    | Show a -> Show (go a)
    | Local name -> Local (number name)
    | Global (id, types) -> Global (id, List.map closed types)
    | Case (tag, es) -> Case (tag, all es)
    | Product es -> Product (all es)
    | Part (a, i) -> Part (go a, i)
    | Array items -> Array (List.map (function One a -> One (go a) | Spread a -> Spread (go a)) items)
    | Index (a, b) -> let a = go a in Index (a, go b)
    | Call (f, es) -> let f = go f in Call (f, all es)
    | Lambda (params, a) -> let params = List.map (fun (p, ty) -> (pattern p, closed ty)) params in Lambda (params, go a)
    | Itself (name, a) -> let name = number name in Itself (name, go a)
    | If (a, b, c) -> let a = go a in let b = go b in If (a, b, go c)
    | Match (a, arms) ->
        let a = go a in
        let arm (arm : arm) =
          let pattern = pattern arm.pattern in
          let guard = Option.map go arm.guard in
          { pattern; guard; body = go arm.body; at = nowhere }
        in
        Match (a, List.map arm arms)
    | Is (a, p) -> let a = go a in Is (a, pattern p)
    | Let (p, a, b) -> let a = go a in let p = pattern p in Let (p, a, go b)
    | Arithmetic (op, a, b) -> let a = go a in Arithmetic (op, a, go b)
    | Compare (op, a, b) -> let a = go a in Compare (op, a, go b)
    | Negative a -> Negative (go a)
    | ToFloat a -> ToFloat (go a)
    | Try a -> Try (go a)
    | Return a -> Return (go a)
    (* What a type says at a binding changes nothing that the program does. *)
    | Keeps { value; _ } -> (go value).e
  in
  let patterns = List.map pattern patterns in
  (patterns, all expressions)

let digest value = Digest.string (Marshal.to_string value [ Marshal.No_sharing ])

let code_of (f : func) = conditions f @ Option.to_list (the_body f)

let digest_of (f : func) =
  digest
    ( bare (code_of f) (List.map fst f.params @ List.concat_map (fun one -> one.fits @ one.unless) f.ensures),
      List.map (fun (_, ty) -> closed ty) f.params, closed f.result, f.types, List.sort compare f.uses,
      (List.length f.requires, List.length f.validates, List.map (fun one -> (List.length one.fits, List.length one.unless)) f.ensures) )

(* The functions and constants of a program that are not from the library, with their code. *)
let parts program =
  let all = Hashtbl.create 256 in
  Hashtbl.iter (fun id (f : func) -> if f.at.file <> "library" then Hashtbl.replace all id (digest_of f, code_of f)) program.functions;
  Hashtbl.iter (fun id (value : expr) -> if value.pos.file <> "library" then Hashtbl.replace all id (digest (bare [ value ] []), [ value ])) program.constants;
  all

(* ---- types that are not the same in both programs ---- *)

let declared program name =
  Option.map
    (fun (d : declared) ->
      ( d.params,
        (match d.shape with
        | Record fields -> Record (List.map (fun (name, ty) -> (name, closed ty)) fields)
        | Cases cases -> Cases (List.map (fun (name, parts) -> (name, List.map closed parts)) cases)
        | Basic -> Basic ),
        (* Without the places. *)
        let amount (a : Syntax.amount) = (List.map (fun (n, times, _) -> (n, times)) a.names, a.plus) in
        let size (sized : Syntax.sized) = match sized.size with Any -> [] | Exactly a -> [ Some (amount a) ] | Between (low, high) -> [ Some (amount low); Option.map amount high ] in
        List.map (List.map (Option.map size)) d.sizes ))
    (Hashtbl.find_opt program.types name)

(* The types in both programs whose cases or fields have another order, other words or other defaults, or another look in a text. Code that is the same may give something
   else then: it sorts, shows or reads JSON. *)
let turned old now =
  let names (d : declared) = match d.shape with Cases all -> List.map (fun (name, _) -> snd (Syntax.split_name name)) all | Record all -> List.map fst all | Basic -> [] in
  let differs key (a : declared) (b : declared) =
    let common a b = List.filter (fun name -> List.mem name (names b)) (names a) in
    let word program d name = word_of program.types key (Option.get (List.find_index (( = ) name) (names d))) name in
    let default (program : program) name = Option.map (fun value -> digest (bare [ value ] [])) (Hashtbl.find_opt program.constants (default_name key name)) in
    let is_other name = word old a name <> word now b name || default old name <> default now name in
    ((match a.shape with Cases _ -> a.ordered || b.ordered | _ -> true) && common a b <> common b a) || List.exists is_other (common a b)
  in
  (* What stands below a type without a name: nobody calls the look in a text, but whoever shows the type gives another text. *)
  let below =
    let one program other id (f : func) all =
      match String.rindex_opt id '.' with
      | Some i when f.at.file <> "library" && Syntax.is_unnamed (String.sub id (i + 1) (String.length id - i - 1)) ->
          let same = match Hashtbl.find_opt other.functions id with Some g -> digest_of f = digest_of g | None -> false in
          let key = String.sub id 0 i in
          if same || List.mem key all || not (Hashtbl.mem other.types key && Hashtbl.mem program.types key) then all else key :: all
      | _ -> all
    in
    Hashtbl.fold (one old now) old.functions (Hashtbl.fold (one now old) now.functions [])
  in
  Hashtbl.fold (fun key a all -> match Hashtbl.find_opt now.types key with Some b when a != b && (not (List.mem key all)) && differs key a b -> key :: all | _ -> all) old.types below

(* The types in this one, also those in their parts. *)
let types_in program ty =
  let seen = Hashtbl.create 16 in
  let rec go ty =
    match look ty with
    | Con (name, parts) ->
        List.iter go parts;
        if not (Hashtbl.mem seen name) then (
          Hashtbl.replace seen name ();
          match declared program name with
          | Some (_, Record fields, _) -> List.iter (fun (_, ty) -> go ty) fields
          | Some (_, Cases cases, _) -> List.iter (fun (_, parts) -> List.iter go parts) cases
          | _ -> ())
    | Tuple parts -> List.iter go parts
    | Fun _ -> Hashtbl.replace seen "→" ()
    | Var _ | Unknown _ -> ()
  in
  go ty;
  List.of_seq (Hashtbl.to_seq_keys seen)

(* The rule below a type can call any function: whether its values are those of the other program, only asking them says. *)
let is_same_type a b ty = List.for_all (fun name -> declared a name = declared b name && not (is_ruled a.types name)) (types_in a ty)

(* Asked for each value, so it is noted, for the last two programs in both directions. *)
let same_types : (program * program * (ty, bool) Hashtbl.t) list ref = ref []

let is_same_type a b ty =
  let known =
    match List.find_opt (fun (x, y, _) -> x == a && y == b) !same_types with
    | Some (_, _, known) -> known
    | None -> let known = Hashtbl.create 16 in same_types := List.take 2 ((a, b, known) :: !same_types); known
  in
  match Hashtbl.find_opt known ty with
  | Some found -> found
  | None -> let found = is_same_type a b ty in Hashtbl.replace known ty found; found

(* This value of one program in the other. None: the other one has no such value, or one that breaks a length or a limit in its type. A field that it has more
   gets its default. *)
let rec convert from into ty value =
  let found = converted from into ty value in
  Option.bind found (fun value -> if Fitting.fitted into.program Fitting.nearest ty value = found then found else None)

and converted from into ty (value : Eval.value) : Eval.value option =
  let a = from.program and b = into.program in
  let all types values : Eval.value list option =
    let found = List.map2 (convert from into) types values in
    if List.mem None found then None else Some (List.map Option.get found)
  in
  if is_same_type a b ty then Some value
  else
    match (Eval.parts_of a ty, value) with
    | `Dict (k, v), dict ->
        let pairs = Eval.pairs dict in
        let one (key, value) = Option.map (fun parts -> Eval.P parts) (all [ k; v ] [ key; value ]) in
        let found = List.map one pairs in
        if List.mem None found then None
        else Some (within into (fun () -> Eval.func b "Dict.from" [ k; v ] [ A (Array.of_list (List.map Option.get found)) ]))
    | `Array item, A items -> Option.map (fun all -> Eval.A (Array.of_list all)) (all (List.map (fun _ -> item) (Array.to_list items)) (Array.to_list items))
    | `Cases (_, cases), C (tag, values) -> (
        let name, types = List.nth cases tag in
        match Eval.parts_of b ty with
        | `Cases (_, others) -> (
            match List.find_index (fun (other, parts) -> other = name && List.map closed parts = List.map closed types) others with
            | Some tag -> Option.map (fun values -> Eval.C (tag, values)) (all types values)
            | None -> None)
        | _ -> None)
    | `Product fields, P values -> (
        match Eval.parts_of b ty with
        | `Product others ->
            let known = List.combine (List.map fst fields) (List.combine (List.map snd fields) values) in
            let type_name = match look ty with Con (name, _) -> name | _ -> "" in
            let one (name, wanted) =
              match List.assoc_opt name known with
              | Some (ty, value) when closed ty = closed wanted -> convert from into ty value
              | Some _ -> None
              | None ->
                  let id = default_name type_name name in
                  if Hashtbl.mem b.constants id then
                    let default = Hashtbl.find b.constants id in
                    Some (within into (fun () -> Eval.eval { program = b; vars = []; locals = []; stops_as = None } { default with e = Constant id }))
                  else None
            in
            if type_name = "" then Option.map (fun all -> Eval.P all) (all (List.map snd fields) values)
            else
              let found = List.map one others in
              if List.mem None found then None else Some (Eval.P (List.map Option.get found))
        | _ -> None)
    | _ -> Some value

(* ---- what can be compared ---- *)

(* A type parameter stands for I64 here: that belongs to all groups. *)
let types_of (f : func) = List.map (fun _ -> i64) f.types
let of_params (f : func) = List.map (fun (_, ty) -> closed (substitute (List.map (fun name -> (name, i64)) f.types) ty)) f.params
let of_result (f : func) = closed (substitute (List.map (fun name -> (name, i64)) f.types) f.result)

(* Why not? *)
let obstacle old now id =
  match (Hashtbl.find_opt old.program.functions id, Hashtbl.find_opt now.program.functions id) with
  | None, _ | _, None -> Some "a constant, and what uses it cannot be compared"
  | _ when is_rule id -> Some "the rule of a type"
  | _ when is_smaller id -> Some "what shrinks says"
  | Some f, Some g ->
      let functions program (f : func) = List.exists (fun ty -> List.mem "→" (types_in program ty)) (of_result f :: of_params f) in
      if f.uses <> [] || g.uses <> [] then Some ("uses " ^ String.concat ", " (if g.uses = [] then f.uses else g.uses))
      else if f.params = [] && g.params = [] then Some "takes nothing"
      else if List.length f.types <> List.length g.types || of_params f <> of_params g || of_result f <> of_result g then Some "has another signature"
      else if functions old.program f || functions now.program g then Some "takes or gives a function"
      else None

(* What all callers write in place, for each parameter: the 2 of factors(n, 2, []). None: something else, too.
   Calls within itself do not count, since they come from there. Tests alone say nothing about what callers write. *)
let written (program : program) id =
  let rec is_plain e =
    match e.e with
    | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Constant _ -> true
    | Negative a -> is_plain a
    | Case (_, all) | Product all -> List.for_all is_plain all
    | Array items -> List.for_all (function One a -> is_plain a | Spread _ -> false) items
    | _ -> false
  in
  let n = List.length (Hashtbl.find program.functions id).params in
  let all = Array.make n (Some []) and calls = ref 0 and names = ref 0 in
  let one e =
    match e.e with
    | Global (other, _) when other = id -> incr names
    | Call ({ e = Global (other, _); _ }, arguments) when other = id ->
        incr calls;
        List.iteri (fun i a -> all.(i) <- (match all.(i) with Some known when is_plain a -> Some (a :: known) | _ -> None)) arguments
    | _ -> ()
  in
  (* The library calls nothing of a program, and to read all its bodies was 40 % of a small comparison. *)
  Hashtbl.iter (fun other (f : func) -> if other <> id && f.at.file <> "library" then List.iter one (List.concat_map Places.all_of (code_of f))) program.functions;
  Hashtbl.iter (fun _ value -> List.iter one (Places.all_of value)) program.constants;
  let outside_tests = !calls in
  List.iter (fun test -> List.iter one (List.concat_map Places.all_of (Places.code_of_test test))) program.tests;
  if outside_tests = 0 || !names > !calls || not (Array.mem None all) then List.init n (fun _ -> None) else Array.to_list all

(* ---- inputs ---- *)

let below n = Random.int (max 1 n)
let pick all = all.(below (Array.length all))
let chance percent = below 100 < percent

type pool = { ints : int64 array; floats : float array; texts : string array; runes : int64 array }

let literals code =
  let ints = ref [] and floats = ref [] and texts = ref [] and runes = ref [] in
  let add cell value = if not (List.mem value !cell) then cell := value :: !cell in
  let int ty n = if look ty = rune then add runes n else add ints n in
  let rec pattern p =
    match p.p with
    | PInt n -> int p.pty n
    | PRange (a, b) -> List.iter (fun n -> if n <> Int64.min_int && n <> Int64.max_int then add ints n) [ a; b ]
    | PText t -> add texts t
    | PCase (_, all) | PProduct all | POr all -> List.iter pattern all
    | PArray (a, rest, b) -> List.iter pattern (a @ Option.to_list rest @ b)
    | PAny | PName _ -> ()
  in
  let one e =
    (match e.e with Int n -> int e.ty n | Float x -> add floats x | Text t -> add texts t | Rune r -> add runes (Int64.of_int r) | _ -> ());
    List.iter pattern (Places.patterns_of e)
  in
  List.iter one (List.concat_map Places.all_of code);
  { ints = Array.of_list !ints; floats = Array.of_list !floats; texts = Array.of_list !texts; runes = Array.of_list !runes }

(* The characters of a text. *)
let characters text =
  let rec go i = if i >= String.length text then [] else let n = Uchar.utf_decode_length (String.get_utf_8_uchar text i) in String.sub text i n :: go (i + n) in
  go 0

exception Too_deep

type recent = (ty, Eval.value list) Hashtbl.t

(* Values of a type that are not put together from their parts, and those that are simpler than one of them. *)
type source = { make : recent -> int -> Eval.value; below : Eval.value -> Eval.value list }

(* For tried.ml: opaque types, whose values come from the functions of their file. *)
let sources : (ty -> source option) ref = ref (fun _ -> None)

(* A Date has to be a day that exists. Numbers and texts are drawn here. *)
let drawn_by program ty =
  match look ty with
  | Con (("I64" | "F64" | "String" | "Rune" | "Bool"), _) -> None
  | _ -> (
      match !sources ty with
      | Some source -> Some source
      | None ->
          let one own = { make = (fun _ _ -> within (side program) (fun () -> Eval.func program own [] [])); below = (fun _ -> []) } in
          Option.map one (own_random program ty))

(* `recent`: what this input holds already, by its type. Taken again, it gives keys that are the same, items in order, and names that are found. *)
let rec draw side pool recent depth ty : Eval.value =
  let ty = closed ty in
  if depth < -8 then raise Too_deep;
  let known = Option.value ~default:[] (Hashtbl.find_opt recent ty) in
  if known <> [] && chance 30 then List.nth known (below (List.length known))
  else
    (* Not every value can be made to keep the lengths and limits in its type: there is no index into an empty array. *)
    let rec next n = match fitting side pool recent depth ty (fresh side pool recent depth ty) with Some value -> value | None -> if n = 0 then raise Too_deep else next (n - 1) in
    let value = next 20 in
    Hashtbl.replace recent ty (value :: known);
    value

and fitting side pool recent depth ty value =
  let within low high n =
    let width = match high with Some high when Int64.sub high low < 1000L -> Int64.to_int (Int64.sub high low) + 1 | _ -> 1000 in
    if chance 50 then Fitting.nearest.within low high n else Int64.add low (Int64.of_int (below width))
  in
  Fitting.fitted side.program { item = draw side pool recent (depth - 1); within } ty value

and fresh side pool recent depth ty : Eval.value =
  let draw = draw side pool recent in
  let program = side.program in
  match drawn_by program ty with
  | Some { make; _ } -> make recent depth
  | None -> (
      match Eval.parts_of program ty with
      | `Basic "Bool" -> I (Int64.of_int (below 2))
      | `Basic "I64" ->
          let near n = Int64.add n (Int64.of_int (below 3 - 1)) in
          I
            (match below 20 with
            | (0 | 1 | 2 | 3 | 4 | 5) when pool.ints <> [||] -> near (pick pool.ints)
            | 6 | 7 | 8 -> Int64.of_int (-below 12)
            | 9 | 10 -> Int64.of_int (below 2000)
            | 11 -> pick [| Int64.max_int; Int64.min_int; Int64.shift_left 1L (31 + below 31); Int64.neg (Int64.shift_left 1L (31 + below 31)) |]
            | _ -> Int64.of_int (below 12))
      | `Basic "F64" ->
          F
            (match below 10 with
            | (0 | 1 | 2) when pool.floats <> [||] || pool.ints <> [||] ->
                let all = Array.append pool.floats (Array.map Int64.to_float pool.ints) in
                pick all +. (float_of_int (below 3 - 1) /. pick [| 1.0; 2.0; 1000.0 |])
            | 3 | 4 -> float_of_int (below 41 - 20) /. 2.0
            | 5 -> float_of_int (below 2000) /. 100.0
            | 6 -> pick [| 1e300; -1e300; 1e-300; 0.1; 1e15 |]
            | _ -> float_of_int (below 12))
      | `Basic "Rune" -> I (if pool.runes <> [||] && chance 50 then pick pool.runes else Int64.of_int (Char.code (pick [| 'a'; 'b'; 'Z'; '0'; '7'; ' '; '\n'; '-'; '.'; '"' |])))
      | `Basic "String" ->
          let piece () =
            match below 10 with
            | (0 | 1 | 2 | 3 | 4) when pool.texts <> [||] -> pick pool.texts
            | 5 when pool.runes <> [||] -> Syntax.utf8 (Int64.to_int (pick pool.runes))
            | 5 | 6 -> string_of_int (if pool.ints <> [||] && chance 50 then Int64.to_int (pick pool.ints) else below 30)
            | 7 -> pick [| "é"; "日"; " "; "  "; "\""; "\\"; "-"; "." |]
            | _ -> pick [| "a"; "b"; "word"; "x"; "A"; "0" |]
          in
          let between = pick [| ""; " "; " "; "\n"; "," |] in
          S (String.concat between (List.init (below (2 + (2 * max 0 depth))) (fun _ -> piece ())))
      | `Basic _ -> I 0L
      | `Dict (k, v) ->
          let items = List.init (below 5) (fun _ -> Eval.P [ draw (depth - 1) k; draw (depth - 1) v ]) in
          within side (fun () -> Eval.func program "Dict.from" [ k; v ] [ A (Array.of_list items) ])
      | `Array item -> A (Array.init (if depth <= 0 then below 2 else below (pick [| 2; 4; 8 |])) (fun _ -> draw (depth - 1) item))
      | `Product fields -> P (List.map (fun (_, ty) -> draw (depth - 1) ty) fields)
      | `Cases (_, cases) ->
          let all = List.mapi (fun tag (_, parts) -> (tag, parts)) cases in
          let few = List.filter (fun (_, parts) -> parts = [] || not (List.exists (fun part -> List.exists (fun name -> match ty with Con (own, _) -> own = name | _ -> false) (types_in program part)) parts)) all in
          let tag, parts = pick (Array.of_list (if depth <= 0 && few <> [] then few else all)) in
          C (tag, List.map (draw (depth - 1)) parts))

let is_digit c = '0' <= c && c <= '9'
let has_digit = String.exists is_digit

(* The same value with a small change somewhere. *)
let rec mutate side pool ty (value : Eval.value) : Eval.value =
  let again () = draw side pool (Hashtbl.create 8) 2 ty in
  let nth_changed types values =
    let i = below (List.length values) in
    List.mapi (fun k (ty, value) -> if k = i then mutate side pool ty value else value) (List.combine types values)
  in
  if chance 15 || Option.is_some (drawn_by side.program ty) then again ()
  else
    let changed : Eval.value =
    match (Eval.parts_of side.program ty, value) with
    | `Basic "I64", I n when chance 60 -> I (Int64.add n (if chance 50 then 1L else -1L))
    | `Basic "F64", F x when chance 50 -> F (x +. pick [| 1.0; -1.0; 0.5; -0.5 |])
    | `Basic "String", S text when chance 50 && has_digit text ->
        (* Another number in place of one. *)
        let places = List.filter (fun i -> is_digit text.[i] && (i = 0 || not (is_digit text.[i - 1]))) (List.init (String.length text) Fun.id) in
        let at = pick (Array.of_list places) in
        let rec behind i = if i < String.length text && is_digit text.[i] then behind (i + 1) else i in
        let stop = behind at in
        let n = if pool.ints <> [||] && chance 70 then Int64.add (pick pool.ints) (Int64.of_int (below 3 - 1)) else Int64.of_int (below 100) in
        S (String.sub text 0 at ^ Int64.to_string n ^ String.sub text stop (String.length text - stop))
    | `Basic "String", S text ->
        let all = characters text in
        let n = List.length all in
        let i = below (n + 1) in
        let from = List.take i all and rest = List.drop i all in
        let more = if pool.texts <> [||] && chance 60 then pick pool.texts else pick [| "a"; " "; "0"; "\n"; "-" |] in
        S (String.concat "" (match below 3 with 0 -> from @ [ more ] @ rest | 1 -> from @ List.drop 1 rest | _ -> from @ [ more ] @ List.drop 1 rest))
    | `Array item, A items -> (
        let n = Array.length items in
        let all = Array.to_list items in
        let i = below n in
        match below 5 with
        | _ when n = 0 -> A [| draw side pool (Hashtbl.create 8) 2 item |]
        | 0 -> A (Array.of_list (List.filteri (fun k _ -> k <> i) all))
        | 1 -> A (Array.append items [| items.(i) |])
        | 2 -> A (Array.append items [| draw side pool (Hashtbl.create 8) 2 item |])
        | 3 -> let j = below n in A (Array.mapi (fun k x -> if k = i then items.(j) else if k = j then items.(i) else x) items)
        | _ -> A (Array.mapi (fun k x -> if k = i then mutate side pool item x else x) items))
    | `Product fields, P (_ :: _ as values) -> P (nth_changed (List.map snd fields) values)
    | `Cases (_, cases), C (tag, (_ :: _ as values)) when chance 80 -> C (tag, nth_changed (snd (List.nth cases tag)) values)
    | _ -> again ()
    in
    match fitting side pool (Hashtbl.create 8) 2 ty changed with Some value -> value | None -> again ()

(* `change` gets each part of a value with its type, from outside to inside; None: look into it. Where a type has lengths or limits the value keeps them. *)
let rec rework program change ty (value : Eval.value) : Eval.value =
  let all types values = List.map2 (rework program change) types values in
  if drawn_by program ty <> None then value
  else
    match change (look ty) value with
    | Some value -> value
    | None -> (
        let found : Eval.value = match (Eval.parts_of program ty, value) with
        | `Array item, A items -> A (Array.map (rework program change item) items)
        | `Product fields, P values -> P (all (List.map snd fields) values)
        | `Cases (_, cases), C (tag, values) -> C (tag, all (snd (List.nth cases tag)) values)
        | _ -> value in
        Option.value ~default:value (Fitting.fitted program Fitting.nearest ty found))

(* The values of this type in a value, but not those inside of others: each can stand in its place. *)
let rec inside_of side wanted depth ty (value : Eval.value) =
  let ty = closed ty in
  let all types values = List.concat (List.map2 (inside_of side wanted (depth + 1)) types values) in
  if depth > 0 && ty = wanted then [ value ]
  else if depth > 5 || drawn_by side.program ty <> None then []
  else
    match (Eval.parts_of side.program ty, value) with
    | `Array item, A items when Array.length items < 40 -> List.concat_map (inside_of side wanted (depth + 1) item) (Array.to_list items)
    | `Dict (k, v), dict -> List.concat_map (fun (key, value) -> all [ k; v ] [ key; value ]) (Eval.pairs dict)
    | `Product fields, P values -> all (List.map snd fields) values
    | `Cases (_, cases), C (tag, values) -> all (snd (List.nth cases tag)) values
    | _ -> []

(* Only a type that contains itself has any, and most do not. *)
let contains_itself side ty =
  match Hashtbl.find_opt side.about ty with
  | Some known -> known
  | None ->
      let simplest = Option.map (fun e -> Eval.eval { program = side.program; vars = []; locals = []; stops_as = None } e) (Drawn.simplest side.program ty) in
      let found = (List.exists (Drawn.reaches side.program ty) (Drawn.inside side.program ty), simplest) in
      Hashtbl.replace side.about ty found;
      found

(* Toward 2000-01-01. A 29th to 31st day is there only in some months, so nothing else changes as long as it is one. *)
let simpler_date year month day =
  let one year month day = Eval.P [ I year; I month; I day ] in
  let nearer to_ n = if n = to_ then [] else List.sort_uniq compare [ to_; Int64.add to_ (Int64.div (Int64.sub n to_) 2L); (if n > to_ then Int64.pred n else Int64.succ n) ] |> List.filter (( <> ) n) in
  (if year <> 2000L || month <> 1L || day <> 1L then [ one 2000L 1L 1L ] else [])
  @ List.map (fun day -> one year month day) (nearer 1L day)
  @ if day > 28L then [] else List.map (fun month -> one year month day) (nearer 1L month) @ List.map (fun year -> one year month day) (nearer 2000L year)

(* Values that are a little simpler. Each step goes down, so that it ends; where a type has lengths or limits that holds for nearly all, and whoever asks counts. *)
let rec simpler side ty (value : Eval.value) : Eval.value list =
  let all = simpler_parts side ty value in
  if not (Rules.has_rules side.program.types ty) then all
  else
    let without : Eval.value list =
      match (Eval.parts_of side.program ty, value) with
      | `Product fields, P values -> List.map (fun all -> Eval.P all) (Fitting.without side.program (List.map snd fields) values)
      | _ -> []
    in
    let fitting = List.filter_map (Fitting.fitted side.program Fitting.nearest ty) (without @ all) in
    List.rev (List.fold_left (fun found one -> if one = value || List.mem one found then found else one :: found) [] fitting)

and simpler_parts side ty (value : Eval.value) : Eval.value list =
  let one_of types values (make : Eval.value list -> Eval.value) =
    List.concat (List.mapi (fun i (ty, value) -> List.map (fun other -> make (List.mapi (fun k x -> if k = i then other else x) values)) (simpler side ty value)) (List.combine types values))
  in
  let parts all = (* without some of them *)
    let n = List.length all in
    (if n > 0 then [ [] ] else []) @ (if n > 3 then [ List.take (n / 2) all; List.drop (n / 2) all ] else []) @ if n > 1 && n < 40 then List.init n (fun i -> List.filteri (fun k _ -> k <> i) all) else []
  in
  match drawn_by side.program ty with
  | Some { below; _ } -> ( match (look ty, value) with Con ("date.Date", _), P [ I year; I month; I day ] -> simpler_date year month day | _ -> below value)
  | None -> (
    match (Eval.parts_of side.program ty, value) with
    | `Basic "Rune", I n -> List.filter_map (fun c -> let c = Int64.of_int (Char.code c) in if n > 127L || (n <> c && (n < 97L || n > c)) && n <> 97L then Some (Eval.I c) else None) [ 'a' ]
    | `Basic "Bool", I n -> if n = 1L then [ I 0L ] else []
    | `Basic "I64", I n ->
        let closer = Int64.(if n > 0L then pred n else succ n) in
        if n = 0L then [] else (if n < 0L && n <> Int64.min_int then [ Eval.I (Int64.neg n) ] else []) @ [ Eval.I 0L ] @ (if n > 1L then [ Eval.I 1L ] else if n < -1L then [ Eval.I (-1L) ] else []) @ [ Eval.I (Int64.div n 10L); I (Int64.div n 2L) ] @ (if Int64.abs n > 16L then [ Eval.I (Int64.sub n (Int64.div n 4L)); I (Int64.sub n (Int64.div n 16L)) ] else []) @ [ I closer ]
    | `Basic "F64", F x -> if x = 0.0 then [] else (if x < 0.0 then [ Eval.F (-.x) ] else []) @ List.filter_map (fun y -> if y <> x && Float.abs y < Float.abs x then Some (Eval.F y) else None) [ 0.0; Float.trunc x; Float.trunc (x /. 2.0); Float.trunc (x *. 10.0) /. 10.0; float_of_string (Printf.sprintf "%.12g" (x -. Float.copy_sign 1.0 x)) ]
    | `Basic "String", S text -> 
        let all = characters text in
        (* Only what is hard to read: main/lib.tes says more than aaaaaaaaaaaa. *)
        let is_plain c = String.length c = 1 && c.[0] > ' ' in
        let plain = if List.length all < 40 then List.concat (List.mapi (fun i c -> if is_plain c then [] else [ List.mapi (fun k x -> if k = i then "a" else x) all ]) all) else [] in
        List.map (fun all -> Eval.S (String.concat "" all)) (parts all @ plain)
    | `Dict (k, v), dict ->
        let pairs = List.map (fun (key, value) -> Eval.P [ key; value ]) (Eval.pairs dict) in
        let make all = within side (fun () -> Eval.func side.program "Dict.from" [ k; v ] [ A (Array.of_list all) ]) in
        List.map make (parts pairs) @ one_of (List.map (fun _ -> Tuple [ k; v ]) pairs) pairs make
    | `Array item, A items ->
        let all = Array.to_list items in
        List.map (fun all -> Eval.A (Array.of_list all)) (parts all) @ if List.length all < 40 then one_of (List.map (fun _ -> item) all) all (fun all -> A (Array.of_list all)) else []
    | `Product fields, P values ->
        let ty = closed ty in
        (if (match ty with Con _ -> fst (contains_itself side ty) | _ -> false) then inside_of side ty 0 ty value else []) @ one_of (List.map snd fields) values (fun all -> P all)
    | `Cases (_, cases), C (tag, values) ->
        let types = snd (List.nth cases tag) in
        (* The simplest value, the part of a tree that is a tree itself, a case that comes before this one and holds nothing. *)
        let ty = closed ty in
        let is_deep, simplest = contains_itself side ty in
        (match simplest with Some (C (other, _ :: _) as simplest) when other <> tag && values <> [] -> [ simplest ] | _ -> [])
        @ (if is_deep then inside_of side ty 0 ty value else [])
        @ List.concat (List.mapi (fun i (_, parts) -> if parts = [] && (i < tag || values <> []) then [ Eval.C (i, []) ] else []) cases)
        @ one_of types values (fun all -> C (tag, all))
    | _ -> [])

(* ---- one function ---- *)

type difference = { input : Eval.value list; was : outcome; is : outcome }

type found = {
  id : string;
  tried : int; (* inputs that both take *)
  arrives : bool; (* some of them run code that differs *)
  endless : int; (* inputs that take too much *)
  homeless : int; (* inputs that the types of today cannot hold *)
  stopped : int; (* of these, how many stop in both *)
  differ : int;
  given : (string * Eval.value * ty) list; (* parameters that only had this value, since all callers write it *)
  rounding : int; (* of these, how many only in the last digits of an F64 *)
  looks : int; (* of these, how many are = but do not look the same: the order of a Dict, -0.0 *)
  examples : difference list;
  refused : (Eval.value list * int) option; (* an input that only the new `requires` says no to, and how many *)
  accepted : (Eval.value list * int) option; (* only the old one *)
  missed : (bool * string * int) list; (* branches in changed lines that no input reaches; true: in the old code *)
}

(* The same but for the last digits. *)
let rec is_near a b =
  match ((a : Eval.value), (b : Eval.value)) with
  | F x, F y -> x = y || Float.abs (x -. y) <= 1e-9 *. Float.max (Float.abs x) (Float.abs y)
  | A a, A b -> Array.length a = Array.length b && Array.for_all2 is_near a b
  | P a, P b -> List.compare_lengths a b = 0 && List.for_all2 is_near a b
  | C (i, a), C (j, b) -> i = j && List.compare_lengths a b = 0 && List.for_all2 is_near a b
  | (I _ | S _), _ -> a = b
  | _ -> false

type task = {
  id : string;
  old : side;
  now : side;
  changed : string list; (* the definitions that differ and that it reaches *)
  is_new : bool -> Syntax.pos -> bool; (* does this line of the old or of the new code differ? *)
}

let key (pos : Syntax.pos) = (pos.file, pos.line, pos.col)

(* Places of the old (true) and the new code. One is looked up at each step, and the usual table would spend more on that than the step costs. *)
module Marks = Hashtbl.Make (struct
  type t = bool * (string * int * int)

  let equal (old, (file, line, col)) (old', (file', line', col')) = Int.equal line line' && Int.equal col col' && Bool.equal old old' && String.equal file file'
  let hash (old, (_, line, col)) = (((line * 512) + col) * 2) + Bool.to_int old
end)

(* The branches in this code: where one of several ways starts. *)
let branches code =
  let places e = List.map (fun (e : expr) -> e.pos) (Places.all_of e) in
  let one e =
    match e.e with
    | If (c, a, b) -> [ (a, places c); (b, places c) ]
    | Match (value, arms) -> List.map (fun (arm : arm) -> (arm.body, (arm.at :: places value) @ Option.fold ~none:[] ~some:places arm.guard)) arms
    | _ -> []
  in
  List.concat_map one (List.concat_map Places.all_of code)

let code_in program id =
  match Hashtbl.find_opt program.functions id with Some f -> code_of f | None -> Option.to_list (Hashtbl.find_opt program.constants id)

let looks_same side ty a b =
  let text v = try within side (fun () -> Eval.show side.program ty v) with Enough | Eval.Stop _ | Stack_overflow | Out_of_memory -> "" in
  let rec is_zero = function Eval.F 0.0 -> true | A all -> Array.exists is_zero all | P all | C (_, all) -> List.exists is_zero all | _ -> false in
  (compare a b = 0 && not (is_zero a)) || text a = text b

(* Can this be a value of this type? Tests may call a function with type parameters for others than I64. *)
let rec is_value program ty (value : Eval.value) =
  let all types values = List.compare_lengths types values = 0 && List.for_all2 (is_value program) types values in
  match (Eval.parts_of program ty, value) with
  | `Basic "String", S _ | `Basic "F64", F _ -> true
  | `Basic name, I _ -> name <> "String" && name <> "F64"
  | `Array item, A items -> Array.for_all (is_value program item) items
  | `Dict (k, v), P (A _ :: _) -> List.for_all (fun (key, value) -> is_value program k key && is_value program v value) (Eval.pairs value)
  | `Product fields, P values -> all (List.map snd fields) values
  | `Cases (_, cases), C (tag, values) -> tag < List.length cases && all (snd (List.nth cases tag)) values
  | _ -> false

(* The arguments that this function gets while the tests run. *)
let from_tests ?reaching side id =
  let params = of_params (Hashtbl.find side.program.functions id) in
  let found = ref [] and count = ref 0 in
  let call other arguments = if other = id && !count < 200 && (not (List.mem arguments !found)) && List.for_all2 (is_value side.program) params arguments then (incr count; found := arguments :: !found) in
  let known = Option.map Array.of_list reaching in
  let reaches i test = match known with Some known -> known.(i) | None -> Hashtbl.mem (Places.reached side.program (Places.code_of_test test)) id in
  let one i test =
    if !count < 200 && reaches i test then
      try ignore (within ~call side (fun () -> Eval.test_results { side.program with tests = [ test ] })) with Enough | Stack_overflow | Failure _ -> ()
  in
  List.iteri one side.program.tests;
  List.rev !found

(* At most so many inputs, and no more after a second of work or 20 that take too much. On the clock a busy PC would give other answers. *)
let rounds = ref 1500

(* `seeds`: inputs for which a function that this one calls gave something else, each value with its type. *)
let compare_one ?(seeds = []) { id; old; now; changed; is_new } =
  (* The same inputs each time, so that the same change gets the same answer. *)
  Random.init 1;
  let f = Hashtbl.find old.program.functions id in
  let types = types_of f and params = of_params f and result = of_result f in
  let mine side id = match Hashtbl.find_opt side.program.functions id with Some f -> f.at.file <> "library" | None -> not (is_default id) in
  let code side = List.concat_map (code_in side.program) (List.filter (mine side) (List.of_seq (Hashtbl.to_seq_keys (Places.reached_from side.program id)))) in
  let pool = literals (code old @ code now) in
  (* ---- what is reached ---- *)
  let watched = Marks.create 64 and seen = Marks.create 64 in
  (* Nearly all steps are in code that nobody watches, and most of those end here: one byte for all places whose line and column give the same number. *)
  let some_there = Bytes.make 4096 '\000' and near (pos : Syntax.pos) = ((pos.line * 131) + pos.col) land 4095 in
  let watch_one is_old pos = Bytes.set some_there (near pos) '\001'; Marks.replace watched (is_old, key pos) () in
  let watch is_old program = List.iter (fun id -> List.iter (fun e -> watch_one is_old e.pos) (List.concat_map Places.all_of (code_in program id))) changed in
  watch true old.program;
  watch false now.program;
  (* The last expression at each of these bytes, and in which run: the second time a loop comes there, it has nothing to say. *)
  let met = Array.make 4096 None and met_in = Array.make 4096 0 and run = ref 0 in
  let visit is_old mine =
    incr run;
    let this_run = !run in
    let mark pos =
      if Bytes.get some_there (near pos) <> '\000' then
        let k = (is_old, key pos) in
        if Marks.mem watched k && not (Marks.mem mine k) then Marks.replace mine k ()
    in
    let at_first e =
      mark e.pos;
      (* A constant is worked out only once, maybe by another input. *)
      match e.e with Constant name when List.mem name changed -> List.iter (fun (e : expr) -> mark e.pos) (code_in (if is_old then old else now).program name) | _ -> ()
    in
    fun (e : expr) ->
      let i = near e.pos in
      if not (met_in.(i) = this_run && match met.(i) with Some other -> other == e | None -> false) then (
        met.(i) <- Some e;
        met_in.(i) <- this_run;
        at_first e)
  in
  (* ---- one input ---- *)
  let endless = ref 0 and homeless = ref 0 in
  let ask input =
    let mine = Marks.create 32 in
    match List.map2 (convert old now) params input with
    | converted when not (List.mem None converted) -> (
        let converted = List.map Option.get converted in
        match (is_allowed old id types input, is_allowed now id types converted) with
        | Some true, Some true -> (
            let was = outcome ~visit:(visit true mine) old id types input in
            let left = !steps in
            let is = outcome ~visit:(visit false mine) now id types converted in
            if was = Unknown_outcome || is = Unknown_outcome then incr endless;
            let same =
              match (was, is) with
              | Gave a, Gave b -> (match convert old now result a with Some a -> Some (Eval.equal now.program result a b && looks_same now result a b) | None -> Some false)
              | Stopped _, Stopped _ -> Some true
              | Gave _, Unknown_outcome when left > !most_steps * 9 / 10 -> Some false
              | Unknown_outcome, _ | _, Unknown_outcome -> None
              | _ -> Some false
            in
            match same with Some same -> `Ran (same, { input; was; is }, mine) | None -> `Nothing)
        | Some true, Some false -> `Refused input
        | Some false, Some true -> `Accepted input
        | _ -> `Nothing)
    | _ -> incr homeless; `Nothing
    | exception (Enough | Stack_overflow | Out_of_memory | Eval.Stop _) -> `Nothing
  in
  let is_equal { was; is; _ } = match (was, is) with Gave a, Gave b -> (match convert old now result a with Some a -> Eval.equal now.program result a b | None -> false) | _ -> false in
  let nearly d = (match (d.was, d.is) with Gave a, Gave b -> is_near a b | _ -> false) || is_equal d in
  let fixed =
    let plain ty e = let value = within now (fun () -> Eval.eval { program = now.program; vars = []; locals = []; stops_as = None } e) in convert now old ty value in
    let one ty = Option.map (fun all -> Array.of_list (List.sort_uniq compare (List.filter_map (plain ty) all))) in
    List.map2 one params (written now.program id)
  in
  let choose i ty make = match List.nth fixed i with Some all when all <> [||] -> pick all | _ -> make ty in
  let fits input = List.for_all2 (fun fixed value -> match fixed with Some all when all <> [||] -> Array.mem value all | _ -> true) fixed input in
  let shrink wanted input_of first =
    let left = ref 400 and before = !endless in
    let rec go now =
      let candidates = List.concat (List.mapi (fun i (ty, value) -> List.map (fun other -> List.mapi (fun k x -> if k = i then other else x) (input_of now)) (simpler old ty value)) (List.combine params (input_of now))) in
      let good input = if !left <= 0 || !endless > before + 10 then None else (decr left; if fits input then wanted (ask input) else None) in
      match List.find_map good candidates with Some next -> go next | None -> now
    in
    go first
  in
  (* ---- all inputs ---- *)
  let tried = ref 0 and stopped = ref 0 and differ = ref 0 and rounding = ref 0 and looks = ref 0 in
  let refused = ref None and accepted = ref None in
  let count cell input = cell := Some (match !cell with Some (first, n) -> (first, n + 1) | None -> (input, 1)) in
  let corpus = ref [||] and ways = Hashtbl.create 8 in
  let known = Hashtbl.create 256 in
  let one input =
    if not (Hashtbl.mem known input) then (
      Hashtbl.replace known input ();
      match ask input with
      | `Nothing -> ()
      | `Refused input -> count refused input
      | `Accepted input -> count accepted input
      | `Ran (same, d, mine) ->
          incr tried;
          (match (d.was, d.is) with Stopped _, Stopped _ -> incr stopped | _ -> ());
          let more = Marks.fold (fun k () more -> if Marks.mem seen k then more else (Marks.replace seen k (); true)) mine false in
          if more then corpus := Array.append !corpus [| input |];
          if not same then (
            incr differ;
            if nearly d then incr rounding;
            if is_equal d then incr looks;
            let way = (nearly d, List.sort compare (List.of_seq (Marks.to_seq_keys mine))) in
            if (not (Hashtbl.mem ways way)) && Hashtbl.length ways < 12 then Hashtbl.replace ways way d))
  in
  let from_tests side id = List.filter (fun input -> side != old || fits input) (from_tests side id) in
  let there = from_tests old id in
  let back = List.filter_map (fun input -> let all = List.map2 (convert now old) params input in if List.mem None all then None else Some (List.map Option.get all)) (from_tests now id) in
  List.iter one there;
  let back = List.filter fits back in
  List.iter one back;
  corpus := Array.append !corpus (Array.of_list (List.take 50 (there @ back)));
  let start = Sys.time () in
  let i = ref 0 in
  while !i < !rounds && !endless < 20 && Sys.time () -. start < 1.0 do
    incr i;
    match
      if !corpus <> [||] && chance 50 then
        let input = pick !corpus in
        let k = below (List.length input) in
        List.mapi (fun j (ty, value) -> if j = k then choose j ty (fun ty -> mutate old pool ty value) else value) (List.combine params input)
      else
        let recent = Hashtbl.create 16 in
        if seeds <> [] && chance 50 then List.iter (fun (ty, value) -> Hashtbl.add recent ty [ value ]) (List.nth seeds (below (List.length seeds)));
        List.mapi (fun j ty -> choose j ty (draw old pool recent (1 + below 4))) params
    with
    | input -> one input
    | exception (Too_deep | Enough | Eval.Stop _ | Stack_overflow | Out_of_memory) -> ()
  done;
  (* ---- what to say ---- *)
  let examples =
    let all = List.of_seq (Hashtbl.to_seq ways) in
    let wanted near = function `Ran (false, d, _) when nearly d = near -> Some d | _ -> None in
    let shrunk = List.map (fun ((near, _), d) -> (near, shrink (wanted near) (fun (d : difference) -> d.input) d)) all in
    let real = List.filter (fun (near, _) -> not near) shrunk in
    let unique = List.fold_left (fun seen (_, d) -> if List.exists (fun (e : difference) -> e.input = d.input) seen then seen else d :: seen) [] (if real = [] then shrunk else real) in
    let size d = Marshal.total_size (Marshal.to_bytes d.input []) 0 in
    List.take 2 (List.sort (fun a b -> compare (size a) (size b)) unique)
  in
  let missed is_old side =
    let body id = match Hashtbl.find_opt side.program.functions id with Some f -> Option.to_list (the_body f) | None -> code_in side.program id in
    (* What somebody wrote: around a toJson the compiler puts a check whether it gives JSON. *)
    let rec written (e : expr) = match e.e with Let (_, value, _) when e.pos.file = "library" -> written value | _ -> e in
    let start e = let e = written e in (e, List.map (fun (e : expr) -> e.pos) (Places.all_of e)) in
    let all = List.concat_map (fun id -> List.map start (body id) @ branches (body id)) changed in
    (* The stop of that check stands where the function does. *)
    let own = List.filter_map (fun id -> Option.map (fun (f : func) -> f.at) (Hashtbl.find_opt side.program.functions id)) changed in
    let all = List.filter (fun ((e : expr), _) -> e.pos.file <> "library" && not (List.mem e.pos own)) all in
    let is_missed ((e : expr), because) = List.exists (is_new is_old) (e.pos :: because) && not (Marks.mem seen (is_old, key e.pos)) in
    List.sort_uniq compare (List.map (fun ((e : expr), _) -> (is_old, e.pos.file, e.pos.line)) (List.filter is_missed all))
  in
  {
    id; tried = !tried; stopped = !stopped; differ = !differ; rounding = !rounding; looks = !looks; examples;
    given = List.concat (List.map2 (fun ((p : pattern), ty) fixed -> match (p.p, fixed) with PName own, Some [| value |] -> [ (List.hd (String.split_on_char '.' own), value, closed ty) ] | _ -> []) f.params fixed);
    arrives = Marks.length watched = 0 || Marks.length seen > 0; endless = !endless; homeless = !homeless;
    refused = Option.map (fun (input, n) -> (shrink (function `Refused input -> Some input | _ -> None) Fun.id input, n)) !refused;
    accepted = Option.map (fun (input, n) -> (shrink (function `Accepted input -> Some input | _ -> None) Fun.id input, n)) !accepted;
    missed = missed false now @ missed true old;
  }

(* ---- all functions ---- *)

type answer =
  | Compared of found * found list * string list (* and its callers, if it differs; those next to it of which nothing is known *)
  | Lost of string * string (* a function, and why not *)

(* In a process of its own, so that whatever goes wrong there harms nothing. *)
let launch ?(megabytes = 1024) seconds work =
  let from, into = Unix.pipe ~cloexec:true () in
  flush_all ();
  match Child.fork () with
  | 0 ->
      ignore (Unix.setitimer ITIMER_PROF { it_interval = 0.0; it_value = float_of_int seconds });
      let heavy = 1024 * 1024 / 8 * megabytes in
      ignore (Gc.create_alarm (fun () -> if (Gc.quick_stat ()).heap_words > heavy then Unix._exit 3));
      let out = Unix.out_channel_of_descr into in
      (match work () with found -> Marshal.to_channel out found []; flush out | exception e -> prerr_endline (Printexc.to_string e); Unix._exit 2);
      Unix._exit 0
  | pid ->
      Unix.close into;
      (pid, from)

(* Its answer. None: it was ended. *)
let collect (pid, from) =
  let input = Unix.in_channel_of_descr from in
  let found = try Some (Marshal.from_channel input) with End_of_file | Failure _ -> None in
  close_in input;
  ignore (Unix.waitpid [] pid);
  found

let apart seconds work = collect (launch seconds work)

(* The functions to compare for what differs: itself, or else the nearest callers that can be. *)
let targets old now =
  let before = parts old.program and after = parts now.program in
  let types = turned old.program now.program in
  let uses_these program (_, code) = List.exists (fun (e : expr) -> List.exists (fun name -> List.mem name types) (types_in program e.ty)) (List.concat_map Places.all_of code) in
  let by_types = if types = [] then [] else Hashtbl.fold (fun id part all -> if Hashtbl.mem before id && Hashtbl.mem now.program.functions id && uses_these now.program part then id :: all else all) after [] in
  let differs id = match (Hashtbl.find_opt before id, Hashtbl.find_opt after id) with Some (a, _), Some (b, _) -> a <> b | _ -> false in
  let changed = List.sort compare (List.filter differs (List.of_seq (Hashtbl.to_seq_keys after))) in
  let only a b = Hashtbl.fold (fun id _ all -> if Hashtbl.mem b id || is_default id then all else id :: all) a [] in
  let by_types = List.filter (fun id -> not (List.mem id changed)) by_types in
  let callers = Hashtbl.create 256 and calls = Places.calls now.program in
  Hashtbl.iter (fun id (_, code) -> List.iter (fun other -> Hashtbl.add callers other id) (List.sort_uniq compare (calls code))) after;
  (* Score.make says what another rule means. But one of a type with nothing but limits, which nobody calls, says nothing that the program does. *)
  let is_silent id =
    let is_made (program : program) = match made_for program.types id with Some (_, d) -> not d.ruled | None -> false in
    is_made old.program && is_made now.program && Hashtbl.find_all callers id = []
  in
  let changed = List.filter (fun id -> not (is_silent id)) changed in
  (* Of packages only what the program uses, before or now. *)
  let unused =
    if not (List.exists (fun id -> package_of id <> "") changed) then []
    else
      let used { program; _ } parts = Places.reached ~json:true program (Hashtbl.fold (fun id (_, code) all -> if package_of id = "" then code @ all else all) parts (List.concat_map Places.code_of_test program.tests)) in
      let was = used old before and is = used now after in
      List.filter (fun id -> package_of id <> "" && not (Hashtbl.mem was id || Hashtbl.mem is id)) changed
  in
  let changed = List.filter (fun id -> not (List.mem id unused)) changed in
  let chosen = Hashtbl.create 16 and lost = ref [] in
  let one id =
    let seen = Hashtbl.create 16 in
    let rec near = function
      | [] -> []
      | ids ->
          let ids = List.filter (fun id -> not (Hashtbl.mem seen id)) (List.sort_uniq compare ids) in
          List.iter (fun id -> Hashtbl.replace seen id ()) ids;
          let good, others = List.partition (fun id -> obstacle old now id = None) ids in
          good @ near (List.concat_map (Hashtbl.find_all callers) others)
    in
    match near [ id ] with
    | [] when Hashtbl.mem now.program.constants id && Hashtbl.find_all callers id = [] -> () (* only tests use it *)
    | [] when is_rule id || is_smaller id -> ()
    | [] -> lost := (id, Option.value ~default:"" (obstacle old now id)) :: !lost
    | found -> List.iter (fun target -> Hashtbl.replace chosen target (id :: Option.value ~default:[] (Hashtbl.find_opt chosen target))) found
  in
  List.iter one changed;
  let quiet = List.filter (fun id -> not (Hashtbl.mem chosen id)) by_types in
  List.iter one quiet;
  (* What calls the rule of a type is a caller of what the rule calls. *)
  let rec above id = List.concat_map (fun one -> if one = id then [] else if is_rule one || is_smaller one then List.filter (( <> ) id) (above one) else [ one ]) (Hashtbl.find_all callers id) in
  let rec around seen id = (* the nearest callers of this one that can be compared *)
    let next = List.filter (fun id -> not (List.mem id seen)) (List.sort_uniq compare (above id)) in
    let good, others = List.partition (fun id -> obstacle old now id = None) next in
    List.sort_uniq compare (good @ List.concat_map (around (next @ seen)) others)
  in
  let lost = List.filter (fun (id, _) -> not (List.mem id quiet)) (List.rev !lost) in
  (* Those of the program itself come first. *)
  let order a b = compare (package_of a <> "", a) (package_of b <> "", b) in
  (List.sort order (List.map fst (List.of_seq (Hashtbl.to_seq chosen))), lost, unused, changed @ only after before @ only before after, quiet, above, fun id -> List.filter (( <> ) id) (around [ id ] id))

let most_callers = 6
let most_seconds = 20.0

let find ~is_new old now =
  let chosen, lost, unused, changed, quiet, direct, above = targets old now in
  let one seeds id =
    let reached = Places.reached_from now.program id and before = Places.reached_from old.program id in
    let changed = List.filter (fun id -> Hashtbl.mem reached id || Hashtbl.mem before id) changed in
    apart 8 (fun () -> compare_one ~seeds { id; old; now; changed; is_new })
  in
  let known = Hashtbl.create 16 and start = Unix.gettimeofday () in
  let one seeds id = if Unix.gettimeofday () -. start > most_seconds then None else one seeds id in
  let one seeds id =
    match Hashtbl.find_opt known id with
    | Some (Some (found : found)) when seeds = [] || found.differ > 0 -> Some found
    | Some None -> None
    | _ -> let found = one seeds id in Hashtbl.replace known id found; found
  in
  (* What made a function give something else is a good input for its callers, too. *)
  let seed id input = List.combine (of_params (Hashtbl.find old.program.functions id)) input in
  let seeds_of (c : found) = List.map (fun (d : difference) -> seed c.id d.input) c.examples in
  (* Upward as long as something differs. *)
  let rec callers seen = function
    | [] -> []
    | _ when List.length seen >= most_callers -> []
    | (id, _) :: rest when List.mem id seen -> callers seen rest
    | (id, seeds) :: rest -> (
        match one seeds id with
        | None -> callers (id :: seen) rest
        | Some found -> found :: callers (id :: seen) (rest @ if found.differ > 0 then List.map (fun id -> (id, seeds_of found @ seeds)) (above id) else []))
  in
  let whole id =
    match one [] id with
    | None -> Lost (id, "it takes too much time or memory")
    | Some found when found.differ > 0 || found.refused <> None ->
        let seeds = seeds_of found @ (match found.refused with Some (input, _) -> [ seed id input ] | None -> []) in
        let all = callers [ id ] (List.map (fun id -> (id, seeds)) (above id)) in
        let is_known id = List.exists (fun (c : found) -> c.id = id) all in
        Compared (found, all, List.filter (fun id -> not (is_known id || id = "main")) (List.sort_uniq compare (direct id)))
    | Some found -> Compared (found, [], [])
  in
  (* Code that is the same is only shown if it gives something else. *)
  let says = function Compared (c, _, _) -> c.differ > 0 || not (List.mem c.id quiet) | Lost (id, _) -> not (List.mem id quiet) in
  (List.filter says (List.map whole chosen) @ List.map (fun (id, why) -> Lost (id, why)) lost, unused)

(* ---- what is shown ---- *)

(* If the look of a type stops, or takes too long, or hides what matters here (`plain`), the parts are shown. *)
let shown ?(plain = false) ~from side ty value =
  let text sorted = within side (fun () -> Eval.show ~sorted ~made:true ~from side.program ty value) in
  if plain then text true else try text false with Enough | Eval.Stop _ | Stack_overflow | Out_of_memory -> text true

(* A large value without the fields that say nothing: zero and empty ones, or those that `other` has, too. *)
let rec brief ~from side ty ?other (value : Eval.value) =
  let program = side.program in
  let brief = brief ~from in
  let rec is_plain = function Eval.I 0L | F 0.0 | S "" | A [||] -> true | P all -> List.for_all is_plain all | _ -> false in
  let nth i = match (other : Eval.value option) with Some (P all) when i < List.length all -> List.nth_opt all i | _ -> None in
  match (Eval.parts_of program ty, value) with
  | _ when hides_text program (Some from) ty -> hidden_text ty
  | `Product ((first, _) :: _ as fields), P values when first <> "" ->
      let own = match look ty with Con (own, _) -> own | _ -> "" in
      (* .. stands for the default, if there is one. *)
      let says i name value = match nth i with Some other -> value <> other | None -> not (is_plain value) || Hashtbl.mem program.constants (default_name own name) in
      let one i (name, ty) = let value = List.nth values i in if says i name value then Some (name ^ ": " ^ brief side ty ?other:(nth i) value) else None in
      let shown = List.filter_map Fun.id (List.mapi one fields) in
      "⟨" ^ String.concat ", " (shown @ if List.length shown < List.length fields then [ ".." ] else []) ^ "⟩"
  | `Product fields, P values -> "(" ^ String.concat ", " (List.mapi (fun i (_, ty) -> brief side ty ?other:(nth i) (List.nth values i)) fields) ^ ")"
  | `Array item, A items -> "[" ^ String.concat ", " (List.map (fun value -> brief side item value) (Array.to_list items)) ^ "]"
  | `Cases (key, cases), C (tag, [ one ]) when is_kinds key -> brief side (List.hd (snd (List.nth cases tag))) one
  | `Cases (key, cases), C (tag, (_ :: _ as values)) ->
      let name, types = List.nth cases tag in
      let name = made_text program.types key name in
      let others = match other with Some (C (same, others)) when same = tag -> List.map Option.some others | _ -> List.map (fun _ -> None) values in
      name ^ "(" ^ String.concat ", " (List.map2 (fun ty (value, other) -> brief side ty ?other value) types (List.combine values others)) ^ ")"
  | _ -> shown ~from side ty value

let most_differing = 5
let most_names = 20

let shorten most text = let all = characters text in if List.length all > most then String.concat "" (List.take (most - 3) all) ^ "..." else text

(* An opaque type shows in the file of this function what an f-string there would show. *)
let from_of side id = file_of side.program (Hashtbl.find side.program.functions id).at

let value_text ?(plain = false) ~from (side : side) ty ?other value =
  let whole = shown ~plain ~from side ty value in
  if List.length (characters whole) > 80 && own_text side.program ty = None then brief ~from side ty ?other value else whole

(* prices.price(6) *)
let call_text ?plain side id input =
  let f = Hashtbl.find side.program.functions id in
  (* The look of a type itself is asked for the parts, not for what it makes of them. *)
  let plain = plain = Some true || String.ends_with ~suffix:Syntax.own_look id in
  let values = List.map2 (fun ty input -> shorten 160 (value_text ~plain ~from:(from_of side id) side ty input)) (of_params f) input in
  let own = match String.rindex_opt id '.' with Some i -> String.sub id (i + 1) (String.length id - i - 1) | None -> id in
  match values with
  | [ value ] when own = Syntax.own_look -> Printf.sprintf "f\"{%s}\"" value
  | [ value ] when Syntax.is_unnamed own -> "-" ^ value
  | [ a; b ] when Syntax.is_unnamed own -> Printf.sprintf "%s %s %s" a (Scope.sign_text own) b
  | _ when made_for side.program.types id <> None ->
      let fields = match made_for side.program.types id with Some (_, { shape = Record fields; _ }) -> List.map fst fields | _ -> [] in
      let record = "⟨" ^ String.concat ", " (List.map2 (fun name value -> name ^ ": " ^ value) fields values) ^ "⟩" in
      if is_rule id then record else Printf.sprintf "%s(%s)" (Scope.title id) record
  | _ -> Printf.sprintf "%s(%s)" (Scope.title id) (String.concat ", " values)

let some_of most names = String.concat ", " (List.take most names) ^ if List.length names > most then ", ..." else ""

(* `step`: the lines for the first step that differs with this input, if anybody wants them: first_step.ml. *)
let show ?(step = fun _ _ _ _ -> []) old now answers =
  let from_of = from_of old and value = value_text and call ?plain = call_text ?plain old in
  let ended ?plain ~from side ty ?other = function
    | Gave v -> value ?plain ~from side ty ?other:(match other with Some (Gave v) -> Some v | _ -> None) v
    | Stopped why -> "stops: " ^ why
    | Unknown_outcome -> "takes too long"
  in
  let example id (d : difference) =
    let result = of_result (Hashtbl.find old.program.functions id) in
    let both plain = (ended ~plain ~from:(from_of id) old result ~other:d.is d.was, ended ~plain ~from:(from_of id) now result ~other:d.was d.is) in
    let plain = let was, is = both false in was = is in
    let was, is = both plain in
    let was = characters was and is = characters is in
    (* Both from a little before the first character that differs, if that stands far behind. *)
    let rec same n a b = match (a, b) with x :: a, y :: b when x = y -> same (n + 1) a b | _ -> n in
    let from = same 0 was is - 40 in
    let shown all = if from > 80 then "..." ^ shorten 120 (String.concat "" (List.drop from all)) else shorten 160 (String.concat "" all) in
    Printf.sprintf "  %s was %s, is %s\n" (call ~plain id d.input) (shown was) (shown is)
  in
  let names all = String.concat ", " (List.map (fun (c : found) -> Scope.title c.id) all) in
  let places all =
    let place (is_old, file, line) = Printf.sprintf "%s%s:%d" (if is_old then "old " else "") (Filename.basename file) line in
    String.concat ", " (List.map place (List.take 4 all)) ^ if List.length all > 4 then ", ..." else ""
  in
  let missed (c : found) =
    match c.missed with [] -> "" | all -> "; no input reaches " ^ places all
  in
  let is_different = function Compared (c, _, _) -> c.differ > 0 | Lost _ -> false in
  let one = function
    | Lost (id, why) -> Printf.sprintf "%s: not compared, %s\n" (Scope.title id) why
    | Compared (c, callers, others) ->
        let other, rest = List.partition (fun (c : found) -> c.differ > 0) callers in
        (* A caller that never came to what differs, or always stops, says nothing. *)
        let equal, silent = List.partition (fun (c : found) -> c.arrives && c.stopped < c.tried) rest in
        let unknown = List.map (fun (c : found) -> Scope.title c.id) silent @ List.map (fun id -> Scope.title id) others in
        let of_callers =
          (if other = [] then "" else Printf.sprintf "  so do its callers: %s\n" (names other))
          ^ (if equal = [] then "" else Printf.sprintf "  no difference found in callers: %s\n" (names equal))
          ^ if unknown = [] then "" else Printf.sprintf "  callers that were not compared: %s\n" (some_of 6 unknown)
        in
        let why_none =
          if c.endless > 0 then "it takes too much for all inputs that were tried"
          else if c.homeless > 0 then "the types of today cannot hold the inputs of before"
          else "no input was found that both take"
        in
        let demands words = function None -> "" | Some (input, n) -> Printf.sprintf "%s %s %s%s\n" (Scope.title c.id) words (call c.id input) (if n > 1 then Printf.sprintf " and %d more" (n - 1) else "") in
        (if c.differ = 0 && c.tried = 0 then Printf.sprintf "%s: not compared, %s\n" (Scope.title c.id) why_none
         else if c.differ = 0 && not c.arrives then Printf.sprintf "%s: not compared, none of %d inputs gets to what differs%s\n" (Scope.title c.id) c.tried (match c.missed with [] -> "" | all -> ": " ^ places all)
         else if c.differ = 0 then
           Printf.sprintf "%s: the same for %d inputs%s%s%s%s\n" (Scope.title c.id) c.tried
             (match c.given with [] -> "" | all -> ", as all callers write with " ^ String.concat ", " (List.map (fun (name, given, ty) -> Printf.sprintf "%s = %s" name (shorten 40 (value ~from:(from_of c.id) old ty given))) all))
             (if c.stopped * 2 > c.tried then Printf.sprintf ", but %d of them stop" c.stopped else "")
             (if c.homeless > 0 then Printf.sprintf "; the types of today cannot hold %d more" c.homeless else "") (missed c)
         else
           Printf.sprintf "%s gives something else for %d of %d inputs%s%s:\n" (Scope.title c.id) c.differ c.tried (if c.looks = c.differ then ", which are equal but look different" else if c.rounding = c.differ then ", only in the last digits" else "") (missed c)
           ^ String.concat "" (List.mapi (fun i d -> example c.id d ^ if i > 0 then "" else String.concat "" (List.map (Printf.sprintf "    %s\n") (step old now c.id d))) c.examples)
           ^ of_callers)
        ^ demands "requires more now, which excludes" c.refused
        ^ (if c.differ = 0 && other <> [] then Printf.sprintf "  so its callers give something else: %s\n" (names other) else "")
        ^ demands "requires less now, and takes" c.accepted
  in
  let different, others = List.partition is_different answers in
  let more = List.drop most_differing different in
  String.concat "" (List.map one (List.take most_differing different))
  ^ (if more = [] then "" else Printf.sprintf "%d more give something else: %s\n" (List.length more) (some_of most_names (List.filter_map (function Compared (c, _, _) -> Some (Scope.title c.id) | Lost _ -> None) more)))
  ^ String.concat "" (List.map one others)

let nothing = "no function differs that was there before\n"

(* Two programs with the texts of all their files. *)
let answer_with ~step ~old:(before, old_files) ~now:(after, new_files) =
  let known text =
    let all = Hashtbl.create 256 in
    List.iter (fun line -> Hashtbl.replace all (String.trim line) ()) (String.split_on_char '\n' text);
    all
  in
  let tables files = List.map (fun (path, text) -> (path, (known text, Array.of_list (String.split_on_char '\n' text)))) files in
  let was = tables old_files and is = tables new_files in
  let is_new is_old (pos : Syntax.pos) =
    let mine, others = if is_old then (was, is) else (is, was) in
    match (List.assoc_opt pos.file mine, List.assoc_opt pos.file others) with
    | Some (_, text), Some (known, _) -> pos.line <= Array.length text && not (Hashtbl.mem known (String.trim text.(pos.line - 1)))
    | _ -> true
  in
  let old = side before and now = side after in
  match find ~is_new old now with
  | [], [] -> nothing
  | answers, unused -> show ~step old now answers ^ if unused = [] then "" else Printf.sprintf "not compared, since this program does not use them: %s\n" (some_of 6 (List.map (fun id -> Scope.title id) unused))

let answer = answer_with ~step:(fun _ _ _ _ -> [])

(* `texts`: all files of the program as they are now. "@" is HEAD, but without a commit it is a mistake. *)
let after_change ?(since = "@") ?(step = fun ~old_texts:_ ~texts:_ _ _ _ _ -> []) ~keep (program : program) ~texts =
  let changed = Places.old_texts ~since (Filename.dirname program.file) and before = Before.at ~since program.file in
  (* `files`: those of the old program. *)
  let unknown files = match Before.unknown before program.file files with [] -> "" | all -> Printf.sprintf "not in this commit, so taken as they are now: %s\n" (String.concat ", " all) in
  if changed = [] && not (Before.is_other before program.file texts) then nothing ^ unknown texts
  else (
      let read path = match List.assoc_opt (Filename.basename path) changed with Some text -> Ok text | None -> Build.try_read path in
      let load text disk = Files.program ~keep ~disk ~package:(Before.package before program.file) ~files:(fun () -> Places.files_at ~since (Filename.dirname program.file)) ~read program.file text in
      match Result.map (fun text -> Before.load before ~is_bad:(fun (found, _) -> Result.is_error found) (load text)) (read program.file) with
      | Error why -> why ^ "\n"
      | Ok (Error mistakes, _) ->
          let first = match mistakes with ((pos : Syntax.pos), message) :: _ -> Printf.sprintf ": %s:%d: %s" (Filename.basename pos.file) pos.line message | [] -> "" in
          "nothing is compared, since the old program does not compile" ^ first ^ "\n"
      | Ok (Ok old, old_files) -> answer_with ~step:(step ~old_texts:old_files ~texts) ~old:(old, old_files) ~now:(program, texts) ^ unknown old_files)
