(* A new state is dropped, and the old one is used on: (token, _) ← next(state), and then parse(state). Most of the time the new one was meant, and nothing
   else says so: both have the same type. `tessera check` gives a hint (notes/hints.md).

   A part of the result of a call is _, a value of the same type went into this call, and that value stands further on. If another part of this
   type has a name, that one may be the new state, and nothing is said. *)

open Types
open Typed

type t = {
  at : Syntax.pos; (* of the binding, the arm or the test with the _ *)
  used : Syntax.pos; (* the first place of the old one behind it *)
  old : string; (* state, or world.store *)
  ty : string;
  callee : string; (* the function that got it, or "" for one without a name *)
  name_it : string; (* what to write to use the new one *)
  mean_it : string; (* what to write to go on with the old one, or "" where that takes more than a few words *)
}

let same a b = show ~exact:true a = show ~exact:true b

(* state.store: the local, and the parts on the way. *)
let rec path e =
  match e.e with
  | Local own -> Some (own, [])
  | Part (whole, i) -> Option.map (fun (own, parts) -> (own, parts @ [ i ])) (path whole)
  | _ -> None

let rec begins a b = match (a, b) with [], _ -> true | x :: a, y :: b -> x = y && begins a b | _ :: _, [] -> false

(* The first place of this value, of a part of it, or of what it is a part of, if it stands in front of `best`. *)
let rec first_place (own, parts) best e =
  match path e with
  | Some (other, found) ->
      let is_first = match best with None -> true | Some best -> compare e.pos best < 0 in
      if other = own && is_first && (begins parts found || begins found parts) then Some e.pos else best
  | None -> List.fold_left (first_place (own, parts)) best (children e)

(* A value of this type can hold values of these. Not what is in an Option: parent(node) is Some(_) only asks whether there is one. *)
let rec inside ty = match look ty with Tuple parts -> List.concat_map inside parts | Con ("Result", good :: _) -> inside good | ty -> [ ty ]

(* The types of all that _ stands for in a pattern. What an Err gives back is no new state, and neither is a
   part of a tree: look(ty) is List(_), where all are of the type Type. *)
let rec dropped pattern =
  match pattern.p with
  | PAny -> inside pattern.pty
  | PCase (1, _) when (match look pattern.pty with Con ("Result", _) -> true | _ -> false) -> []
  | PCase (_, [ { p = PAny; pty } ]) when (match (look pattern.pty, look pty) with Con ("Option", _), Tuple _ -> false | Con ("Option", _), _ -> true | _ -> false) -> []
  | PCase (_, parts) | PProduct parts -> List.filter (fun ty -> not (same ty pattern.pty)) (List.concat_map dropped parts)
  | POr parts -> List.concat_map dropped parts
  | PArray _ | PName _ | PInt _ | PText _ | PRange _ -> []

let plain_name own = match String.rindex_opt own '.' with Some i when i > 0 -> String.sub own 0 i | _ -> own

(* The values that go into the calls which can give this value, and into the calls in their arguments, each with the function that gets it. *)
let rec given e =
  match e.e with
  | Call (f, arguments) ->
      let callee = match f.e with Global (id, _) -> Scope.title id | Local own -> plain_name own | _ -> "" in
      List.concat_map (argument callee) arguments
  | Try inner | Let (_, _, inner) | Part (inner, _) | Keeps { value = inner; _ } -> given inner
  | If (_, yes, no) -> given yes @ given no
  | Match (_, arms) -> List.concat_map (fun (arm : arm) -> given arm.body) arms
  | Product all | Case (_, all) -> List.concat_map given all
  | _ -> []

and argument callee e =
  match (path e, e.e) with
  | Some way, _ -> [ (way, e, callee) ]
  | None, (Product all | Case (_, all)) -> List.concat_map (argument callee) all
  (* ⟨..state, tried: true⟩ is a Let with the state as its value. *)
  | None, Let ({ p = PName _; _ }, base, _) when same base.ty e.ty -> argument callee base
  (* add(users, nameOf(user)) gets no User. next(skipped(state)) does. *)
  | None, _ -> List.filter (fun (_, (one : expr), _) -> List.exists (same one.ty) (inside e.ty)) (given e)

(* As it stands in the program. *)
let rec words table e =
  match e.e with
  | Local own -> plain_name own
  | Part (whole, i) ->
      let field =
        match look whole.ty with
        | Con (name, _) -> ( match Hashtbl.find_opt table name with Some { shape = Record fields; _ } -> fst (List.nth fields i) | _ -> string_of_int i)
        | _ -> string_of_int i
      in
      words table whole ^ "." ^ field
  | _ -> ""

(* ---- what to write instead: test/parts/advice.ml takes each advice of test/advised.txt and checks the program ---- *)

(* All names in this function. A new name must be none of them: most of the time the checker refuses a second one. *)
let names_in (f : func) =
  let all = Hashtbl.create 64 in
  let add own = Hashtbl.replace all (plain_name own) () in
  let binds pattern = List.iter (fun (own, _) -> add own) (bound pattern) in
  let rec go e =
    (match e.e with
    | Local own | Itself (own, _) -> add own
    | Global (id, _) | Constant id -> Hashtbl.replace all (snd (split_file id)) ()
    | Let (pattern, _, _) | Is (_, pattern) -> binds pattern
    | Lambda (params, _) -> List.iter (fun (pattern, _) -> binds pattern) params
    | Match (_, arms) -> List.iter (fun (arm : arm) -> binds arm.pattern) arms
    | _ -> ());
    List.iter go (children e)
  in
  List.iter (fun (pattern, _) -> binds pattern) f.params;
  Option.iter go (the_body f);
  all

let free_name taken name =
  let rec go i = let one = Printf.sprintf "%s%d" name i in if Hashtbl.mem taken one then go (i + 1) else one in
  if Hashtbl.mem taken name then go 2 else name

(* The _ that hold a value, so that a name can stand in place of each. *)
let rec blanks pattern = match pattern.p with PAny -> [ pattern.pty ] | PCase (_, all) | PProduct all | POr all -> List.concat_map blanks all | PArray (a, rest, b) -> List.concat_map blanks (a @ Option.to_list rest @ b) | _ -> []
let rec has_choices pattern = match pattern.p with POr _ -> true | PCase (_, all) | PProduct all -> List.exists has_choices all | _ -> false

let to_name_it taken pattern ty =
  let fresh = free_name taken "new" in
  let holds inner = List.exists (same ty) (inside inner) in
  (* In a tuple: (_, new). None: it is in a Result. *)
  let rec name inner =
    match look inner with
    | inner when same inner ty -> Some fresh
    | Tuple parts ->
        let place = List.find_index holds parts in
        let part i one = if Some i = place then name one else Some "_" in
        let all = List.mapi part parts in
        if List.mem None all then None else Some ("(" ^ String.concat ", " (List.filter_map Fun.id all) ^ ")")
    | _ -> None
  in
  let all = blanks pattern in
  match List.find_opt holds all with
  | Some blank when not (has_choices pattern) -> (
      let which = if List.length all = 1 then "_" else Printf.sprintf "the _ for %s" (show blank) in
      match name blank with
      | Some words -> Printf.sprintf "write %s in place of %s, and use %s" words which fresh
      | None -> Printf.sprintf "write %s in place of %s, and take the new %s out of it with match" fresh which (show ty))
  | _ -> Printf.sprintf "give the case with the new %s a line of its own, with a name in place of _" (show ty)

(* Each name in this pattern, and how it is read from the whole: found.0 or found.token. None: the pattern asks for more than names. *)
let rec reads ~table whole pattern =
  let all parts wholes = List.fold_right2 (fun part whole found -> match (reads ~table whole part, found) with Some a, Some b -> Some (a @ b) | _ -> None) parts wholes (Some []) in
  (* found.0.1 would be a number behind a point. *)
  let ends_with_number = match String.rindex_opt whole '.' with Some i when i + 1 < String.length whole -> whole.[i + 1] >= '0' && whole.[i + 1] <= '9' | _ -> false in
  match (pattern.p, look pattern.pty) with
  | PAny, _ -> Some []
  | PName own, _ -> Some [ (plain_name own, whole) ]
  | PProduct parts, Tuple _ -> all parts (List.mapi (fun i _ -> Printf.sprintf (if ends_with_number then "(%s).%d" else "%s.%d") whole i) parts)
  | PProduct parts, Con (name, _) -> (
      match Hashtbl.find_opt table name with Some { shape = Record fields; _ } -> all parts (List.map (fun (field, _) -> whole ^ "." ^ field) fields) | _ -> None)
  | _ -> None

let to_mean_it ~table taken pattern value =
  let found = free_name taken "found" in
  let instead all = String.concat " and " (List.map (fun (name, way) -> Printf.sprintf "%s in place of %s" way name) all) in
  (* next(…) or next(…)?, if the call itself is what is taken apart. *)
  let rec call e =
    match e.e with
    | Call ({ e = Global (id, _); _ }, _) -> let name = plain id in if String.length name > 0 && Lexer.is_name name.[0] then Some (name ^ "(…)") else None
    | Call ({ e = Local own; _ }, _) -> Some (plain_name own ^ "(…)")
    | Try inner -> Option.map (fun words -> words ^ "?") (call inner)
    | _ -> None
  in
  match (pattern.p, look pattern.pty) with
  | PProduct _, _ -> (
      let called = call value in
      match (reads ~table (Option.value ~default:found called) pattern, called) with
      | Some [ (name, way) ], Some _ -> Printf.sprintf "%s ← %s" name way
      | Some (_ :: _), _ ->
          let all = Option.get (reads ~table found pattern) in
          Printf.sprintf "%s ← …, and %s" found (instead all)
      | _ -> "")
  | PCase (tag, [ inner ]), Con ((("Option" | "Result") as kind), _) -> (
      match reads ~table found inner with
      | Some (_ :: _ as all) -> Printf.sprintf "%s(%s), and %s" (if kind = "Result" then "Ok" else if tag = 1 then "Some" else "None") found (instead all)
      | _ -> "")
  | _ -> ""

(* `is_own`: is this the name of a type that the program declares? With I64, String or an array it would be noise: (first, _) ← split(text). *)
let find ~is_own ~table (functions : func list) =
  let found = ref [] in
  let counts ty = match look ty with Con (name, _) -> is_own name | _ -> false in
  (* `rest`: where the names of the pattern are known. *)
  let look_at taken at pattern value rest =
    let names = bound pattern in
    let types = List.filter (fun ty -> counts ty && not (List.exists (fun (_, other) -> same ty other) names)) (dropped pattern) in
    let one (way, (e : expr), callee) =
      if List.exists (same e.ty) types then
        Option.map
          (fun used ->
            let taken = Lazy.force taken in
            { at; used; old = words table e; ty = show e.ty; callee; name_it = to_name_it taken pattern e.ty; mean_it = to_mean_it ~table taken pattern value })
          (List.fold_left (first_place way) None rest)
      else None
    in
    (* match (look(a), look(b)) with (Leaf, _) → … : these are two results, and no function gives a state back beside another value. *)
    let value = unkept value in
    let is_several = match value.e with Product _ -> true | _ -> false in
    if types <> [] && not is_several then Option.iter (fun one -> found := one :: !found) (List.find_map one (given value))
  in
  (* What is true if this test is. *)
  let rec holds (test : expr) = match test.e with Is (value, pattern) -> [ (test.pos, value, pattern) ] | If (a, b, { e = Bool false; _ }) -> holds a @ holds b | _ -> [] in
  let rec go taken (e : expr) =
    let look_at = look_at taken in
    (match e.e with
    | Let (pattern, value, rest) -> look_at e.pos pattern value [ rest ]
    (* _ → … is every other case, and no value that is dropped. *)
    | Match (value, arms) -> List.iter (fun (arm : arm) -> if arm.pattern.p <> PAny then look_at arm.at arm.pattern value (Option.to_list arm.guard @ [ arm.body ])) arms
    | If (test, yes, _) -> List.iter (fun (at, value, pattern) -> look_at at pattern value [ yes ]) (holds test)
    | _ -> ());
    List.iter (go taken) (children e)
  in
  List.iter (fun (f : func) -> Option.iter (go (lazy (names_in f))) (the_body f)) functions;
  List.sort_uniq compare !found
