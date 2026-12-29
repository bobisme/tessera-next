(* From a type as it is written to the type that it means: names, second names, several kinds of errors. Also whether something with
   pub shows a type without. The definitions of types stand in declarations.ml. *)

open Types
open Syntax
open Scope

let basic = [ ("I64", 0); ("F64", 0); ("Bool", 0); ("Rune", 0); ("String", 0); ("Unit", 0); ("Array", 1) ]

(* The types for several kinds of errors that a file mentions, also those that stood in the table already. Check takes them. *)
let made_kinds : (string * declared) list ref = ref []

let rec resolve world ~library (typ : typ) =
  let resolve_at = resolve and resolve = resolve world ~library in
  match typ.t with
  | TTuple [] -> unit
  | TTuple parts -> Tuple (List.map resolve parts)
  | TKinds _ -> error typ.tpos "several kinds stand only in the errors of a Result, as in Result I64 (A | B)"
  | TFun (params, result) ->
      let params = List.map resolve params in
      Fun (params, resolve result)
  | TName (name, []) when not (is_upper_name name) -> Var name
  | TName (name, parts) -> (
      let place, name =
        match of_file world name with
        | Some (other, name) ->
            need_pub other typ.tpos "type" name;
            (other, name)
        | None ->
            need_use world ~library typ.tpos name;
            (world, Option.value (imported world ~library "type" name) ~default:name)
      in
      let own = if library then world.library else place.program in
      let errors = name = "Result" && not (Hashtbl.mem own.types name && not library) && not (Hashtbl.mem own.aliases name) in
      let part i (p : typ) = match p.t with TKinds all when errors && i = 1 -> kinds world (List.map (fun p -> (p.tpos, resolve p)) all) | _ -> resolve p in
      let parts = List.mapi part parts in
      let check params =
        if List.length params <> List.length parts then
          error typ.tpos "%s takes %d types, not %d" name (List.length params) (List.length parts)
      in
      match Hashtbl.find_opt own.aliases name with
      | Some (params, target, place) ->
          check params;
          substitute (List.combine params parts) (resolve_at place ~library target)
      | None -> (
          let key =
            match Hashtbl.find_opt own.types name with
            | Some key -> Some key
            | None when is_hidden world ~library "type" name -> None
            | None -> if List.mem_assoc name basic || Hashtbl.mem world.library.types name then Some name else None
          in
          match key with
          | Some key ->
              check (Hashtbl.find world.table key).params;
              Con (key, parts)
          | None -> error typ.tpos "there is no type %s%s" name (instead (elsewhere world "type" name))))

(* The type for several kinds of errors. The order in which they are written does not matter. *)
and kinds world all =
  let head (pos, ty) =
    match look ty with
    | Con (name, _) -> name
    | Var _ -> error pos "a type parameter among several kinds of errors is not built yet"
    | _ -> error pos "each kind of error is a type with a name"
  in
  let rec twice = function
    | one :: rest -> (
        match List.find_opt (fun other -> head other = head one) rest with
        | Some (pos, ty) -> error pos "%s stands twice" (show ty)
        | None -> twice rest)
    | [] -> ()
  in
  twice all;
  let exact (_, ty) = show ~exact:true ty in
  (match List.find_opt (fun (_, ty) -> variables ty <> []) all with
  | Some (pos, _) -> error pos "a type parameter among several kinds of errors is not built yet"
  | None -> ());
  let cases = List.sort compare (List.map (fun one -> (exact one, [ snd one ])) all) in
  let name = "(" ^ String.concat " | " (List.map fst cases) ^ ")" in
  let made = declared [] (Types.Cases cases) in
  made_kinds := (name, made) :: !made_kinds;
  Hashtbl.replace world.table name made;
  Con (name, [])

and variables ty =
  match look ty with
  | Var name -> [ name ]
  | Con (_, parts) | Tuple parts -> List.concat_map variables parts
  | Fun (params, result) -> List.concat_map variables params @ variables result
  | Unknown _ -> []

(* A type without pub in this one. *)
let rec closed_in world ty =
  match look ty with
  | Con (name, _) when Hashtbl.mem world.closed name -> Some (plain name)
  | Con (name, parts) -> (
      match if is_kinds name then shape world.table name [] else Basic with
      | Cases cases -> List.find_map (closed_in world) (List.concat_map snd cases)
      | _ -> List.find_map (closed_in world) parts)
  | Tuple parts -> List.find_map (closed_in world) parts
  | Fun (params, result) -> List.find_map (closed_in world) (params @ [ result ])
  | Var _ | Unknown _ -> None

(* Others get hold of what is pub, so they have to be able to know its type. *)
let must_be_open pos name = function
  | Some hidden -> error pos "%s is pub, but the type %s in it is not; write pub in front of that, too" name hidden
  | None -> ()

let need_open world pos name ty = must_be_open pos name (closed_in world ty)

(* The same for what a second name stands for. It is not resolved, since it could stand for itself. *)
let rec closed_behind world seen (typ : typ) =
  let all = List.find_map (closed_behind world seen) in
  match typ.t with
  | TTuple parts | TKinds parts -> all parts
  | TFun (params, result) -> all (params @ [ result ])
  | TName (name, parts) -> (
      let place, own = Option.value (of_file world name) ~default:(world, name) in
      match (Hashtbl.find_opt place.program.aliases own, Hashtbl.find_opt place.program.types own) with
      | Some (_, target, home), _ when not (List.mem (home.file, own) seen) -> (
          match closed_behind home ((home.file, own) :: seen) target with Some hidden -> Some hidden | None -> all parts)
      | None, Some key when Hashtbl.mem world.closed key -> Some (plain key)
      | _ -> all parts)

(* A type parameter in it that is none of these. *)
let rec free known (typ : typ) =
  match typ.t with
  | TName (name, []) when not (is_upper_name name) -> if List.mem name known then None else Some (name, typ.tpos)
  | TName (_, parts) | TTuple parts | TKinds parts -> List.find_map (free known) parts
  | TFun (params, result) -> List.find_map (free known) (params @ [ result ])

(* The names on the way from this second name back to itself: `resolve` would never end. A file cannot use itself through others, so
   all of them stand in one file, but the names between them can have a module in front. *)
let circle (world : world) name target =
  let seen = Hashtbl.create 8 in
  let rec go (world : world) way (typ : typ) =
    let all = List.find_map (go world way) in
    match typ.t with
    | TTuple parts | TKinds parts -> all parts
    | TFun (params, result) -> all (params @ [ result ])
    | TName (other, parts) -> (
        let place, own = Option.value (of_file world other) ~default:(world, other) in
        match Hashtbl.find_opt place.program.aliases own with
        | Some (_, _, home) when home.file = world_file && own = name -> Some (List.rev way)
        | Some (_, target, home) when not (Hashtbl.mem seen (home.file, own)) -> (
            Hashtbl.replace seen (home.file, own) ();
            match go home (own :: way) target with Some way -> Some way | None -> all parts)
        | _ -> all parts)
  and world_file = world.file in
  go world [ name ] target

(* A second name for a type, before anything is resolved. *)
let check_alias world name params target pos =
  Option.iter (fun (var, pos) -> error pos "the type %s is not known here" var) (free params target);
  match circle world name target with
  | None -> ()
  | Some way ->
      let way = match way with [ _ ] -> name ^ " stands for itself" | first :: rest -> first ^ " stands for " ^ String.concat ", which stands for " (rest @ [ name ]) | [] -> assert false in
      error pos "%s, so this has no end; only a type with cases or fields can have itself inside, as in type Numbers ← End | More(I64, Numbers)" way

(* The type of the program that this name means, for State.parse. None: there is none, or it is one of the library. *)
let type_named world pos name =
  let place, own =
    match of_file world name with
    | Some (other, own) ->
        need_pub other pos "type" own;
        (other, own)
    | None -> (world, name)
  in
  match (Hashtbl.find_opt place.program.aliases own, Hashtbl.find_opt place.program.types own) with
  | Some (params, target, home), _ -> Some (substitute (instantiate params) (resolve home ~library:false target))
  | None, Some key -> Some (Con (key, List.map (fun _ -> fresh ()) (Hashtbl.find world.table key).params))
  | None, None -> None

(* In a body. There a type can only have the type parameters of the signature. *)
let resolve_in env typ =
  Option.iter
    (fun (name, pos) -> error pos "there is no type %s here; only a signature names a type parameter, as in first(xs: Array %s) → %s" name name name)
    (free env.tparams typ);
  resolve env.world ~library:env.in_library typ
