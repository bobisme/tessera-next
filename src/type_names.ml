(* From a type as it is written to the type that it means: names, second names, several kinds of errors. Also whether something with
   pub shows a type without. The definitions of types stand in declarations.ml. *)

open Types
open Syntax
open Scope

let basic = [ ("I64", 0); ("F64", 0); ("Bool", 0); ("Rune", 0); ("String", 0); ("Unit", 0); ("Array", 1) ]

(* The types for several kinds of errors that a file mentions, also those that stood in the table already. Check takes them. *)
let made_kinds : (string * declared) list ref = ref []

(* `where`: "" if nobody can say one here at all. *)
let nowhere ?(where = "") limits =
  let { swords; title; sat; _ } = List.find (fun one -> one.size <> Any) (all_sized limits) in
  error sat "%s[%s] is not built yet %s. It can stand at a parameter, a result, a binding, a constant and behind for%s, and at a field or a part of a case itself"
    (if title = "" then "" else title ^ " has limits: ") swords
    (if where = "" then "at this place" else where)
    (if where = "" then ", there also inside of Array, Option, Result, Dict, Set and a tuple" else "")

let rec resolve world ~library (typ : typ) =
  match direct world ~library typ with
  (* Table [_] says no more than Table. *)
  | ty, limits when says_nothing limits -> ty
  | _, limits -> nowhere limits

(* The type, and its lengths and limits: whoever calls this has to look after them. *)
and direct world ~library (typ : typ) : ty * limits =
  let resolve = resolve world ~library in
  let alone (ty : ty) : ty * limits = (ty, unlimited) in
  (* Of the types inside of this one. *)
  let inside all = { own = None; inside = List.filter (fun (_, limits) -> not (says_nothing limits)) (List.mapi (fun i (_, limits) -> (i, limits)) all) } in
  match typ.t with
  | TSized ({ t = TName (name, parts); _ }, size, swords) when (match second_name world ~library typ.tpos name with Some { counted = Some _; _ } -> true | _ -> false) -> (
      let alias = Option.get (second_name world ~library typ.tpos name) in
      let n = Option.get alias.counted in
      let ty, limits = behind_second_name world ~library typ.tpos name alias parts in
      let sized size title = (ty, { limits with own = Some { size; swords = words_of_size size; title; sat = typ.tpos } }) in
      match (limits, size) with
      | { own = None; inside = [] }, _ -> error typ.tpos "%s says nothing about its length" name
      (* type Names [n] ← Array String [n]: a length like any other *)
      | { own = Some { size = Exactly { names = [ (_, 1L, _) ]; plus = 0L }; _ }; inside = [] }, _ -> sized size ""
      | { own = Some one; inside = [] }, Exactly amount -> sized (with_amount n amount one.size) (Printf.sprintf "%s [%s]" name swords)
      (* type Both [n] ← (Array I64 [n], Array String [n]) *)
      | _, Exactly amount ->
          let one sized = let size = with_amount n amount sized.size in { sized with size; swords = words_of_size size; sat = typ.tpos } in
          (ty, change_sizes one limits)
      | _, _ ->
          error typ.tpos "%s wants one length, as in %s [n]: it stands for %s" name name
            (match limits with { own = Some one; inside = [] } -> Printf.sprintf "%s[%s]" (show ty) one.swords | _ -> "a type with several"))
  | TSized (one, size, swords) -> (
      let ty, limits = direct world ~library one in
      if limits.own <> None then error typ.tpos "this type has a length or limits already";
      let own = Some { size; swords; title = ""; sat = typ.tpos } in
      match look ty with
      | Con (("Array" | "I64"), _) -> (ty, { limits with own })
      | Con (key, _) when (match Hashtbl.find_opt world.table key with Some { length = Some _; _ } -> true | _ -> false) -> (ty, { limits with own })
      | _ -> error typ.tpos "only an Array and a type such as type Table [n] have a length, and %s has none" (show ty))
  | TTuple [] -> alone unit
  | TTuple parts ->
      let all = List.map (direct world ~library) parts in
      (Types.Tuple (List.map fst all), inside all)
  | TKinds _ -> error typ.tpos "several kinds stand only in the errors of a Result, as in Result I64 (A | B)"
  | TFun (params, result) ->
      let params = List.map resolve params in
      alone (Fun (params, resolve result))
  | TName (name, []) when not (is_upper_name name) -> alone (Var name)
  | TName (name, parts) -> (
      let own, name = place_of_type world ~library typ.tpos name in
      let errors = name = "Result" && not (Hashtbl.mem own.types name && not library) && not (Hashtbl.mem own.aliases name) in
      let part i (p : typ) = match p.t with TKinds all when errors && i = 1 -> alone (kinds world (List.map (fun p -> (p.tpos, resolve p)) all)) | _ -> direct world ~library p in
      let all = List.mapi part parts in
      let parts = List.map fst all and limits = inside all in
      let check params = need_parts typ.tpos name params parts in
      match alias_in world own name with
      | Some alias -> (
          (* Also without a length, as `Index` alone, where the parser sees nothing new. *)
          if alias.counted <> None then Not_in_tessera.form "lengths and limits in types";
          if limits.inside <> [] then nowhere ~where:(Printf.sprintf "in %s, a second name with types of its own" name) limits;
          let ty, limits = with_parts ~library typ.tpos name alias parts in
          match (alias.counted, limits) with
          | None, _ ->
              let here sized = { sized with sat = typ.tpos } in
              let limits = change_sizes here limits in
              (ty, { limits with own = Option.map (fun sized -> { sized with title = name }) limits.own })
          | Some _, { own = Some { size = Exactly { names = [ (_, 1L, _) ]; plus = 0L }; _ }; inside = [] } | _, { own = None; inside = [] } -> alone ty
          | Some _, { own = Some { swords; _ }; _ } -> error typ.tpos "%s wants a length, as in %s [n]: it stands for %s[%s]" name name (show ty) swords
          | Some _, _ -> error typ.tpos "%s wants a length, as in %s [n]" name name)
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
              if limits.inside <> [] && not (List.mem key [ "Array"; "Option"; "Result"; "Dict"; "Set" ]) then nowhere ~where:("inside of " ^ name) limits;
              (Con (key, parts), limits)
          | None -> error typ.tpos "there is no type %s%s" (match typ.t with TName (said, _) when in_root said -> said | _ -> name) (instead (elsewhere world "type" name))))

(* Where this name of a type is looked up, and as what. *)
and place_of_type world ~library at name =
  let place, name =
    match of_file world name with
    | Some (other, name) ->
        need_pub other at "type" name;
        (other, name)
    | None ->
        need_full ~library at name;
        (world, of_std name)
  in
  ((if library then world.library else place.program), name)

(* The library has Index. *)
and alias_in world (own : names) name =
  match Hashtbl.find_opt own.aliases name with
  | None when not (Hashtbl.mem own.types name) -> Hashtbl.find_opt world.library.aliases name
  | found -> found

and second_name world ~library at name =
  let own, name = place_of_type world ~library at name in
  alias_in world own name

and need_parts at name params parts = if List.length params <> List.length parts then error at "%s takes %d types, not %d" name (List.length params) (List.length parts)

(* What a second name stands for, with these types for its parameters. *)
and with_parts ~library at name { aparams; target; home; _ } parts =
  need_parts at name aparams parts;
  let ty, limits = direct home ~library target in
  (substitute (List.combine aparams parts) ty, limits)

(* Pair in front of a record: Pair … …, and the record says what its parameters are. *)
and in_front world ~library at name =
  let own, short = place_of_type world ~library at name in
  let params =
    match (alias_in world own short, Hashtbl.find_opt own.types short) with
    | Some alias, _ -> alias.aparams
    | None, Some key -> (Hashtbl.find world.table key).params
    | None, None -> ( match Hashtbl.find_opt world.table short with Some declared -> declared.params | None -> [])
  in
  let names = List.mapi (fun i _ -> string_of_int i) params in
  let part name = { t = TName (name, []); tpos = at } in
  substitute (List.map (fun name -> (name, fresh ())) names) (resolve world ~library { t = TName (name, List.map part names); tpos = at })

and behind_second_name world ~library at name alias parts = with_parts ~library at name alias (List.map (resolve world ~library) parts)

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
  (* The table outlives this function, so no part may be one that was found out here: later nobody would know what it stands for. *)
  let all = List.map (fun (pos, ty) -> (pos, substitute [] ty)) all in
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
  | TSized (one, _, _) -> all [ one ]
  | TTuple parts | TKinds parts -> all parts
  | TFun (params, result) -> all (params @ [ result ])
  | TName (name, parts) -> (
      let place, own = Option.value (of_file world name) ~default:(world, name) in
      match (Hashtbl.find_opt place.program.aliases own, Hashtbl.find_opt place.program.types own) with
      | Some { target; home; _ }, _ when not (List.mem (home.file, own) seen) -> (
          match closed_behind home ((home.file, own) :: seen) target with Some hidden -> Some hidden | None -> all parts)
      | None, Some key when Hashtbl.mem world.closed key -> Some (plain key)
      | _ -> all parts)

(* A type parameter in it that is none of these. *)
let rec free known (typ : typ) =
  match typ.t with
  | TSized (one, _, _) -> free known one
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
    | TSized (one, _, _) -> all [ one ]
    | TTuple parts | TKinds parts -> all parts
    | TFun (params, result) -> all (params @ [ result ])
    | TName (other, parts) -> (
        let place, own = Option.value (of_file world other) ~default:(world, other) in
        match Hashtbl.find_opt place.program.aliases own with
        | Some { home; _ } when home.file = world_file && own = name -> Some (List.rev way)
        | Some { target; home; _ } when not (Hashtbl.mem seen (home.file, own)) -> (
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
  | Some { aparams; target; home; _ }, _ -> Some (substitute (instantiate aparams) (resolve home ~library:false target))
  | None, Some key -> Some (Con (key, List.map (fun _ -> fresh ()) (Hashtbl.find world.table key).params))
  | None, None -> None

(* In a body. There a type can only have the type parameters of the signature. With the lengths and limits in it, for whoever looks after them. *)
let direct_in env typ =
  Option.iter
    (fun (name, pos) -> error pos "there is no type %s here; only a signature names a type parameter, as in first(xs: Array %s) → %s" name name name)
    (free env.tparams typ);
  direct env.world ~library:env.in_library typ

let resolve_in env typ = match direct_in env typ with ty, limits when says_nothing limits -> ty | _, limits -> nowhere limits
