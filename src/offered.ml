(* What src/lib.tes offers is all that others can name of a package. So a type of the package that shows in it has to be offered too: in what a function takes and gives, in the
   fields and cases of a type, in what stands below that. Types of other packages can show: whoever offers one could name it, so that package offers it. *)

open Types
open Syntax
open Scope

(* The functions below each type that others may call. *)
let below_types below =
  let all = Hashtbl.create 64 in
  let add id (f, is_open) = if is_open then Option.iter (fun i -> Hashtbl.add all (String.sub id 0 i) (id, f)) (String.index_opt id '.') in
  Hashtbl.iter add below;
  all

(* `definitions`: of lib.tes, all of them checked. Gives the mistakes. *)
let check world ~below definitions =
  let offers = world.offers and home = fst (split_package world.file) in
  let known = Hashtbl.create 16 in
  Hashtbl.iter (fun _ key -> Hashtbl.replace known key ()) offers.types;
  let is_ours key = not (is_kinds key || List.mem_assoc key Type_names.basic || Hashtbl.mem world.library.types key) && package_of key = home in
  (* The first one in this type that nobody else can name. *)
  let rec hidden ty =
    match look ty with
    | Con (key, parts) ->
        if is_kinds key then match shape world.table key [] with Types.Cases cases -> List.find_map hidden (List.concat_map snd cases) | _ -> None
        else if is_ours key && not (Hashtbl.mem known key) then Some key
        else List.find_map hidden parts
    | Tuple parts -> List.find_map hidden parts
    | Fun (params, result) -> List.find_map hidden (params @ [ result ])
    | Var _ | Unknown _ -> None
  in
  let of_function (f : signature) = List.find_map hidden (f.ptypes @ [ f.result ]) in
  let below key =
    let one (id, f) = Option.map (fun hidden -> (title id, hidden)) (of_function (Lazy.force f)) in
    match List.sort compare (List.filter_map one (Hashtbl.find_all below key)) with one :: _ -> Some one | [] -> None
  in
  let of_type name key =
    let d = Hashtbl.find world.table key in
    let inside = if d.opaque then None else match d.shape with Types.Record fields -> List.find_map hidden (List.map snd fields) | Types.Cases cases -> List.find_map hidden (List.concat_map snd cases) | _ -> None in
    match inside with Some hidden -> Some (name, hidden) | None -> below key
  in
  let of_name name =
    let named = Option.map (fun hidden -> (name, hidden)) in
    match (Hashtbl.find_opt offers.types name, Hashtbl.find_opt offers.aliases name, Hashtbl.find_opt offers.functions name, Hashtbl.find_opt offers.constants name) with
    | Some key, _, _, _ -> of_type name key
    | _, Some alias, _, _ -> named (hidden (fst (Type_names.direct alias.home ~library:false alias.target)))
    | _, _, Some f, _ -> named (of_function f)
    | _, _, _, Some id -> named (Option.bind (Hashtbl.find_opt world.done_constants id) (fun (value : Typed.expr) -> hidden value.ty))
    | _ -> None
  in
  let one definition =
    let offered =
      match definition with
      | Offer { name; pos; _ } -> [ (name, pos) ]
      | (Function { name; pub = true; pos; _ } | Constant { name; pub = true; pos; _ } | RecordType { name; pub = true; pos; _ } | CaseType { name; pub = true; pos; _ } | Alias { name; pub = true; pos; _ })
        when fst (split_name name) = "" -> [ (name, pos) ]
      | _ -> []
    in
    let say (name, pos) =
      match of_name name with
      | Some (who, key) -> Some (pos, Printf.sprintf "this package offers %s, but not the type %s in it, so others could not name that; write pub %s in lib.tes, too" who (plain key) (plain key))
      | None -> None
    in
    List.filter_map say offered
  in
  List.concat_map one definitions
