(* Records: a new one, a copy with other fields, reading a field. Their definitions stand in declarations.ml, their patterns in
   patterns.ml. *)

open Types
open Syntax
open Scope
open Fit
module T = Typed

let record env want e base fields =
  let rec twice = function
    | (name, _) :: rest -> if List.mem_assoc name rest then error e.pos "the field %s stands twice" name else twice rest
    | [] -> ()
  in
  twice fields;
  let base = Option.map (fun base -> (base.pos, expr env want base)) base in
  let ty =
    match (base, look want) with
    | Some (_, base), _ -> base.ty
    | None, Con _ -> want
    | None, _ -> (
        (* No hint at all: the one record type with these fields. *)
        let mine = List.sort compare (List.map fst fields) in
        let fits name =
          let d : declared = Hashtbl.find env.world.table name in
          match if seen_shape env name (List.map (fun _ -> fresh ()) d.params) = Basic then Basic else d.shape with
          | Types.Record wanted when List.sort compare (List.map fst wanted) = mine -> Some (name, d)
          | _ -> None
        in
        match List.filter_map fits (seen_types env) with
        | [ (name, d) ] -> Con (name, List.map (fun _ -> fresh ()) d.params)
        | [] -> error e.pos "no record type has just these fields"
        | several ->
            error e.pos "%s have these fields; say which one is meant" (String.concat " and " (List.sort compare (List.map (fun (name, _) -> written env.world "type" name (plain name)) several))))
  in
  expect e.pos want ty;
  (match base with Some (_, base) -> need_inside base | None -> ());
  match look ty with
  | Con (name, parts) -> (
      match seen_shape env name parts with
      | Types.Record wanted ->
          List.iter (fun (field, (value : expr)) -> if not (List.mem_assoc field wanted) then error value.pos "%s has no field %s" (plain name) field) fields;
          (* Worked out in the order in which they are written, then put into the order of the type. *)
          let values = List.map (fun (field, value) -> (field, rename field, expr env (List.assoc field wanted) value)) fields in
          let copied = rename "old" in
          let part i (field, ty) =
            match List.find_opt (fun (other, _, _) -> other = field) values with
            | Some (_, own, value) -> { value with T.e = T.Local own }
            | None -> (
                match base with
                | Some (pos, base) -> { T.e = T.Part ({ base with T.e = T.Local copied }, i); ty; pos }
                | None -> error e.pos "the field %s of %s is missing" field (plain name))
          in
          let product = { T.e = T.Product (List.mapi part wanted); ty; pos = e.pos } in
          let bind own (value : T.expr) body = { body with T.e = T.Let ({ T.p = T.PName own; pty = value.ty }, value, body) } in
          let inner = List.fold_right (fun (_, own, value) body -> bind own value body) values product in
          (match base with Some (_, base) -> bind copied base inner | None -> inner)
      | _ -> error e.pos "%s is no record" (show ty))
  | _ -> error e.pos "expected %s, got a record" (show ty)

(* value.name, where `value` is no module. *)
let field env want (e : expr) value name =
  let hides =
    match value.e with
    | Name m when Hashtbl.mem env.world.files m || Hashtbl.mem env.world.used m -> Printf.sprintf ". The value %s hides the module %s here; give it another name" m m
    | _ -> ""
  in
  let value = expr env (fresh ()) value in
  match look value.ty with
  | Con (type_name, parts) -> (
      match seen_shape env type_name parts with
      | Record fields -> (
          match List.find_index (fun (field, _) -> field = name) fields with
          | Some i -> is e want (snd (List.nth fields i)) (T.Part (value, i))
          | None ->
              error e.pos "%s has no field %s, only %s%s" (plain type_name) name (String.concat ", " (List.map fst fields)) hides)
      | _ ->
          (match Option.map look (inside value.ty) with
          | Some (Con (record, parts) as good) when (match seen_shape env record parts with Record _ -> true | _ -> false) -> mismatch value.pos good value.ty
          | _ -> ());
          error e.pos "%s has no fields; a function is called as %s(value)%s" (show value.ty) name hides)
  | Unknown _ -> error e.pos "the type of the value in front of .%s is not known here; give it one%s" name hides
  | _ -> error e.pos "%s has no field %s%s" (show value.ty) name hides
