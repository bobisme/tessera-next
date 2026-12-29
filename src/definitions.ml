(* One definition: the signature of a function and its body, constants, tests and properties. Types and `use` stand in
   declarations.ml. *)

open Types
open Syntax
open Scope
open Type_names
open Fit
open Patterns
open Calls
open Expressions
open Effects
module T = Typed

let function_id world ~library name = if library && not (String.contains name '.') then "." ^ name else own_id world name

let signature world ~library name params result where =
  let resolve = resolve world ~library in
  let ptypes = List.map (fun (p : param) -> resolve (Option.get p.ptype)) params in
  let result = resolve result in
  let tparams = distinct (List.concat_map variables (ptypes @ [ result ])) in
  let where =
    List.map
      (fun (group, (typ : typ)) ->
        if not (List.mem group [ "Eq"; "Ord"; "Key"; "Num" ]) then error typ.tpos "there is no group %s" group;
        match resolve typ with
        | Var var when List.mem var tparams -> (group, var)
        | _ -> error typ.tpos "expected a type parameter of this function")
      where
  in
  { id = function_id world ~library name; tparams; ptypes; result; where }

let start world ~library = { world; in_library = library; locals = []; given = []; returns = None; later = ref []; expr }

let statements env body =
  let one (env, found) = function
    | Assert (test, pos) ->
        let test = expr env bool test in
        (env, T.Assert (test, pos) :: found)
    | Bind b ->
        let target, value, names = binding env b in
        (bind env names, T.Bind (target, value) :: found)
  in
  let _, found = List.fold_left one (env, []) body in
  finish env;
  List.rev found

let uses_of world ~library definitions =
  List.filter_map (function Function { name; uses; _ } -> Some (function_id world ~library name, uses) | _ -> None) definitions

let define world names functions ~library definition =
  let env = start world ~library in
  match definition with
  | Function { name; params; uses; body; pos; _ } ->
      let s = Hashtbl.find names.functions (if library then function_id world ~library name else name) in
      let env = { env with given = s.where; returns = Some s.result } in
      let params = List.map2 (fun ty (p : param) -> (sure env ty p.name, ty)) s.ptypes params in
      let env = bind env (List.concat_map (fun ((_, names), _) -> names) params) in
      let body = if body.e = Primitive then None else Some (in_function env.returns (fun () -> expr env s.result body)) in
      finish env;
      let params = List.map (fun ((p, _), ty) -> (p, ty)) params in
      Hashtbl.replace functions s.id { T.id = s.id; types = s.tparams; params; result = s.result; uses = effects_of uses; body; at = pos };
      []
  | Constant { name; pub; pos; _ } ->
      Option.iter (fun (value : T.expr) -> if pub then need_open world pos name value.ty) (constant env name);
      []
  | RowTest { name; rows; pos } ->
      if (not (Hashtbl.mem world.program.functions name)) && imported_function env name = None && types_with env name = [] then error pos "there is no function %s to test" name;
      List.map
        (fun (row : row) ->
          let result = fresh () in
          let at e = { e; pos = row.rpos } in
          let actual = expr env result (at (Call (at (Name name), row.arguments))) in
          let expected = expr env result row.expected in
          demand env row.rpos "Eq" result "a test";
          finish env;
          T.Row { name = Printf.sprintf "%s %s%s" name (quoted row.label) (in_file world); actual; expected })
        rows
  | BlockTest { name; body; _ } -> [ T.Block { name = quoted name ^ in_file world; body = statements env body } ]
  | Property { name; draws; body; _ } ->
      let draw (name, (typ : typ)) =
        let ty = resolve_in env typ in
        demand env typ.tpos "Eq" ty "a property";
        (name, rename name, ty)
      in
      let draws = List.map draw draws in
      let env = bind env (List.map (fun (name, own, ty) -> (name, (own, ty))) draws) in
      [ T.Property { name = quoted name ^ in_file world; draws; body = statements env body } ]
  | RecordType _ | CaseType _ | Alias _ | Use _ -> []
