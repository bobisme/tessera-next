(* Patterns: what they fit, and the names that they bind. Whether a `match` leaves something out is found in cover.ml. *)

open Types
open Syntax
open Scope
open Fit
module T = Typed

(* Gives the names that the pattern binds, too. `free`: names that may come again, such as that of the matched value. `again`: what the
   first of several alternatives has bound; the others bind the same. *)
let rec pattern env ?(sure = false) ?(free = []) ?(again = []) ty (p : pattern) : T.pattern * (string * (string * ty)) list =
  let make p' = { T.p = p'; pty = ty } in
  (* A pattern for one of several kinds of errors. *)
  let inside fits =
    match List.find_index fits (kinds_in env ty) with
    | Some tag ->
        let inner, names = pattern env ~sure ~free ~again (List.nth (kinds_in env ty) tag) p in
        Some (make (T.PCase (tag, [ inner ])), names)
    | None -> None
  in
  let all types patterns =
    let found = List.map2 (fun ty p -> pattern env ~sure ~free ~again ty p) types patterns in
    let names = List.concat_map snd found in
    let rec twice = function
      | (name, _) :: rest -> if List.mem_assoc name rest then error p.ppos "the name %s stands twice in this pattern" name else twice rest
      | [] -> ()
    in
    twice names;
    (List.map fst found, names)
  in
  let one_kind =
    if kinds_in env ty = [] then None
    else
      match p.p with
      | PCase (name, _) ->
          let case = find_case env p.ppos name in
          inside (fun kind -> match look kind with Con (name, _) -> name = case.type_name | _ -> false)
      | PText _ -> inside (fun kind -> look kind = string)
      | PInt _ | PRange _ -> inside (fun kind -> look kind = i64)
      | PRune _ -> inside (fun kind -> look kind = rune)
      | PBool _ -> inside (fun kind -> look kind = bool)
      | _ -> None
  in
  match p.p with
  | _ when one_kind <> None -> Option.get one_kind
  | PAny -> (make T.PAny, [])
  | PName name when List.mem_assoc name again ->
      let own, first = List.assoc name again in
      if not (unify first ty) then error p.ppos "%s is of the type %s in the first alternative, and %s here" name (show first) (show ty);
      (make (T.PName own), [ (name, (own, ty)) ])
  | PName name ->
      let taken what =
        if sure then error p.ppos "%s %s; take another name" name what
        else error p.ppos "%s %s. A name in a pattern is a new one; to compare, write 'if ... = %s' behind it" name what name
      in
      if not (List.mem name free) then (
        if List.mem_assoc name env.locals then
          taken "already has a value here";
        if (not env.in_library) && Hashtbl.mem env.world.program.constants name then
          taken "is a constant");
      let own = rename name in
      (make (T.PName own), [ (name, (own, ty)) ])
  | PInt n ->
      expect p.ppos ty i64;
      (make (T.PInt n), [])
  | PRune r ->
      expect p.ppos ty rune;
      (make (T.PInt (Int64.of_int r)), [])
  | PRange (low, high) ->
      expect p.ppos ty i64;
      let low = Option.value low ~default:Int64.min_int and high = Option.value high ~default:Int64.max_int in
      if low > high then error p.ppos "this range is empty";
      (make (T.PRange (low, high)), [])
  | PText t ->
      expect p.ppos ty string;
      (make (T.PText t), [])
  | PBool b ->
      expect p.ppos ty bool;
      (make (T.PCase (Bool.to_int b, [])), [])
  | PCase (name, parts) ->
      let case = find_case env p.ppos name in
      let vars = instantiate case.type_params in
      expect p.ppos ty (Con (case.type_name, List.map snd vars));
      if List.length parts <> List.length case.parts then
        error p.ppos "%s holds %d values, not %d" name (List.length case.parts) (List.length parts);
      let parts, names = all (List.map (substitute vars) case.parts) parts in
      (make (T.PCase (case.tag, parts)), names)
  | PTuple parts ->
      let types = List.map (fun _ -> fresh ()) parts in
      expect p.ppos ty (Tuple types);
      let parts, names = all types parts in
      (make (T.PProduct parts), names)
  | PRecord fields -> (
      match look ty with
      | Con (name, parts) -> (
          match seen_shape env name parts with
          | Record wanted ->
              List.iter
                (fun (field, _) -> if not (List.mem_assoc field wanted) then error p.ppos "%s has no field %s" (plain name) field)
                fields;
              let inner =
                List.map
                  (fun (field, _) ->
                    match List.assoc_opt field fields with
                    | Some p -> p
                    | None -> error p.ppos "name the field %s too, or write %s: _" field field)
                  wanted
              in
              let parts, names = all (List.map snd wanted) inner in
              (make (T.PProduct parts), names)
          | _ -> error p.ppos "%s is no record" (show ty))
      | _ -> error p.ppos "the type of this record is not known here")
  | PArray (before, rest, after) ->
      let item = fresh () in
      expect p.ppos ty (array item);
      let types = List.map (fun _ -> item) in
      let rest = Option.to_list rest in
      let parts, names = all (types before @ List.map (fun _ -> ty) rest @ types after) (before @ rest @ after) in
      let n = List.length before and r = List.length rest in
      let between a b = List.filteri (fun i _ -> i >= a && i < b) parts in
      let rest = match between n (n + r) with [ one ] -> Some one | _ -> None in
      (make (T.PArray (between 0 n, rest, between (n + r) (List.length parts))), names)
  | POr parts ->
      let first, names = pattern env ~sure ~free ~again ty (List.hd parts) in
      let missing some others = List.find_opt (fun (name, _) -> not (List.mem_assoc name others)) some in
      let other part =
        let checked, own = pattern env ~sure ~free ~again:(names @ again) ty part in
        let say pos name = error pos "%s has a value in the other alternatives, but not in this one; each binds the same names" name in
        Option.iter (fun (name, _) -> say part.ppos name) (missing names own);
        Option.iter (fun (name, _) -> say (List.hd parts).ppos name) (missing own names);
        checked
      in
      let others = List.map other (List.tl parts) in
      (make (T.POr (first :: others)), names)

(* A pattern that has to fit always: of a parameter or a binding. *)
let sure ?free env ty (p : pattern) =
  let checked, names = pattern env ~sure:true ?free ty p in
  (match checked.p with
  | T.PAny | T.PName _ -> ()
  | _ -> later env (fun () -> cover env p.ppos ty [ checked ]));
  (checked, names)
