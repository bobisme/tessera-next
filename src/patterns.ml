(* Patterns: what they fit, and the names that they bind. Whether a `match` leaves something out is found in cover.ml. *)

open Types
open Syntax
open Scope
open Fit
module T = Typed

(* The code has one test for each combination, and with a guard the guard too. *)
let few_combinations pos pattern =
  let n = T.combinations pattern and most = 64 in
  if n > most then
    error pos "these alternatives stand for %s%d patterns, one for each combination, and at most %d are possible; take fewer in one line, or ask for a part behind the arrow"
      (if n = 1_000_000 then "more than " else "") n most

(* Gives the names that the pattern binds, too. `free`: names that may come again, such as that of the matched value. `again`: what the
   first of several alternatives has bound; the others bind the same. `instead`: what to write if nobody uses the name. *)
let rec pattern env ?(sure = false) ?(free = []) ?(again = []) ?(instead = "write _ instead") ty (p : pattern) : T.pattern * (string * (string * ty)) list =
  let make p' = { T.p = p'; pty = ty } in
  (* A pattern for one of several kinds of errors. *)
  let inside fits =
    match List.find_index fits (kinds_in env ty) with
    | Some tag ->
        let inner, names = pattern env ~sure ~free ~again ~instead (List.nth (kinds_in env ty) tag) p in
        Some (make (T.PCase (tag, [ inner ])), names)
    | None -> None
  in
  (* The same name may be a field in one alternative and the rest of an array in the next. *)
  let everywhere = "take it out of every alternative: write _, in a record field: _, for the rest of an array .." in
  let write what = if instead = everywhere then everywhere else what in
  let all ?(instead = fun _ -> write "write _ instead") types patterns =
    let found = List.mapi (fun i (ty, p) -> pattern env ~sure ~free ~again ~instead:(instead i) ty p) (List.combine types patterns) in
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
          let is_of key kind = match look kind with Con (name, _) -> name = key | _ -> false in
          let has_it kind = match look kind with Con (key, _) -> case_in env.world.table key name <> None | _ -> false in
          (match List.filter has_it (kinds_in env ty) with
          | [] -> inside (is_of (find_case_in_pattern env p.ppos (fresh ()) name).type_name)
          | [ _ ] -> inside has_it
          | several ->
              let one kind = (match look kind with Con (key, _) -> written env.world "type" key (plain key) | _ -> "") ^ "." ^ name in
              error p.ppos "several of these errors have a case %s; write %s" name (String.concat " or " (List.map one several)))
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
      Unused.note own p.ppos name instead;
      (make (T.PName own), [ (name, (own, ty)) ])
  | PInt n ->
      if look ty = f64 then error p.ppos "an F64 cannot be a pattern; write n if n = %Ld" n;
      expect p.ppos ty i64;
      (make (T.PInt n), [])
  | PRune r ->
      expect p.ppos ty rune;
      (make (T.PInt (Int64.of_int r)), [])
  | PRange _ when look ty = f64 -> error p.ppos "an F64 cannot be a pattern; write n if 0 ≤ n ≤ 1"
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
      let case = find_case_in_pattern env p.ppos ty name in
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
              let leave_out i = write (Printf.sprintf "write %s: _" (fst (List.nth wanted i))) in
              let parts, names = all ~instead:leave_out (List.map snd wanted) inner in
              (make (T.PProduct parts), names)
          | _ -> error p.ppos "%s" (no_record env ty))
      | _ -> error p.ppos "the type of this record is not known here")
  | PArray (before, rest, after) ->
      let item = fresh () in
      expect p.ppos ty (array item);
      let types = List.map (fun _ -> item) in
      let rest = Option.to_list rest in
      let n = List.length before and r = List.length rest in
      let leave_out i = write (if r = 1 && i = n then "write .. without a name" else "write _ instead") in
      let parts, names = all ~instead:leave_out (types before @ List.map (fun _ -> ty) rest @ types after) (before @ rest @ after) in
      let between a b = List.filteri (fun i _ -> i >= a && i < b) parts in
      let rest = match between n (n + r) with [ one ] -> Some one | _ -> None in
      (make (T.PArray (between 0 n, rest, between (n + r) (List.length parts))), names)
  | POr parts ->
      let instead = everywhere in
      let first, names = pattern env ~sure ~free ~again ~instead ty (List.hd parts) in
      let missing some others = List.find_opt (fun (name, _) -> not (List.mem_assoc name others)) some in
      let other part =
        let checked, own = pattern env ~sure ~free ~again:(names @ again) ~instead ty part in
        let say pos name = error pos "%s has a value in the other alternatives, but not in this one; each binds the same names" name in
        Option.iter (fun (name, _) -> say part.ppos name) (missing names own);
        Option.iter (fun (name, _) -> say (List.hd parts).ppos name) (missing own names);
        checked
      in
      let others = List.map other (List.tl parts) in
      let found = make (T.POr (first :: others)) in
      few_combinations p.ppos found;
      (found, names)

(* A pattern that has to fit always: of a parameter or a binding. *)
let sure ?free ?instead env ty (p : pattern) =
  let checked, names = pattern env ~sure:true ?free ?instead ty p in
  (match checked.p with
  | T.PAny | T.PName _ -> ()
  | _ -> later env (fun () -> cover env p.ppos ty [ checked ]));
  (checked, names)
