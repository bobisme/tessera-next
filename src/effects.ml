(* Effects: does each signature say with `uses` what the function does? Looks only at functions that are checked otherwise. *)

open Types
open Syntax
open Scope
module T = Typed

(* The names behind `uses`. *)
let effects_of uses =
  let rec twice = function
    | (name, _) :: rest -> (match List.assoc_opt name rest with Some pos -> error pos "%s stands twice" name | None -> twice rest)
    | [] -> ()
  in
  let one (name, pos) =
    if List.mem name built_effects then name
    else if name = "fs" || List.mem name effects then error pos "the effect %s is not built yet, only %s" name (String.concat ", " built_effects)
    else error pos "there is no effect %s; they are %s" name (String.concat ", " effects)
  in
  twice uses;
  List.map one uses

(* The functions that this expression mentions, called or not. *)
let rec mentions (e : T.expr) =
  let all = List.concat_map mentions in
  match e.e with
  | Global (id, _) -> [ (id, e.pos) ]
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Constant _ -> []
  | Join es | Case (_, es) | Product es -> all es
  | Show a | Part (a, _) | Lambda (_, a) | Itself (_, a) | Negative a | ToFloat a | Try a | Is (a, _) -> mentions a
  | Array items -> List.concat_map (function T.One a | T.Spread a -> mentions a) items
  | Index (a, b) | Let (_, a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> all [ a; b ]
  | Call (f, es) -> all (f :: es)
  | If (a, b, c) -> all [ a; b; c ]
  | Match (a, arms) -> mentions a @ List.concat_map (fun (arm : T.arm) -> all (Option.to_list arm.guard @ [ arm.body ])) arms

(* Who mentions a function has its effects: whether it is called here, handed on, or kept in a record or a list for later. So no
   effect gets lost, and nobody has to follow where functions go. Whoever takes a function needs no word about it, since the
   effects count where the function comes from.

   `functions` holds the library too; `definitions` are the ids of those to look at, with what stands behind their `uses`. Gives
   the mistakes. *)
let check_effects (functions : (string, T.func) Hashtbl.t) definitions constants tests =
  let found = ref [] in
  let mistake pos format = Printf.ksprintf (fun message -> found := (pos, message) :: !found) format in
  let find id : T.func = Hashtbl.find functions id in
  (* The name of a function, for a message about this place. *)
  let short (pos : pos) id = short ~file:(if (find id).at.file = pos.file then fst (split_file id) else "") id in
  let list some = String.concat ", " (List.filter (fun one -> List.mem one some) effects) in
  let own =
    List.map
      (fun (id, uses) ->
        let f = find id in
        (id, (f, uses, match f.body with Some body -> mentions body | None -> [])))
      definitions
  in
  (* What each of these functions really does. The signature counts for what is not among them, and for what the runtime has. *)
  let real = Hashtbl.create 16 in
  let real_of id = match Hashtbl.find_opt real id with Some some -> some | None -> (find id).uses in
  List.iter (fun (id, ((f : T.func), _, _)) -> if f.body <> None then Hashtbl.replace real id []) own;
  let callers = Hashtbl.create 64 in
  List.iter (fun (id, (_, _, mentioned)) -> List.iter (fun (other, _) -> Hashtbl.add callers other id) mentioned) own;
  (* From where an effect comes to everybody who mentions it, once for each function. *)
  let rec spread one = function
    | [] -> ()
    | id :: rest when Hashtbl.mem real id && not (List.mem one (real_of id)) ->
        Hashtbl.replace real id (one :: real_of id);
        spread one (List.rev_append (Hashtbl.find_all callers id) rest)
    | _ :: rest -> spread one rest
  in
  let outside = Hashtbl.create 16 in
  Hashtbl.iter (fun other _ -> if not (Hashtbl.mem real other) then Hashtbl.replace outside other ()) callers;
  Hashtbl.iter (fun other () -> List.iter (fun one -> spread one (Hashtbl.find_all callers other)) (find other).uses) outside;
  List.iter
    (fun (id, ((f : T.func), uses, mentioned)) ->
      (* What the others really do, not what they say: so all signatures on the way get their message at once. *)
      let missing (id, _) = List.filter (fun one -> not (List.mem one f.uses)) (real_of id) in
      (* Rather another function than this one itself. *)
      let others, itself = List.partition (fun (other, _) -> other <> id) mentioned in
      (match List.find_opt (fun one -> missing one <> []) (others @ itself) with
      | Some ((other, pos) as one) ->
          let needed = List.concat_map (fun (id, _) -> real_of id) mentioned in
          mistake pos "%s uses %s, so %s does too; its signature needs 'uses %s'" (short pos other) (list (missing one)) (short pos id) (list needed)
      | None -> ());
      List.iter
        (fun (one, pos) -> if not (List.mem one (real_of id)) then mistake pos "%s does not use %s; take it out of the signature" (short pos id) one)
        uses)
    own;
  let nowhere why e =
    match List.find_opt (fun (id, _) -> (find id).uses <> []) (mentions e) with
    | Some (id, pos) -> mistake pos "%s uses %s, and %s" (short pos id) (list (find id).uses) why
    | None -> ()
  in
  List.iter (fun (id, _) -> List.iter (nowhere "a condition in a signature has no effects") (T.conditions (find id))) definitions;
  List.iter
    (fun (name, value) ->
      nowhere (if is_default name then "a default is a fixed value; give this field its value where the record is made" else "a constant is only a value; write a function") value)
    constants;
  let in_test = nowhere "in a test this is not built yet" in
  let statement = function T.Assert (e, _) | T.Bind (_, e) -> in_test e in
  List.iter
    (function
      | T.Row { actual; expected; _ } -> List.iter in_test [ actual; expected ]
      | T.Block { body; _ } | T.Property { body; _ } -> List.iter statement body)
    tests;
  List.sort_uniq compare !found
