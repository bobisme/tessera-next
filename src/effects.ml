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
    else if name = "fs" then error pos "fs for all three is not built yet; write those that the function uses: fs.read, fs.write, fs.remove"
    else if List.mem name effects then error pos "the effect %s is not built yet, only %s" name (String.concat ", " built_effects)
    else error pos "there is no effect %s; they are %s" name (String.concat ", " effects)
  in
  twice uses;
  List.map one uses

(* Functions that an expression mentions, called or not, with the places. *)
type mentions = (string * pos) list

(* All that the effects of one file depend on. *)
type summary = {
  functions : one list;
  constants : (string * mentions) list;
  tests : mentions list;
  ruled : string list; (* functions and constants in which a value of a type with lengths or limits is made: for Proven. "" is a test *)
}

and one = {
  id : string;
  at : pos;
  says : string list; (* the effects in its signature *)
  written : (string * pos) list option; (* the same as it stands behind `uses`; None: the compiler has made this function *)
  body : mentions option; (* None: the runtime has it *)
  conditions : mentions list;
}

(* `library`: its functions, if this is not the library itself. Those without effects do not matter. *)
let summary ?(library : (string, T.func) Hashtbl.t = Hashtbl.create 1) ~(table : Types.table) (functions : (string, T.func) Hashtbl.t) definitions constants tests =
  let matters id = match Hashtbl.find_opt library id with Some f -> f.uses <> [] | None -> true in
  let mentions e =
    let found = ref [] in
    let rec go (e : T.expr) =
      (match e.e with Global (id, _) when matters id -> found := (id, e.pos) :: !found | _ -> ());
      List.iter go (T.children e)
    in
    go e;
    List.rev !found
  in
  let written = Hashtbl.create 64 in
  List.iter (fun (id, uses) -> Hashtbl.replace written id uses) definitions;
  let one id (f : T.func) found =
    { id; at = f.at; says = f.uses; written = Hashtbl.find_opt written id; body = Option.map mentions (T.the_body f); conditions = List.map mentions (T.conditions f) } :: found
  in
  let has_rules = Hashtbl.fold (fun _ (d : declared) found -> found || d.sizes <> []) table false in
  let rec makes (e : T.expr) = (match e.e with Product _ -> Rules.has_rule table e.ty 0 | Case (tag, _) -> Rules.has_rule table e.ty tag | _ -> false) || List.exists makes (T.children e) in
  let ruled () =
    let of_function id (f : T.func) found = if List.exists makes (T.conditions f @ Option.to_list (T.the_body f)) then id :: found else found in
    let of_constant (name, value) = if makes value then Some name else None in
    let of_statement = function T.Assert (e, _) | T.Bind (_, e) -> makes e in
    let of_test = function T.Row { actual; expected; _ } -> makes actual || makes expected | T.Block { body; _ } | T.Property { body; _ } -> List.exists of_statement body in
    List.sort compare (Hashtbl.fold of_function functions (List.filter_map of_constant constants @ if List.exists of_test tests then [ "" ] else []))
  in
  let statement = function T.Assert (e, _) | T.Bind (_, e) -> mentions e in
  let test = function
    | T.Row { actual; expected; _ } -> [ mentions actual; mentions expected ]
    | T.Block { body; _ } | T.Property { body; _ } -> List.map statement body
  in
  {
    functions = Hashtbl.fold one functions [];
    constants = List.map (fun (name, value) -> (name, mentions value)) constants;
    tests = List.filter (fun one -> one <> []) (List.concat_map test tests);
    ruled = (if has_rules then ruled () else []);
  }

(* Who mentions a function has its effects: whether it is called here, handed on, or kept in a record or a list for later. So no
   effect gets lost, and nobody has to follow where functions go. Whoever takes a function needs no word about it, since the
   effects count where the function comes from.

   `library`: its functions, which are right already. Gives the mistakes. *)
(* Functions that are called where nobody writes their name can have no effects, and their signature cannot say any: why not? *)
let has_none id =
  let own = snd (split_name (snd (split_file id))) in
  if is_unnamed own then Some "what stands below a type without a name, such as its look in a text, has no effects; write a function with a name"
  else if is_json own then Some (own ^ " is called wherever JSON is made or read, so it has no effects")
  else None

let check_effects (library : (string, T.func) Hashtbl.t) summaries =
  let found = ref [] in
  let mistake pos format = Printf.ksprintf (fun message -> found := (pos, message) :: !found) format in
  let known = Hashtbl.create 1024 in
  List.iter (fun summary -> List.iter (fun one -> Hashtbl.replace known one.id one) summary.functions) summaries;
  let find id =
    match Hashtbl.find_opt known id with
    | Some one -> one
    | None -> let f = Hashtbl.find library id in { id; at = f.at; says = f.uses; written = None; body = None; conditions = [] }
  in
  (* The name of a function, for a message about this place. *)
  let short (pos : pos) id = short ~file:(if (find id).at.file = pos.file then fst (split_file id) else "") id in
  let list some = String.concat ", " (List.filter (fun one -> List.mem one some) effects) in
  let own =
    List.concat_map
      (fun summary -> List.filter_map (fun f -> Option.map (fun uses -> (f.id, (f, uses, Option.value f.body ~default:[]))) f.written) summary.functions)
      summaries
  in
  (* What each of these functions really does. The signature counts for what is not among them, and for what the runtime has. *)
  let real = Hashtbl.create 16 in
  let real_of id = match Hashtbl.find_opt real id with Some some -> some | None -> (find id).says in
  List.iter (fun (id, (f, _, _)) -> if f.body <> None then Hashtbl.replace real id []) own;
  let callers = Hashtbl.create 64 in
  List.iter (fun (id, (_, _, mentioned)) -> List.iter (fun (other, _) -> Hashtbl.add callers other id) mentioned) own;
  (* From where an effect comes to everybody who mentions it, once for each function. Not on from one that can have none: it gets the message, and then nobody
     needs another signature. *)
  let rec spread one = function
    | [] -> ()
    | id :: rest when Hashtbl.mem real id && has_none id = None && not (List.mem one (real_of id)) ->
        Hashtbl.replace real id (one :: real_of id);
        spread one (List.rev_append (Hashtbl.find_all callers id) rest)
    | _ :: rest -> spread one rest
  in
  let outside = Hashtbl.create 16 in
  Hashtbl.iter (fun other _ -> if not (Hashtbl.mem real other) then Hashtbl.replace outside other ()) callers;
  Hashtbl.iter (fun other () -> List.iter (fun one -> spread one (Hashtbl.find_all callers other)) (find other).says) outside;
  List.iter
    (fun (id, (f, uses, mentioned)) ->
      (* What the others really do, not what they say: so all signatures on the way get their message at once. *)
      let missing (id, _) = List.filter (fun one -> not (List.mem one f.says)) (real_of id) in
      (* Rather another function than this one itself. *)
      let others, itself = List.partition (fun (other, _) -> other <> id) mentioned in
      (match (List.find_opt (fun one -> missing one <> []) (others @ itself), has_none id) with
      | Some ((other, pos) as one), Some why -> mistake pos "%s uses %s, but %s" (short pos other) (list (missing one)) why
      | Some ((other, pos) as one), None ->
          let needed = List.concat_map (fun (id, _) -> real_of id) mentioned in
          mistake pos "%s uses %s, so %s does too; its signature needs 'uses %s'" (short pos other) (list (missing one)) (short pos id) (list needed)
      | None, _ -> ());
      List.iter
        (fun (one, pos) -> if not (List.mem one (real_of id)) then mistake pos "%s does not use %s; take it out of the signature" (short pos id) one)
        uses)
    own;
  (* Here, too, what it really does: a `uses` that is missing or too much there is no reason for another message, or for none, here. *)
  let nowhere why mentions =
    match List.find_opt (fun (id, _) -> real_of id <> []) mentions with
    | Some (id, pos) -> mistake pos "%s uses %s, and %s" (short pos id) (list (real_of id)) why
    | None -> ()
  in
  List.iter (fun (_, (f, _, _)) -> List.iter (nowhere "a condition in a signature has no effects") f.conditions) own;
  let constant (name, value) =
    nowhere (if is_default name then "a default is a fixed value; give this field its value where the record is made" else "a constant is only a value; write a function") value
  in
  List.iter (fun summary -> List.iter constant summary.constants; List.iter (nowhere "in a test this is not built yet") summary.tests) summaries;
  List.sort_uniq compare !found
