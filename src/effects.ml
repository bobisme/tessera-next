(* Effects: does each signature say with `uses` what the function does? Looks only at functions that are checked otherwise. *)

open Types
open Syntax
open Scope
module T = Typed

(* `uses fs` is short for these. *)
let all_of = function "fs" -> [ "fs.read"; "fs.write"; "fs.remove" ] | name -> [ name ]

(* The names behind `uses`. *)
let effects_of uses =
  let rec twice = function
    | (name, at) :: rest -> (
        (* Of fs and fs.read the second one is too much, whichever stands first. *)
        match List.find_opt (fun (other, _) -> other = name || List.mem other (all_of name) || List.mem name (all_of other)) rest with
        | Some (other, pos) when other = name -> error pos "%s stands twice" name
        | Some (other, pos) -> let whole, part, pos = if name = "fs" then (name, other, pos) else (other, name, at) in error pos "%s is all of %s, so leave %s out" whole (String.concat ", " (all_of whole)) part
        | None -> twice rest)
    | [] -> ()
  in
  let one (name, pos) =
    if List.mem name built_effects || name = "fs" then all_of name
    else if List.mem name effects then error pos "the effect %s is not built yet, only %s" name (String.concat ", " built_effects)
    else error pos "there is no effect %s; they are %s" name (String.concat ", " effects)
  in
  twice uses;
  List.concat_map one uses

(* Is there a function in such a value? It may have effects that nobody sees here. *)
let holds_function table =
  let known = Hashtbl.create 16 in
  let rec holds ~named ty =
    match look ty with
    | Fun _ -> true
    | Tuple parts -> List.exists (holds ~named) parts
    | Con (name, parts) -> List.exists (holds ~named) parts || named name
    | Var _ | Unknown _ -> false
  in
  (* Of a type by its name, with all that is in it. *)
  let of_type name =
    let seen = Hashtbl.create 8 in
    let rec named name =
      (not (Hashtbl.mem seen name))
      && (Hashtbl.replace seen name ();
          match Hashtbl.find_opt table name with
          | Some { shape = Record fields; _ } -> List.exists (fun (_, ty) -> holds ~named ty) fields
          | Some { shape = Cases cases; _ } -> List.exists (fun (_, parts) -> List.exists (holds ~named) parts) cases
          | _ -> false)
    in
    named name
  in
  let named name =
    match Hashtbl.find_opt known name with
    | Some found -> found
    | None ->
        let found = of_type name in
        Hashtbl.replace known name found;
        found
  in
  holds ~named

(* Functions that an expression mentions, called or not, with the places. *)
type mentions = (string * pos) list

(* What starts a program of the system, or says which one: std.process.run, or std.process.command. *)
type start =
  | Program of string (* the text in the call *)
  | Unknown_program (* no text stands there *)
  | Changed (* another command than the function got, or than another one has made: ⟨..command, args: …⟩ *)

(* All that the effects of one file depend on. *)
type summary = {
  functions : one list;
  constants : (string * mentions) list;
  commands : (string * (start * pos) list) list; (* the constants that make a command *)
  tests : mentions list;
  ruled : string list; (* functions and constants in which a value of a type with lengths or limits is made, or bound with some: for Proven. "" is a test *)
}

and one = {
  id : string;
  at : pos;
  says : string list; (* the effects in its signature *)
  written : (string * pos) list option; (* the same as it stands behind `uses`; None: the compiler has made this function *)
  body : mentions option; (* None: the runtime has it *)
  conditions : mentions list;
  starts : (start * pos) list;
  given : (string option * pos) list; (* where it calls a function that it has got, None, or hands one to this function *)
}

type whose = Foreign | Ours | Through (* in this order: see `given` *)

(* `library`: its functions, if this is not the library itself. Those without effects do not matter. `has_rules`: Rules.any_rules of the table. *)
let rec summary ?(library : (string, T.func) Hashtbl.t = Hashtbl.create 1) ~(table : Types.table) ~has_rules (functions : (string, T.func) Hashtbl.t) definitions constants tests =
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
  let holds = holds_function table in
  let is_start id = List.mem id [ "process.run"; "process.lines"; "process.show"; "process.command" ] in
  let starts package e =
    let found = ref [] in
    (* `ours`: the names of commands that were made in here, so with a program that stands in here too. Each has a name of its own in here, also where one gets a new value (Patterns). A constant counts only in its own file. *)
    let rec is_ours ours (e : T.expr) =
      match e.e with
      | Local name -> List.mem name ours
      | Constant name -> (match List.assoc_opt name constants with Some value -> package_of name = package && is_ours [] value | None -> false)
      | Call ({ e = Global (id, _); _ }, _) -> id = command
      | Product ({ e = Part (old, 0); _ } :: _) -> is_ours ours old
      | Let (pattern, value, body) -> is_ours (bound ours pattern value) body
      | Keeps { value; _ } -> is_ours ours value
      | If (_, a, b) -> is_ours ours a && is_ours ours b
      | _ -> false
    and bound ours (pattern : T.pattern) value = match pattern.p with PName name when is_ours ours value -> name :: ours | _ -> ours
    and command = "process.command" in
    let rec go ours (e : T.expr) =
      match e.e with
      | Call ({ e = Global (id, _); pos; _ }, ({ e = Text program; _ } :: _ as arguments)) when is_start id -> found := (Program program, pos) :: !found; List.iter (go ours) arguments
      | Global (id, _) when is_start id -> found := (Unknown_program, e.pos) :: !found
      | Let (pattern, value, body) -> go ours value; go (bound ours pattern value) body
      | Product parts when (match look e.ty with Con (name, _) -> name = Scope.command | _ -> false) ->
          if not (is_ours ours e) then found := (Changed, e.pos) :: !found;
          List.iter (go ours) parts
      | _ -> List.iter (go ours) (T.children e)
    in
    go [] e;
    List.rev !found
  in
  let one id (f : T.func) found =
    let given = if List.exists (fun (_, ty) -> holds ty) f.params then given ~library ~holds f else [] in
    { id; at = f.at; says = f.uses; written = Hashtbl.find_opt written id; body = Option.map mentions (T.the_body f); conditions = List.map mentions (T.conditions f); starts = Option.fold ~none:[] ~some:(starts (package_of id)) (T.the_body f); given } :: found
  in
  let rec makes (e : T.expr) = (match e.e with Product _ -> Rules.has_rule table e.ty 0 | Case (tag, _) -> Rules.has_rule table e.ty tag | Keeps _ -> true | _ -> false) || List.exists makes (T.children e) in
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
    commands = List.filter_map (fun (name, value) -> match starts (package_of name) value with [] -> None | found -> Some (name, found)) constants;
    tests = List.filter (fun one -> one <> []) (List.concat_map test tests);
    ruled = (if has_rules || !T.some_kept then ruled () else []);
  }

(* What a function does with the functions that it gets, by themselves or in a record: does it call one, or hand it to others? Nobody knows what such a function does, since its type
   does not say. One that is written here is no matter: its body is looked at where it stands, and `mentions` has those with a name. *)
and given ~library ~holds (f : T.func) =
  let found = ref [] in
  let add who (e : T.expr) = found := (who, e.pos) :: !found in
  let to_function id at (e : T.expr) =
    match Hashtbl.find_opt library id with
    | None -> add (Some id) e
    (* length(r.all) and map(r.all, one ↦ one.name) call nothing of it: there it is only an `a`. *)
    | Some (g : T.func) -> if List.exists (fun (i, (_, ty)) -> (at = None || at = Some i) && holds ty) (List.mapi (fun i param -> (i, param)) g.params) then add None e
  in
  let takes_some (e : T.expr) = match look e.ty with Fun (params, _) -> List.exists holds params | _ -> false in
  (* May a function in it call one that it gets? A type of one's own with functions counts, whatever they take. *)
  let rec holds_taker ty =
    match look ty with
    | Fun (params, result) -> List.exists holds params || holds_taker result
    | Tuple parts -> List.exists holds_taker parts
    | Con (name, parts) -> List.exists holds_taker parts || holds (Con (name, []))
    | Var _ | Unknown _ -> false
  in
  (* What a function gives back in the middle, by a guard or a ?. *)
  let rec left (e : T.expr) = match e.e with Lambda _ -> [] | Return value | Try value -> value :: left value | _ -> List.concat_map left (T.children e) in
  (* Who wrote the functions in this value? Foreign: one may be from outside. Ours: each was written here, and if it calls what it gets, that was seen. Through: so were those that
     they give back; _ ↦ r.read is only Ours. ours: the locals that are not Foreign. *)
  let least = List.fold_left min Through in
  let rec whose ours (e : T.expr) =
    if not (holds e.ty) then Through
    else
      match e.e with
      | Local name -> Option.value (List.assoc_opt name ours) ~default:Foreign
      | Constant _ -> if holds_taker e.ty then Foreign else Through
      | Call (_, _) when holds_taker e.ty -> Foreign
      | Call (called, arguments) -> if least (List.map (whose ours) (called :: arguments)) = Through then Through else Foreign
      | Global _ -> Through
      (* It can give back what it gets, but that stands as an argument where it is called. *)
      | Lambda (params, body) ->
          let inside = List.concat_map (fun (p, _) -> List.map (fun (name, _) -> (name, Through)) (T.bound p)) params @ ours in
          if least (List.map (whose inside) (body :: left body)) = Through then Through else Ours
      | Itself (name, inner) -> whose ((name, Through) :: ours) inner
      | Let (p, value, rest) -> whose (with_value ours p value) rest
      | Keeps { value; _ } -> whose ours value
      | Match (value, arms) -> least (List.map (fun (arm : T.arm) -> whose (with_value ours arm.pattern value) arm.body) arms)
      | _ -> least (List.map (whose ours) (T.children e))
  and with_value ours pattern value = match whose ours value with Foreign -> ours | found -> List.map (fun (name, _) -> (name, found)) (T.bound pattern) @ ours in
  let rec go ours (e : T.expr) =
    match e.e with
    | Call ({ e = Global (id, _); _ }, arguments) ->
        (* The library calls no function that another one has given it: for it that is only a `b`. *)
        let enough = if Hashtbl.mem library id then Ours else Through in
        List.iteri (fun i one -> if whose ours one < enough then to_function id (Some i) one) arguments;
        List.iter (go ours) arguments
    | Call (called, arguments) ->
        if whose ours called = Foreign then add None called;
        List.iter (go ours) (called :: arguments)
    (* Handed on by its name, as in map(r.all, ask). *)
    | Global (id, _) -> if takes_some e then to_function id None e
    | Let (p, value, rest) -> go ours value; go (with_value ours p value) rest
    | Itself (name, _) -> List.iter (go (with_value ours { p = PName name; pty = e.ty } e)) (T.children e)
    | Match (value, arms) ->
        go ours value;
        List.iter (fun (arm : T.arm) -> let ours = with_value ours arm.pattern value in Option.iter (go ours) arm.guard; go ours arm.body) arms
    | _ -> List.iter (go ours) (T.children e)
  in
  (* `validates` decides what it gives, and a built program looks at `requires` and `ensures`, too. *)
  (match T.the_body f with Some body -> List.iter (go []) (T.conditions f @ [ body ]) | None -> found := [ (None, f.at) ]);
  List.rev !found

(* An effect in a signature that the function has no use for. That is no mistake (bn-2nic), only a hint of `tessera check`. *)
type unused = { at : pos; who : string; what : string }

(* Who mentions a function has its effects: whether it is called here, handed on, or kept in a record or a list for later. So no
   effect gets lost, and nobody has to follow where functions go. Whoever takes a function needs no word about it, since the
   effects count where the function comes from.

   `uses` is an upper bound: callers go by it, also where the function needs less. So one that needs less some day changes no caller.

   `library`: its functions, which are right already. Gives the mistakes, and what is unused if there are none. *)
(* Functions that are called where nobody writes their name can have no effects, and their signature cannot say any: why not? *)
let has_none id =
  let own = snd (split_name (snd (split_file id))) in
  if is_unnamed own then Some "what stands below a type without a name, such as its look in a text, has no effects; write a function with a name"
  else if is_json own then Some (own ^ " is called wherever JSON is made or read, so it has no effects")
  else None

(* A number for each function; those that call each other, also through others, have the same (Tarjan's algorithm). *)
let groups functions =
  let calls = Hashtbl.create 64 and index = Hashtbl.create 64 and group = Hashtbl.create 64 in
  List.iter (fun (id, called) -> Hashtbl.replace calls id called) functions;
  let waiting = ref [] in
  (* The first function of all that it reaches and that are still waiting. *)
  let rec visit id =
    match Hashtbl.find_opt index id with
    | Some n -> if Hashtbl.mem group id then max_int else n
    | None ->
        let n = Hashtbl.length index in
        Hashtbl.replace index id n;
        waiting := id :: !waiting;
        let low = List.fold_left (fun low other -> if Hashtbl.mem calls other then min low (visit other) else low) n (Hashtbl.find calls id) in
        let rec take = function other :: rest -> Hashtbl.replace group other n; if other = id then waiting := rest else take rest | [] -> () in
        if low = n then (take !waiting; max_int) else low
  in
  List.iter (fun (id, _) -> ignore (visit id)) functions;
  group

(* Does somebody call this function that a value holds? None: here; Some id: this function gets it, and may hand it on. `given`: what that one does with those that it gets. *)
let calls_it given who =
  let seen = Hashtbl.create 8 in
  let rec go = function
    | [] -> false
    | None :: _ -> true
    | Some id :: rest -> if Hashtbl.mem seen id then go rest else (Hashtbl.replace seen id (); go (List.rev_append (List.map fst (given id)) rest))
  in
  go [ who ]

(* On a disk of its own, that is empty at first. *)
let in_a_test = [ "fs.read"; "fs.write"; "fs.remove"; "net" (* no server, only what std.http.pretend makes: Clif.runtime_name *) ]

(* Is nothing wrong in this file, so that check_effects has no message? If that is so for each file of a program, a function does no more than its signature says, by what the functions
   say that it mentions. So this hangs on the code of the file and on signatures. Only `given` looks into other functions. `says`: the effects in the signature of a function. *)
let is_signed ~says ~given summary =
  let at_most some = List.for_all (fun (id, _) -> List.for_all (fun one -> List.mem one some) (says id)) in
  let one f =
    f.written = None
    || at_most f.says (Option.value f.body ~default:[])
       && List.for_all (at_most []) f.conditions
       && (has_none f.id = None || not (List.exists (fun (who, _) -> calls_it given who) f.given))
  in
  List.for_all one summary.functions && List.for_all (fun (_, value) -> at_most [] value) summary.constants && List.for_all (at_most in_a_test) summary.tests

let check_effects (library : (string, T.func) Hashtbl.t) summaries =
  let found = ref [] in
  let mistake pos format = Printf.ksprintf (fun message -> found := (pos, message) :: !found) format in
  let known = Hashtbl.create 64 in
  List.iter (fun summary -> List.iter (fun one -> Hashtbl.replace known one.id one) summary.functions) summaries;
  let find id =
    match Hashtbl.find_opt known id with
    | Some one -> one
    | None -> let f = Hashtbl.find library id in { id; at = f.at; says = f.uses; written = None; body = None; conditions = []; starts = []; given = [] }
  in
  (* The name of a function, for a message about this place. *)
  let files = Hashtbl.create 16 in
  Hashtbl.iter (fun id (one : one) -> if one.written <> None then Hashtbl.replace files one.at.file (fst (split_file id))) known;
  let short (pos : pos) id = short ~file:(Option.value (Hashtbl.find_opt files pos.file) ~default:"") id in
  let list some = String.concat ", " (List.filter (fun one -> List.mem one some) effects) in
  let own =
    List.concat_map
      (fun summary -> List.filter_map (fun f -> Option.map (fun uses -> (f.id, (f, uses, Option.value f.body ~default:[]))) f.written) summary.functions)
      summaries
  in
  (* What each of these functions does: first what really happens, then with all that signatures say beyond that. Only the signature counts for what is not
     among them, and for what the runtime has. *)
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
  let truth = Hashtbl.copy real in
  let unused = List.concat_map (fun (id, (_, uses, _)) -> List.filter_map (fun (one, pos) -> if List.exists (fun part -> List.mem part (real_of id)) (all_of one) then None else Some (id, one, pos)) uses) own in
  let more = List.concat_map (fun (id, (f, uses, _)) -> if uses = [] then [] else List.filter_map (fun one -> if List.mem one (real_of id) then None else Some (one, id)) f.says) own in
  List.iter (fun (one, id) -> spread one [ id ]) more;
  List.iter
    (fun (id, (f, _, mentioned)) ->
      (* Also what the others do without saying it: so all signatures on the way get their message at once. *)
      let missing (id, _) = List.filter (fun one -> not (List.mem one f.says)) (real_of id) in
      (* Rather another function than this one itself. *)
      let others, itself = List.partition (fun (other, _) -> other <> id) mentioned in
      match (List.find_opt (fun one -> missing one <> []) (others @ itself), has_none id) with
      | Some ((other, pos) as one), Some why -> mistake pos "%s uses %s, but %s" (short pos other) (list (missing one)) why
      | Some ((other, pos) as one), None ->
          let needed = List.concat_map (fun (id, _) -> real_of id) mentioned in
          mistake pos "%s uses %s, so %s does too; its signature needs 'uses %s'" (short pos other) (list (missing one)) (short pos id) (list needed)
      | None, _ -> ())
    own;
  (* A function that the value holds may have effects too, and no type says whether. Then it is not called in f"{value}", a < b or toJson(value), not even far below. *)
  let calls_it = calls_it (fun id -> (find id).given) in
  List.iter
    (fun (id, (f, _, _)) ->
      match if has_none id = None then None else List.find_opt (fun (who, _) -> calls_it who) f.given with
      | None -> ()
      | Some (who, pos) ->
          let what = match who with None -> "this" | Some other -> short pos other in
          let who_has_none = if is_rule id then "the rule of a type" else if is_json (snd (split_name (snd (split_file id)))) then "toJson, which is called wherever JSON is made," else "what stands below a type without a name, such as its look in a text," in
          mistake pos "%s calls a function that the value holds. It may have effects, but %s has none; call it earlier and keep in a field what it gives, or write a function with a name" what who_has_none)
    own;
  (* Here, too, with what it does without saying it: a `uses` that is missing there is no reason for no message here. *)
  let nowhere ?(but = []) ?(instead = "") why mentions =
    let left some = List.filter (fun one -> not (List.mem one but)) some in
    let real_of id = left (real_of id) in
    match List.find_opt (fun (id, _) -> real_of id <> []) mentions with
    | Some (id, pos) ->
        let is_idle = Option.map left (Hashtbl.find_opt truth id) = Some [] in
        mistake pos "%s uses %s, and %s%s" (short pos id) (list (real_of id)) why
          (if is_idle then Printf.sprintf ". But neither %s nor what it calls needs any of it: then take it out of their signatures" (short pos id) else instead)
    | None -> ()
  in
  List.iter (fun (id, (f, _, _)) -> List.iter (nowhere (if is_rule id then "the rule of a type has no effects" else "a condition in a signature has no effects")) f.conditions) own;
  let constant (name, value) =
    nowhere (if is_default name then "a default is a fixed value; give this field its value where the record is made" else "a constant is only a value; write a function") value
  in
  List.iter (fun summary -> List.iter constant summary.constants; List.iter (nowhere ~but:in_a_test "a test can only use fs.read, fs.write and fs.remove, on an empty disk of its own" ~instead:"; test a function that gets or returns the value instead") summary.tests) summaries;
  (* Not if it calls another one that says it: then its own signature has to. But of functions that call each other, none has it only because of the others. *)
  let hints =
    lazy
      (let group = if unused = [] then Hashtbl.create 1 else groups (List.map (fun (id, (_, _, mentioned)) -> (id, List.map fst mentioned)) own) in
       let needed = Hashtbl.create 16 in
       let is_with_it id other = match Hashtbl.find_opt group other with Some n -> n = Hashtbl.find group id | None -> false in
       let note (id, (_, _, mentioned)) = List.iter (fun (other, _) -> if not (is_with_it id other) then List.iter (fun one -> Hashtbl.replace needed (Hashtbl.find group id, one) ()) (real_of other)) mentioned in
       if unused <> [] then List.iter note own;
       let left = List.filter (fun (id, one, _) -> not (List.exists (fun part -> Hashtbl.mem needed (Hashtbl.find group id, part)) (all_of one))) unused in
       List.sort compare (List.map (fun (id, what, at) -> { at; who = short at id; what }) left))
  in
  (List.sort_uniq compare !found, hints)

let effectful summary = List.filter (fun f -> f.says <> []) summary.functions

(* What is unused, if each file is signed. Then a function that says no effect has none and mentions nobody who has, so only the others count: `effectful` of each file. *)
let unused library files =
  let known = Hashtbl.create 64 in
  List.iter (List.iter (fun f -> Hashtbl.replace known f.id ())) files;
  let says_one (id, _) = Hashtbl.mem known id || match Hashtbl.find_opt library id with Some (f : T.func) -> f.uses <> [] | None -> false in
  let alone f = { f with body = Option.map (List.filter says_one) f.body; conditions = []; given = [] } in
  snd (check_effects library (List.map (fun functions -> { functions = List.map alone functions; constants = []; commands = []; tests = []; ruled = [] }) files))
