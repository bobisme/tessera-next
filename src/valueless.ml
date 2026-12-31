(* Types of which nobody can ever make a value: type Node ← ⟨value: I64, next: Node⟩, where each Node needs another one first (bn-1llx).

   A type has a value if all its fields have one, or all parts of one of its cases. An Array, a Set and a Dict can be empty, unless a length says
   that they are not, and a function is a value whatever it gives. A type parameter counts as a type with values: whoever puts in one without has been told there.
   What a rule behind `requires` says is not looked at. *)

open Types

(* A type, and for each of its parameters whether that has a value. There are only so many of them, also where a type contains itself with larger parameters. *)
type key = string * bool list

(* `left`: the parts of a case, or the fields, that are not known to have a value yet. Only the first one is looked at, and again when one of the keys
   that it waits for turns out to have a value. So no part is gone through again once it has one, and nothing waits twice for the same. *)
type work = { entry : entry; params : (string * bool) list; mutable left : (ty * Syntax.sized option) list; mutable waits : key list }
and entry = { mutable has_one : bool; mutable asked_by : work list (* go on when this one has a value *) }

type known = { table : table; entries : (key, entry) Hashtbl.t; to_do : work Queue.t; how_many : (string, int) Hashtbl.t }

let known table = { table; entries = Hashtbl.create 64; to_do = Queue.create (); how_many = Hashtbl.create 64 }

(* A type with k parameters could be asked for in 2^k ways. Behind so many it counts as one with a value, so nothing is refused that has one. *)
let most_ways = 64

(* The least number of a range, and whether nothing is in it. With a name in it nobody knows here. *)
let least (sized : Syntax.sized option) =
  match sized with
  | Some { size = Exactly { names = []; plus } | Between ({ names = []; plus }, _); _ } -> plus
  | _ -> 0L

let is_nothing (sized : Syntax.sized option) =
  match sized with Some { size = Between ({ names = []; plus = low }, Some { names = []; plus = high }); _ } -> low > high | _ -> false

(* No array has a length below 0. *)
let is_below_zero (sized : Syntax.sized option) =
  match sized with Some { size = Exactly { names = []; plus } | Between (_, Some { names = []; plus }); _ } -> plus < 0L | _ -> false

(* The parts of a record as one case, each with its length or limit. *)
let cases_of (d : declared) =
  let without = List.map (fun part -> (part, None)) in
  match d.shape with
  | Basic -> None
  | Record fields -> Some [ (match d.sizes with [ sizes ] -> List.combine (List.map snd fields) sizes | _ -> without (List.map snd fields)) ]
  | Cases cases -> Some (if d.sizes = [] then List.map (fun (_, parts) -> without parts) cases else List.map2 (fun (_, parts) sizes -> List.combine parts sizes) cases d.sizes)

(* `ask`: of a type with a name. `params`: the names of the parameters and whether they have a value. *)
let rec has_value ask params (ty, sized) =
  (not (is_nothing sized))
  &&
  match look ty with
  | Fun _ | Unknown _ -> true
  | Var name -> Option.value (List.assoc_opt name params) ~default:true
  | Tuple parts -> List.for_all (fun part -> has_value ask params (part, None)) parts
  | Con ("Array", [ _ ]) when is_below_zero sized -> false
  | Con ("Array", [ item ]) -> least sized <= 0L || has_value ask params (item, None)
  | Con (name, parts) -> ask (name, List.map (fun part -> has_value ask params (part, None)) parts)

let find known ((name, given) as key : key) =
  match Hashtbl.find_opt known.entries key with
  | Some entry -> entry
  | None ->
      let entry = { has_one = false; asked_by = [] } in
      let ways = Option.value (Hashtbl.find_opt known.how_many name) ~default:0 in
      Hashtbl.replace known.how_many name (ways + 1);
      Hashtbl.replace known.entries key entry;
      let declared = if ways >= most_ways then None else Hashtbl.find_opt known.table name in
      (match Option.map (fun d -> (d, cases_of d)) declared with
      | None | Some (_, None) -> entry.has_one <- true
      | Some (d, Some cases) ->
          let params = if List.compare_lengths d.params given = 0 then List.combine d.params given else [] in
          List.iter (fun parts -> Queue.add { entry; params; left = parts; waits = [] } known.to_do) cases);
      entry

let rec go_on known work =
  let ask key =
    let found = find known key in
    if not (found.has_one || List.mem key work.waits) then (
      work.waits <- key :: work.waits;
      found.asked_by <- work :: found.asked_by);
    found.has_one
  in
  if not work.entry.has_one then
    match work.left with
    | [] ->
        work.entry.has_one <- true;
        List.iter (fun other -> Queue.add other known.to_do) work.entry.asked_by;
        work.entry.asked_by <- []
    | part :: rest ->
        if has_value ask work.params part then (
          work.left <- rest;
          work.waits <- [];
          go_on known work)

let ask known key =
  let entry = find known key in
  while not (Queue.is_empty known.to_do) do go_on known (Queue.pop known.to_do) done;
  entry.has_one

let whole known name = (name, match Hashtbl.find_opt known.table name with Some d -> List.map (fun _ -> true) d.params | None -> [])

(* ---- for the message ---- *)

(* A field or a part of a case that has no value, with the words for it. *)
let first_without known name =
  let d : declared = Hashtbl.find known.table name in
  let is_without part = not (has_value (ask known) [] part) in
  let words = match d.shape with Record fields -> [ List.map (fun (field, _) -> field_text field) fields ] | Cases cases -> List.map (fun (case, parts) -> List.map (fun _ -> case) parts) cases | Basic -> [] in
  List.find_map (fun (words, parts) -> List.find_opt (fun (_, part) -> is_without part) (List.combine words parts)) (List.combine words (Option.value (cases_of d) ~default:[]))

(* The type of the program inside of this one that has no value by itself: Node in (I64, Option2 Node). *)
let rec leads_to known (ty, sized) =
  if is_nothing sized || has_value (ask known) [] (ty, sized) then None
  else
    match look ty with
    | Con (name, _) when name <> "Array" && not (ask known (whole known name)) -> Some name
    | Con (_, parts) | Tuple parts -> List.find_map (fun part -> leads_to known (part, None)) parts
    | _ -> None

(* From one type without a value to the next, until one comes again: these need each other. Each with the field that needs the next one. *)
let circle known name =
  let seen = Hashtbl.create 16 in
  let rec go path name =
    if Hashtbl.mem seen name then
      let rec until found = function ((other, _) as one) :: rest -> if other = name then one :: found else until (one :: found) rest | [] -> found in
      `Circle (until [] path)
    else (
      Hashtbl.replace seen name ();
      match first_without known name with
      | Some ((_, part) as field) -> ( match leads_to known part with Some next -> go ((name, field) :: path) next | None -> `Nothing_fits (name, field))
      | None -> assert false)
  in
  go [] name

(* `types`: those that a file declares, with their places. *)
let check table types =
  let known = known table in
  let with_place = Hashtbl.create 16 in
  List.iter (fun (name, pos) -> Hashtbl.replace with_place name pos) types;
  let refuse (name, pos) =
    Not_in_tessera.form "types without a value";
    let is_record name = match (Hashtbl.find table name).shape with Record _ -> true | _ -> false in
    let text (ty, (sized : Syntax.sized option)) = show ty ^ match sized with Some { swords; _ } -> (if look ty = i64 then "[" else " [") ^ swords ^ "]" | None -> "" in
    match circle known name with
    | `Nothing_fits (name, (word, part)) -> Syntax.error (Option.value (Hashtbl.find_opt with_place name) ~default:pos) "nobody can make a value of %s: nothing fits %s in %s" (plain name) (text part) word
    | `Circle ((first, (word, ((ty, sized) as part))) :: others) ->
        let is_array = match look ty with Con ("Array", _) -> true | _ -> false in
        let place = Option.value (Hashtbl.find_opt with_place first) ~default:pos in
        let through =
          if others = [] then
            match (Hashtbl.find table first).shape with
            | Cases (_ :: _ :: _) -> Printf.sprintf "%s needs another %s first, and no other case can be made either" word (plain first)
            | Cases _ -> Printf.sprintf "each one holds another %s" (plain first)
            | _ -> Printf.sprintf "each one holds another %s in %s" (plain first) word
          else
            let step (name, (word, _)) = Printf.sprintf "%s in %s" (plain name) word in
            Printf.sprintf "each one needs another %s first, through %s" (plain first) (String.concat ", " (List.filteri (fun i _ -> i < 4) (List.map step ((first, (word, part)) :: others)) @ if List.length others > 3 then [ "…" ] else []))
        in
        let repair =
          if is_array && sized <> None then Printf.sprintf "let the array in %s be empty, without %s" word (match sized with Some { swords; _ } -> "[" ^ swords ^ "]" | None -> "")
          else if is_record first then Printf.sprintf "put an Option or an Array around %s, as in %s: Option %s" (if others = [] then "it" else "one of them") word (let text = show ty in if String.contains text ' ' && text.[0] <> '(' then "(" ^ text ^ ")" else text)
          else "add a case without one, or put an Option or an Array around it"
        in
        Syntax.error place "nobody can make a value of %s: %s; %s" (plain first) through repair
    | `Circle [] -> assert false
  in
  List.iter (fun ((name, _) as one) -> if not (ask known (whole known name)) then refuse one) types
