(* impossible("why") stands where something cannot happen. Two rules:

   - The reason is written out at that place, so that nobody hands on an empty one.
   - Behind a `_` it is refused if the cases can be named. Somebody adds a case later, and the compiler would say nothing.

   A type has names for its cases if it is of the program, or Bool, Option or Result. Those of the library may get cases at any time, and
   need the `_`. Inside of a pattern a `_` counts only if another line tells the cases apart at the same place: Some(_) says that there is
   no Some at all, whatever is in it. *)

open Types
open Typed
open Cover

let id = ".impossible"

(* A text, or an f-string with some words of its own. *)
let check_reason (e : expr) =
  let rec says e = match e.e with Text s -> String.trim s <> "" | Join parts -> List.exists says parts | _ -> false in
  if not (says e) then Syntax.error e.pos "say here why this cannot happen, as in impossible(\"a block has at least one line\")"

(* Whoever works this out certainly gets to an impossible(...). A lambda counts as if it was called. *)
let rec certain e =
  match e.e with
  | Call ({ e = Global (name, _); _ }, _) when name = id -> true
  | If (test, yes, no) -> certain test || (certain yes && certain no)
  | Match (value, arms) -> certain value || List.for_all (fun (arm : arm) -> certain arm.body) arms
  | _ -> List.exists certain (children e)

let takes_all pattern = match pattern.p with PAny | PName _ -> true | _ -> false

(* May one value fit both? In doubt, yes. *)
let rec together a b =
  match (a.p, b.p) with
  | POr all, _ -> List.exists (fun a -> together a b) all
  | _, POr all -> List.exists (together a) all
  | PCase (i, xs), PCase (j, ys) -> i = j && List.for_all2 together xs ys
  | PProduct xs, PProduct ys -> List.for_all2 together xs ys
  | PInt a, PInt b -> a = b
  | PText a, PText b -> a = b
  | (PInt n, PRange (low, high) | PRange (low, high), PInt n) -> low <= n && n <= high
  | PRange (a, b), PRange (c, d) -> a <= d && c <= b
  | PArray (xs, None, _), PArray (ys, None, _) -> List.length xs = List.length ys && List.for_all2 together xs ys
  | _ -> true

(* n of n.12, as it stands in the program. *)
let plain own = List.hd (String.split_on_char '.' own)

(* The names that the advice still has. *)
let kept : string list ref = ref []

let literal ty pattern =
  let one n = if look ty = rune then describe ~name:(fun _ _ name -> name) (Hashtbl.create 1) ty (KBetween (n, n)) [] else Int64.to_string n in
  match pattern.p with PName own -> kept := own :: !kept; plain own | PInt n -> one n | PRange (a, b) -> one a ^ "..=" ^ one b | PText t -> Syntax.quoted t | _ -> "_"

(* What `pattern` still takes, in patterns that name the cases, and whether it has a `_` in the place of names. `rows`: the other lines,
   and for each whether it certainly takes what fits it before this one does. *)
let named ~grows ~is_foreign ~name table ty rows pattern =
  let hides = ref false in
  let can_be_named ty =
    match look ty with
    | Con ("Bool", _) -> true
    | Con (name, parts) -> (match shape table name parts with Cases _ -> not (grows name) | _ -> false)
    | _ -> false
  in
  let has_parts ty =
    match look ty with
    | Con ("Array", _) | Tuple _ -> true
    | Con (name, parts) -> (match shape table name parts with Record _ -> not (is_foreign name) | _ -> false)
    | _ -> false
  in
  let is_union ty = match look ty with Con (name, _) -> is_kinds name | _ -> false in
  let rec go ~top types rows row =
    match (types, row) with
    | ty :: types, first :: others -> (
        let rows = List.concat_map (fun (sure, row) -> List.map (fun first -> (sure, first :: List.tl row)) (flatten (List.hd row))) rows in
        steps := !steps + 1 + List.length rows;
        if !steps > 300_000 then raise Too_long;
        let split first =
          let one (kind, parts) =
            let inside row = Option.map (fun inner -> inner @ List.tl row) (specialize kind parts (List.hd row)) in
            match inside (first :: others) with
            | None -> []
            | Some row ->
                let rows = List.filter_map (fun (sure, row) -> Option.map (fun row -> (sure, row)) (inside row)) rows in
                let n = List.length parts in
                let whole found = describe ~name table ty kind (List.filteri (fun i _ -> i < n) found) :: List.filteri (fun i _ -> i >= n) found in
                List.map whole (go ~top:(top && is_union ty) (parts @ types) rows row)
          in
          List.concat_map one (kinds ~grows table ty (first :: List.map (fun (_, row) -> List.hd row) rows))
        in
        let as_it_is first rows = List.map (fun rest -> literal ty first :: rest) (go ~top:false types (List.map (fun (sure, row) -> (sure, List.tl row)) rows) others) in
        let one first =
          match first.p with
          | PAny | PName _ ->
              let told_apart = List.exists (fun (_, row) -> not (takes_all (List.hd row))) rows in
              if can_be_named ty && (top || told_apart) then (
                hides := true;
                split first)
              else if told_apart && has_parts ty then split first
              else as_it_is first (List.filter (fun (_, row) -> takes_all (List.hd row)) rows)
          | PInt _ | PText _ | PRange _ ->
              let kind = match first.p with PInt n -> KBetween (n, n) | PRange (a, b) -> KBetween (a, b) | PText t -> KText (Some t) | _ -> assert false in
              as_it_is first (List.filter (fun (_, row) -> specialize kind [] (List.hd row) <> None) rows)
          | _ -> split first
        in
        List.concat_map one (flatten first))
    | _ -> if List.exists fst rows then [] else [ [] ]
  in
  let one pattern =
    let rows = List.filter (fun (_, other) -> together pattern other) rows in
    List.map List.hd (go ~top:true [ ty ] (List.map (fun (sure, other) -> (sure, [ other ])) rows) [ pattern ])
  in
  let found = List.concat_map one (flatten pattern) in
  (!hides, List.fold_left (fun all one -> if List.mem one all then all else all @ [ one ]) [] found)

(* Of (IOError | Problem), the cases of IOError cannot be named. Cover says "_ for IOError" there. *)
let without_name text =
  let part = "_ for " in
  let n = String.length part in
  let rec at i = i + n <= String.length text && (String.sub text i n = part || at (i + 1)) in
  at 0

let check ~grows ~is_foreign ~name table ty (arms : (Syntax.pos * arm) list) =
  let one i (pos, (arm : arm)) =
    if certain arm.body then (
      let rows = List.filteri (fun j _ -> j <> i) (List.mapi (fun j (_, (other : arm)) -> (j < i && other.guard = None, other.pattern)) arms) in
      steps := 0;
      last_kinds := [];
      kept := [];
      match named ~grows ~is_foreign ~name table ty rows arm.pattern with
      | exception Too_long -> ()
      | false, _ -> ()
      | true, [] -> Syntax.error pos "every case has a line of its own already, and this one would also take those that are added later; leave it out"
      | true, found -> (
          let most = 12 in
          let rest, names = List.partition without_name found in
          let list = String.concat " | " (List.filteri (fun i _ -> i < most) names) in
          (* (n, _) becomes (n, Closed(_)), but a name for the cases themselves has no place any more. *)
          let gone = List.filter_map (fun (own, _) -> if List.mem own !kept then None else Some (plain own)) (bound arm.pattern) in
          let instead = if gone = [] then "" else Printf.sprintf "; %s has no value then, so use the matched value itself" (String.concat " and " gone) in
          (* Cases of several values grow by multiplication. *)
          let several = match names with first :: _ -> String.starts_with ~prefix:"(" first || String.starts_with ~prefix:"⟨" first | [] -> false in
          let hint = if several then " (shorter: match on one value, and inside its arms on the next)" else "" in
          let more = if List.length names > most then Printf.sprintf ", and %d more%s" (List.length names - most) hint else "" in
          match (names, rest) with
          | [], _ -> ()
          | _, [] -> Syntax.error pos "name the cases that cannot happen, since this would also take those that are added later: write %s%s%s" list more instead
          | _ -> Syntax.error pos "name the cases that cannot happen, since this would also take those that are added later: write %s%s in a line above this one%s" list more instead))
  in
  List.iteri one arms
