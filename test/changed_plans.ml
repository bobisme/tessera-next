(* Is the key of a function (src/passed_plans.ml) another one whenever the two checkers may say something else of it? Takes functions of real plans, changes one thing in one of them, or in what
   the tables or a called function say, and asks for the key and for the verdict in front of the change and behind it. The same key with another verdict is a hole: a wrong plan would pass
   because a right one did. In test/parts/passed_plans.ml, and more of them with ./check plans random. *)

open Tessera
open Core

(* One function with all that the checks can know of it. *)
type one = { was : func option (* None: its loops were filled, and only the plan is looked at *); plan : Plan_check.signature; calls : Plan_check.signature list; kinds : kind Table.t; many : (int, shaped list) Hashtbl.t; vars : int array; values : int array }

let rec go_through f e =
  f e;
  match e with
  | Dup (_, e) | Drop (_, e) | Release (_, e) | Open (_, _, _, _, e) -> go_through f e
  | Reuse (_, es, _) -> List.iter (go_through f) es
  | Gone ({ lost; _ }, e) -> List.iter (go_through f) lost; go_through f e
  | e -> List.iter (go_through f) (Cases.parts e)

(* All functions of a program that travel to machine code, with marks. *)
let functions (lowered : Lower.lowered) =
  let next = ref lowered.last and before = ref [] and shapes = Planned.no_shapes () in
  let ((_, kinds, _) as plan) = Memory.placed ~shapes ~before:(fun all -> before := all) lowered.code (fun () -> incr next; !next) in
  let named all = let by_name = Hashtbl.create 64 in List.iter (fun (one : Plan_check.signature) -> Hashtbl.replace by_name one.func.name one) all; by_name in
  let one by_name was (plan : Plan_check.signature) =
    let vars = ref (List.map fst plan.func.params) and values = ref [] and names = ref [] in
    let rec fixed = function Function f -> names := f :: !names | Fields all | Items (all, _) -> List.iter fixed all | _ -> () in
    let see = function
      | Let (v, _, _) -> vars := v :: !vars
      | Many (vs, _, _) -> vars := vs @ !vars; if Hashtbl.mem shapes.of_many (List.hd vs) then values := List.hd vs :: !values
      | Open (_, _, parts, _, _) -> vars := List.map snd parts @ !vars
      | Call (f, _, _) | Closure (f, _, _) -> names := f :: !names
      | Fixed one -> fixed one
      | _ -> ()
    in
    go_through see plan.func.body;
    (* Of a function that is called nothing but this is read. *)
    let bare (one : Plan_check.signature) = { one with func = { one.func with body = Int 0L } } in
    let names = List.filter (( <> ) plan.func.name) (List.sort_uniq compare !names) in
    { was; plan; calls = List.map (fun f -> bare (Hashtbl.find by_name f)) names; kinds; many = shapes.of_many; vars = Array.of_list !vars; values = Array.of_list !values }
  in
  let all = Plan_check.signatures ~shapes plan in
  let planned = List.map2 (fun was -> one (named all) (Some was)) !before all in
  (* As in src/planned.ml. *)
  let marked, _, modes = plan in
  let functions = List.map (fun (f : func) -> { f with body = without_marks f.body }) marked in
  let filled = In_loops.program (fun () -> incr next; !next) ~shapes (functions, kinds) in
  let all = Plan_check.signatures ~shapes (filled, kinds, modes) in
  let is_new (one : Plan_check.signature) = not (List.memq one.func functions) in
  Array.of_list (planned @ List.map (one (named all) None) (List.filter is_new all))

let key { was; plan; calls; kinds; many; _ } =
  let shapes = { (Planned.no_shapes ()) with of_many = many } in
  let bodies = List.map (fun (one : Plan_check.signature) -> one.func) calls in
  let before = Option.map (fun was -> was :: bodies) was in
  List.hd (fst (Passed_plans.keys ~version:"1" ?before ~shapes ~kinds (plan :: calls)))

let lost { was; plan; _ } = match was with Some was -> Lost.faults ~before:[ was ] [ plan.func ] | None -> []

let is_right ({ plan; calls; kinds; many; _ } as one) =
  let shapes = { (Planned.no_shapes ()) with of_many = many } in
  let function_named f = List.find_opt (fun (one : Plan_check.signature) -> one.func.name = f) (plan :: calls) in
  match lost one = [] && Plan_check.faults ~known:{ function_named; left = [ plan ] } ~shapes ([ plan.func ], kinds, Hashtbl.create 1) = [] with
  | said -> said
  | exception _ -> false

(* The same value with another word, number or text at one place, wherever that is: so nothing has to be named here, and what is new in core.ml is changed too. A small number becomes the one
   below it, which every variant without arguments allows; 0 stays, since that is an empty list or None as well. *)
let changed (type a) (value : a) : a =
  let can_change x = if Obj.is_int x then (Obj.obj x : int) <> 0 else let tag = Obj.tag x in tag = Obj.string_tag || tag = Obj.custom_tag in
  let rec count x = if can_change x then 1 else if Obj.is_int x || Obj.tag x >= Obj.no_scan_tag then 0 else (let n = ref 0 in for i = 0 to Obj.size x - 1 do n := !n + count (Obj.field x i) done; !n) in
  let all = count (Obj.repr value) in
  if all = 0 then value
  else
    let left = ref (Random.int all) in
    let other x =
      if Obj.is_int x then Obj.repr ((Obj.obj x : int) - 1)
      else if Obj.tag x = Obj.string_tag then Obj.repr ((Obj.obj x : string) ^ "x")
      else Obj.repr (Int64.sub (Obj.obj x : int64) 1L)
    in
    let rec go x =
      if can_change x then (decr left; if !left = -1 then other x else x)
      else if Obj.is_int x || Obj.tag x >= Obj.no_scan_tag then x
      else
        let rec from i =
          if i = Obj.size x || !left < 0 then x
          else
            let old = Obj.field x i in
            let one = go old in
            if one == old then from (i + 1) else (let copy = Obj.dup x in Obj.set_field copy i one; copy)
        in
        from 0
    in
    Obj.obj (go (Obj.repr value))

let pick all = all.(Random.int (Array.length all))

(* A mark for a read that is left out is rare: so some of the changes are for these only. *)
let is_left_out = function Gone ({ because = Left_out (_, Part (Var _, _, _)); _ }, _) -> true | _ -> false
let count_left_out body = let n = ref 0 in go_through (fun e -> if is_left_out e then incr n) body; !n

(* Another variable, object, word or layout in one of them. *)
let with_another_read vars body =
  let left = ref (Random.int (count_left_out body)) in
  let rec go e =
    match e with
    | Gone (({ because = Left_out (v, Part (Var x, i, layout)); _ } as gone), rest) when (decr left; !left = -1) ->
        let because =
          match Random.int 4 with
          | 0 -> Left_out (pick vars, Part (Var x, i, layout))
          | 1 -> Left_out (v, Part (Var (pick vars), i, layout))
          | 2 -> Left_out (v, Part (Var x, (if i > 0 && Random.bool () then i - 1 else i + 1), layout))
          | _ -> Left_out (v, Part (Var x, i, { layout with refs = Array.mapi (fun at is_object -> is_object <> (at = i)) layout.refs }))
        in
        Gone ({ gone with because }, rest)
    | Gone (gone, rest) -> Gone (gone, go rest)
    | Dup (v, e) -> Dup (v, go e)
    | Drop (v, e) -> Drop (v, go e)
    | Release (v, e) -> Release (v, go e)
    | Open (v, layout, parts, memory, e) -> Open (v, layout, parts, memory, go e)
    | Let (v, a, b) -> let a = go a in Let (v, a, go b)
    | Many (vs, a, b) -> let a = go a in Many (vs, a, go b)
    | If (a, b, c) -> let a = go a in let b = go b in If (a, b, go c)
    | Block (l, a, b) -> let a = go a in Block (l, a, go b)
    | Return a -> Return (go a)
    | Once (name, a, k) -> Once (name, go a, k)
    | e -> e
  in
  go body

(* The same steps in the same order, but they lie in each other in another way: out of an arm, or behind a label. lost.ml asks to which call both arms of an `If` come first. *)
let moved body =
  let other = function
    | If (test, a, b) -> Some (match Random.int 3 with 0 -> If (test, Let (0, a, b), Int 0L) | 1 -> If (test, Int 0L, Let (0, a, b)) | _ -> Let (0, If (test, a, Int 0L), b))
    | Call (f, (_ :: _ as es), pos) -> Some (Let (0, Call (f, [], pos), Words es))
    | (Let _ | Return _) as e when Random.bool () -> Some (Block (0, e, Int 0L))
    | _ -> None
  in
  let count = ref 0 in
  let rec see e = (match e with If _ | Call (_, _ :: _, _) | Let _ | Return _ -> incr count | _ -> ()); List.iter see (Cases.parts e) in
  see body;
  if !count = 0 then body
  else
    let left = ref (Random.int !count) in
    let rec go e =
      let here = match e with If _ | Call (_, _ :: _, _) | Let _ | Return _ -> decr left; !left = -1 | _ -> false in
      if here then Option.value (other e) ~default:e
      else match e with
      | Let (v, a, b) -> let a = go a in Let (v, a, go b)
      | Many (vs, a, b) -> let a = go a in Many (vs, a, go b)
      | If (a, b, c) -> let a = go a in let b = go b in If (a, b, go c)
      | Block (l, a, b) -> let a = go a in Block (l, a, go b)
      | Return a -> Return (go a)
      | Call (f, es, pos) -> Call (f, List.map go es, pos)
      | Once (name, a, k) -> Once (name, go a, k)
      | e -> e
    in
    go body

(* `work` gets the changed one; the tables are as they were behind it. *)
let with_a_change one work =
  let in_table find replace table v other =
    let old = find table v in
    replace table v (other old);
    Fun.protect ~finally:(fun () -> replace table v old) (fun () -> work one)
  in
  match Random.int 11 with
  | 0 when one.was <> None -> work { one with was = Option.map changed one.was }
  | 10 when one.was <> None -> work { one with was = Option.map (fun (was : func) -> { was with body = moved was.body }) one.was }
  | 1 when one.vars <> [||] -> in_table Table.find Table.replace one.kinds (pick one.vars) (function Raw -> Ref | Ref -> Maybe | Maybe -> Raw)
  | 2 | 3 when one.values <> [||] -> in_table Hashtbl.find Hashtbl.replace one.many (pick one.values) changed
  | 4 | 5 when one.calls <> [] ->
      let at = Random.int (List.length one.calls) in
      work { one with calls = List.mapi (fun i call -> if i = at then changed call else call) one.calls }
  | 6 -> work { one with plan = { (changed { one.plan with func = { one.plan.func with body = Int 0L } }) with func = one.plan.func } }
  | _ -> work { one with plan = { one.plan with func = { one.plan.func with body = changed one.plan.func.body } } }

(* All that can have changed, but the tables. *)
let shown one =
  let signature (one : Plan_check.signature) =
    let table all = String.concat "; " (List.map (fun { first; last; shapes } -> Printf.sprintf "%d to %d: %d shapes" first last (List.length shapes)) all) in
    Printf.sprintf "%s: takes %s, given %s, gives %s" one.func.name (String.concat " " (List.map string_of_bool (Array.to_list one.takes))) (table one.given) (table one.gives)
  in
  let with_places (f : func) =
    let all = ref [] in
    let see = function Runtime (_, _, { pos; _ }) | Call (_, _, pos) | Apply (_, _, _, pos) -> all := Printf.sprintf "%S:%d:%d" pos.file pos.line pos.col :: !all | _ -> () in
    go_through see f.body;
    print f ^ "  places: " ^ String.concat " " (List.rev !all)
  in
  String.concat "\n" ([ "in front of the passes:"; (match one.was with Some was -> with_places was | None -> "does not count: its loops were filled"); "the plan:"; with_places one.plan.func ] @ List.map signature (one.plan :: one.calls))

let why ({ plan; calls; kinds; many; _ } as one) =
  let shapes = { (Planned.no_shapes ()) with of_many = many } in
  let function_named f = List.find_opt (fun (one : Plan_check.signature) -> one.func.name = f) (plan :: calls) in
  match lost one @ Plan_check.faults ~known:{ function_named; left = [ plan ] } ~shapes ([ plan.func ], kinds, Hashtbl.create 1) with
  | said -> String.concat "\n" said
  | exception e -> Printexc.to_string e

(* The others change whatever there is, this one only marks of that sort. *)
let with_a_change one work =
  let body = one.plan.func.body in
  if count_left_out body > 0 && Random.bool () then work { one with plan = { one.plan with func = { one.plan.func with body = with_another_read one.vars body } } } else with_a_change one work

type found = { mutable filled : int; mutable reads : int; mutable tried : int; mutable same_key : int; mutable now_wrong : int; mutable holes : string list }

let look seed count programs =
  Random.init seed;
  let all = Array.concat (List.map functions programs) in
  let has_one one = count_left_out one.plan.func.body > 0 in
  let some = List.filter has_one (Array.to_list all) in
  (* Most of them are in plans with records in objects. *)
  let more = Fun.protect ~finally:(fun () -> Flat.on := true) (fun () -> Flat.on := false; List.concat_map (fun program -> List.filter has_one (Array.to_list (functions program))) programs) in
  let with_reads = Array.of_list (some @ more) in
  let filled = Array.of_list (List.filter (fun one -> one.was = None) (Array.to_list all)) in
  let found = { filled = Array.length filled; reads = Array.length with_reads; tried = 0; same_key = 0; now_wrong = 0; holes = [] } in
  for _ = 1 to count do
    let one = match Random.int 10 with 0 when with_reads <> [||] -> pick with_reads | 1 | 2 when filled <> [||] -> pick filled | _ -> pick all in
    let before = key one in
    with_a_change one (fun other ->
        found.tried <- found.tried + 1;
        let same = before <> None && key other = before in
        if same then found.same_key <- found.same_key + 1;
        let right = is_right other in
        if not right then found.now_wrong <- found.now_wrong + 1;
        (* All of them are right before. *)
        if same && not right then found.holes <- (shown one ^ "\n--- and with the same key\n" ^ shown other ^ "\n" ^ why other) :: found.holes)
  done;
  found

let said found =
  Printf.sprintf "%d functions with a read that is left out, %d with filled loops; changed plans: %d, of which %d are wrong now; %d have the key of the right one, and %d of these are wrong%s" found.reads found.filled found.tried found.now_wrong found.same_key (List.length found.holes)
    (match found.holes with [] -> "" | first :: _ -> "\n" ^ first)

let is_good found = found.reads > 0 && found.filled > 0 && found.holes = [] && 4 * found.now_wrong > found.tried && found.same_key > 0
