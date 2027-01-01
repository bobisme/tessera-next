(* Which words of a function belong into a register for floats: notes/floats.md.

   Nothing in front of this file knows of such registers. In Core an F64 is a word like an I64, its bits, and a variable that is a number has the kind Raw. So whatever this file says, the
   program means the same: clif.ml can turn the one into the other at any place, without a loss. It only takes longer. *)

open Core

let reads_floats = function
  | FAdd | FSub | FMul | FDiv | FNegative | FRoot | FEqual | FNotEqual | FLess | FLessEqual | ToInt -> true
  | _ -> false

(* The variables that are read as an F64 somewhere, and those whose value goes into one of these: out of an `if`, or as an argument for the next round of a loop. *)
let wanted (f : func) =
  let found = Table.create 16 and first = ref [] and sources = Table.create 16 in
  let hand v w = if v <> w then Table.replace sources w (v :: Option.value (Table.find_opt sources w) ~default:[]) in
  let rec read = function Var v -> if not (Table.mem found v) then (Table.replace found v (); first := v :: !first) | e -> go [] e
  (* `into`: the variables that get the words of `e`. *)
  and go into e =
    match e with
    | Var v -> ( match into with [ w ] -> hand v w | _ -> ())
    | Let (v, a, b) -> go [ v ] a; go into b
    | Many (vs, a, b) -> go vs a; go into b
    | If (a, b, c) -> go [] a; go into b; go into c
    | Block (_, a, b) -> go into a; go into b
    | Words es when List.compare_lengths es into = 0 -> List.iter2 (fun e w -> go [ w ] e) es into
    | Op (op, es) when reads_floats op -> List.iter read es
    | Finite (a, _) -> read a
    | Call (name, es, _) when name = f.name -> List.iter2 (fun e (v, _) -> go [ v ] e) es f.params
    | Dup (_, e) | Drop (_, e) | Release (_, e) | Open (_, _, _, _, e) -> go into e
    | Reuse (_, es, _) -> List.iter (go []) es
    | e -> List.iter (go []) (Cases.parts e)
  in
  go [] f.body;
  let rec back v = List.iter (fun v -> if not (Table.mem found v) then (Table.replace found v (); back v)) (Option.value (Table.find_opt sources v) ~default:[]) in
  List.iter back !first;
  found
