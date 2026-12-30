(* Values that somebody makes up and that have to keep the lengths and limits in their types (rules.ml): random ones, and small ones in place of large ones, for
   compare.ml, tried.ml and smaller.ml. What the programs themselves draw is in drawn.ml. *)

open Types
open Typed
open Eval

(* Bounds stand in the values, so each step has to stay within 64 bits. *)
exception No_number

let checked op a b =
  let wide = Int64.to_float a in
  let near = match (op : Syntax.arithmetic) with Add -> wide +. Int64.to_float b | Sub -> wide -. Int64.to_float b | Mul -> wide *. Int64.to_float b | _ -> raise No_number in
  if Float.abs near > 4e18 then raise No_number;
  match op with Add -> Int64.add a b | Sub -> Int64.sub a b | _ -> Int64.mul a b

(* What rules.ml writes and nothing else: sums of the parts and of their lengths, and what is compared with them. *)
let rec number (parts : value array) (e : expr) =
  match e.e with
  | Int n -> n
  | Arithmetic (op, a, b) -> checked op (number parts a) (number parts b)
  | Call ({ e = Global ("Array.length", _); _ }, [ xs ]) -> ( match part parts xs with A items -> Int64.of_int (Array.length items) | _ -> raise No_number)
  | _ -> int (part parts e)

and part parts (e : expr) =
  match e.e with
  | Local own -> parts.(Rules.number_of own)
  | Part (whole, i) -> ( match part parts whole with P all -> List.nth all i | _ -> raise No_number)
  | _ -> raise No_number

let rec holds parts (e : expr) =
  match e.e with
  | Bool answer -> answer
  | If (a, b, c) -> if holds parts a then holds parts b else holds parts c
  | Compare (op, a, b) -> ( let order = Int64.compare (number parts a) (number parts b) in match op with Eq -> order = 0 | Le -> order <= 0 | Lt -> order < 0 | _ -> raise No_number)
  | _ -> raise No_number

let is_kept parts (rule : Rules.rule) = try holds parts rule.holds.test with No_number -> false

(* The rules of a type, worked out once: there are values of it in each input. *)
let known : ((string, declared) Hashtbl.t * (ty * int, Rules.rule list) Hashtbl.t) option ref = ref None

let rules program ty tag =
  if not (Rules.has_rule program.types ty tag) then []
  else
    let all = match !known with Some (types, all) when types == program.types -> all | _ -> let all = Hashtbl.create 16 in known := Some (program.types, all); all in
    let key = (Derived.closed ty, tag) in
    match Hashtbl.find_opt all key with
    | Some found -> found
    | None -> let found = Rules.of_type program.types ty tag in Hashtbl.replace all key found; found

(* How to go about it. `item`: one more for an array that is too short; `within`: a number from the first one to the second in place of another. *)
type way = { item : ty -> value; within : int64 -> int64 option -> int64 -> int64 }

let nearest = { item = (fun _ -> raise No_number); within = (fun low high n -> if n < low then low else Option.fold ~none:n ~some:(min n) high) }

(* No array gets longer than that, since somebody has to read it. A longer one may get shorter. *)
let most = 60L

let rec resized program way ty value count =
  if count < 0L then raise No_number;
  match (look ty, value) with
  | Con ("Array", [ item ]), A items ->
      let had = Array.length items in
      if count > max most (Int64.of_int had) then raise No_number;
      let n = Int64.to_int count in
      A (Array.init n (fun i -> if i < had then items.(i) else way.item item))
  | Con (key, _), P values -> (
      match (Rules.measured program.types key, parts_of program ty) with
      | Some (at, _), `Product fields ->
          let one i value = if i <> at then value else match value with I _ -> I count | _ -> resized program way (snd (List.nth fields i)) value count in
          parts program way ty 0 (List.map snd fields) (List.mapi one values) (fun values -> P values)
      | _ -> raise No_number)
  | _ -> raise No_number

(* Changes parts so that they keep the rule of the type, those first that others are measured with. *)
and parts program way ty tag types values make =
  let rules = rules program ty tag in
  let found = Array.of_list values in
  if List.for_all (is_kept found) rules then make values
  else
    let set i value = found.(i) <- value in
    let one (rule : Rules.rule) =
      let limit = Option.get rule.holds.limit in
      let bounds () = (number found rule.low, Option.map (number found) rule.high) in
      let small i = match found.(i) with I n when n < 0L || n > 12L -> set i (I (Int64.abs (Int64.rem n 10L))) | _ -> () in
      let has = number found (Rules.measure program.types rule.value) in
      (* 500 in front of three items: the number changes. 90 in front of 908: the array does. *)
      let is_far () = match bounds () with low, high -> low > max 12L has || Option.fold ~none:false ~some:(fun high -> high < 0L) high | exception No_number -> true in
      if limit.is_length && is_far () then List.iter small rule.needs;
      if not (is_kept found rule) then
        let low, high = try bounds () with No_number -> List.iter small rule.needs; bounds () in
        if Option.fold ~none:false ~some:(fun high -> high < low) high then raise No_number;
        match found.(rule.part) with
        | I n -> set rule.part (I (way.within low high n))
        | value -> set rule.part (resized program way (List.nth types rule.part) value (nearest.within low high has))
    in
    (* Two that are measured with each other need a second time. *)
    List.iter one rules;
    List.iter one rules;
    if List.for_all (is_kept found) rules then make (Array.to_list found) else raise No_number

(* What grows without many steps has to pass here: a text that is doubled again and again, or repeat(1000000000, x). *)
let most_items = 100_000
let is_too_large id arguments =
  let too_long = match (id, arguments) with (("Array.range" | "Array.through"), [ I low; I high ]) -> low < high && (let n = Int64.sub high low in n < 0L || n > Int64.of_int most_items) | _ -> false in
  let large = function Eval.S s -> String.length s > 10 * most_items | A a -> Array.length a > most_items | I n -> id = "Array.repeat" && n > Int64.of_int most_items | _ -> false in
  too_long || List.exists large arguments

(* What stands behind `requires` below the type. The rule can call any function, so its steps are counted, apart from those of whoever asks. *)
exception Enough

(* A line of a rule for the fields of a value, and what else a field could be that breaks it: which one, and what it is compared with. *)
type line = { holds : value list -> value; asks : (int * Syntax.compare * (value list -> value)) option }

(* `rules`: the lines of each type, and all that its rule asks. Without that each value would prepare them anew. *)
type asked = { program : program; constants : value Known.t; known : Eval.known; rules : (string, line list * (value list -> value) list) Hashtbl.t }

let asked : asked option ref = ref None

let asked_of program =
  match !asked with
  | Some found when found.program == program -> found
  | _ ->
      let found = { program; constants = Known.create 16; known = nothing_known ~counted:true; rules = Hashtbl.create 8 } in
      asked := Some found;
      found

let apart ~steps program work =
  let { constants = constants'; known = known'; _ } = asked_of program in
  let before = (!constants, !Eval.known, !step, !called) and left = ref steps in
  constants := constants';
  Eval.known := known';
  step := (fun _ -> decr left; if !left < 0 then raise Enough);
  called := (fun id arguments -> if is_too_large id arguments then raise Enough);
  Fun.protect work ~finally:(fun () -> let a, b, c, d = before in constants := a; Eval.known := b; step := c; called := d)

(* For Check: does a value written out keep the rule of its type? *)
let works_out program (e : expr) =
  let place = Eval.place program e.pos in
  match apart ~steps:200_000 program (fun () -> eval { program; vars = []; locals = []; stops_as = None } e) with
  | _ -> `Holds
  | exception Stop why when String.starts_with ~prefix:place why -> `Breaks (String.sub why (String.length place) (String.length why - String.length place))
  | exception Stop why -> `Breaks ("the rule of this type stops for these values: " ^ why)
  | exception (Enough | Stack_overflow | Out_of_memory) -> `Unknown

let keeping_own_rule program ty (value : value) =
  match (look ty, value) with
  | Con (key, types), P parts when is_ruled program.types key ->
      let f = Hashtbl.find program.functions (rule_id key) in
      let found = Array.of_list parts in
      let prepare () =
        let ready = prepared program f types in
        let place own = List.find_index (fun ((pattern : pattern), _) -> pattern.p = PName own) f.params in
        let one test =
          let asks = match Drawn.asks_of test with
            | Some (own, op, _, other) when List.mem (look other.ty) [ i64; f64 ] -> Option.map (fun i -> (i, op, ready other)) (place own)
            | _ -> None
          in
          { holds = ready test; asks }
        in
        let own = List.filter (fun (c : condition) -> c.limit = None) f.requires in
        (List.concat_map (fun (c : condition) -> List.map one (Drawn.conjuncts c.test)) own, List.map (fun (c : condition) -> ready c.test) f.requires)
      in
      let is_broken holds = int (holds (Array.to_list found)) = 0L in
      let one { holds; asks } =
        if is_broken holds then (
          (match Option.map (fun (i, op, other) -> (i, op, other (Array.to_list found))) asks with
          | Some (i, op, I n) -> found.(i) <- I (match op with Lt -> checked Sub n 1L | Gt | Ne -> checked Add n 1L | Eq | Le | Ge -> n)
          | Some (i, op, F x) -> found.(i) <- F (match op with Lt -> x -. 1.0 | Gt | Ne -> x +. 1.0 | Eq | Le | Ge -> x)
          | _ -> raise No_number);
          if is_broken holds then raise No_number)
      in
      let work () =
        let rules = (asked_of program).rules and name = Types.show ~exact:true ty in
        let lines, all = match Hashtbl.find_opt rules name with
          | Some found -> found
          | None ->
              let made = prepare () in
              Hashtbl.replace rules name made;
              made
        in
        List.iter one lines;
        (* What was changed last can break what was asked first, and a limit too. *)
        if List.exists is_broken all then raise No_number
      in
      (try apart ~steps:20_000 program work with Stop _ | Enough | Stack_overflow | Out_of_memory -> raise No_number);
      P (Array.to_list found)
  | _ -> value

(* The same value, or one that is close to it and keeps the rule of its type. None: nobody finds one. What is inside of it keeps its own already. *)
let fitted program way ty (value : value) =
  if not (Rules.has_rules program.types ty) then Some value
  else
    try
      Some
        (keeping_own_rule program ty @@ match (parts_of program ty, value) with
        | `Product fields, P values -> parts program way ty 0 (List.map snd fields) values (fun all -> P all)
        | `Cases (_, cases), C (tag, values) -> parts program way ty tag (snd (List.nth cases tag)) values (fun all -> C (tag, all))
        | _ -> value)
    with No_number -> None

(* Arrays that are equally long, also those that a value of a type Table [n] is as long as, and numbers I64 that say so: all of them without the item with the same
   number. Values that fit together get smaller together. *)
let without program types (values : value list) =
  let counted ty (value : value) =
    match (look ty, value) with
    | Con (key, _), P parts when Rules.measured program.types key <> None -> ( match parts_of program ty with `Product fields -> Some (List.map snd fields, parts) | _ -> None)
    | _ -> None
  in
  let rec cut n i ty (value : value) =
    match value with
    | A items when Array.length items = n && (match look ty with Con ("Array", _) -> true | _ -> false) -> A (Array.of_list (List.filteri (fun k _ -> k <> i) (Array.to_list items)))
    | I m when m = Int64.of_int n && look ty = i64 -> I (Int64.pred m)
    | _ -> (
        match counted ty value with
        | None -> value
        | Some (types, parts) -> ( match fitted program nearest ty (P (List.map2 (cut n i) types parts)) with Some value -> value | None -> raise No_number))
  in
  let rec lengths ty (value : value) =
    match (look ty, value) with
    | Con ("Array", _), A items -> [ Array.length items ]
    | _ -> ( match counted ty value with Some (types, parts) -> List.concat (List.map2 lengths types parts) | None -> [])
  in
  let all = List.concat (List.map2 lengths types values) in
  let one n i = try Some (List.map2 (cut n i) types values) with No_number -> None in
  let is_shared n = 0 < n && n < 40 && List.length (List.filter (( = ) n) all) > 1 in
  List.concat_map (fun n -> List.filter_map (one n) (List.init n Fun.id)) (List.filter is_shared (List.sort_uniq compare all))
