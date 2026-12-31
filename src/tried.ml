(* What functions promise, tried on random values: guide/WRITING.md, "What a function promises".

   The evaluator (eval.ml) runs each function that has a `requires`, `validates` or `ensures`, with inputs made as for `tessera compare`
   (compare.ml). Only inputs that `requires` allows count. Random ones seldom fit together, so some are made to: indexes that are in the
   array, equal lengths, a number that is what a condition compares it with. Nothing is proven: 200 inputs that keep a promise are not all.

   That a broken `validates` gives its error needs no test here: the compiler puts it in front of the body (Typed.whole). *)

open Types
open Typed

(* ---- which functions ---- *)

let has_promises (f : func) = f.requires <> [] || f.validates <> [] || f.ensures <> []

(* Why it cannot be tried. *)
let obstacle program (f : func) =
  if f.uses <> [] then Some ("uses " ^ String.concat ", " f.uses)
  else if List.exists (fun ty -> List.mem "→" (Compare.types_in program ty)) (Compare.of_params f) then Some "takes a function"
  else None

(* Those with promises, in the order in which they stand in the files. `all`: also those without, to measure what this would say. *)
let functions ?(all = false) program =
  let ours = Hashtbl.fold (fun _ (f : func) found -> if f.at.file <> "library" && package_of f.id = "" && f.body <> None && not (is_rule f.id || is_smaller f.id) && (all || has_promises f) then f :: found else found) program.functions [] in
  List.sort (fun (a : func) (b : func) -> compare (a.at.file, a.at.line, a.id) (b.at.file, b.at.line, b.id)) ours

(* ---- values of opaque types ---- *)

exception Nobody_makes of string

type makers = { functions : func list; constants : string list }

(* The functions and constants with `pub` in the file of an opaque type that give one, alone or in an Option, a Result or a tuple. Others may
   give what nobody outside of that file ever sees. *)
let makers program ~texts key =
  let is_about (f : func) =
    let rec go ty =
      match look ty with
      | Con (name, _) when name = key -> true
      | Con (("Option" | "Result"), good :: _) -> go good
      | Tuple parts -> List.exists go parts
      | _ -> false
    in
    f.uses = [] && go f.result && obstacle program f = None
  in
  let file = fst (split_file key) in
  let is_own (path, _) = file_of program { Syntax.file = path; line = 0; col = 0 } = file in
  let definitions = match List.find_opt is_own texts with Some (path, text) -> Parser.program path text | None -> [] in
  let pub = List.filter_map (function Syntax.Function { pub = true; pos; _ } -> Some pos | _ -> None) definitions in
  let functions = Hashtbl.fold (fun _ (f : func) all -> if List.mem f.at pub && is_about f then f :: all else all) program.functions [] in
  let is_constant id = match Hashtbl.find_opt program.constants id with Some { ty; _ } -> (match look ty with Con (name, _) -> name = key | _ -> false) | None -> false in
  let constants = List.filter_map (function Syntax.Constant { pub = true; name; _ } when is_constant (Places.key_of file name) -> Some (Places.key_of file name) | _ -> None) definitions in
  { functions = List.sort (fun (a : func) (b : func) -> compare a.id b.id) functions; constants = List.sort compare constants }

(* The opaque types of the program in these types. *)
let opaque_in program types =
  let all = List.concat_map (Compare.types_in program) types in
  List.filter (fun key -> is_opaque program.types key && not (String.contains key '.')) (List.sort_uniq compare all)

(* Those that are needed for this function, each with what makes it. *)
let needed_makers program ~texts (f : func) =
  let known = Hashtbl.create 8 in
  let rec go = function
    | [] -> ()
    | key :: rest when Hashtbl.mem known key -> go rest
    | key :: rest ->
        let all = makers program ~texts key in
        Hashtbl.replace known key all;
        go (opaque_in program (List.concat_map Compare.of_params all.functions) @ rest)
  in
  go (opaque_in program (Compare.of_params f));
  known

(* The parts of a result that have the wanted type. *)
let rec parts_like program key ty (value : Eval.value) =
  match (look ty, value) with
  | Con (name, _), _ when name = key -> [ value ]
  | Con ("Option", [ good ]), C (1, [ value ]) | Con ("Result", good :: _), C (0, [ value ]) -> parts_like program key good value
  | Tuple types, P values -> List.concat (List.map2 (parts_like program key) types values)
  | _ -> []

(* ---- what is found out ---- *)

type found = {
  id : string;
  tried : int; (* different inputs that `requires` allows *)
  possible : int; (* so many there are at most *)
  refused : int; (* those that it does not *)
  because : string; (* the condition that most of them break *)
  broken : string list; (* lines about a small input that breaks a promise *)
  only : string; (* None or Err, if it gave nothing else *)
  unchecked : bool; (* it has an `ensures`, but no result had what they name *)
  silent : (int * string) option; (* it has an `ensures` with cases: how many results had none, and one of them *)
  stops : (int * string list) option; (* how many inputs made it stop, lines about a small one, and what to do; without numbers that get too large *)
  too_large : bool; (* for some inputs a number gets too large *)
  ended : int; (* how many inputs gave a result *)
  endless : int; (* inputs that take too much *)
  cut_short : bool; (* it takes so long that there was no time for all inputs *)
}

let wanted = ref 200
let most_rounds = ref 4000
let most_steps = ref 20_000 (* for one input *)
let most_work = ref 2_000_000 (* steps for one function *)

(* Fewer than these, although `requires` refused most: that says nothing. *)
let too_few found = (found.ended = 0 && found.broken = [] && found.stops = None) || (found.tried < min 20 found.possible && found.refused > found.tried)

(* So many inputs there are at most: 7 for a parameter of type I64[1..=7], or a large number. *)
let possible (f : func) =
  let one (pattern, ty) =
    let limits (c : condition) =
      match (c.limit, c.test.e, pattern.p) with
      | Some _, If ({ e = Compare (Syntax.Le, { e = Int low; _ }, { e = Local name; _ }); _ }, { e = Compare (Syntax.Le, _, { e = Int high; _ }); _ }, _), PName own when name = own && Int64.abs low < 0x1000000000000000L && Int64.abs high < 0x1000000000000000L && Int64.sub high low < 1000L ->
          Some (max 1 (Int64.to_int (Int64.sub high low) + 1))
      | _ -> None
    in
    match look ty with Con ("Bool", _) -> 2 | _ -> Option.value ~default:1000 (List.find_map limits f.requires)
  in
  List.fold_left (fun all param -> min 1000 (all * one param)) 1 f.params

(* ---- inputs that fit together ---- *)

let below = Compare.below
let chance = Compare.chance
let pick_from all = List.nth all (below (List.length all))

let rework = Compare.rework
let is_number ty = look ty = i64

(* How long the arrays and texts are, those in others left out. *)
let lengths program params input =
  let found = ref [] in
  let look_at _ : Eval.value -> Eval.value option = function
    | A items as value -> found := Array.length items :: !found; Some value
    | S text as value -> found := List.length (Compare.characters text) :: !found; Some value
    | _ -> None
  in
  List.iter2 (fun ty value -> ignore (rework program look_at ty value)) params input;
  !found

(* Numbers from 0 to 9. *)
let small program params input =
  let one ty : Eval.value -> Eval.value option = function
    | I n when is_number ty -> Some (I (Int64.abs (Int64.rem n 10L)))
    | F x -> Some (F (Float.abs (if chance 30 then Float.rem x 1.0 else Float.rem x 10.0)))
    | _ -> None
  in
  List.map2 (rework program one) params input

let fitted (side : Compare.side) params input =
  let program = side.program in
  let with_all change input = List.map2 (rework program change) params input in
  let equal_lengths input =
    match List.filter (( < ) 0) (lengths program params input) with
    | [] -> input
    | all ->
        let n = List.fold_left min max_int all in
        let cut _ : Eval.value -> Eval.value option = function
          | A items when Array.length items >= n -> Some (A (Array.sub items 0 n))
          | S text -> Some (S (String.concat "" (List.take n (Compare.characters text))))
          | A _ as value -> Some value
          | _ -> None
        in
        with_all cut input
  in
  let places input =
    match lengths program params input with
    | [] -> input
    | all -> with_all (fun ty value -> match value with I _ when is_number ty -> Some (I (Int64.of_int (below (pick_from all + if chance 25 then 2 else 0)))) | _ -> None) input
  in
  let in_order input =
    let one ty (value : Eval.value) : Eval.value option =
      match (ty, value) with
      | Con ("Array", [ item ]), A items ->
          let compare a b = Eval.order program item a b in
          let items = Array.to_list items in
          Some (A (Array.of_list (if chance 50 then List.sort_uniq compare items else List.stable_sort compare items)))
      | _ -> None
    in
    (* Some types have no order. *)
    try Compare.within side (fun () -> with_all one input) with Failure _ -> input
  in
  (* An item of an array that is handed over, too. *)
  let items_of input =
    let one ty value =
      let known = List.concat (List.map2 (fun other (value : Eval.value) -> match (look other, value) with Con ("Array", [ item ]), A items when Compare.closed item = ty -> Array.to_list items | _ -> []) params input) in
      if known <> [] && chance 50 then pick_from known else value
    in
    List.map2 one params input
  in
  let sometimes percent change input = if chance percent then change input else input in
  input |> sometimes 25 (small program params) |> sometimes 25 equal_lengths |> sometimes 30 places |> sometimes 15 in_order |> sometimes 40 items_of

(* What is compared with this value, or something just beside it. *)
let near op : Eval.value -> Eval.value = function
  | I n -> let by = Int64.of_int (below 3) in I (match (op : Syntax.compare) with Eq | Ne -> n | Lt | Le -> Int64.sub n by | Gt | Ge -> Int64.add n by)
  | F x -> let by = float_of_int (below 3) in F (match op with Eq | Ne -> x | Lt | Le -> x -. by | Gt | Ge -> x +. by)
  | value -> value

let turned : Syntax.compare -> Syntax.compare = function Lt -> Gt | Le -> Ge | Gt -> Lt | Ge -> Le | same -> same

(* The parameter p: Option (Array Day) with each day in it from 1 to 7. The condition is one that Rules.tests_inside has made: it goes through p as the type does. Seven of a hundred random
   numbers are a day, and of five random arrays not one has only days in it. *)
let kept_inside (side : Compare.side) (f : func) types input (c : condition) =
  let env = Eval.inside side.program f types input in
  let with_own (env : Eval.env) own value = { env with locals = (own, value) :: env.locals } in
  (* `value` is what `own` stands for; what `change` makes of the part of it that `e` reads. *)
  let rec at env own e change value =
    let made id ty items =
      let parts = match look ty with Con (_, parts) -> parts | _ -> [] in
      let item = match parts with [ item ] -> item | _ -> Tuple parts in
      let from = { e = Local "made"; ty = array item; pos = e.pos } in
      Eval.eval (with_own env "made" (Eval.A items)) { e = Call ({ e = Global (id, parts); ty = Fun ([ from.ty ], ty); pos = e.pos }, [ from ]); ty; pos = e.pos }
    in
    match (e.e, value) with
    | Local name, _ when name = own -> change value
    (* The names of a Table [3] get another length, so its ages have to follow. *)
    | Part (whole, i), _ ->
        let one = function
          | Eval.P parts as before -> Option.value ~default:before (Fitting.fitted side.program Fitting.nearest whole.ty (Eval.P (List.mapi (fun k part -> if k = i then change part else part) parts)))
          | other -> other
        in
        at env own whole one value
    | Call ({ e = Global ((("Dict.keys" | "Dict.values") as id), _); _ }, [ dict ]), _ ->
        let keys, values = List.split (Eval.pairs value) in
        let changed all = match change (Eval.A (Array.of_list all)) with Eval.A items -> Array.to_list items | _ -> all in
        let keys, values = if id = "Dict.keys" then (changed keys, values) else (keys, changed values) in
        made "Dict.from" dict.ty (Array.of_list (List.map2 (fun key value -> Eval.P [ key; value ]) keys values))
    | Call ({ e = Global ("Set.items", _); _ }, [ set ]), _ -> (
        match change (Eval.eval (with_own env own value) e) with Eval.A items -> made "Set.from" set.ty items | _ -> value)
    | _ -> value
  in
  let rec mended env own test (value : Eval.value) =
    let env = with_own env own value in
    let is_own e = match e.e with Local name -> name = own | _ -> false in
    match test.e with
    | Call ({ e = Global ("Array.all", _); _ }, [ xs; { e = Lambda ([ ({ p = PName item; _ }, _) ], inner); _ } ]) ->
        at env own xs (function Eval.A items -> Eval.A (Array.map (mended env item inner) items) | other -> other) value
    | If ({ e = Is (whole, { p = PCase (tag, [ { p = PName held; _ } ]); _ }); _ }, inner, { e = Bool true; _ }) ->
        at env own whole (function Eval.C (tag', [ one ]) when tag' = tag -> Eval.C (tag, [ mended env held inner one ]) | other -> other) value
    | If (a, b, { e = Bool false; _ }) -> mended env own b (mended env own a value)
    | Compare (op, a, b) when Eval.int (Eval.eval env test) = 0L -> (
        let of_length op other xs =
          match (near op (Eval.eval env other), value) with
          | Eval.I n, _ -> at env own xs (function Eval.A items when Array.length items > 0 && n >= 0L && n < 100L -> Eval.A (Array.init (Int64.to_int n) (fun i -> items.(i mod Array.length items))) | other -> other) value
          | _ -> value
        in
        match (a.e, b.e) with
        | Call ({ e = Global ("Array.length", _); _ }, [ xs ]), _ -> of_length op b xs
        | _, Call ({ e = Global ("Array.length", _); _ }, [ xs ]) -> of_length (turned op) a xs
        | _ -> if is_own b then near (turned op) (Eval.eval env a) else at env own a (fun _ -> near op (Eval.eval env b)) value)
    | _ -> value
  in
  (* Which parameter it is about stands in front of the limit. *)
  let one ((pattern : pattern), _) value = match pattern.p with PName own when List.exists (fun (_, (e : expr)) -> e.e = Local own) c.shown -> mended env own c.test value | _ -> value in
  Compare.within side (fun () -> List.map2 one f.params input)

(* A parameter that a broken condition compares with something becomes what it is compared with, or lies just beside it:
   for total = sum(parts) the sum. *)
let solved (side : Compare.side) (f : func) types (c : condition) input =
  let env = Eval.inside side.program f types input in
  let is_broken e = Eval.int (Eval.eval env e) = 0L in
  let place name = List.find_index (fun ((p : pattern), _) -> p.p = PName name) f.params in
  let one e =
    let ways =
      match e.e with
      | Compare (op, a, b) ->
          let from op a b = match a.e with Local name -> Option.to_list (Option.map (fun i -> (i, op, b)) (place name)) | _ -> [] in
          from op a b @ from (turned op) b a
      | _ -> []
    in
    match ways with
    | [] -> None
    | _ when not (is_broken e) -> None
    | _ ->
        let i, op, other = pick_from ways in
        let value = near op (Eval.eval env other) in
        Some (List.mapi (fun k old -> if k = i then value else old) input)
  in
  Compare.within side (fun () -> List.find_map one (Drawn.conjuncts c.test))

(* ---- one function ---- *)

type answer =
  | Refused of int (* by the condition with this number *)
  | Endless
  | Gave of Eval.value * int * bool (* how many promises were checked, and whether none is about this result *)
  | Stopped of string
  | Broken of Eval.value option * string

(* 9223372036854775807 + 1: nearly every function has such inputs, and nobody means them. Only at the end, as arithmetic and [..0..<n] say it: the words of
   an error of the program can say "too large" as well. *)
let is_large why =
  let is_impossible = List.mem "this cannot happen" (List.map String.trim (String.split_on_char ':' why)) in
  (not is_impossible)
  && List.exists
    (fun words -> String.ends_with ~suffix:words why)
    [ " does not fit into 64 bits"; "the result is too large for an F64"; " numbers is too large; to go through a range, hand it to map, fold or for directly" ]

(* For each function with promises, which tests reach it. Found out once for a program, since it goes through all that each test reaches. *)
let reaching : (program * (string, bool list) Hashtbl.t) option ref = ref None

let tests_of program =
  match !reaching with
  | Some (known, tests) when known == program -> tests
  | _ ->
      let promising = functions program and tests = Hashtbl.create 64 in
      let reached = List.map (fun test -> Places.reached program (Places.code_of_test test)) program.tests in
      List.iter (fun (f : func) -> Hashtbl.replace tests f.id (List.map (fun all -> Hashtbl.mem all f.id) reached)) promising;
      reaching := Some (program, tests);
      tests

let try_one program ~texts id =
  (* The same inputs each time, so that the same program gets the same answer. *)
  Random.init 1;
  Eval.seed := 1L;
  Compare.most_steps := !most_steps;
  let side = Compare.side program in
  let f = Hashtbl.find program.functions id in
  let types = Compare.types_of f and params = Compare.of_params f and result = Compare.of_result f in
  let work = ref 0 in
  let within ?visit todo = Fun.protect (fun () -> Compare.within ?visit side todo) ~finally:(fun () -> work := !work + !most_steps - max 0 !Compare.steps) in
  let reached = List.of_seq (Hashtbl.to_seq_keys (Places.reached_from program id)) in
  let ours id = match Hashtbl.find_opt program.functions id with Some f -> f.at.file <> "library" | None -> not (is_default id) in
  let pool = Compare.literals (List.concat_map (Compare.code_in program) (List.sort compare (List.filter ours reached))) in
  (* ---- opaque types ---- *)
  let known = needed_makers program ~texts f in
  let made : (string, Eval.value list) Hashtbl.t = Hashtbl.create 8 in
  (* prices.of(5), for a value that shows only Price(…) in other files. *)
  let origins : (string * Eval.value, string) Hashtbl.t = Hashtbl.create 64 in
  let source ty =
    match look ty with
    | Con (key, own) when Hashtbl.mem known key ->
        let { functions = all; constants } = Hashtbl.find known key in
        let size value = let text = Eval.show program ty value in (String.length text, text) in
        let make recent depth =
          if all = [] && constants = [] then raise (Nobody_makes key);
          let simple = List.filter (fun m -> not (List.mem key (List.concat_map (Compare.types_in program) (Compare.of_params m)))) all in
          let rec again n =
            if n = 0 then raise Compare.Too_deep;
            let i = below (List.length constants + List.length all) in
            if i < List.length constants || (constants <> [] && depth <= 0) then
              let id = pick_from constants in
              let value = within (fun () -> Eval.eval { program; vars = []; locals = []; stops_as = None } { e = Constant id; ty; pos = f.at }) in
              Hashtbl.replace origins (key, value) (Scope.title id);
              value
            else
            let (m : func) = pick_from (if (depth <= 0 || chance 40) && simple <> [] then simple else all) in
            (* Only the types that stand right behind the name of the type, as in Index k. The others are I64. *)
            let rec vars ty = match look ty with
              | Con (name, parts) when name = key -> List.concat (List.map2 (fun part ty -> match look part with Var name -> [ (name, ty) ] | _ -> []) parts own)
              | Con (_, parts) | Tuple parts -> List.concat_map vars parts
              | _ -> []
            in
            let vars = vars m.result in
            let vars = List.map (fun name -> (name, Option.value ~default:i64 (List.assoc_opt name vars))) m.types in
            let types = List.map snd vars in
            let arguments = List.map (fun (_, ty) -> Compare.draw side pool recent (min 2 (depth - 1)) (substitute vars ty)) m.params in
            let run () =
              let env = Eval.inside program m types arguments in
              if List.for_all (Eval.is_true env) m.requires then parts_like program key (substitute vars m.result) (Eval.func program m.id types arguments) else []
            in
            match within run with
            | [] -> again (n - 1)
            | found ->
                let value = pick_from found in
                if m.types = [] && not (Hashtbl.mem origins (key, value)) then Hashtbl.replace origins (key, value) (Compare.call_text side m.id arguments);
                Hashtbl.replace made key (value :: Option.value ~default:[] (Hashtbl.find_opt made key));
                value
            | exception (Eval.Stop _ | Compare.Enough | Stack_overflow) -> again (n - 1)
          in
          again 8
        in
        let below value =
          let largest = size value in
          let all = List.filter (fun other -> size other < largest) (Option.value ~default:[] (Hashtbl.find_opt made key)) in
          List.take 5 (List.sort_uniq (fun a b -> compare (size a) (size b)) all)
        in
        Some { Compare.make; below }
    | _ -> None
  in
  Compare.sources := source;
  (* ---- one input ---- *)
  let bare = { (within (fun () -> Eval.ready program id types)) with f = { f with ensures = [] } } in
  let requires = Array.of_list f.requires in
  let refusals = Array.make (max 1 (Array.length requires)) 0 in
  let own_words = List.map (fun { holds = c; _ } -> Eval.place program c.test.pos ^ c.words) f.ensures in
  (* The function calls itself with what it does not allow: then it is the caller at fault. The message has the place of the call, so a call that
     another function makes looks different. *)
  let calls_of_itself (f : func) =
    let owed (e : expr) (g : func) = List.map (fun (c : condition) -> Eval.place program e.pos ^ c.words) g.requires in
    let names (e : expr) = match e.e with Global (other, _) when other = f.id -> owed e f | Global (other, _) when other = smaller_id f.id -> owed e (Hashtbl.find program.functions other) | _ -> [] in
    List.sort_uniq compare (List.concat_map names (List.concat_map Places.all_of (Compare.code_of f)))
  in
  let own_calls = calls_of_itself f in
  let starts_with_one all why = List.exists (fun words -> String.starts_with ~prefix:words why) all in
  let ask ?visit input =
    (* A condition that stops says no, like one that is false: the caller owes that it can be worked out. *)
    let first = ref 0 in
    let refusal =
      let rec go env i = if i = Array.length requires then None else (first := i; if Eval.is_true env requires.(i) then go env (i + 1) else Some i) in
      match within (fun () -> go (Eval.inside program f types input) 0) with
      | answer -> answer
      | exception (Eval.Stop _ | Compare.Enough | Stack_overflow) -> Some !first
    in
    match refusal with
    | Some i -> Refused i
    | None -> (
        match within ?visit (fun () -> Eval.call program None bare id types input) with
        | exception Eval.Stop why -> if starts_with_one own_words why || starts_with_one own_calls why then Broken (None, why) else Stopped why
        | exception (Compare.Enough | Stack_overflow | Out_of_memory) -> Endless
        | value -> (
            let checked = ref 0 and is_silent = ref true in
            let one env ({ holds = c; _ } as promise) =
              Option.iter
                (fun env ->
                  incr checked;
                  is_silent := false;
                  try Eval.need env c (Eval.place program c.test.pos)
                  with Eval.Stop why when not (starts_with_one own_words why) ->
                    (* A number that gets too large only in the condition says nothing about the function. *)
                    if is_large why then decr checked
                    else Eval.stop "%s%s cannot be worked out: %s" (Eval.place program c.test.pos) c.words why)
                (Eval.is_about env promise value)
            in
            match within (fun () -> let env = Eval.inside program f types input in List.iter (one env) f.ensures) with
            | () -> Gave (value, !checked, !is_silent)
            | exception Eval.Stop why -> Broken (Some value, why)
            | exception (Compare.Enough | Stack_overflow | Out_of_memory) -> Endless))
  in
  let shrink is_wanted first answer =
    let left = ref 400 in
    let rec go input answer =
      let one_of i (ty, value) = List.map (fun other -> List.mapi (fun k x -> if k = i then other else x) input) (Compare.simpler side ty value) in
      (* A number that stands in several places, in all of them at once. *)
      let numbers = ref [] in
      let note ty (value : Eval.value) = (match value with I n when is_number ty && Int64.abs n > 2L && not (List.mem n !numbers) -> numbers := n :: !numbers | _ -> ()); None in
      List.iter2 (fun ty value -> ignore (rework program note ty value)) params input;
      let instead n m = List.map2 (rework program (fun ty value -> if is_number ty && value = Eval.I n then Some (Eval.I m) else None)) params input in
      let together = List.concat_map (fun n -> List.map (instead n) [ 0L; 1L; 2L ]) (List.take 10 !numbers) in
      let candidates = together @ Fitting.without program params input @ List.concat (List.mapi one_of (List.combine params input)) in
      let candidates = List.filter (( <> ) input) candidates in
      let good input = if !left <= 0 then None else (decr left; match ask input with answer when is_wanted answer -> Some (input, answer) | _ -> None | exception _ -> None) in
      match List.find_map good candidates with Some (input, answer) -> go input answer | None -> (input, answer)
    in
    go first answer
  in
  (* ---- all inputs ---- *)
  let tried = ref 0 and refused = ref 0 and endless = ref 0 and checked = ref 0 and stopped = ref 0 in
  let ended = ref 0 and silent = ref 0 and first_silent = ref None in
  let tags = Hashtbl.create 4 and first_stop = ref None and broken = ref None in
  let known_inputs = Hashtbl.create 256 in
  let with_result = ref [] and with_stop = ref [] and too_large = ref false and left_possible = ref (possible f) in
  (* Inputs that reached something new, and the ones that came closest to being allowed. *)
  let corpus = ref [||] and nearest = ref [||] and nearest_of = ref 0 in
  let reached_places = Bytes.make 65536 '0' and is_new = ref false in
  let visit (e : expr) =
    let i = ((e.pos.line * 211) + e.pos.col) land 65535 in
    if Bytes.unsafe_get reached_places i = '0' && e.pos.file <> "library" then (Bytes.unsafe_set reached_places i '1'; is_new := true)
  in
  (* Gives the condition that refused it. *)
  let one input =
    if Hashtbl.mem known_inputs input then None
    else (
      Hashtbl.replace known_inputs input ();
      is_new := false;
      let answer = ask ~visit input in
      (match answer with Refused _ | Endless -> () | _ -> incr tried);
      if !is_new then corpus := Array.append !corpus [| input |];
      (match answer with
      | Refused i ->
          incr refused;
          refusals.(i) <- refusals.(i) + 1;
          (* Of the ten in I64[0..=9] a requires n ≠ 0 leaves nine. *)
          if requires.(i).limit = None && !left_possible < 1000 then decr left_possible;
          if i > !nearest_of then (nearest := [||]; nearest_of := i);
          if i = !nearest_of && Array.length !nearest < 20 then nearest := Array.append !nearest [| input |]
      | Endless -> incr endless
      | Gave (value, n, is_silent) ->
          if is_silent then (incr silent; if !first_silent = None then first_silent := Some (input, answer));
          checked := !checked + n;
          incr ended;
          with_result := input :: !with_result;
          Hashtbl.replace tags (match value with C (tag, _) -> tag | _ -> -1) ()
      | Stopped why when is_large why -> too_large := true
      | Stopped why -> (with_stop := (input, why) :: !with_stop; incr stopped; if !first_stop = None then first_stop := Some (input, answer))
      | Broken _ -> broken := Some (input, answer));
      match answer with Refused i -> Some i | _ -> None)
  in
  let fresh () =
    let recent = Hashtbl.create 16 in
    fitted side params (List.map (Compare.draw side pool recent (1 + below 4)) params)
  in
  let changed input =
    let k = below (List.length input) in
    List.mapi (fun i (ty, value) -> if i = k then Compare.mutate side pool ty value else value) (List.combine params input)
  in
  (* An input that a condition refused, a little closer to what it asks for. *)
  let repaired i input =
    match below 10 with
    | 0 | 1 | 2 | 3 | 4 -> (
        match solved side f types requires.(i) input with
        | Some input -> input
        | None -> fitted side params input
        | exception (Eval.Stop _ | Compare.Enough | Stack_overflow) -> fitted side params input)
    | 5 | 6 -> fitted side params input
    | _ -> changed input
  in
  let next () =
    if params = [] then []
    else if !nearest <> [||] && !tried * 4 < !refused && chance 50 then repaired !nearest_of (Compare.pick !nearest)
    else if !corpus <> [||] && chance 40 then changed (Compare.pick !corpus)
    else if !endless > 3 && chance 80 then small program params (fresh ()) (* a function that counts down *)
    else fresh ()
  in
  let inside = List.filter (fun (c : condition) -> match c.limit with Some { inside = Some _; _ } -> true | _ -> false) f.requires in
  let next () = List.fold_left (kept_inside side f types) (next ()) inside in
  (* A change to a good input often breaks only one condition, so it is worth another try. *)
  let rec attempt more input = match one input with Some i when more > 0 -> attempt (more - 1) (repaired i input) | _ -> () in
  (* What the author's own tests hand over: a good line for a parser is hard to make up. Up to a quarter, so that there is room for others. *)
  Compare.most_steps := 10 * !most_steps;
  let reaching = Hashtbl.find_opt (tests_of program) id in
  let given = Compare.from_tests ?reaching side id in
  (* Spread over all of them, since a function that calls itself hands over 3000, 2999, 2998, ... *)
  let each = 1 + (List.length given * 4 / !wanted) in
  let given = List.filteri (fun i _ -> i mod each = 0) given in
  Compare.most_steps := !most_steps;
  List.iter (fun input -> if !broken = None then ignore (one input)) given;
  corpus := Array.append !corpus (Array.of_list given);
  endless := 0;
  let rounds = ref 0 in
  while !tried < !wanted && !rounds < !most_rounds && !work < !most_work && !endless < 20 && !broken = None do
    incr rounds;
    try attempt 2 (next ()) with Compare.Too_deep | Compare.Enough | Eval.Stop _ | Stack_overflow | Out_of_memory -> ()
  done;
  (* ---- what to say ---- *)
  let shorten = Compare.shorten 160 in
  let call input = Compare.call_text side id input in
  let lines (input, answer) =
    let gives = function Some value -> " gives " ^ shorten (Compare.value_text ~from:(Compare.from_of side id) side result value) | None -> "" in
    let from = Compare.from_of side id in
    let origin ((p : pattern), _) ty value =
      match (look ty, p.p) with
      | Con (key, _), PName name when hides_text program (Some from) ty ->
          Option.to_list (Option.map (fun text -> Printf.sprintf "with %s = %s" (List.hd (String.split_on_char '.' name)) text) (Hashtbl.find_opt origins (key, value)))
      | _ -> []
    in
    let origins = List.concat (List.map2 (fun param (ty, value) -> origin param ty value) f.params (List.combine params input)) in
    match answer with Gave (value, _, _) -> [ call input ^ gives (Some value) ] | Broken (value, why) -> ((call input ^ gives value) :: origins) @ [ why ] | Stopped why -> (call input :: origins) @ [ why ] | _ -> []
  in
  let is_broken = function Broken _ -> true | _ -> false and is_stop = function Stopped why -> not (is_large why) | _ -> false in
  (* A function below this one that got what it allows, and breaks its own `ensures` or calls itself with what it does not allow. Not one that takes a function:
     that one can be the mistake. *)
  let to_blame =
    let promises other =
      match Hashtbl.find_opt program.functions other with
      | Some g when other <> id && ours other && not (List.exists (fun (_, ty) -> Effects.holds_function program.types ty) g.params) ->
          (* An `ensures` that stops itself says only its line. *)
          let lines e = List.map (fun (e : expr) -> Eval.place program e.pos) (Places.all_of e) in
          let body = match the_body g with Some body -> lines body | None -> [] in
          let of_ensures = List.filter (fun line -> line <> "" && not (List.mem line body)) (List.concat_map (fun { holds = c; _ } -> lines c.test) g.ensures) in
          Some (other, List.map (fun { holds = c; _ } -> Eval.place program c.test.pos ^ c.words) g.ensures @ of_ensures @ calls_of_itself g)
      | _ -> None
    in
    let all = lazy (List.filter_map promises (List.sort compare reached)) in
    fun why -> Option.map fst (List.find_opt (fun (_, words) -> starts_with_one words why) (Lazy.force all))
  in
  let what_to_do small why =
    let own = snd (Syntax.split_name (snd (split_file id))) in
    (* Nobody calls these with a promise in hand: a `requires` is refused there. *)
    let is_called_from_outside = id = "main" || Scope.is_json own || Syntax.is_unnamed own in
    let ways = if id = "main" then "Write validates … else …, or give a result here." else if is_called_from_outside then "Give a result here, or let the type have a rule." else "For input from outside write validates … else …; or give a result here." in
    match to_blame why with
    | Some other -> Printf.sprintf "The mistake is in %s, which breaks its own promise." (Scope.title other)
    | None when is_called_from_outside -> Printf.sprintf "%d of %d inputs stop. %s" !stopped !tried ways
    | None -> (
        let mine = List.filter_map (fun (input, why) -> if to_blame why = None then Some input else None) !with_stop in
        (* The small one can stop for another reason than those that it was made of. *)
        let mine = if List.mem small mine then mine else small :: mine in
        match Lacking.proposal program f params ~stopped:mine ~ended:!with_result with
        | Some missing -> Printf.sprintf "requires %s would refuse %s, and no other. %s" (String.concat " ∧ " missing) (if List.length mine > 1 then Printf.sprintf "all %d inputs that stop" (List.length mine) else "it") ways
        | None -> Printf.sprintf "%d of %d inputs stop. Say in a requires what this function needs. %s" !stopped !tried ways)
  in
  let most = ref 0 in
  Array.iteri (fun i n -> if n > refusals.(!most) then most := i) refusals;
  let only =
    match (look result, List.of_seq (Hashtbl.to_seq_keys tags)) with
    | Con ("Option", _), [ 0 ] -> "None"
    | Con ("Result", _), [ 1 ] -> "Err"
    | _ -> ""
  in
  {
    id; cut_short = !work >= !most_work && !tried < !wanted; ended = !ended; tried = !tried; possible = !left_possible; refused = !refused; endless = !endless; only;
    because = (if requires = [||] then "" else 
      (* Without "take requires " or "nextDay wants " in front. *)
      let words = requires.(!most).words in
      let without before = if String.starts_with ~prefix:before words then Some (String.sub words (String.length before) (String.length words - String.length before)) else None in
      Option.value ~default:words (List.find_map without [ Scope.title id ^ " requires "; Scope.title id ^ " wants " ]));
    broken = (match !broken with Some (input, answer) -> lines (shrink is_broken input answer) | None -> []);
    unchecked = f.ensures <> [] && !checked = 0 && !ended > 0 && !broken = None;
    silent =
      (match !first_silent with
      | Some (input, answer) when !silent < !ended && List.exists (fun one -> one.line <> None) f.ensures ->
          let is_silent = function Gave (_, _, is_silent) -> is_silent | _ -> false in
          Some (!silent, String.concat "" (lines (shrink is_silent input answer)))
      | _ -> None);
    stops = Option.map (fun (input, answer) -> (let small = shrink is_stop input answer in (!stopped, lines small @ match snd small with Stopped why -> [ what_to_do (fst small) why ] | _ -> []))) !first_stop;
    too_large = !too_large;
  }

(* ---- all functions ---- *)

type outcome = Found of found | Not_tried of string (* and why not *)

(* In a process of its own, with a limit of memory if the system has that command and no lower one stands already: a list that doubles with each step
   takes all memory of the PC before anything here can count. *)
let limited work =
  ignore (Sys.command (Printf.sprintf "command -v prlimit > /dev/null && prlimit --pid %d --as=4294967296 2> /dev/null" (Unix.getpid ())));
  work ()

let work program ~texts (f : func) () =
  limited (fun () -> try Found (try_one program ~texts f.id) with Nobody_makes key -> Not_tried (Printf.sprintf "nothing with pub in its file gives %s" (plain key)))

(* Several at once, in this order. `seconds`: after so many no new one starts, but at least one is always tried. What is left out is not in the
   list. Whether a function is tried hangs on the clock, but not what is said about it. *)
let outcomes ?seconds ?(cores = min 8 (Domain.recommended_domain_count ())) program ~texts functions =
  let start = Unix.gettimeofday () in
  let is_over () = match seconds with Some most -> Unix.gettimeofday () -. start >= most | None -> false in
  (* A second of CPU for each, so that the last ones do not take long behind the end. *)
  let each = if seconds = None then 5 else 1 in
  let found = ref [] in
  let rec go running waiting =
    match waiting with
    | f :: rest when List.length running < cores && ((running = [] && !found = []) || not (is_over ())) -> go ((f, Compare.launch ~megabytes:256 each (work program ~texts f)) :: running) rest
    | _ when running = [] -> ()
    | _ ->
        let ready, _, _ = Unix.select (List.map (fun (_, (_, from)) -> from) running) [] [] (-1.0) in
        let ended, running = List.partition (fun (_, (_, from)) -> List.mem from ready) running in
        List.iter (fun (f, one) -> found := (f, Option.value ~default:(Not_tried "it takes too much time or memory") (Compare.collect one)) :: !found) ended;
        go running waiting
  in
  go [] functions;
  !found

(* ---- what is kept ---- *)

(* A test that calls the function, and whatever makes values for it, with random values. It never runs: its key (unchanged.ml) says whether
   something has changed that this function reaches. *)
let as_test program ~texts (f : func) =
  let makers = List.of_seq (Hashtbl.to_seq_values (needed_makers program ~texts f)) in
  let functions = List.sort_uniq (fun (a : func) (b : func) -> compare a.id b.id) (List.concat_map (fun all -> all.functions) makers) in
  let constant id = let ty = (Hashtbl.find program.constants id).ty in Bind ({ p = PAny; pty = ty }, { e = Constant id; ty; pos = f.at }) in
  let constants = List.map constant (List.sort_uniq compare (List.concat_map (fun all -> all.constants) makers)) in
  let one n (f : func) =
    let types = Compare.types_of f and params = Compare.of_params f in
    let draws = List.mapi (fun i ty -> (Printf.sprintf "tried.%d.%d" n i, ty)) params in
    let called = { e = Global (f.id, types); ty = Fun (params, Compare.of_result f); pos = f.at } in
    let call = { e = Call (called, List.map (fun (own, ty) -> { e = Local own; ty; pos = f.at }) draws); ty = Compare.of_result f; pos = f.at } in
    (List.map (fun (own, ty) -> (own, own, ty)) draws, Bind ({ p = PAny; pty = call.ty }, call))
  in
  let all = List.mapi one (f :: functions) in
  Property { name = f.id; draws = List.concat_map fst all; fitting = None; body = List.map snd all @ constants }

let version = "3"

(* The key of what was found out, from that of the test above and those of the tests that hand something over to this function. *)
let key program (f : func) own tests =
  let theirs = List.filter_map (fun (reaches, key) -> if reaches then Some key else None) (List.combine (Hashtbl.find (tests_of program) f.id) tests) in
  Option.map (fun own -> Unchanged.digest ("tried", version, own, theirs)) own

(* Only what says nothing has to be tried again. *)
let is_good = function Found found -> found.broken = [] && found.stops = None && found.tried > 0 && not (too_few found) | Not_tried _ -> false
let is_broken = function Found { broken = _ :: _; _ } | Found { stops = Some _; _ } -> true | _ -> false

(* Two more keys, only for the order. The code of the function itself: if it is not known, somebody has just changed it, or it broke a promise. And
   whether it was tried as it is now, though not enough: such a function must not take the time of the others again and again. *)
let own_key f = Some (Unchanged.digest ("tried itself", version, Compare.digest_of f))
let seen_key key = Option.map (fun key -> Unchanged.digest ("tried before", key)) key

let in_order functions =
  let known key = Unchanged.passed (List.map key functions) in
  let rank own seen = if not own then 0 else if not seen then 1 else 2 in
  let ranks = List.map2 rank (known (fun (f, _) -> own_key f)) (known (fun (_, key) -> seen_key key)) in
  List.map snd (List.stable_sort (fun (a, _) (b, _) -> Int.compare a b) (List.combine ranks functions))

let note functions outcomes =
  let one (f, key) =
    match List.find_opt (fun (other, _) -> other == f) outcomes with
    | None -> []
    | Some (_, outcome) -> [ (key, is_good outcome); (own_key f, not (is_broken outcome)); (seen_key key, true) ]
  in
  Unchanged.note (List.filter_map (fun (key, good) -> Option.map (fun key -> (key, good)) key) (List.concat_map one functions))

(* ---- what is shown ---- *)

let show ~unchanged outcomes =
  let title (f : func) = Scope.title f.id ^ match f.types with [] -> "" | types -> Printf.sprintf " (I64 for %s)" (String.concat ", " types) in
  let names all = String.concat ", " (List.map title (List.take 8 all)) ^ if List.length all > 8 then Printf.sprintf " and %d more" (List.length all - 8) else "" in
  let owner id = Scope.title id in
  let of_function (f, _) = f in
  let found = List.filter_map (fun (f, outcome) -> match outcome with Found found -> Some (f, found) | Not_tried _ -> None) outcomes in
  let few, enough = List.partition (fun (_, (found : found)) -> found.broken = [] && found.stops = None && (found.tried = 0 || too_few found)) found in
  let is_wrong (_, (found : found)) = found.broken <> [] and only_stops (_, (found : found)) = found.broken = [] && found.stops <> None in
  let stopping = List.filter only_stops found in
  let failed = List.filter is_wrong found @ stopping in
  let failure (_, (found : found)) =
    let lines =
      match (found.broken, found.stops) with
      | [], Some (_, lines) -> Printf.sprintf "FAILED %s stops for an input that its signature allows" (owner found.id) :: lines
      | broken, _ -> Printf.sprintf "FAILED what %s promises" (owner found.id) :: broken
    in
    String.concat "\n  " lines ^ "\n"
  in
  let note (_, (found : found)) =
    let only = if found.only <> "" && found.tried >= 20 && found.broken = [] then Printf.sprintf "%s gave %s for all %d inputs" (owner found.id) found.only found.tried else "" in
    let unchecked = if found.unchecked then "no result had what its ensures is about" else "" in
    let silent =
      match found.silent with
      | Some (n, example) when found.broken = [] -> Printf.sprintf "%s: its ensures has no line for %d of %d results, as in %s\n" (owner found.id) n found.ended example
      | _ -> ""
    in
    silent ^ match (only, unchecked) with "", "" -> "" | "", why -> Printf.sprintf "%s: %s\n" (owner found.id) why | only, "" -> only ^ "\n" | only, _ -> only ^ ", so its ensures was never checked\n"
  in
  let seldom ((f : func), (found : found)) =
    let not_tested = owner found.id ^ " is not tested by this: " in
    if found.tried > 0 && found.ended = 0 then
      Printf.sprintf "%sit stops for all %d inputs, since numbers get too large\n" not_tested found.tried
    else if found.endless > found.tried then
      Printf.sprintf "%sit takes too long for %d of %d inputs%s\n" not_tested found.endless (found.tried + found.endless) (if f.requires = [] then "" else " that its requires allows")
    else if found.refused > 0 then
      Printf.sprintf "%s%s of %d random inputs had %s\n" not_tested (if found.tried = 0 then "none" else "only " ^ string_of_int found.tried) (found.tried + found.refused) found.because
    else not_tested ^ "no values were found for its parameters\n"
  in
  let counts =
    match List.sort compare (List.map (fun (_, (found : found)) -> found.ended) (List.filter (fun one -> not (List.memq one failed)) enough)) with
    | [] -> ""
    | all -> let least = List.hd all and most = List.nth all (List.length all - 1) in Printf.sprintf " with %s inputs" (if least = most then string_of_int most else Printf.sprintf "%d to %d" least most)
  in
  let short = List.length (List.filter (fun (_, (found : found)) -> found.cut_short && found.broken = []) enough) in
  let counts = if short = 0 then counts else Printf.sprintf "%s (%d of them with fewer than %d, since they take long)" counts short !wanted in
  let words = if unchanged = 0 then "" else Printf.sprintf "; %d unchanged since they were kept" unchanged in
  let last =
    if enough <> [] then Printf.sprintf "promises of %s tried%s, %d broken%s\n" (names (List.map of_function enough)) counts (List.length failed - List.length stopping) (if stopping = [] then words else Printf.sprintf ", %d stopped%s" (List.length stopping) words)
    else if unchanged > 0 then Printf.sprintf "0 promises tried%s\n" words
    else ""
  in
  let left = List.filter_map (fun ((f : func), outcome) -> match outcome with Not_tried why -> Some (Printf.sprintf "%s (%s)" (owner f.id) why) | Found _ -> None) outcomes in
  let left = if left = [] then "" else Printf.sprintf "promises not tried: %s\n" (String.concat ", " (List.take 4 left) ^ if List.length left > 4 then Printf.sprintf " and %d more" (List.length left - 4) else "") in
  let large = List.filter_map (fun ((f, (found : found)) as one) -> if found.too_large && not (List.memq one failed) then Some f else None) enough in
  let large = if large = [] then "" else Printf.sprintf "numbers get too large for some inputs of %s; that is no failure\n" (names large) in
  String.concat "" (List.map failure failed @ List.map note enough @ List.map seldom few) ^ large ^ last ^ left

(* An edit should get its answer within a second. The suite says another number: on a busy PC a second function is not begun in this time. *)
let most_seconds = Option.value ~default:0.8 (Option.bind (Sys.getenv_opt "TESSERA_TRY_SECONDS") float_of_string_opt)

(* What the functions of a program promise, and whether it is kept. Each function with its key; None: always tried. `all`: also those that have not
   changed since they were good, and without an end. *)
let answer ?(seconds = most_seconds) ?cores ~all program ~texts functions =
  let known = if all then List.map (fun _ -> false) functions else Unchanged.passed (List.map snd functions) in
  let chosen = List.filter_map (fun (one, known) -> if known then None else Some one) (List.combine functions known) in
  let left_out, can_be = List.partition_map (fun ((f, _) as one) -> match obstacle program f with Some why -> Left (f, Not_tried why) | None -> Right one) chosen in
  (* Before each function gets a process of its own. *)
  if can_be <> [] then ignore (tests_of program);
  let tried = outcomes ?seconds:(if all then None else Some seconds) ?cores program ~texts (List.map fst (if all then can_be else in_order can_be)) in
  note can_be tried;
  let outcome (f, _) = Option.map (fun (_, outcome) -> (f, outcome)) (List.find_opt (fun (other, _) -> other == f) (tried @ left_out)) in
  let words = show ~unchanged:(List.length functions - List.length chosen) (List.filter_map outcome chosen) in
  let later = List.length can_be - List.length tried in
  let later = if later = 0 then "" else Printf.sprintf "promises of %d more functions not tried yet, to keep this short: the next tessera test goes on with them, --all tries all\n" later in
  (words ^ later, not (List.exists (fun (_, outcome) -> is_broken outcome) tried))
