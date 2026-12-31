(* A small value in place of the one for which a property failed, since people and agents read it to find their mistake.

   The program with the tests knows nothing about this: it only says which property failed and with which random numbers, so one that passes costs
   nothing more. The evaluator draws the same values again, in a process of its own, and tries smaller ones: Compare.simpler. *)

open Types
open Typed

(* Where these words begin in a text. *)
let find text words =
  let n = String.length words in
  let rec go i = if i + n > String.length text then None else if String.sub text i n = words then Some i else go (i + 1) in
  go 0

(* ---- limits ---- *)

(* Counted in steps of the evaluator and not on the clock, so that a busy PC finds the same. *)
let most_for_one = 2_000_000
let most_tries = 1000
let least_for_one = 100_000

(* For all properties of a run together. Behind that, values are shown as they were drawn. *)
let most_for_all = 10_000_000

(* ---- what happened ---- *)

type outcome =
  | Holds
  | Fails of string list (* what the test says *)
  | Stops of string
  | Unknown (* it takes too much *)

(* Without what hangs on the values: `line 3: # × # does not fit into # bits`. Two stops with the same words are the same mistake. *)
let kind why =
  let cut = match find why ", but " with Some i -> String.sub why 0 i | None -> why in
  let out = Buffer.create 64 and n = String.length cut in
  let is_digit i = i < n && '0' <= cut.[i] && cut.[i] <= '9' in
  let rec text i = if i >= n then n else if cut.[i] = '\\' then text (i + 2) else if cut.[i] = '"' then i + 1 else text (i + 1) in
  let rec number i = if is_digit i || (i < n && cut.[i] = '.' && is_digit (i + 1)) then number (i + 1) else i in
  (* The place in front keeps its number. *)
  let rec go i =
    if i < n then
      if cut.[i] = '"' then (Buffer.add_char out '"'; go (text (i + 1)))
      else if is_digit i || (cut.[i] = '-' && is_digit (i + 1)) then (Buffer.add_char out '#'; go (number (i + 1)))
      else (Buffer.add_char out cut.[i]; go (i + 1))
  in
  let front = match find cut ": " with Some i -> i | None -> 0 in
  Buffer.add_string out (String.sub cut 0 front);
  go front;
  Buffer.contents out

(* The same assert, or the same stop at the same place. Else it is another mistake than the one that was found. *)
let same a b =
  let place = function first :: _ -> ( match find first "this does not hold" with Some i -> String.sub first 0 i | None -> first) | [] -> "" in
  match (a, b) with Fails a, Fails b -> place a = place b | Stops a, Stops b -> kind a = kind b | _ -> false

(* ---- several values together ---- *)

(* Values that fail only together: one that stands in several places is changed in all of them, and of arrays that are equally long the same items go. *)
let together side types input =
  let counts = Hashtbl.create 16 and order = ref [] in
  let note ty (value : Eval.value) =
    (match value with
    | I _ | S _ | F _ when look ty <> bool ->
        let key = (look ty, value) in
        if not (Hashtbl.mem counts key) then order := key :: !order;
        Hashtbl.replace counts key (1 + Option.value ~default:0 (Hashtbl.find_opt counts key))
    | _ -> ());
    None
  in
  List.iter2 (fun ty value -> ignore (Compare.rework side.Compare.program note ty value)) types input;
  let several = List.filter (fun key -> Hashtbl.find counts key > 1) (List.rev !order) in
  let instead (ty, value) other = List.map2 (Compare.rework side.program (fun at found -> if found = value && look at = ty then Some other else None)) types input in
  let equal = List.concat_map (fun ((ty, value) as key) -> List.map (instead key) (Compare.simpler side ty value)) (List.take 10 several) in
  Fitting.without side.program types input @ equal

(* ---- one property ---- *)

(* Why a value may be larger than it has to be. *)
let too_slow = "not made smaller: one run takes too long"
let cut_short = "not made smaller any further: the search for smaller values has an end"
let used_up = "not made smaller: the properties above took too long"

(* The lines below FAILED "…", and the steps that it took. None: the evaluator does not find what the program found. *)
let lines ?(first_run = most_for_one) program ~round ~seed ~budget test =
  match test with
  | Row _ | Block _ -> None
  | Property { draws; fitting; body; _ } -> (
      let side = Compare.side program in
      let types = List.map (fun (_, _, ty) -> Compare.closed ty) draws in
      let used = ref 0 in
      let within most work =
        Compare.most_steps := most;
        Fun.protect (fun () -> Compare.within side work) ~finally:(fun () -> used := !used + most - max 0 !Compare.steps)
      in
      let property = within most_for_one (fun () -> Eval.try_property program ~draws ~body) in
      (* These values or some close to them that keep the lengths and limits behind the `for`: with one item less in the xs of [n], those of [2 × n] have two less. *)
      let fitted =
        match fitting with
        | None -> fun ~was:_ input -> Some input
        | Some fitting ->
            let fits, number = Eval.is_fitting program draws fitting in
            (* `was`: the values before, which kept all of it. *)
            let rec near ~was input (bounds : bounds) ty (value : Eval.value) : Eval.value =
              let part i = Option.fold ~none:(fun _ value -> value) ~some:(near ~was input) (List.assoc_opt i bounds.parts) in
              let value =
                match bounds.between with
                | None -> value
                | Some (low, high) -> (
                    let has = Fitting.number [| value |] (Rules.measure program.types (Derived.local (Rules.numbered 0) ty)) in
                    let from = number low input in
                    let within = Fitting.nearest.within from (Option.map (fun high -> number high input) high) in
                    (* A set of 276 and 279 behind a = 275 has two items behind a = 3 as well: 4 and 7. *)
                    let count = if within has = has then has else within (try Fitting.checked Add from (Fitting.checked Sub has (number low was)) with Fitting.No_number -> has) in
                    match value with _ when count = has -> value | I _ -> I count | _ -> Fitting.resized program Fitting.nearest ty value count)
              in
              match (look ty, value) with
              | Con ("Array", [ item ]), A items -> A (Array.map (part 0 item) items)
              | Tuple types, P values -> P (List.mapi (fun i (ty, value) -> part i ty value) (List.combine types values))
              | _ when bounds.parts = [] -> value
              | Con ("Option", [ item ]), C (1, [ value ]) -> C (1, [ part 0 item value ])
              | Con ("Result", ([ _; _ ] as types)), C (tag, [ value ]) -> C (tag, [ part tag (List.nth types tag) value ])
              | Con ("Set", [ item ]), P [ dict ] -> Eval.func program "Set.from" [ item ] [ A (Array.of_list (List.map (fun (key, _) -> part 0 item key) (Eval.pairs dict))) ]
              | Con ("Dict", [ key; value ]), dict ->
                  Eval.func program "Dict.from" [ key; value ] [ A (Array.of_list (List.map (fun (k, v) -> Eval.P [ part 0 key k; part 1 value v ]) (Eval.pairs dict))) ]
              | _ -> value
            in
            let change ~was input k = List.mapi (fun i (ty, value) -> if i = k then near ~was input (List.nth fitting.bounds i) ty value else value) (List.combine types input) in
            let each = List.mapi (fun i _ -> i) types in
            fun ~was input ->
              let work () = let input = if fits input then input else List.fold_left (change ~was) input (each @ each) in if fits input then Some input else None in
              try within least_for_one work with Fitting.No_number | Compare.Enough | Eval.Stop _ | Stack_overflow | Out_of_memory -> None
      in
      let ask most input =
        match within most (fun () -> property input) with
        | [] -> Holds
        | reasons -> Fails reasons
        | exception Eval.Stop why -> Stops why
        | exception (Compare.Enough | Stack_overflow | Out_of_memory) -> Unknown
      in
      let say outcome input =
        let shown = within least_for_one (fun () -> Eval.with_values program ~draws ~body input) in
        match outcome with Fails reasons -> reasons @ shown | Stops why -> ("stopped: " ^ why) :: shown | Holds | Unknown -> shown
      in
      Eval.seed := seed;
      match within most_for_one (fun () -> Eval.draw_values program draws fitting round) with
      | exception (Compare.Enough | Eval.Stop _ | Stack_overflow | Out_of_memory) -> None
      | first -> (
          let answer = if budget = 0 then Unknown else ask first_run first in
          match answer with
          | Holds -> None
          | Unknown -> Some (`Drawn (say answer first @ [ (if budget = 0 then used_up else too_slow) ]), !used)
          | _ ->
              (* About what a hundred runs like the first one cost. *)
              let each = (4 * !used) + 2000 in
              let most = min budget (max least_for_one (min most_for_one (100 * !used))) in
              let tried = Hashtbl.create 64 in
              Hashtbl.replace tried (Marshal.to_string first []) ();
              (* Goes on behind what was left out last, and ends when nothing in a whole round is any good. *)
              let rec go input answer from =
                let all = Array.of_list (candidates input) in
                let n = Array.length all in
                let rec next k =
                  if k = n then (input, answer, [])
                  else if !used >= most || Hashtbl.length tried > most_tries then (input, answer, [ cut_short ])
                  else
                    let i = (from + k) mod n in
                    match fitted ~was:input all.(i) with
                    | Some smaller when not (Hashtbl.mem tried (Marshal.to_string smaller [])) ->
                        Hashtbl.replace tried (Marshal.to_string smaller []) ();
                        let found = ask each smaller in
                        if same answer found then go smaller found i else next (k + 1)
                    | _ -> next (k + 1)
                in
                next 0
              and candidates input =
                together side types input @ List.filter_map (function Eval.P input -> Some input | _ -> None) (Compare.simpler side (Tuple types) (P input))
              in
              let input, answer, note = go first answer 0 in
              Some (`Made_smaller (say answer input @ note), !used)))

(* Never for longer than a second or two, whatever goes wrong. *)
let apart program ~round ~seed ~budget test =
  let work budget () = try lines program ~round ~seed ~budget test with _ -> None in
  let ask budget = Option.join (Compare.apart 1 (work budget)) in
  match ask budget with
  | Some _ as found -> found
  | None when budget = 0 -> None
  | None -> Option.map (function `Drawn all, used -> (`Drawn (List.map (fun line -> if line = used_up then too_slow else line) all), used) | found -> found) (ask 0)

(* ---- the output of the tests ---- *)

(* The program puts lines around what it says of a property: \001 with the numbers of the test and the round and its random numbers, and \002 at the end. What
   stands between them is said better here. The rest goes through as it comes. *)
let pass_on ?(way = fun ~said:_ _ -> []) program tests from =
  let left = ref most_for_all and is_first = ref true in
  let better mark said =
    match Scanf.sscanf mark "\001%d %d %Ld%!" (fun i round seed -> (List.nth_opt tests i, round, seed)) with
    | exception (Scanf.Scan_failure _ | Failure _ | End_of_file) -> said
    | None, _, _ -> said
    (* Neither draws anything. Of the first test that fails, and only of that: how its value came about. *)
    | Some ((Row _ | Block _) as test), _, _ ->
        let show = !is_first in
        is_first := false;
        let own = List.map (fun line -> if String.starts_with ~prefix:"  " line then String.sub line 2 (String.length line - 2) else line) (List.tl said) in
        (* A stop names its line. *)
        if show && not (List.exists (String.starts_with ~prefix:"stopped: ") own) then said @ List.map (( ^ ) "  ") (way ~said:own test) else said
    | Some test, round, seed -> (
        is_first := false;
        let stops = List.exists (String.starts_with ~prefix:"  stopped: ") said in
        let put all = List.hd said :: List.map (fun line -> "  " ^ line) all in
        match (apart program ~round ~seed ~budget:(max 0 !left) test, said) with
        | None, _ | _, [] -> said
        | Some (`Made_smaller all, used), _ -> left := !left - used; put all
        (* The evaluator did not get to the end: what the program said, and behind a stop the values as they were. *)
        | Some (`Drawn all, used), _ -> left := !left - used; 
            let all = if stops then all else [ List.nth all (List.length all - 1) ] in
            said @ List.map (fun line -> "  " ^ line) all)
  in
  let buffer = Bytes.create 65536 and rest = ref "" and inside = ref None in
  let line text =
    match !inside with
    | None when String.starts_with ~prefix:"\001" text -> inside := Some (text, [])
    | None -> print_string text; print_char '\n'
    | Some (mark, said) when text = "\002" -> inside := None; List.iter print_endline (better mark (List.rev said))
    | Some (mark, said) -> inside := Some (mark, text :: said)
  in
  let rec go () =
    match Unix.read from buffer 0 (Bytes.length buffer) with
    | 0 -> ()
    | n ->
        let all = String.split_on_char '\n' (!rest ^ Bytes.sub_string buffer 0 n) in
        let last = List.length all - 1 in
        List.iteri (fun i text -> if i < last then line text else rest := text) all;
        flush stdout;
        go ()
    | exception Unix.Unix_error (EINTR, _, _) -> go ()
  in
  go ();
  (* Somebody has ended the program. *)
  Option.iter (fun (_, said) -> List.iter print_endline (List.rev said)) !inside;
  print_string !rest;
  flush stdout
