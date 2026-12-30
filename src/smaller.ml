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
  let lengths = List.filter_map (function Eval.A items when Array.length items > 0 -> Some (Array.length items) | _ -> None) input in
  let without n i = List.map (function Eval.A items when Array.length items = n -> Eval.A (Array.of_list (List.filteri (fun k _ -> k <> i) (Array.to_list items))) | value -> value) input in
  let pairs = List.filter (fun n -> n < 40 && List.length (List.filter (( = ) n) lengths) > 1) (List.sort_uniq compare lengths) in
  List.concat_map (fun n -> List.init n (without n)) pairs @ equal

(* ---- one property ---- *)

(* Why a value may be larger than it has to be. *)
let too_slow = "not made smaller: one run takes too long"
let cut_short = "not made smaller any further: the runs take too long"
let used_up = "not made smaller: the properties above took too long"

(* The lines below FAILED "…", and the steps that it took. None: the evaluator does not find what the program found. *)
let lines ?(first_run = most_for_one) program ~round ~seed ~budget test =
  match test with
  | Row _ | Block _ -> None
  | Property { draws; body; _ } -> (
      let side = Compare.side program in
      let types = List.map (fun (_, _, ty) -> Compare.closed ty) draws in
      let used = ref 0 in
      let within most work =
        Compare.most_steps := most;
        Fun.protect (fun () -> Compare.within side work) ~finally:(fun () -> used := !used + most - max 0 !Compare.steps)
      in
      let property = within most_for_one (fun () -> Eval.try_property program ~draws ~body) in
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
      match within most_for_one (fun () -> Eval.draw_values program ~round draws) with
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
                    let key = Marshal.to_string all.(i) [] in
                    if Hashtbl.mem tried key then next (k + 1)
                    else (
                      Hashtbl.replace tried key ();
                      let found = ask each all.(i) in
                      if same answer found then go all.(i) found i else next (k + 1))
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
let pass_on program tests from =
  let left = ref most_for_all in
  let better mark said =
    match Scanf.sscanf mark "\001%d %d %Ld%!" (fun i round seed -> (List.nth_opt tests i, round, seed)) with
    | exception (Scanf.Scan_failure _ | Failure _ | End_of_file) -> said
    | None, _, _ -> said
    | Some test, round, seed -> (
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
