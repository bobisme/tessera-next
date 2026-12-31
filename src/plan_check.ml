(* Checks the memory plan: that every hold is given back or handed on once, on each way through a function, and that nobody looks at an object that may be gone.
   A second opinion on memory.ml, so it uses nothing of that file. It reads only what clif.ml gets, and each function says which parameters it takes over.

   Each way through a function counts the holds of each object. Making one, taking it over and `Dup` give a hold; `Drop`, handing on, storing and returning use one up.
   At the end of a function all counts are 0, and where two ways meet they are the same: so each place is looked at once, however many ways lead there.
   An object without a hold of its own may be used while the object that it was read from is alive. What the caller lends and what stands in the
   program itself always is. A hand-over uses up the hold, so what was read from the old object is gone with it: that is all that writing in place asks for.

   A way is left out only if a fact excludes it that holds on all ways that lead there. Where nobody can know, a generous answer decides only whether a word may be 0, and
   never what is looked at.

   What it cannot know, or believes:
   - what clif.ml and the runtime promise (backend/runtime/holds.txt), and that an index is good.
   - whether two tests always agree. Then it refuses a good program.
   - whether an object has the words that it is read with, unless it was made in the same function and no ways have met since. Also whether they are those of the case that
     was tested. And whether an array has numbers or objects, wherever it was made (bn-j5m6).
   - whether an object is a text where the runtime wants one.
   - what a function value takes, and what is in an array: so whether a number is right there. And whether a number that a stop names as its place is a text.
   - whether a word that is an object in some cases and 0 in others is there. It needs a test of the first number of its value, or, among parameters, of any number in front of
     it. Nobody knows which case has the word, nor how many cases there are: behind a test for 0 and one for 1, where both ways have met again and a third one has stopped,
     it still counts as an object. See also `is_perhaps_never`.
   - whether a variable was bound on this way or on another one, if it is a number or somebody else holds it. clif.ml fails there.
   After a stop nothing is counted: the program ends there. *)

open Core

(* Off in the build of a user. ./check turns it on. *)
let on = ref (Sys.getenv_opt "TESSERA_CHECK_PLAN" = Some "1")

exception Wrong of string

let () = Printexc.register_printer (function Wrong why -> Some why | _ -> None)

(* ---- what the runtime promises: backend/runtime/holds.txt ---- *)

type argument = Takes | Lends | Place | Kept | Is_number | Takes_any | Takes_marked | Lends_any | By_clif
type promise = { arguments : argument list; gives_object : bool }

(* None: no plan may call it. A line is read when somebody asks for its function: all of them were half of what the checker costs a small program. *)
let read_promises text =
  let found = Hashtbl.create 128 in
  let argument = function
    | "takes" -> Takes | "lends" -> Lends | "place" -> Place | "kept" -> Kept | "number" -> Is_number | "takes_any" -> Takes_any | "takes_marked" -> Takes_marked | "lends_any" -> Lends_any | "by_clif" -> By_clif
    | other -> failwith ("backend/runtime/holds.txt: what is " ^ other ^ "?")
  in
  let promise line =
    match List.rev (List.tl (List.filter (( <> ) "") (String.split_on_char ' ' line))) with
    | [ "not_in_plans" ] -> None
    | (("new" | "number") as gives) :: "→" :: before -> Some { arguments = List.rev_map argument before; gives_object = gives = "new" }
    | _ -> failwith ("backend/runtime/holds.txt: " ^ line)
  in
  let add line = if line <> "" && line.[0] <> '#' then Hashtbl.add found (String.sub line 0 (Option.value ~default:(String.length line) (String.index_opt line ' '))) (lazy (promise line)) in
  List.iter add (String.split_on_char '\n' text);
  found

let promises = lazy (read_promises Runtime_holds.text)

(* ---- values ---- *)

(* A value is the number of an object, or one of these. A 0 can stand for an object that is not there, in a word that another case has no use for. Behind these come numbers that
   stand in the plan as such: records and cases that are not made leave tests of them behind, and what could never run need not be right. *)
let number = -1
let zero = -2
let middle = -0x1_0000_0000
let constant n = if n = 0L then zero else if Int64.abs n < 0x8000_0000L && n <> Int64.min_int then middle - Int64.to_int n else number
let known x = if x = zero then Some 0 else if abs (x - middle) < 0x8000_0000 then Some (middle - x) else None
let is_number x = x < 0 && x <> zero

(* And behind these the numbers that nobody knows, each with a name of its own: see `numbers`. *)
let first_unknown = min_int / 2

(* Where an object comes from: from another one, with its number, or one of these. *)
let nowhere_else = -1 (* it was made or taken over here, and lives as long as somebody has a hold *)
let always = -2 (* lent by the caller, or part of the program *)
let in_program = -3 (* the second, in `from`: nobody has to count it, so it can also travel as a number *)

type thing = {
  from : int;
  also : int; (* where two ways met: from both, so both have to be alive. Else `always` *)
  zero_too : bool; (* two ways met, and it was a 0 on one of them *)
  room : int; (* 0, or: not an object but the memory of one with so many words, from Open *)
  made : bool array; (* which words of it are objects, if it was made in this function. Else, or if that is not known: empty *)
  mutable beside : int list; (* only with zero_too: the numbers that came in front of it, one of which says whether it is there *)
  mutable variable : int; (* the first one that had it, or -1 *)
  mutable seen : int; (* the last question that came here: see `is_alive` *)
}

module Counts = Map.Make (Int)

(* What the tests on a way have left of a number. *)
type fact = One_of of int list | None_of of int list
type facts = fact Counts.t (* by number *)

type state = {
  held : int Counts.t; (* by object, only those that are not 0 *)
  facts : facts; (* on all ways that lead here. Only these say that something never happens *)
  for_zeros : facts; (* the same, but without the ways that perhaps never are: see `is_perhaps_never` *)
  same : int Counts.t; (* two numbers that a test has found to be the same, each by the other *)
}

(* Tests on the way to a place, the last one first, and how they went. *)
type way = (exp * bool) list

type signature = { func : func; takes : bool array }

type t = {
  functions : (string, signature) Hashtbl.t;
  kinds : kind Table.t; (* what clif.ml takes each variable for *)
  mutable self : func;
  (* Of the variables, by number: the value, and in which function it was set. One pair for all functions, since making tables was a third of the work here. *)
  mutable values : int array;
  mutable set_in : int array;
  mutable now : int; (* the number of this function *)
  labels : (state * way) option ref Table.t; (* how the first jump came there *)
  (* Of each unknown number which ones it can be, if that is known, and what was known on the ways that gave this one. *)
  mutable numbers : (int * facts) list array;
  mutable unknown : int; (* so many of them are in use *)
  words_of : int Table.t; (* the words of objects that somebody read: reading one again gives the same object *)
  mutable things : thing array;
  mutable count : int;
  mutable question : int;
}

(* `Gives`: its words, and the holds behind it. `Never`: nothing goes on behind it. *)
type flow = Never | Gives of int list * state

let value_of t v = if v < Array.length t.values && t.set_in.(v) = t.now then Some t.values.(v) else None

let set_value t v x =
  let n = Array.length t.values in
  if v >= n then (
    let more = Array.make (max 1024 (v + 1)) 0 in
    t.values <- Array.append t.values more;
    t.set_in <- Array.append t.set_in more);
  t.values.(v) <- x;
  t.set_in.(v) <- t.now

(* ---- what a refusal says ---- *)

(* A test as `tessera core` shows it, in one line. *)
let shown e =
  let text = print { name = ""; params = []; results = []; body = e } in
  let lines = List.filter (( <> ) "") (List.map String.trim (List.tl (String.split_on_char '\n' text))) in
  let text = String.concat "; " lines in
  if String.length text > 200 then String.sub text 0 200 ^ " …" else text

let most_steps = 12

let refuse t (way : way) format =
  let say rule =
    let one (test, went) = Printf.sprintf "\n    %s: %s" (if went then "yes" else "no") (shown test) in
    let left_out = List.length way - most_steps in
    let steps = List.rev_map one (List.take most_steps way) in
    let steps = if left_out > 0 then Printf.sprintf "\n    … %d tests before" left_out :: steps else steps in
    raise (Wrong (Printf.sprintf "in %s: %s\n  the way there:%s" t.self.name rule (if way = [] then " no tests" else String.concat "" steps)))
  in
  Printf.ksprintf say format

let name t x =
  if x = zero then "0" else if x < 0 then "a number"
  else match t.things.(x).variable with -1 -> "an object without a name" | v -> Printf.sprintf "v%d" v

(* ---- objects and their holds ---- *)

let nothing = { from = nowhere_else; also = always; zero_too = false; room = 0; made = [||]; beside = []; variable = -1; seen = 0 }

let add t thing =
  if t.count = Array.length t.things then t.things <- Array.append t.things (Array.make t.count nothing);
  t.things.(t.count) <- thing;
  t.count <- t.count + 1;
  t.count - 1

let holds state x = match Counts.find_opt x state.held with Some n -> n | None -> 0
let set state x n = { state with held = (if n = 0 then Counts.remove x state.held else Counts.add x n state.held) }

(* Each object is asked once for a question, however many ways lead back to it. *)
let is_alive t counts x =
  t.question <- t.question + 1;
  let rec go x =
    x = always || x = in_program
    || x <> nowhere_else
       && (let thing = t.things.(x) in
           thing.seen = t.question || (thing.seen <- t.question; thing.from <= always && thing.also = always || Counts.mem x counts.held || (go thing.from && go thing.also)))
  in
  go x

let no_memory t way x = if t.things.(x).room > 0 then refuse t way "%s is free memory, but it is used as an object" (name t x)

let use t way counts x =
  if x >= 0 then (
    no_memory t way x;
    if not (is_alive t counts x) then refuse t way "%s is used, but this way has no hold of it, and what it was read from may be gone" (name t x))

(* One hold less. `how`: what happens to it. *)
let hand t way counts x how =
  if x < 0 then counts
  else (
    no_memory t way x;
    match holds counts x with
    | 0 -> refuse t way "%s is %s, but this way has no hold of it to give" (name t x) how
    | n -> set counts x (n - 1))

(* A new one with one hold. *)
let make ?(room = 0) ?(zero_too = false) ?(made = [||]) t counts =
  let x = add t { nothing with room; zero_too; made } in
  (x, set counts x 1)

let is_forever t x = t.things.(x).from <= always && t.things.(x).also = always
let of_program ?(made = [||]) t = add t { nothing with from = in_program; made }
let read_from ?(zero_too = false) t x = add t { nothing with zero_too; from = (if is_forever t x then t.things.(x).from else x) }

let read_once t x i read =
  let key = (x lsl 20) + i in
  match Table.find_opt t.words_of key with
  | Some known -> known
  | None ->
      let word = read () in
      Table.replace t.words_of key word;
      word

let word_of t x i = read_once t x i (fun () -> read_from t x)

(* ---- what tests say of numbers ---- *)

(* A value that comes in words has the number of its case in one of them. Where ways meet, each brings a number and a 0 for the words that its case does not have.
   So whoever forgets the numbers looks at that 0 where a test has excluded it. *)

let unknown_number t can_be =
  if t.unknown = Array.length t.numbers then t.numbers <- Array.append t.numbers (Array.make (max 256 t.unknown) []);
  t.numbers.(t.unknown) <- can_be;
  t.unknown <- t.unknown + 1;
  first_unknown - (t.unknown - 1)

let can_be t x = if x <= first_unknown then t.numbers.(first_unknown - x) else []

let without some = List.filter (fun n -> not (List.mem n some))
let all_of a b = if a = b then a else List.sort_uniq Int.compare (a @ b)

(* What is known where two ways meet. *)
let either a b =
  let one _ a b =
    match (a, b) with
    | Some (One_of a), Some (One_of b) -> Some (One_of (all_of a b))
    | Some (None_of a), Some (None_of b) -> Some (None_of (without (without b a) a))
    | Some (One_of a), Some (None_of b) | Some (None_of b), Some (One_of a) -> Some (None_of (without a b))
    | _ -> None
  in
  if a == b then a else Counts.merge one a b

let both a b =
  let one _ a b =
    match (a, b) with
    | One_of a, One_of b -> Some (One_of (List.filter (fun n -> List.mem n b) a))
    | One_of a, None_of b | None_of b, One_of a -> Some (One_of (without b a))
    | None_of a, None_of b -> Some (None_of (all_of a b))
  in
  if a == b then a else Counts.union one a b

let most_numbers = 32

let one_number t here there a b =
  let ways state x = match known x with Some n -> [ (n, state.facts) ] | None -> can_be t x in
  match (ways here a, ways there b) with
  | [], _ | _, [] -> number
  | a, b when List.length a + List.length b > most_numbers -> number
  | a, b ->
      let add all (n, facts) = match List.assoc_opt n all with None -> (n, facts) :: all | Some others -> (n, either facts others) :: List.remove_assoc n all in
      unknown_number t (List.fold_left add a b)

(* Behind a test that only these numbers in `x` pass. `only`: it asks for this one; `but`: for all others. None: no number passes, so nothing comes this way. *)
let facts_behind t facts x ?only ?but passes =
  let left fact = Some (Counts.add x fact facts) in
  match (known x, Counts.find_opt x facts, can_be t x) with
  | Some n, _, _ -> if passes n then Some facts else None
  | None, Some (One_of all), [] -> ( match List.filter passes all with [] -> None | rest -> left (One_of rest))
  | None, before, [] -> (
      let others = match before with Some (None_of others) -> others | _ -> [] in
      match (only, but) with
      | Some n, _ -> if List.mem n others then None else left (One_of [ n ])
      | None, Some n when List.length others < most_numbers -> left (None_of (all_of others [ n ]))
      | _ -> Some facts)
  | None, before, ways -> (
      let is_left n = match before with Some (One_of left) -> List.mem n left | Some (None_of others) -> not (List.mem n others) | None -> true in
      let ways = List.filter (fun (n, _) -> is_left n) ways in
      match List.filter (fun (n, _) -> passes n) ways with
      | [] -> None
      | rest when List.compare_lengths rest ways = 0 -> Some facts
      (* So it came on one of these ways, and what was known there is so. *)
      | (_, first) :: others as rest ->
          let there = List.fold_left (fun facts (_, other) -> either facts other) first others in
          Some (Counts.add x (One_of (List.map fst rest)) (both facts there)))

let assume t state x ?only ?but passes =
  let behind facts =
    match (facts_behind t facts x ?only ?but passes, Counts.find_opt x state.same) with
    | Some facts, Some other -> facts_behind t facts other ?only ?but passes
    | facts, _ -> facts
  in
  match behind state.facts with
  | None -> None
  | Some facts -> Some { state with facts; for_zeros = (if state.for_zeros == state.facts then facts else Option.value ~default:facts (behind state.for_zeros)) }

let comparison : op -> (int -> int -> bool) option = function
  | IEqual -> Some ( = ) | INotEqual -> Some ( <> ) | ILess -> Some ( < ) | ILessEqual -> Some ( <= )
  | _ -> None

(* Has a test on this way excluded a number that `x` could be? *)
let is_narrowed t state x =
  match Counts.find_opt x state.for_zeros with
  | None | Some (None_of []) -> false
  | Some (None_of _) -> true
  | Some (One_of left) -> ( match can_be t x with [] -> true | all -> List.compare_lengths left all < 0)

(* A word that a case may not have is an object only behind a test of its number. *)
let may_be_zero t state x = x >= 0 && t.things.(x).zero_too && not (List.exists (is_narrowed t state) t.things.(x).beside)

(* A number that is none of 0, 1, … up to some other one: perhaps the type has no more cases, which no plan says, and nothing ever comes this way. It is looked at like any other.
   But where it meets another way, a word that a test has shown to be there on that one is not in doubt again. *)
let is_perhaps_never state = Counts.exists (fun _ fact -> match fact with None_of (_ :: _ :: _ as others) -> others = List.init (List.length others) Fun.id | _ -> false) state.facts

let known_on_both a b =
  if a.facts == b.facts && a.for_zeros == b.for_zeros && a.same == b.same then a
  else
    let same = if a.same == b.same then a.same else Counts.merge (fun _ a b -> if a = b then a else None) a.same b.same in
    let facts = either a.facts b.facts in
    let for_zeros =
      match (is_perhaps_never a, is_perhaps_never b) with
      | true, false -> b.for_zeros
      | false, true -> a.for_zeros
      | _ -> if a.for_zeros == a.facts && b.for_zeros == b.facts then facts else either a.for_zeros b.for_zeros
    in
    { a with facts; for_zeros; same }

(* The number of a case is its first word. Of an object that was made here it is known. *)
let the_case = 0xf_ffff
let case_of t x = read_once t x the_case (fun () -> unknown_number t [])
let note_case t x = function first :: _ when is_number first && first <> number || first = zero -> Table.replace t.words_of ((x lsl 20) + the_case) first | _ -> ()

(* ---- variables ---- *)

let kind_name = function Raw -> "a number" | Ref -> "an object" | Maybe -> "an object or 0"

(* clif.ml counts only what it takes for an object, and looks for a 0 only where that says so. Later a test may have shown that the object is there, which nobody
   knows here: so only the first one who gets it has to say so. *)
let fits t state x kind =
  if is_number x then kind = Raw
  else if x = zero then kind <> Ref
  else
    if may_be_zero t state x then kind = Maybe else kind <> Raw || t.things.(x).from = in_program

let bind t way state v x =
  if value_of t v <> None then refuse t way "v%d gets a value a second time" v;
  let x = if x = number then unknown_number t [] else x in
  (match Table.find t.kinds v with
  | kind when fits t state x kind -> ()
  | kind -> refuse t way "v%d gets %s, but clif.ml takes it for %s" v (if x >= 0 && t.things.(x).zero_too then "an object or 0" else if x >= 0 then "an object" else name t x) (kind_name kind)
  | exception Not_found -> refuse t way "nobody knows what v%d is" v);
  if x >= 0 && t.things.(x).variable < 0 then t.things.(x).variable <- v;
  set_value t v x

(* Several at once. Flat gives a value in words as its numbers, the one of its case first, and then its objects. `one_value`: else they are parameters, and nobody knows
   where a value begins. *)
let bind_all ?(one_value = false) t way state vs words =
  let one (numbers, was_object) v x =
    bind t way state v x;
    let x = t.values.(v) in
    if x < 0 && Table.find t.kinds v = Raw then ((if was_object then [ x ] else if one_value && numbers <> [] then numbers else x :: numbers), false)
    else (
      if x >= 0 && t.things.(x).zero_too then t.things.(x).beside <- numbers @ t.things.(x).beside;
      (numbers, true))
  in
  ignore (List.fold_left2 one ([], false) vs words)

let look t way v = if v < Array.length t.values && t.set_in.(v) = t.now then t.values.(v) else refuse t way "v%d is used where it has no value" v

(* ---- where two ways meet ---- *)

(* `other_way`: the way that came first is told too. *)
let same_counts t way other_way a b =
  if not (a.held == b.held || Counts.equal Int.equal a.held b.held) then (
    let differs _ n m = if n = m then None else Some (Option.value ~default:0 n, Option.value ~default:0 m) in
    let x, (n, m) = Counts.min_binding (Counts.merge differs a.held b.held) in
    let other = match other_way with (test, went) :: _ -> Printf.sprintf " (last test there: %s: %s)" (if went then "yes" else "no") (shown test) | [] -> "" in
    refuse t way "two ways meet, and %s has %d holds on this one but %d on the other%s" (name t x) m n other);
  known_on_both a b

(* Two values of one word become one. *)
let one_of_both t way here there a b =
  if a = b then a
  else if a < 0 && b < 0 then one_number t here there a b
  else if is_number a || is_number b then refuse t way "two ways meet with one value, which is an object on one of them (%s) and a number on the other" (name t (max a b))
  else (
    let zero_on state x = x < 0 || may_be_zero t state x in
    let origin x = if x < 0 then in_program else (no_memory t way x; if is_forever t x then t.things.(x).from else x) in
    let from = origin a and also = origin b in
    (* `also` says only that there is nothing more. *)
    let from, also =
      if also > always then if from > always then (from, also) else (also, always)
      else if from = in_program then (also, always)
      else (from, always)
    in
    add t { nothing with from; also; zero_too = zero_on here a || zero_on there b })

(* Each word of the value is one object here and another one there, and may have a hold that comes along. That is so if one side has one more hold of an object than the
   other: the word that has it here takes it, and with it one of what this word is there, and so on until both sides are the same.
   In (a, b) here and (b, a) there both sides are the same already, and the words take the holds too. *)
let meet t way first second =
  match (first, second) with
  | Never, other | other, Never -> other
  | Gives (a, here), Gives (b, there) ->
      if List.compare_lengths a b <> 0 then refuse t way "two ways meet with %d and with %d words" (List.length a) (List.length b);
      let words = List.map2 (fun a b -> (a, b, one_of_both t way here there a b)) a b in
      let result = List.map (fun (_, _, x) -> x) words in
      let differ = List.filter (fun (a, b, _) -> a <> b && (a >= 0 || b >= 0)) words in
      if differ = [] || (here.held == there.held && List.compare_length_with differ 1 = 0) then Gives (result, same_counts t way [] here there)
      else
        let more x here there = x >= 0 && holds here x > holds there x in
        let rec settle open_ here there =
          let wants (a, b, _) = more a here there || more b there here in
          let both (a, b, _) = (a < 0 || more a here there) && (b < 0 || more b there here) in
          match (List.find_opt both open_, List.find_opt wants open_) with
          | None, None ->
              let objects side = List.sort Int.compare (List.filter (fun x -> x >= 0) (List.map side open_)) in
              let from = objects (fun (a, _, _) -> a) in
              if from = objects (fun (_, b, _) -> b) && List.for_all (fun x -> holds here x >= List.length (List.filter (( = ) x) from)) from then
                let move counts =
                  let counts = List.fold_left (fun counts x -> set counts x (holds counts x - 1)) counts from in
                  List.fold_left (fun counts (_, _, x) -> if x >= 0 then set counts x 1 else counts) counts open_
                in
                (move here, move there)
              else (here, there)
          | Some word, _ | None, Some word ->
              let a, b, x = word in
              let take own counts = if own < 0 then counts else match holds counts own with
                | 0 -> refuse t way "two ways meet with one value: on one of them it has a hold, but %s has none on the other" (name t own)
                | n -> set counts own (n - 1)
              in
              settle (List.filter (fun other -> other != word) open_) (set (take a here) x 1) (set (take b there) x 1)
        in
        let here, there = settle differ here there in
        Gives (result, same_counts t way [] here there)

(* ---- the end of a function ---- *)

let ended t way counts values =
  let results = t.self.results in
  if List.compare_lengths values results <> 0 then refuse t way "%d words are returned, not %d" (List.length values) (List.length results);
  let one counts x kind =
    if not (fits t counts x kind) then refuse t way "%s is returned as %s" (name t x) (kind_name kind);
    hand t way counts x "returned"
  in
  let left = List.fold_left2 one counts values results in
  match Counts.min_binding_opt left.held with
  (* Each way through a function comes here by itself. *)
  | Some (x, n) -> refuse t way "the function ends, and %s still has %d %s that nobody gives back" (name t x) n (if n = 1 then "hold" else "holds")
  | None -> Never

(* ---- calls ---- *)

let function_named t way f = match Hashtbl.find_opt t.functions f with Some known -> known | None -> refuse t way "there is no function %s" f

(* Whoever calls a function value does not know which function it is. So that one takes over all objects, itself first, and gives one word. The runtime calls the other sort,
   which takes over nothing. *)
let by_address t way f ~along =
  let { func; takes } = function_named t way f in
  if is_for_the_runtime f then (
    if along then refuse t way "%s is for the runtime, but takes values along" f)
  else (
    (match func.params with (_, Ref) :: _ when List.length func.results = 1 -> () | _ -> refuse t way "%s is called by its address, but does not get itself first and give one word" f);
    List.iteri (fun i (v, kind) -> if is_object kind && not takes.(i) then refuse t way "%s is called by its address, but does not take over v%d" f v) func.params)

(* First what is handed over, then what is lent: whoever takes over an object may free it, and everything in it, before looking at the others. *)
let hand_all t way counts values ~to_ takes =
  let counts = List.fold_left2 (fun counts x takes -> if takes then hand t way counts x ("handed to " ^ to_) else counts) counts values takes in
  List.iter2 (fun x takes -> if not takes then use t way counts x) values takes;
  counts

let result t counts = function
  | Raw -> (number, counts)
  | (Ref | Maybe) as kind -> make t counts ~zero_too:(kind = Maybe)

(* ---- one way after the other ---- *)

(* In front of the first word of an object stands one word, or two if it has more than 23. Memory comes in steps of 16 bytes (memory.rs). *)
let fits_into ~room words =
  let front words = if words > 23 then 2 else 1 in
  let steps words = (words + front words + 1) / 2 in
  front words = front room && steps words <= steps room

(* `last`: what this gives is what the function gives. *)
let rec walk ?(last = false) t (way : way) counts e : flow =
  match e with
  | Let (v, a, b) -> (
      match walk t way counts a with
      | Never -> Never
      | Gives ([ x ], counts) -> bind t way counts v x; walk ~last t way counts b
      | Gives (words, _) -> refuse t way "v%d gets %d words" v (List.length words))
  | Many (vs, a, b) -> (
      match walk t way counts a with
      | Never -> Never
      | Gives (words, _) when List.compare_lengths vs words <> 0 -> refuse t way "%d variables get %d words" (List.length vs) (List.length words)
      | Gives (words, counts) -> bind_all ~one_value:true t way counts vs words; walk ~last t way counts b)
  | If (test, a, b) ->
      let yes, no = tested t way counts test in
      let side went e = function None -> Never | Some counts -> walk ~last t ((test, went) :: way) counts e in
      let first = side true a yes in
      meet t way first (side false b no)
  | Block (label, a, b) -> (
      let jumped = ref None in
      Table.replace t.labels label jumped;
      let first = walk ~last t way counts a in
      Table.remove t.labels label;
      match !jumped with
      | None -> first
      | Some (counts, way_there) -> meet t way first (walk ~last t way_there counts b))
  | Dup (v, e) -> walk ~last t way (dup t way counts v) e
  | Drop (v, e) -> walk ~last t way (drop t way counts v) e
  | Release (m, e) -> walk ~last t way (free t way counts m "released") e
  | Open (v, layout, parts, memory, e) -> walk ~last t way (opened t way counts v layout parts memory) e
  | Return a -> walk ~last:true t way counts a
  (* The second time it returns at once, with a hold of its own. The first time one hold stays with the program. *)
  | Once (_, a, kind) ->
      if t.self.results <> [ kind ] || kind = Maybe then refuse t way "a constant is worked out once, but as something else than the function gives";
      if not (Counts.is_empty counts.held) then refuse t way "a constant is worked out once, and %s has a hold in front of that" (name t (fst (Counts.min_binding counts.held)));
      walk ~last:true t way counts a
  | e -> ( match step t way counts e with Gives (words, counts) when last -> ended t way counts words | flow -> flow)

and dup t way counts v =
  let x = look t way v in
  use t way counts x;
  if Table.find t.kinds v = Raw then refuse t way "v%d is a number, but gets a hold" v;
  if x < 0 then counts else set counts x (holds counts x + 1)

and drop t way counts v =
  let x = look t way v in
  if Table.find t.kinds v = Raw then refuse t way "v%d is a number, but gives a hold back" v;
  hand t way counts x "dropped"

(* How it goes on if the test says yes, and if it says no. None: that never happens. *)
and tested t way counts test =
  let both a b = match (a, b) with None, other | other, None -> other | Some a, Some b -> Some (same_counts t way [] a b) in
  let from side went test = function None -> (None, None) | Some counts -> tested t ((side, went) :: way) counts test in
  let plain () =
    match walk t way counts test with
    | Never -> (None, None)
    | Gives (word, counts) -> (
        numbers t way word "a test";
        match known (List.hd word) with Some 0 -> (None, Some counts) | Some _ -> (Some counts, None) | None -> (Some counts, Some counts))
  in
  match test with
  | Op (op, [ ((Var _ | Int _) as a); ((Var _ | Int _) as b) ]) when comparison op <> None -> (
      let value = function Var v -> look t way v | Int n -> constant n | _ -> number in
      let x = value a and y = value b in
      numbers t way [ x; y ] "an operand";
      let compare = Option.get (comparison op) in
      let against x n passes =
        let if_ equal = if op = equal then Some n else None in
        let equal = if_ IEqual and other = if_ INotEqual in
        (assume t counts x ?only:equal ?but:other passes, assume t counts x ?only:other ?but:equal (fun m -> not (passes m)))
      in
      match (known x, known y) with
      | _, Some n when x <> number -> against x n (fun m -> compare m n)
      | Some n, _ when y <> number -> against y n (fun m -> compare n m)
      | _ when op = IEqual && x <> number && y <> number -> (Some { counts with same = Counts.add x y (Counts.add y x counts.same) }, Some counts)
      | _ -> (Some counts, Some counts))
  | If (first, a, b) ->
      let yes, no = tested t way counts first in
      let a_yes, a_no = from first true a yes in
      let b_yes, b_no = from first false b no in
      (both a_yes b_yes, both a_no b_no)
  | Let (v, a, b) -> (
      match walk t way counts a with
      | Never -> (None, None)
      | Gives ([ x ], counts) -> bind t way counts v x; tested t way counts b
      | Gives (words, _) -> refuse t way "v%d gets %d words" v (List.length words))
  | Dup (v, e) -> tested t way (dup t way counts v) e
  | Drop (v, e) -> tested t way (drop t way counts v) e
  | _ -> plain ()

and opened t way counts v layout parts memory =
  let x = look t way v in
  an_object t way counts x;
  fits_layout t way x layout;
  let counts = hand t way counts x "taken apart" in
  let part (last, counts) (i, own) =
    if i <= last || i >= layout.size then refuse t way "word %d of v%d is taken out twice, or is not there" i v;
    if layout.refs.(i) then (
      let word = word_of t x i in
      bind t way counts own word;
      (i, set counts word (holds counts word + 1)))
    else (bind t way counts own number; (i, counts))
  in
  let _, counts = List.fold_left part (-1, counts) (List.sort (fun (a, _) (b, _) -> Int.compare a b) parts) in
  match memory with
  | None -> counts
  | Some m ->
      let x, counts = make ~room:layout.size t counts in
      t.things.(x).variable <- m;
      if value_of t m <> None then refuse t way "v%d gets a value a second time" m;
      set_value t m x;
      counts

and step t way counts e =
  match e with
  | Var v -> Gives ([ look t way v ], counts)
  | Int n -> Gives ([ constant n ], counts)
  | Str _ | Message _ -> Gives ([ of_program t ], counts)
  | Plain n ->
      let x = of_program t in
      note_case t x [ constant (Int64.of_int n) ];
      Gives ([ x ], counts)
  | Fixed x ->
      fixed t way x;
      let is_object = function Number _ -> false | _ -> true in
      let value = function Number n -> constant n | Fields all -> of_program t ~made:(Array.of_list (List.map is_object all)) | _ -> of_program t in
      let made = value x in
      (match x with Bare n -> note_case t made [ constant (Int64.of_int n) ] | Fields (first :: _) -> note_case t made [ value first ] | _ -> ());
      Gives ([ made ], counts)
  | Closure (f, [], _) -> by_address t way f ~along:false; Gives ([ of_program t ], counts)
  | Words es -> all t way counts es (fun words counts -> Gives (words, counts))
  | Jump label ->
      (match Table.find_opt t.labels label with
      | None -> refuse t way "there is no L%d" label
      | Some ({ contents = None } as jumped) -> jumped := Some (counts, way)
      | Some ({ contents = Some (before, way_before) } as jumped) -> jumped := Some (same_counts t way way_before before counts, way_before));
      Never
  | Stop _ -> Never
  | StopNumbers (place, a, _, b, _) ->
      all t way counts [ place; a; b ] (fun values counts ->
          place_of t way counts (List.hd values);
          numbers t way (List.tl values) "a number in a message";
          Never)
  | Call (f, es, _) ->
      all t way counts es (fun values counts ->
          let { func; takes } = function_named t way f in
          if List.compare_lengths values func.params <> 0 then refuse t way "%s gets %d values, not %d" f (List.length values) (List.length func.params);
          List.iter2 (fun x (v, kind) -> if not (fits t counts x kind) then refuse t way "%s gets %s for v%d, which is %s there" f (name t x) v (kind_name kind)) values func.params;
          let counts = hand_all t way counts values ~to_:f (Array.to_list takes) in
          let give (found, counts) kind = let x, counts = result t counts kind in (x :: found, counts) in
          let found, counts = List.fold_left give ([], counts) func.results in
          Gives (List.rev found, counts))
  | Runtime (f, es, _) -> all t way counts es (fun values counts -> all_there t way counts es values; runtime_call t way counts f values)
  | Apply (f, es, kind, _) ->
      all t way counts (f :: es) (fun values counts ->
          if List.hd values < 0 then refuse t way "%s is called" (name t (List.hd values));
          all_there t way counts (f :: es) values;
          let counts = hand_all t way counts values ~to_:"a function value" (List.map (fun _ -> true) values) in
          let x, counts = result t counts kind in
          Gives ([ x ], counts))
  | Closure (f, es, _) ->
      by_address t way f ~along:true;
      stored ~code:true t way counts es "a function value"
  | Object (_, es, _) -> stored t way counts es "an object"
  | Reuse (m, es, _) -> (
      match stored t way counts es "an object" with
      | Never -> Never
      | Gives (made, counts) ->
          let room = t.things.(memory_of t way m).room in
          if not (fits_into ~room (List.length es)) then refuse t way "an object of %d words is made in the memory of one with %d" (List.length es) room;
          Gives (made, free t way counts m "used for another object"))
  | Array (es, flag, _) ->
      all t way counts es (fun values counts ->
          let is_right x = if flag = 0 then x < 0 else x >= 0 in
          (match List.find_opt (fun x -> not (is_right x)) values with
          | Some x -> refuse t way "%s is put into an array of %s" (name t x) (if flag = 0 then "numbers" else "objects")
          | None -> ());
          all_there t way counts es values;
          let counts = List.fold_left (fun counts x -> hand t way counts x "put into an array") counts values in
          let x, counts = make t counts in
          Gives ([ x ], counts))
  | Join (es, _) ->
      all t way counts es (fun values counts ->
          List.iter (fun x -> an_object t way counts x; use t way counts x) values;
          let x, counts = make t counts in
          Gives ([ x ], counts))
  | Tag a -> part_of t way counts a (case_of t)
  | Length a -> part_of t way counts a (fun _ -> number)
  | Part (a, i, layout) ->
      if i >= layout.size then refuse t way "word %d is read of an object with %d" i layout.size;
      part_of t way counts a (fun x -> fits_layout t way x layout; if layout.refs.(i) then word_of t x i else number)
  | Item (a, i, kind) -> indexed t way counts a i (fun x -> if is_object kind then read_from t x ~zero_too:(kind = Maybe) else number)
  | Byte (a, i) -> indexed t way counts a i (fun _ -> number)
  | Op (_, es) ->
      all t way counts es (fun values counts ->
          numbers t way values "an operand";
          Gives ([ number ], counts))
  | Checked (_, a, b, place) ->
      all t way counts [ a; b; place ] (fun values counts ->
          numbers t way (List.take 2 values) "an operand";
          place_of t way counts (List.nth values 2);
          Gives ([ number ], counts))
  | Finite (a, place) ->
      all t way counts [ a; place ] (fun values counts ->
          numbers t way (List.take 1 values) "an operand";
          place_of t way counts (List.nth values 1);
          Gives ([ number ], counts))
  | Let _ | Many _ | If _ | Block _ | Dup _ | Drop _ | Release _ | Open _ | Return _ | Once _ -> walk t way counts e
  | Sure _ | Case _ -> refuse t way "a step in front of the plan is still in it"

(* From left to right. *)
and all t way counts es k =
  let rec go found counts = function
    | [] -> k (List.rev found) counts
    | Var v :: rest -> go (look t way v :: found) counts rest
    | e :: rest -> (
        match walk t way counts e with
        | Never -> Never
        | Gives ([ x ], counts) -> go (x :: found) counts rest
        | Gives (words, _) -> refuse t way "a value of %d words stands where one belongs" (List.length words))
  in
  go [] counts es

and numbers t way values what = List.iter (fun x -> if x >= 0 then refuse t way "%s is an object, but stands where %s belongs" (name t x) what) values
and an_object t way state x =
  if x < 0 then refuse t way "%s stands where an object belongs" (name t x);
  if may_be_zero t state x then refuse t way "%s may be 0, but stands where an object belongs" (name t x)

(* What goes where nobody looks for a 0. A 0 may stand there as a number, but not as an object that is not there. *)
and all_there t way state es values =
  let one e x =
    match e with
    | Var v when x = zero && Table.find t.kinds v <> Raw -> refuse t way "v%d is 0, but goes where nobody looks for that" v
    | _ -> if x >= 0 then an_object t way state x
  in
  List.iter2 one es values

(* What a stop names is alive: a text of the program, mostly. A function may get it as a number, so nobody knows more of it there. *)
and place_of t way counts x =
  if not (is_number x) then (
    an_object t way counts x;
    use t way counts x)

and part_of t way counts a give =
  all t way counts [ a ] (fun values counts ->
      let x = List.hd values in
      an_object t way counts x;
      use t way counts x;
      Gives ([ give x ], counts))

and indexed t way counts a i give =
  all t way counts [ a; i ] (fun values counts ->
      let x = List.hd values in
      numbers t way (List.tl values) "an index";
      an_object t way counts x;
      use t way counts x;
      Gives ([ give x ], counts))

(* The marks in the object say what happens to its words, and the layout says it where it is taken apart. *)
and fits_layout t way x layout =
  let made = t.things.(x).made in
  if made <> [||] && made <> layout.refs then refuse t way "%s was made with other words than it is read with here" (name t x)

(* clif.ml marks which words of the new object are objects, and takes everything but a variable for a number. *)
and stored ?(code = false) t way counts es what =
  all t way counts es (fun values counts ->
      List.iter2 (fun e x -> match e with Var _ -> () | _ -> if x >= 0 then refuse t way "an object that is no variable is put into %s, so clif.ml takes it for a number" what) es values;
      all_there t way counts es values;
      let counts = List.fold_left (fun counts x -> hand t way counts x ("put into " ^ what)) counts values in
      let marks = List.map (function Var v -> is_object (Table.find t.kinds v) | _ -> false) es in
      let x, counts = make t counts ~made:(Array.of_list (if code then false :: marks else marks)) in
      if not code then note_case t x values;
      Gives ([ x ], counts))

and memory_of t way m =
  let x = look t way m in
  if x < 0 || t.things.(x).room = 0 then refuse t way "v%d is used as free memory, but it is %s" m (if x < 0 then name t x else "an object");
  x

and free t way counts m how =
  let x = memory_of t way m in
  if holds counts x <> 1 then refuse t way "the memory v%d is %s a second time" m how;
  set counts x 0

and runtime_call t way counts f values =
  match Hashtbl.find_opt (Lazy.force promises) f with
  | None -> refuse t way "backend/runtime/holds.txt does not say what tes_%s does with its arguments" f
  | Some (lazy None) -> refuse t way "a plan calls tes_%s, which is only for clif.ml" f
  | Some (lazy (Some { arguments; gives_object })) ->
      let arguments = List.filter (( <> ) By_clif) arguments in
      if List.compare_lengths values arguments <> 0 then refuse t way "tes_%s gets %d values, not %d" f (List.length values) (List.length arguments);
      let a_number x = numbers t way [ x ] ("a number for tes_" ^ f) in
      let rec fit = function
        | (x, Takes_marked) :: ((mark, _) :: _ as rest) ->
            (match known mark with
            | Some 0 -> a_number x
            | Some _ -> an_object t way counts x
            | None -> refuse t way "nobody knows what tells tes_%s whether it gets an object" f);
            fit rest
        | (x, one) :: rest ->
            (match one with
            | Is_number -> a_number x
            | Place -> place_of t way counts x
            | Kept -> if x < 0 || t.things.(x).from <> in_program then refuse t way "%s is no text of the program, but tes_%s keeps it" (name t x) f
            | (Takes_any | Lends_any) when x < 0 -> ()
            | _ -> an_object t way counts x);
            fit rest
        | [] -> ()
      in
      fit (List.combine values arguments);
      let counts = hand_all t way counts values ~to_:("tes_" ^ f) (List.map (fun one -> one = Takes || one = Takes_any || one = Takes_marked) arguments) in
      if f = "stop" then Never
      else
        let x, counts = result t counts (if gives_object then Ref else Raw) in
        Gives ([ x ], counts)

and fixed t way = function
  | Function f -> by_address t way f ~along:false
  | Fields all -> List.iter (fixed t way) all
  | Items (all, flag) ->
      if List.exists (function Number _ -> flag <> 0 | _ -> flag = 0) all then refuse t way "a constant array has other items than its mark says";
      List.iter (fixed t way) all
  | Number _ | Text _ | Bare _ -> ()

let one t { func; takes } =
  t.self <- func;
  t.now <- t.now + 1;
  t.count <- 0;
  t.unknown <- 0;
  Table.reset t.words_of;
  Table.reset t.labels;
  if Array.length takes <> List.length func.params then refuse t [] "it has %d parameters, but says of %d whether it takes them over" (List.length func.params) (Array.length takes);
  if is_for_the_runtime func.name && Array.exists Fun.id takes then refuse t [] "the runtime calls it, and keeps what it gives, but it takes something over";
  let param (counts, i) (_, kind) =
    let zero_too = kind = Maybe in
    let x, counts = if kind = Raw then (number, counts) else if takes.(i) then make t counts ~zero_too else (add t { nothing with from = always; zero_too }, counts) in
    ((counts, i + 1), x)
  in
  let (counts, _), values = List.fold_left_map param ({ held = Counts.empty; facts = Counts.empty; for_zeros = Counts.empty; same = Counts.empty }, 0) func.params in
  bind_all t [] counts (List.map fst func.params) values;
  ignore (walk ~last:true t [] counts func.body)

(* What is wrong, the first fault of each function. `modes`: which parameters each function says it takes over. *)
let faults (functions, kinds, (modes : (string, bool array) Hashtbl.t)) =
  let known = Hashtbl.create 256 in
  let all = List.map (fun (func : func) -> { func; takes = Option.value ~default:[||] (Hashtbl.find_opt modes func.name) }) functions in
  List.iter (fun one -> Hashtbl.replace known one.func.name one) all;
  let self = { name = ""; params = []; results = []; body = Int 0L } in
  let t =
    { functions = known; kinds; self; values = [||]; set_in = [||]; now = 0; words_of = Table.create 64; labels = Table.create 8; numbers = [||]; unknown = 0; things = Array.make 256 nothing; count = 0; question = 0 }
  in
  List.filter_map (fun func -> match one t func with () -> None | exception Wrong why -> Some why) all

let check plan =
  match faults plan with
  | [] -> ()
  | first :: others ->
      let more = if others = [] then "" else Printf.sprintf "\n  and %d more functions with such a fault" (List.length others) in
      raise
        (Wrong
           (Printf.sprintf
              "the memory plan is wrong; this is a mistake in the compiler, not in the program\n  %s%s\n\
              \  To report it: the files of the program, all of this message, and what TESSERA_CHECK_PLAN=0 tessera core FILE prints, where the names v1, v2, … stand." first more))
