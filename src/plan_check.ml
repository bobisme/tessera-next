(* Checks the memory plan: that every hold is given back or handed on once, on each way through a function, and that nobody looks at an object that may be gone.
   A second opinion on memory.ml, so it uses nothing of that file. It reads only what clif.ml gets, and each function says which parameters it takes over.

   Each way through a function counts the holds of each object. Making one, taking it over and `Dup` give a hold; `Drop`, handing on, storing and returning use one up.
   At the end of a function all counts are 0, and where two ways meet they are the same: so each place is looked at once, however many ways lead there.
   An object without a hold of its own may be used while the object that it was read from is alive. What the caller lends and what stands in the
   program itself always is. A hand-over uses up the hold, so what was read from the old object is gone with it: that is all that writing in place asks for.

   A way is left out only if a fact excludes it that holds on all ways that lead there. Flat says which shapes a case can have that travels as its words: which numbers go with
   which objects, and which words are 0 then. That is a claim like all others: wherever such a value is made, its words have to fit one of its shapes. Behind that a test leaves
   some of them, and a word that may be 0 is an object if all that are left have it.
   The shapes say too as which layouts the program opens each word that is an object. So a word is opened or read only where all shapes that are left have this layout, and an object that was
   made here, or that another value speaks of, goes only where it may be opened as what it is.

   Where a pass took a piece out, the plan has a mark that says why (`Core.because`). The reason has to be true there, by the same facts and shapes. A mark uses nothing, and one in a
   place that nothing reaches is right. Whether anything is gone without a mark is asked in lost.ml.
   A mark can also have the read that gave a variable its value (`Left_out`), where nothing but marks asks for that one any more. Behind it marks may name the variable, and nobody else, since no
   code gives it a value. What is known of a word stays true when its object is gone: whatever is written into that memory is another object here.

   What it cannot know, or believes:
   - whether a test is itself wrong, and whether code was moved to a wrong place. Only the random programs find that, by what they print. That goes for a test too that a pass has
     worked out wrongly before it made the mark, as `2 = 3` to 1: the mark then speaks of the 1 that stands there, and that is what it says.
   - whether the arm that a mark has as lost is the right one, or stayed while the other went. `Core.arms` decides it by the reason, for all passes, and nobody looks again.
   - whether the piece that a mark calls lost belonged to the number that it names, and of `Is_not` whether the value is `found`: only that it can be, and that it is not `asked`.
   - what clif.ml and the runtime promise (backend/runtime/holds.txt), and that an index is good.
   - whether two tests always agree. Then it refuses a good program.
   - whether an object has the words that it is read with, unless it was made in the same function and no ways have met since, or is a word of a case that travels as its words. Of such a word it
     believes the table where Flat does not know all layouts, and where an object goes into a value that was read from another one, or came from a call or from outside: nobody knows what it is.
   - as what an object is opened that was there before the value it went into, or is a word of another object: it stays what it was, and what the value says of it is not asked. Only when it
     goes in it has to fit.
   - whether it is another type with the same words. For the memory it is the same.
   - whether an array has numbers or objects, wherever it was made, and what its items are (bn-j5m6).
   - whether an object is a text where the runtime wants one, or an array in one case and a text in another.
   - what a function value takes, and what is in an array: so whether a number is right there. And whether a number that a stop names as its place is a text.
   - whether an object has as many cases as `Tag` says. That comes from the type, as a layout does. Only a case that is made or asked for as one that there cannot be is refused.
   - what hangs together in more than `most_boxes` ways. Then it refuses a good program. First it forgets only as what words may be opened whose case nobody can test any more.
     Many numbers that hang on the same case (`x ← if a = 0 then 1 else 2`, 800 times) stay in one group, which costs the square of how many there are: 1.5 seconds.
     Two types with many cases each in one value have the product of them as shapes: with 60 cases 2 seconds, with 90 it is 9. Three types: 0.2 seconds with 20 cases each, 3 with 32, 7.5 with 38.
   - that a hold may belong to another name on each way: `if a = 0 {0, 0} else {1, x}`, and then the new word is dropped and `x` never. Where the word is 0 nothing happens, but it
     refuses that. No plan does it.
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
let middle = -0x1000_0000_0000_0000

(* Facts, and values that are known, have a number as an int, which is one bit too short, and values need room for others beside it. So each of the largest ones gets a stand-in from
   `first_large` on: two different numbers never look the same, and `less` and `shown_number` know what it stands for. *)
let first_large = 0x800_0000_0000_0000
let large = ref [||]

let int_of n =
  if Int64.compare n (Int64.of_int first_large) < 0 && Int64.compare n (Int64.of_int (-first_large)) > 0 then Int64.to_int n
  else
    match Array.find_index (Int64.equal n) !large with
    | Some i -> first_large + i
    | None -> large := Array.append !large [| n |]; first_large + Array.length !large - 1

let number_of i = if i >= first_large then !large.(i - first_large) else Int64.of_int i
let less a b = if a < first_large && b < first_large then a < b else Int64.compare (number_of a) (number_of b) < 0
let shown_number i = Int64.to_string (number_of i)
(* From here down: the numbers that nobody knows, each with a name of its own: see `numbers`. *)
let first_unknown = 2 * middle

let constant n = if n = 0L then zero else middle - int_of n
let known x = if x = zero then Some 0 else if x < zero && x > first_unknown + (first_large / 2) then Some (middle - x) else None
let is_number x = x < 0 && x <> zero

(* Where an object comes from: from another one, with its number, or one of these. *)
let nowhere_else = -1 (* it was made or taken over here, and lives as long as somebody has a hold *)
let always = -2 (* lent by the caller, or part of the program *)
let in_program = -3 (* the second, in `from`: nobody has to count it, so it can also travel as a number *)

type thing = {
  from : int;
  also : int; (* where two ways met: from both, so both have to be alive. Else `always` *)
  zero_too : bool; (* it is a 0 on some ways: see `may_be_zero` *)
  room : int; (* 0, or: not an object but the memory of one with so many words, from Open *)
  made : bool array; (* which words of it are objects, if it was made in this function. Else, or if that is not known: empty *)
  mutable owners : (int * int) list; (* the cases that it is a word of, and where in them *)
  mutable typed : (int * int) list; (* the same, for the question as what it may be opened. Also where it is never 0, which `owners` leaves out *)
  is_word : bool; (* a word of an object that somebody read: whoever reads it again gets this same thing, on any way (`words_of`) *)
  mutable asked : int list; (* the numbers that somebody got who asked for its case: see `case_of` *)
  mutable variable : int; (* the first one that had it, or -1 *)
  mutable seen : int; (* the last question that came here: see `is_alive` *)
}

module Counts = Map.Make (Int)

(* What the tests on a way have left of a number. *)
type fact = One_of of int list | None_of of int list
type facts = fact Counts.t (* by number *)

(* What a value can be that has a number of its case: one that travels as its words, the case of an object, or just a number that is one of a few. *)
type case = {
  forms : shape array;
  all : int list; (* 0, 1, … for each of them *)
  only_numbers : bool; (* each shape is a number, so whoever knows the shape needs no `fact` for it *)
  of_object : bool; (* the case of an object, which may be asked for again anywhere *)
  mutable for_types : bool; (* `forget` left it only for the question as what a word may be opened *)
}

(* Of some cases those shapes that are left. A group is a list of them, never empty, and one of them is so: so it says which shapes of its cases go together, as behind (None, None)
   in a match of two. What stands in two groups has nothing to do with each other. Of a case that is in no group nothing is known: it has any of its shapes. *)
type box = int list Counts.t
type group = box list

type state = {
  held : int Counts.t; (* by object, only those that are not 0 *)
  facts : facts;
  groups : group Counts.t; (* by case: the group that it is in *)
  same : int Counts.t; (* two numbers that a test has found to be the same, each by the other *)
}

(* Tests on the way to a place, the last one first, and how they went. *)
type way = (exp * bool) list

type signature = { func : func; takes : bool array; given : shaped list; gives : shaped list }

(* Where the words go that an expression gives. `Into`: the variables of a Many, with their kinds, and the cases among them. *)
type goal = Goes_on | Ends | Into of kind array * (int * shaped) list

type t = {
  function_named : string -> signature option;
  kinds : kind Table.t; (* what clif.ml takes each variable for *)
  mutable self : func;
  mutable gives : shaped list; (* the cases among its results *)
  (* Of the variables, by number: the value, and in which function it was set. One pair for all functions, since making tables was a third of the work here. *)
  mutable values : int array;
  mutable set_in : int array;
  mutable now : int; (* the number of this function *)
  left_out : int Table.t; (* variables that only marks may name, and only behind the mark that says what they were: see `behind_mark` *)
  labels : (state * way) option ref Table.t; (* how the first jump came there *)
  mutable unknown : int; (* so many numbers have a name *)
  of_many : (int, shaped list) Hashtbl.t;
  cases : case Table.t;
  cases_of_objects : (int, case) Hashtbl.t; (* by how many there are *)
  mutable count_of_cases : int;
  mutable named : (int * int) list array; (* the owners of each number with a name, as in `thing` *)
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
    let more = Array.make (max 64 (max n (v + 1))) 0 in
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

let nothing = { from = nowhere_else; also = always; zero_too = false; room = 0; made = [||]; owners = []; typed = []; is_word = false; asked = []; variable = -1; seen = 0 }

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
let read_from ?(zero_too = false) ?(is_word = false) t x = add t { nothing with zero_too; is_word; from = (if is_forever t x then t.things.(x).from else x) }

(* The number of a case is its first word. Of an object that was made here it is known. *)
let the_case = 0xf_ffff

let read_once t x i read =
  let key = (x lsl 20) + i in
  match Table.find_opt t.words_of key with
  | Some known -> known
  | None ->
      let word = read () in
      Table.replace t.words_of key word;
      word

let word_of t x i = read_once t x i (fun () -> read_from t x ~is_word:true)

(* ---- what tests say of numbers ---- *)

let unknown_number t =
  if t.unknown = Array.length t.named then t.named <- Array.append t.named (Array.make (max 32 t.unknown) []);
  t.named.(t.unknown) <- [];
  t.unknown <- t.unknown + 1;
  first_unknown - (t.unknown - 1)

let same_numbers a b = a == b || List.equal Int.equal a b
let without some = List.filter (fun n -> not (List.mem n some))
let all_of a b = if a == b || same_numbers a b then a else List.sort_uniq Int.compare (a @ b)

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

let most_numbers = 32

(* Behind a test that only these numbers in `x` pass. `only`: it asks for this one; `but`: for all others. None: no number passes, so nothing comes this way. *)
let fact_behind facts x ?only ?but passes =
  let left fact = Some (Counts.add x fact facts) in
  match Counts.find_opt x facts with
  | Some (One_of all) -> ( match List.filter passes all with [] -> None | rest -> left (One_of rest))
  | before -> (
      let others = match before with Some (None_of others) -> others | _ -> [] in
      match (only, but) with
      | Some n, _ -> if List.mem n others then None else left (One_of [ n ])
      | None, Some n when List.length others < most_numbers -> left (None_of (all_of others [ n ]))
      | _ -> Some facts)

(* ---- cases that travel as their words ---- *)

let owners t x = if x >= 0 then t.things.(x).owners else if x <= first_unknown then t.named.(first_unknown - x) else []

let add_owner t x owner = if x >= 0 then t.things.(x).owners <- owner :: t.things.(x).owners else if x <= first_unknown then t.named.(first_unknown - x) <- owner :: t.named.(first_unknown - x)

let shape t case i = (Table.find t.cases case).forms.(i)
let number_at shape at = Option.map int_of (List.assoc_opt at shape.numbers)

let add_case t made =
  let case = t.count_of_cases in
  t.count_of_cases <- case + 1;
  Table.replace t.cases case made;
  case

let every shapes = List.mapi (fun i _ -> i) shapes
let new_case t shapes = add_case t { forms = Array.of_list shapes; all = every shapes; only_numbers = false; of_object = false; for_types = false }
let numbers_only ?(of_object = false) numbers = { forms = Array.of_list (List.map (fun n -> { numbers = [ (0, number_of n) ]; there = []; opened = [] }) numbers); all = every numbers; only_numbers = true; of_object; for_types = false }

let group_of t state case = match Counts.find_opt case state.groups with Some group -> group | None -> [ Counts.singleton case (Table.find t.cases case).all ]

(* Two boxes as one, if that says no less: if they differ in one case only, or one of them says nothing new. *)
let one_box a b =
  let differ = ref 0 and a_inside = ref true and b_inside = ref true in
  (* Most of them do not go together, and the second difference mostly says so: then it stops. *)
  let goes_on some others =
    same_numbers some others
    || (incr differ;
        if !a_inside && not (List.for_all (fun n -> List.mem n others) some) then a_inside := false;
        if !b_inside && not (List.for_all (fun n -> List.mem n some) others) then b_inside := false;
        !differ < 2 || !a_inside || !b_inside)
  in
  if not (Counts.equal goes_on a b) then None else if !a_inside then Some b else if !b_inside then Some a else Some (Counts.union (fun _ a b -> Some (all_of a b)) a b)

let rec add_box all box =
  let rec go before = function
    | [] -> box :: all
    | other :: rest -> ( match one_box box other with Some both -> add_box (List.rev_append before rest) both | None -> go (other :: before) rest)
  in
  go [] all

let most_boxes = 64

(* Too many say less as one. Then a good plan may be refused, but no wrong one is let through. First goes what is known only for the sake of types: whether an object is there is asked far more
   often, and hangs on the other cases. *)
let few_boxes t = function
  | ([] | [ _ ]) as all -> all
  | all ->
      let merged = List.fold_left add_box [] in
      let are_many boxes = List.compare_length_with boxes most_boxes > 0 in
      let without_types = Counts.mapi (fun case left -> let case = Table.find t.cases case in if case.for_types then case.all else left) in
      let few = merged all in
      let few = if are_many few then merged (List.map without_types few) else few in
      if are_many few then [ List.fold_left (Counts.union (fun _ a b -> Some (all_of a b))) (List.hd few) (List.tl few) ] else few

(* A case that can be anything whatever the others are goes out. And if one box is left, nothing in it hangs together. *)
let rec put t groups boxes =
  let is_free case box = List.compare_lengths (Counts.find case box) (Table.find t.cases case).all = 0 in
  match boxes with
  | [ box ] -> Counts.fold (fun case left groups -> if is_free case box then Counts.remove case groups else Counts.add case [ Counts.singleton case left ] groups) box groups
  | _ -> (
      let free, bound = List.partition (fun case -> List.for_all (is_free case) boxes) (List.map fst (Counts.bindings (List.hd boxes))) in
      let groups = List.fold_left (fun groups case -> Counts.remove case groups) groups free in
      match free with
      | [] -> List.fold_left (fun groups case -> Counts.add case boxes groups) groups bound
      | _ -> put t groups (few_boxes t (List.map (Counts.filter (fun case _ -> List.mem case bound)) boxes)))

let put_in t state boxes = { state with groups = put t state.groups boxes }

(* All that is known of these cases, as one group. *)
let together t state cases =
  let add found case = let group = group_of t state case in if List.memq group found || List.exists (Counts.mem case) (List.concat found) then found else group :: found in
  let times a b = few_boxes t (List.concat_map (fun x -> List.map (Counts.union (fun _ x _ -> Some x) x) b) a) in
  match cases with
  | [ case ] -> group_of t state case
  | _ -> ( match List.fold_left add [] cases with [] -> [ Counts.empty ] | first :: others -> List.fold_left times first others)

(* Where two ways meet, what differs on them hangs together from then on. *)
let either_group t a b =
  let same x y = x == y || List.equal (Counts.equal same_numbers) x y in
  let differ = if a.groups == b.groups then Counts.empty else Counts.merge (fun _ x y -> match (x, y) with Some x, Some y when same x y -> None | _ -> Some ()) a.groups b.groups in
  if Counts.is_empty differ then a.groups
  else
    let cases = List.map fst (Counts.bindings differ) in
    put t a.groups (few_boxes t (together t a cases @ together t b cases))

let is_said_to_be_there t state x =
  let all = owners t x in
  let says box (case, at) = match Counts.find_opt case box with Some left -> List.for_all (fun i -> List.mem at (shape t case i).there) left | None -> false in
  List.exists (fun (case, _) -> List.for_all (fun box -> List.exists (says box) all) (group_of t state case)) all

let may_be_zero t state x = x >= 0 && t.things.(x).zero_too && not (is_said_to_be_there t state x)

let assume_one t state x ?only ?but passes =
  let of_case state (case, at) =
    Option.bind state (fun state ->
        let group = group_of t state case in
        let stays i = match number_at (shape t case i) at with Some n -> passes n | None -> true in
        let one box =
          let left = Counts.find case box in
          match List.filter stays left with [] -> None | rest -> Some (if List.compare_lengths rest left = 0 then box else Counts.add case rest box)
        in
        match List.filter_map one group with
        | [] -> None
        | boxes when List.compare_lengths boxes group = 0 && List.for_all2 ( == ) boxes group -> Some state
        | boxes -> Some (put_in t state (few_boxes t boxes)))
  in
  let all = owners t x in
  let state =
    if List.exists (fun (case, _) -> (Table.find t.cases case).only_numbers) all then Some state
    else Option.map (fun facts -> { state with facts }) (fact_behind state.facts x ?only ?but passes)
  in
  List.fold_left of_case state all

let assume t state x ?only ?but passes =
  match known x with
  | Some n -> if passes n then Some state else None
  | None -> (
      match assume_one t state x ?only ?but passes with
      | None -> None
      | Some state as found -> ( match Counts.find_opt x state.same with Some other when known other = None -> assume_one t state other ?only ?but passes | _ -> found))

(* What is known of a word if the cases have the shapes in `picked`: no answer, one, or two, and then it cannot be. *)
let claims t picked x f = List.filter_map (fun (case, at) -> Option.bind (List.assoc_opt case picked) (fun i -> f (shape t case i) at)) (owners t x)

let numbers_in t state picked x =
  match known x with
  | Some n -> [ n ]
  | None ->
      let tested = match Counts.find_opt x state.facts with Some (One_of [ n ]) -> [ n ] | _ -> [] in
      List.sort_uniq Int.compare (tested @ claims t picked x number_at)

let there_in t picked x =
  if x = zero then [ false ]
  else if x < 0 then []
  else
    let said = claims t picked x (fun shape at -> Some (List.mem at shape.there)) in
    List.sort_uniq compare (if t.things.(x).zero_too then said else true :: said)

(* The places in a value that its shapes speak of. *)
let is_place kinds { first; shapes; _ } at = match kinds.(first + at) with Maybe -> true | Raw -> List.exists (fun shape -> List.mem_assoc at shape.numbers) shapes | Ref -> false
let places kinds value = List.filter (is_place kinds value) (List.init (value.last - value.first + 1) Fun.id)

(* The shapes of a value by their numbers: a list for each choice of places that some of them speak of. A case with cases in it has the product of them, and each box asked all shapes:
   10 seconds for two types of 60 cases in one value. *)
let by_numbers shapes =
  let tables = ref [] in
  let add i shape =
    let ats = List.map fst shape.numbers in
    let table = match List.find_opt (fun (others, _) -> same_numbers ats others) !tables with
      | Some (_, table) -> table
      | None -> let table = Hashtbl.create 64 in tables := (ats, table) :: !tables; table in
    Hashtbl.add table (List.map (fun (_, n) -> int_of n) shape.numbers) (i, shape)
  in
  List.iteri add shapes;
  !tables

(* Which shapes of `value` its words have in this box. None: one that is not in the table. No shape at all: this box cannot be. *)
let fitting t state tables cases places words kinds value box =
  let word at = words.(value.first + at) in
  let pick all case = List.concat_map (fun picked -> List.map (fun i -> (case, i) :: picked) (Counts.find case box)) all in
  let numbers, perhaps = List.partition (fun at -> kinds.(value.first + at) = Raw) places in
  let one found picked =
    Option.bind found (fun found ->
        let numbers = List.map (fun at -> (at, numbers_in t state picked (word at))) numbers and there = List.map (fun at -> (at, there_in t picked (word at))) perhaps in
        let cannot_be (_, said) = List.compare_length_with said 1 > 0 in
        if List.exists cannot_be numbers || List.exists cannot_be there then Some found
        else
          let is_there shape = List.for_all (fun (at, said) -> said = [ List.mem at shape.there ]) there in
          let with_numbers (ats, table) =
            let here = List.map (fun at -> List.assoc at numbers) ats in
            if List.mem [] here then [] else List.filter_map (fun (i, shape) -> if is_there shape then Some i else None) (Hashtbl.find_all table (List.map List.hd here)) in
          match List.concat_map with_numbers (Lazy.force tables) with [] -> None | right -> Some (List.rev_append right found))
  in
  Option.map (List.sort_uniq Int.compare) (List.fold_left one (Some []) (List.fold_left pick [ [] ] cases))

(* The same where it needs no box, as mostly: the words are numbers that stand there, objects and 0. None also if it does. *)
let plainly_fitting t words kinds { first; last; shapes } =
  let rec is_right shape at =
    first + at > last
    || (let x = words.(first + at) in
        match kinds.(first + at) with
        | Raw -> ( match List.assoc_opt at shape.numbers with Some n -> known x = Some (int_of n) | None -> true)
        | Maybe -> if List.mem at shape.there then x >= 0 && not t.things.(x).zero_too else x = zero
        | _ -> true)
       && is_right shape (at + 1)
  in
  List.find_index (fun shape -> is_right shape 0) shapes

(* ---- as what an object may be opened ---- *)

let shown_layout { size; refs; always; case } =
  Printf.sprintf "%s of %d words (%s)" (if always then "a record" else Printf.sprintf "case %d" case) size (String.concat "" (List.map (fun is -> if is then "o" else "n") (Array.to_list refs)))

(* A value with thousands of shapes asks this for each of them. *)
let same_layout a b = a == b || (a.size = b.size && a.case = b.case && a.always = b.always && (a.refs == b.refs || a.refs = b.refs))
let among all layout = List.exists (same_layout layout) all

(* The table names the layouts for each shape. Each shape that is left has to have this one: before a test the word may be that of another case. If it says nothing of a word, Flat does not
   know all of them, and it is believed. *)
let may_be_opened t state x layout =
  let all = t.things.(x).typed in
  let has (case, at) i = match List.assoc_opt at (shape t case i).opened with Some known -> among known layout | None -> true in
  let says box ((case, _) as one) = match Counts.find_opt case box with Some left -> List.for_all (has one) left | None -> false in
  all = [] || List.exists (fun (case, _) -> List.for_all (fun box -> List.exists (says box) all) (group_of t state case)) all

(* A word comes into a value where this may be opened as one of `wanted`. Of an object that was made here the words are known, and of one from another value what that one says of it. *)
let is_one_of t state box x wanted =
  let { made; typed; _ } = t.things.(x) in
  let is_made { refs; always; case; _ } =
    refs = made && (always || match Option.bind (Table.find_opt t.words_of ((x lsl 20) + the_case)) known with Some n -> n = case | None -> true) in
  let from_there (case, at) =
    let says i = match List.assoc_opt at (shape t case i).opened with None | Some [] -> true | Some there -> there == wanted || List.for_all (among there) wanted in
    match Counts.find_opt case box with
    | Some left -> List.for_all says left
    | None -> List.for_all (fun box -> List.for_all says (Counts.find case box)) (group_of t state case)
  in
  (made = [||] || List.exists is_made wanted) && (typed = [] || List.exists from_there typed)

let is_opened { shapes; _ } = List.exists (fun shape -> List.exists (fun (_, all) -> all <> []) shape.opened) shapes

let rightly_typed t way state words { first; shapes; _ } ~what =
  let forms = Array.of_list shapes in
  fun box left ->
  let one (at, wanted) =
    let x = words.(first + at) in
    if x >= 0 && wanted <> [] && not (is_one_of t state box x wanted) then
      refuse t way "%s is word %d of a case %s, which is opened there as %s, but it is another object" (name t x) at what (String.concat " or " (List.map shown_layout wanted)) in
  List.iter (fun i -> List.iter one forms.(i).opened) left

let shown_word t state x = match known x with Some n -> shown_number n | None -> if may_be_zero t state x then name t x ^ " or 0" else name t x

(* The words of each value have to fit one of its shapes. Behind that it is known which: by the number of its case in `cases`, if it has one. None: nothing comes this way. *)
let fit t way state words kinds values ~what =
  let words = Array.of_list words in
  let one state (case, value) =
    Option.bind state (fun state ->
        let known_to_be state boxes = match case with Some case -> Some (put_in t state (few_boxes t (List.map (fun (box, left) -> Counts.add case left box) boxes))) | None -> Some state in
        match plainly_fitting t words kinds value with
        | Some i -> rightly_typed t way state words value ~what Counts.empty [ i ]; known_to_be state [ (Counts.empty, [ i ]) ]
        | None -> (
            let places = places kinds value and tables = lazy (by_numbers value.shapes) in
            let cases = List.sort_uniq Int.compare (List.concat_map (fun at -> List.map fst (owners t words.(value.first + at))) places) in
            let rec in_box box =
              match fitting t state tables cases places words kinds value box with
              | None ->
                  let own = List.map (shown_word t state) (Array.to_list (Array.sub words value.first (value.last - value.first + 1))) in
                  refuse t way "a case travels as the words %s, %s, but the table has no such shape for it" (String.concat ", " own) what
              | Some [] -> []
              | Some (_ :: _ :: _ as left) when case <> None || is_opened value -> (
                  (* Several shapes. If a word comes from an older case, each shape of that goes with some of them only: a value may be passed on as it is. *)
                  let is_open one = List.compare_length_with (Counts.find one box) 1 > 0 in
                  match List.find_opt is_open cases with
                  | Some one -> List.concat_map (fun i -> in_box (Counts.add one [ i ] box)) (Counts.find one box)
                  | None -> [ (box, left) ])
              | Some left -> [ (box, left) ]
            in
            match List.concat_map in_box (together t state cases) with
            | [] -> None
            | boxes ->
                let look = rightly_typed t way state words value ~what in
                List.iter (fun (box, left) -> look box left) boxes;
                known_to_be state boxes))
  in
  List.fold_left one (Some state) values

(* From here on the words belong to this case. *)
let own ?(may = fun _ -> true) t words kinds (case, value) =
  List.iter (fun at -> let x = words.(value.first + at) in if may x then add_owner t x (case, at)) (places kinds value)

(* And as what its objects may be opened is what the table says of it. *)
let own_types ?(may = fun _ -> true) t words kinds (case, value) =
  for at = 0 to value.last - value.first do
    let x = words.(value.first + at) in
    if x >= 0 && kinds.(value.first + at) <> Raw && may x then t.things.(x).typed <- (case, at) :: t.things.(x).typed
  done

(* A table that speaks of what is not there. And each word that may be 0 has to be in it. *)
let sane t way what kinds values =
  let one { first; last; shapes } =
    let is kind at = at >= 0 && first + at <= last && kinds.(first + at) = kind in
    if first < 0 || last < first || last >= Array.length kinds || shapes = [] then refuse t way "the table of cases in words has a wrong entry for %s" what;
    if not (List.for_all (fun shape -> List.for_all (fun (at, _) -> is Raw at) shape.numbers && List.for_all (is Maybe) shape.there && List.for_all (fun (at, _) -> is Ref at || is Maybe at) shape.opened) shapes) then
      refuse t way "the table of cases in words takes a number for an object, or an object for a number, in %s" what
  in
  List.iter one values

let said_right t what kinds values =
  if values <> [] || List.mem Maybe kinds then (
    let kinds = Array.of_list kinds in
    sane t [] what kinds values;
    let is_said i = List.exists (fun { first; last; _ } -> first <= i && i <= last) values in
    Array.iteri (fun i kind -> if kind = Maybe && not (is_said i) then refuse t [] "word %d of %s may be 0, and no table says when" i what) kinds)

(* Values that come from outside: they have any of their shapes. *)
let from_outside t words kinds values =
  let words = Array.of_list words in
  List.iter (fun value -> let one = (new_case t value.shapes, value) in own t words kinds one; own_types t words kinds one) values

(* Cases that began behind `before` and have none of these words: nobody asks for them again. Those that only say as what a word may be opened stay, but they are the first
   to go if there are too many boxes. To forget never lets a wrong plan through: then more shapes are left, and each of them has to allow it. *)
let forget t state before words =
  if t.count_of_cases = before then state
  else
    let _, _, later = Counts.split (before - 1) state.groups in
    let kept = lazy (List.concat_map (fun x -> List.map fst (owners t x)) words) in
    let types = lazy (List.concat_map (fun x -> if x >= 0 then List.map fst t.things.(x).typed else []) words) in
    let goes case =
      let one = Table.find t.cases case in
      if one.of_object || List.mem case (Lazy.force kept) then false
      else if List.mem case (Lazy.force types) then (one.for_types <- true; false)
      else true
    in
    let one case _ groups =
      match if goes case then Counts.find_opt case groups else None with
      | None -> groups
      | Some group -> (
          let groups = Counts.remove case groups in
          match List.map (Counts.remove case) group with first :: _ when Counts.is_empty first -> groups | boxes -> put t groups (few_boxes t boxes))
    in
    let groups = Counts.fold one later state.groups in
    if groups == state.groups then state else { state with groups }

let forget_in t before = function Never -> Never | Gives (words, state) -> Gives (words, forget t state before words)

(* Which numbers it can be. None at all: nobody knows. *)
let few state x = match known x with Some n -> [ n ] | None -> ( match Counts.find_opt x state.facts with Some (One_of all) -> all | _ -> [])

(* A number that is one of a few, on each way another one, is a case too: so a test of it says which way it was. *)
let number_as_case t here there a b =
  let ways state x =
    let in_case (case, at) =
      let one box = let left = Counts.find case box in let all = List.filter_map (fun i -> number_at (shape t case i) at) left in if List.compare_lengths all left = 0 then Some (box, List.sort_uniq Int.compare all) else None in
      let group = group_of t state case in
      match List.filter_map one group with boxes when List.compare_lengths boxes group = 0 -> Some boxes | _ -> None
    in
    match (List.find_map in_case (owners t x), few state x) with None, [] -> None | None, all -> Some [ (Counts.empty, all) ] | found, _ -> found
  in
  match (ways here a, ways there b) with
  | Some on_here, Some on_there ->
      let numbers = List.sort_uniq Int.compare (List.concat_map snd (on_here @ on_there)) in
      if List.compare_length_with numbers most_numbers > 0 then (number, here, there)
      else
        let x = unknown_number t and case = add_case t (numbers_only numbers) in
        add_owner t x (case, 0);
        let places some = List.concat (List.mapi (fun i n -> if List.mem n some then [ i ] else []) numbers) in
        let with_it state ways = put_in t state (few_boxes t (List.map (fun (box, some) -> Counts.add case (places some) box) ways)) in
        (x, with_it here on_here, with_it there on_there)
  | _ -> (number, here, there)

let one_number t here there a b =
  match (few here a, few there b) with
  | _ when here.groups != there.groups || owners t a <> [] || owners t b <> [] -> number_as_case t here there a b
  | (_ :: _ as a), (_ :: _ as b) when List.length a + List.length b <= most_numbers ->
      (* Nothing hangs on the way. So only which numbers it can be. *)
      let x = unknown_number t in
      let with_it = Counts.add x (One_of (all_of a b)) in
      let facts = with_it here.facts in
      (x, { here with facts }, { there with facts = (if there.facts == here.facts then facts else with_it there.facts) })
  | _ -> (number, here, there)

let comparison : op -> (int -> int -> bool) option = function
  | IEqual -> Some ( = ) | INotEqual -> Some ( <> ) | ILess -> Some less | ILessEqual -> Some (fun a b -> not (less b a))
  | _ -> None

let known_on_both t a b =
  if a.facts == b.facts && a.groups == b.groups && a.same == b.same then a
  else
    let same = if a.same == b.same then a.same else Counts.merge (fun _ a b -> if a = b then a else None) a.same b.same in
    { a with facts = either a.facts b.facts; groups = either_group t a b; same }

(* Is this number excluded, or are all others? On all ways that lead here, and never by a generous answer. *)
let cannot_be t state x n = assume t state x ~only:n (Int.equal n) = None
let can_only_be t state x n = assume t state x ~but:n (fun m -> m <> n) = None

(* `all`: how many cases there are. Below another case the same word can be an object of another type, so what is known of it is kept for each of them. *)
let case_of t way x ~all =
  if all < 1 then refuse t way "somebody asks for the case of %s as if its type had %d cases" (name t x) all;
  let key i = (x lsl 20) + i in
  match Table.find_opt t.words_of (key the_case) with
  | Some noted ->
      Option.iter (fun n -> if n < 0 || n >= all then refuse t way "%s is case %d of its type, but somebody asks for it as if there were %d cases" (name t x) n all) (known noted);
      noted
  | None ->
      read_once t x (the_case - all) (fun () ->
          let number = unknown_number t in
          let case = match Hashtbl.find_opt t.cases_of_objects all with Some case -> case | None -> let case = numbers_only ~of_object:true (List.init all Fun.id) in Hashtbl.replace t.cases_of_objects all case; case in
          add_owner t number (add_case t case, 0);
          t.things.(x).asked <- number :: t.things.(x).asked;
          number)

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

let is_what_clif_says t way state v x =
  match Table.find t.kinds v with
  | kind when fits t state x kind -> ()
  | kind -> refuse t way "v%d gets %s, but clif.ml takes it for %s" v (if x >= 0 && t.things.(x).zero_too then "an object or 0" else if x >= 0 then "an object" else name t x) (kind_name kind)
  | exception Not_found -> refuse t way "nobody knows what v%d is" v

let bind t way state v x =
  if value_of t v <> None || Table.mem t.left_out v then refuse t way "v%d gets a value a second time" v;
  let x = if x = number then unknown_number t else x in
  is_what_clif_says t way state v x;
  if x >= 0 && t.things.(x).variable < 0 then t.things.(x).variable <- v;
  set_value t v x

let bind_all t way state vs words = List.iter2 (bind t way state) vs words

(* Of a word that is 0 on some ways the table has to say when. *)
let must_be_said t way state v =
  let x = t.values.(v) in
  if may_be_zero t state x && owners t x = [] then refuse t way "v%d may be 0, and no table says when" v

let look t way v =
  if v < Array.length t.values && t.set_in.(v) = t.now then t.values.(v)
  else if Table.mem t.left_out v then refuse t way "v%d is used, but a mark says that only marks ask for it, so nothing reads it" v
  else refuse t way "v%d is used where it has no value" v

(* ---- why a piece is gone ---- *)

(* The case of an object as the tests on this way have asked for it: a mark does not say how many cases there are. If somebody asked in more than one way, those count from which something
   is known here: the others may be meant for another outer case. *)
let asked_case t way state v x =
  match Table.find_opt t.words_of ((x lsl 20) + the_case) with
  | Some noted -> [ noted ]
  | None -> (
      match t.things.(x).asked with
      | [] -> refuse t way "a mark speaks of the case of v%d, but nobody has asked for that" v
      | [ one ] -> [ one ]
      | all -> ( match List.filter (fun number -> List.exists (fun (case, _) -> Counts.mem case state.groups) (owners t number)) all with [] -> refuse t way "a mark speaks of the case of v%d, but no test on this way says anything of it" v | tested -> tested))

let look_for_mark t way v = match Table.find_opt t.left_out v with Some x -> x | None -> look t way v

(* What a mark speaks of. It uses nothing, so an object may be gone by then. More than one: what is said has to be so for one of them. *)
let marked_value t way state value =
  let numbers =
    match value with
    | Int n -> [ constant n ]
    | Var v -> [ look_for_mark t way v ]
    | Tag (Var v, _) -> ( match look_for_mark t way v with x when x >= 0 && t.things.(x).room = 0 -> asked_case t way state v x | x -> refuse t way "a mark asks for the case of v%d, but that is %s" v (if x < 0 then name t x else "free memory"))
    | _ -> refuse t way "a mark speaks of %s, which is no variable, no number and no case of a variable" (shown value)
  in
  List.iter (fun x -> if x >= 0 then refuse t way "a mark speaks of %s as of a number" (name t x)) numbers;
  numbers

(* `Never_gives`, `No_jump` and `Left_out` speak of what goes on behind the mark: see the walk itself, and `behind_mark`. *)
let true_here t way state because =
  let checked value found =
    let found = int_of found in
    match List.filter (fun x -> not (cannot_be t state x found)) (marked_value t way state value) with
    | [] -> refuse t way "a mark says that %s is %s, but it cannot be that" (shown value) (shown_number found)
    | numbers -> (numbers, found)
  in
  match because with
  | Never_gives | No_jump _ | Left_out _ -> ()
  | Is_not { value; asked; found } ->
      let numbers, found = checked value found and asked = int_of asked in
      if asked = found then refuse t way "a mark says that a piece for %s = %s never runs, but also that it is that" (shown value) (shown_number asked);
      if not (List.exists (fun x -> cannot_be t state x asked) numbers) then refuse t way "a mark says that a piece for %s = %s never runs, but no test has excluded that" (shown value) (shown_number asked)
  | Is { value; found } ->
      let numbers, found = checked value found in
      if not (List.exists (fun x -> can_only_be t state x found) numbers) then refuse t way "a mark says that %s can only be %s, but nothing here says so" (shown value) (shown_number found)

(* The marks in the object say what happens to its words, and the layout says it where it is taken apart. *)
let fits_layout t way state x layout =
  if not (may_be_opened t state x layout) then
    refuse t way "%s is opened as %s, but in a case that is left here it is another object" (name t x) (shown_layout layout);
  let made = t.things.(x).made in
  if made <> [||] && made <> layout.refs then refuse t way "%s was made with other words than it is read with here" (name t x)

(* The word that a read gave which is not there any more. As for any read, but for one thing: nobody needs the object for it, so it may be gone. *)
let word_left_out t way state v part =
  match part with
  | Part (Var from, i, layout) ->
      let x = look_for_mark t way from in
      let refuse_it why = refuse t way "a mark says that v%d was word %d of v%d, but %s" v i from why in
      if x < 0 then refuse_it ("that is " ^ name t x);
      if t.things.(x).room > 0 then refuse_it "that is free memory";
      if may_be_zero t state x then refuse_it "that may be 0";
      if i < 0 || i >= layout.size then refuse_it "it has no such word";
      fits_layout t way state x layout;
      if layout.refs.(i) then word_of t x i else unknown_number t
  | _ -> refuse t way "a mark says that v%d was %s, which is no word of a variable" v (shown part)

(* `go` walks through what is left: of a block with this label, or where only marks may name this variable. *)
let behind_mark t way state because go =
  match because with
  | No_jump label ->
      let outer = Table.find_opt t.labels label and jumped = ref None in
      Table.replace t.labels label jumped;
      let found = go () in
      (match outer with Some outer -> Table.replace t.labels label outer | None -> Table.remove t.labels label);
      if !jumped <> None then refuse t way "a mark says that nothing jumps to L%d, but something does" label;
      found
  | Left_out (v, part) ->
      if value_of t v <> None || Table.mem t.left_out v then refuse t way "a mark says that v%d is not read any more, but it has a value" v;
      let x = word_left_out t way state v part in
      is_what_clif_says t way state v x;
      Table.replace t.left_out v x;
      let found = go () in
      Table.remove t.left_out v;
      found
  | Is _ | Is_not _ | Never_gives -> go ()

(* ---- where two ways meet ---- *)

(* `other_way`: the way that came first is told too. *)
let same_counts t way other_way a b =
  if not (a.held == b.held || Counts.equal Int.equal a.held b.held) then (
    let differs _ n m = if n = m then None else Some (Option.value ~default:0 n, Option.value ~default:0 m) in
    let x, (n, m) = Counts.min_binding (Counts.merge differs a.held b.held) in
    let other = match other_way with (test, went) :: _ -> Printf.sprintf " (last test there: %s: %s)" (if went then "yes" else "no") (shown test) | [] -> "" in
    refuse t way "two ways meet, and %s has %d holds on this one but %d on the other%s" (name t x) m n other);
  known_on_both t a b

(* Two values of one word become one. *)
let one_of_both t way here there a b =
  if a = b then a
  else if a < 0 && b < 0 then number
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
let meet t way goal first second =
  match (first, second) with
  | Never, other | other, Never -> other
  | Gives (a, here), Gives (b, there) ->
      if List.compare_lengths a b <> 0 then refuse t way "two ways meet with %d and with %d words" (List.length a) (List.length b);
      let in_table i = match goal with Into (_, values) -> List.exists (fun (_, { first; last; _ }) -> first <= i && i <= last) values | _ -> false in
      let rec all i here there = function
        | a :: rest, b :: others ->
            let x, here, there = if a <> b && a < 0 && b < 0 && not (in_table i) then one_number t here there a b else (one_of_both t way here there a b, here, there) in
            let words, here, there = all (i + 1) here there (rest, others) in
            ((a, b, x) :: words, here, there)
        | _ -> ([], here, there)
      in
      let words, here, there = all 0 here there (a, b) in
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
  List.iter2 (fun x kind -> if not (fits t counts x kind) then refuse t way "%s is returned as %s" (name t x) (kind_name kind)) values results;
  if t.gives <> [] then ignore (fit t way counts values (Array.of_list results) (List.map (fun value -> (None, value)) t.gives) ~what:"returned");
  let one counts x _ = hand t way counts x "returned" in
  let left = List.fold_left2 one counts values results in
  match Counts.min_binding_opt left.held with
  (* Each way through a function comes here by itself. *)
  | Some (x, n) -> refuse t way "the function ends, and %s still has %d %s that nobody gives back" (name t x) n (if n = 1 then "hold" else "holds")
  | None -> Never

(* ---- calls ---- *)

let function_named t way f = match t.function_named f with Some known -> known | None -> refuse t way "there is no function %s" f

(* Whoever calls a function value does not know which function it is. So that one takes over all objects, itself first, and gives one word. The runtime calls the other sort,
   which takes over nothing. *)
let by_address t way f ~along =
  let { func; takes; given; gives } = function_named t way f in
  if given <> [] || gives <> [] then refuse t way "%s is called by its address, but has a case in words" f;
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

let rec walk ?(goal = Goes_on) t (way : way) counts e : flow =
  match e with
  | Let (v, a, b) -> (
      let before = t.count_of_cases in
      match walk t way counts a with
      | Never -> Never
      | Gives ([ x ], counts) ->
          bind t way counts v x;
          must_be_said t way counts v;
          walk ~goal t way (forget t counts before [ x ]) b
      | Gives (words, _) -> refuse t way "v%d gets %d words" v (List.length words))
  | Many (vs, a, b) -> (
      let before = t.count_of_cases in
      let values = match vs with first :: _ -> Option.value ~default:[] (Hashtbl.find_opt t.of_many first) | [] -> [] in
      let kinds = if values = [] then [||] else Array.of_list (List.map (fun v -> Option.value ~default:Raw (Table.find_opt t.kinds v)) vs) in
      sane t way "several variables" kinds values;
      let values = List.map (fun value -> (new_case t value.shapes, value)) values in
      let things = t.count and numbers = t.unknown in
      match walk ~goal:(if values = [] then Goes_on else Into (kinds, values)) t way counts a with
      | Never -> Never
      | Gives (words, _) when List.compare_lengths vs words <> 0 -> refuse t way "%d variables get %d words" (List.length vs) (List.length words)
      | Gives (words, counts) ->
          bind_all t way counts vs words;
          let words = List.map (fun v -> t.values.(v)) vs in
          (* What a call gave as it is has its case already. *)
          let in_words = if values = [] then [||] else Array.of_list words in
          let is_new (_, value) = List.exists (fun at -> let x = in_words.(value.first + at) in known x = None && owners t x = []) (places kinds value) in
          (* A tie holds in the whole function. So only a word that nobody can meet who did not come by here: no older one, and neither the case nor a word of an object, which are the same
             wherever somebody asks for them. Such an object stays what it was, whatever it is put into. What such a word has to do with the value is known all the same, but only on this way: `fit` has put their cases in one group. *)
          let only_here x = if x >= 0 then x >= things && not t.things.(x).is_word else first_unknown - x >= numbers && not (List.exists (fun (case, _) -> (Table.find t.cases case).of_object) (owners t x)) in
          List.iter (fun one -> if is_new one then own ~may:only_here t in_words kinds one; own_types ~may:only_here t in_words kinds one) values;
          List.iter (must_be_said t way counts) vs;
          walk ~goal t way (forget t counts before words) b)
  | If (test, a, b) ->
      let before = t.count_of_cases in
      let yes, no = tested t way counts test in
      let side went e = function None -> Never | Some counts -> forget_in t before (walk ~goal t ((test, went) :: way) counts e) in
      let first = side true a yes in
      meet t way goal first (side false b no)
  | Block (label, a, b) -> (
      let jumped = ref None and before = t.count_of_cases in
      Table.replace t.labels label jumped;
      let first = forget_in t before (walk ~goal t way counts a) in
      Table.remove t.labels label;
      match !jumped with
      | None -> first
      | Some (counts, way_there) -> meet t way goal first (forget_in t before (walk ~goal t way_there (forget t counts before []) b)))
  | Dup (v, e) -> walk ~goal t way (dup t way counts v) e
  | Drop (v, e) -> walk ~goal t way (drop t way counts v) e
  | Release (m, e) -> walk ~goal t way (free t way counts m "released") e
  | Open (v, layout, parts, memory, e) -> walk ~goal t way (opened t way counts v layout parts memory) e
  | Return a -> walk ~goal:Ends t way counts a
  (* Not as what the function gives: there it would never go on. *)
  | Gone ({ because = Never_gives; _ }, rest) -> (
      match walk t way counts rest with Never -> Never | Gives _ -> refuse t way "a mark says that nothing goes on behind a piece that gives no value, but it gives one")
  | Gone ({ because; _ }, rest) ->
      true_here t way counts because;
      behind_mark t way counts because (fun () -> walk ~goal t way counts rest)
  (* The second time it returns at once, with a hold of its own. The first time one hold stays with the program. *)
  | Once (_, a, kind) ->
      if goal <> Ends || t.self.results <> [ kind ] || kind = Maybe then refuse t way "a constant is worked out once, but as something else than the function gives";
      if not (Counts.is_empty counts.held) then refuse t way "a constant is worked out once, and %s has a hold in front of that" (name t (fst (Counts.min_binding counts.held)));
      walk ~goal:Ends t way counts a
  | e -> (
      match (step t way counts e, goal) with
      | Gives (words, counts), Ends -> ended t way counts words
      | Gives (words, counts), Into (kinds, values) when List.compare_length_with words (Array.length kinds) = 0 -> (
          match fit t way counts words kinds (List.map (fun (case, value) -> (Some case, value)) values) ~what:"given to several variables" with
          | Some counts -> Gives (words, counts)
          | None -> Never)
      | flow, _ -> flow)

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
        let too_large (case, _) = let case = Table.find t.cases case in case.of_object && (n < 0 || List.compare_length_with case.all n <= 0) in
        if List.exists too_large (owners t x) then refuse t way "somebody asks whether a case is %s, but its type has none with that number" (shown_number n);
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
  | Gone ({ because; _ }, rest) when because <> Never_gives ->
      true_here t way counts because;
      behind_mark t way counts because (fun () -> tested t way counts rest)
  | _ -> plain ()

and opened t way counts v layout parts memory =
  let x = look t way v in
  an_object t way counts x;
  fits_layout t way counts x layout;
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
          let { func; takes; given; gives } = function_named t way f in
          if List.compare_lengths values func.params <> 0 then refuse t way "%s gets %d values, not %d" f (List.length values) (List.length func.params);
          List.iter2 (fun x (v, kind) -> if not (fits t counts x kind) then refuse t way "%s gets %s for v%d, which is %s there" f (name t x) v (kind_name kind)) values func.params;
          if given <> [] then ignore (fit t way counts values (Array.of_list (List.map snd func.params)) (List.map (fun value -> (None, value)) given) ~what:("handed to " ^ f));
          let counts = hand_all t way counts values ~to_:f (Array.to_list takes) in
          let give (found, counts) kind = let x, counts = result t counts kind in (x :: found, counts) in
          let found, counts = List.fold_left give ([], counts) func.results in
          let found = List.rev found in
          if gives = [] then Gives (found, counts)
          else
            let found = List.map (fun x -> if x = number then unknown_number t else x) found in
            from_outside t found (Array.of_list func.results) gives;
            Gives (found, counts))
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
  | Tag (a, all) -> part_of t way counts a (fun _ x -> case_of t way ~all x)
  | Length a -> part_of t way counts a (fun _ _ -> number)
  | Part (a, i, layout) ->
      if i >= layout.size then refuse t way "word %d is read of an object with %d" i layout.size;
      part_of t way counts a (fun counts x -> fits_layout t way counts x layout; if layout.refs.(i) then word_of t x i else number)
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
  | Let _ | Many _ | If _ | Block _ | Dup _ | Drop _ | Release _ | Open _ | Return _ | Once _ | Gone _ -> walk t way counts e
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
      Gives ([ give counts x ], counts))

and indexed t way counts a i give =
  all t way counts [ a; i ] (fun values counts ->
      let x = List.hd values in
      numbers t way (List.tl values) "an index";
      an_object t way counts x;
      use t way counts x;
      Gives ([ give x ], counts))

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

let one t { func; takes; given; gives } =
  t.self <- func;
  t.gives <- gives;
  t.now <- t.now + 1;
  t.count <- 0;
  t.unknown <- 0;
  t.count_of_cases <- 0;
  Table.reset t.cases;
  Table.reset t.words_of;
  Table.reset t.labels;
  Table.reset t.left_out;
  if Array.length takes <> List.length func.params then refuse t [] "it has %d parameters, but says of %d whether it takes them over" (List.length func.params) (Array.length takes);
  if is_for_the_runtime func.name && Array.exists Fun.id takes then refuse t [] "the runtime calls it, and keeps what it gives, but it takes something over";
  let param (counts, i) (_, kind) =
    let zero_too = kind = Maybe in
    let x, counts = if kind = Raw then (number, counts) else if takes.(i) then make t counts ~zero_too else (add t { nothing with from = always; zero_too }, counts) in
    ((counts, i + 1), x)
  in
  let (counts, _), values = List.fold_left_map param ({ held = Counts.empty; facts = Counts.empty; groups = Counts.empty; same = Counts.empty }, 0) func.params in
  let vs = List.map fst func.params in
  bind_all t [] counts vs values;
  if given <> [] then from_outside t (List.map (fun v -> t.values.(v)) vs) (Array.of_list (List.map snd func.params)) given;
  ignore (walk ~goal:Ends t [] counts func.body)

(* What the table says of the parameters and results of a function. Of all functions first, since whoever calls one reads it. *)
let signature t { func; given; gives; _ } =
  t.self <- func;
  said_right t "its parameters" (List.map snd func.params) given;
  said_right t "its results" func.results gives

let no_shapes = { of_params = Hashtbl.create 1; of_results = Hashtbl.create 1; of_many = Hashtbl.create 1 }

(* What the plan and its tables say of each function, in the order of the plan. `modes`: which parameters each function says it takes over. *)
let signatures ~shapes (functions, _, (modes : (string, bool array) Hashtbl.t)) =
  let one (func : func) =
    let hash = Hashtbl.hash func.name in
    let said table = Option.value ~default:[] (Hashtbl.find_hashed table func.name hash) in
    { func; takes = Option.value ~default:[||] (Hashtbl.find_hashed modes func.name hash); given = said shapes.of_params; gives = said shapes.of_results }
  in
  List.map one functions

(* If some functions have passed before (passed_plans.ml): how to find any of them, and those that are left to look at. *)
type known = { function_named : string -> signature option; left : signature list }

(* What is wrong, the first fault of each function. `asked`: which of them it looks at, if nobody says `known`. It has to know the others too, since these call them. *)
let faults ?known ?(shapes = no_shapes) ?(asked = fun _ -> true) ((_, kinds, _) as plan) =
  let { function_named; left } = match known with
    | Some known -> known
    | None ->
        let all = signatures ~shapes plan in
        let by_name = Texts.create (List.length all) in
        List.iter (fun one -> Texts.replace by_name one.func.name one) all;
        { function_named = Texts.find_opt by_name; left = List.filter (fun one -> asked one.func) all }
  in
  let self = { name = ""; params = []; results = []; body = Int 0L } in
  let t =
    { function_named; kinds; self; values = [||]; set_in = [||]; now = 0; words_of = Table.create 64; left_out = Table.create 8; labels = Table.create 8; unknown = 0; gives = []; of_many = shapes.of_many; cases = Table.create 16; count_of_cases = 0; named = [||]; cases_of_objects = Hashtbl.create 8; things = Array.make 32 nothing; count = 0; question = 0 }
  in
  let wrong look all = List.filter_map (fun func -> match look t func with () -> None | exception Wrong why -> Some why) all in
  match wrong signature left with [] -> wrong one left | found -> found

let check ?known ?shapes ?asked plan =
  match faults ?known ?shapes ?asked plan with
  | [] -> ()
  | first :: others ->
      let more = if others = [] then "" else Printf.sprintf "\n  and %d more functions with such a fault" (List.length others) in
      raise
        (Wrong
           (Printf.sprintf
              "the memory plan is wrong; this is a mistake in the compiler, not in the program\n  %s%s\n\
              \  To report it: the files of the program, all of this message, and what TESSERA_CHECK_PLAN=0 tessera core FILE prints, where the names v1, v2, … stand." first more))
