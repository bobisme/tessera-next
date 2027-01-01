(* Is something gone from a program that no mark speaks of (`Core.gone`)? A second opinion on flat.ml and memory.ml, so it uses nothing of those files.

   For each function it counts the steps that can stop the program or do something: calls, function values that are called, checked arithmetic, stops, constants that are worked out
   once, and all that the runtime is asked for. Each of them stands in the plan or in what a mark says was taken out as often as it stood in the function before: never less, and
   never more. Only the stop `Core.no_test` may be new, and only directly under a mark. If what stood behind that stop went too, the lost piece has the stop once more, as the value of
   a step, and the mark in front of that step (`Core.before_marks`): so there, and only there, this counts as directly under it. A step is known by its kind, its name, and the place in the program that it has or names.
   Variables have other numbers in the plan, so nothing is said of them.

   The branches are counted too, since a test that goes with an arm that only gives a value changes the result without a word: each `If` stands in the plan or in a lost piece, or went
   with a mark (`took_an_if`). They have no names, so only their number counts. The plan may have more of them, but no more than it has `If` that only make an object or only read the
   words of one (`only_makes`): f(x) ← half(x) gets the Option of `half` in words, and as a function value it has to give an object, so it asks for the case.

   A call may stand in both arms of a new `If`: whoever hands over the words of an object that lies somewhere does that behind the test of its case (`opened` in flat.ml). So a call may
   be there once more for each `If` whose arms both come to it before any other step, as far as the function did not have such an `If` before. If it is, there has to be one `If` more
   for it, no less and no more.

   Two things may go without a mark, since nobody can notice it:
   - `I64_text`: of a number that is known the text stands in the program instead. It cannot stop and does nothing.
   - `Once` around a constant whose whole value stands in the program. What would have to be worked out in it is counted all the same.

   What it cannot see:
   - code that was moved to a wrong place: into the other arm, or in front of a test. It is still there.
   - other arguments, an operation that is not checked, a read, or a test that asks for something else.
   - an `If` that is gone without a mark, if the same function got a new one that makes an object or reads its words.
   - whether the reason of a mark is true, whether a test was worked out wrongly before the mark was made, whether the arms were swapped (`Core.arms` decides that for all passes), and whether what a mark calls lost had to go. Above all: if a test went with a call in it, and the mark has that call too, all is well here.
   - one of two steps that look the same: which of them is gone, or that one is lost where the other was doubled.
   - an old stop `no_test` that is lost while a new one came under a mark. And where an old one stands under a mark now, whether it was lost or not, one test of the same function may
     go without a word, wherever that stood.
   - what the passes in front of `before` took out. *)

open Core

type place = Text of string | Given (* the caller says which *)

type step =
  | Calls of string * Place.pos
  | Calls_value of Place.pos
  | Checks of checked * place
  | Checks_size of place
  | Stops of string
  | Stops_with of string * string * place
  | Asks of string * string list * Place.pos (* a function of the runtime, and the texts among what it gets: for a stop they say where and why *)
  | Works_out of string
  | Branches (* all `If`: nothing tells one from another *)

(* `marked`: only of `no_test`, those directly under a mark. `pairs`: only of a call, the `If` whose arms both come to it first: those in the plan and in lost pieces, less those that
   were there before. *)
type count = { step : step; mutable before : int; mutable stays : int; mutable lost : int; mutable marked : int; mutable pairs : int }

let step_of e =
  let place = function Message text | Str text -> Text text | _ -> Given in
  match e with
  | Call (f, _, pos) -> Some (Calls (f, pos))
  | Apply (_, _, _, pos) -> Some (Calls_value pos)
  | Checked (op, _, _, at) -> Some (Checks (op, place at))
  | Finite (_, at) -> Some (Checks_size (place at))
  | Stop why -> Some (Stops why)
  | StopNumbers (at, _, sign, _, why) -> Some (Stops_with (sign, why, place at))
  | Runtime ("I64_text", _, _) -> None
  | Runtime (f, es, mark) -> Some (Asks (f, List.filter_map (function Message text | Str text -> Some text | _ -> None) es, mark.pos))
  | Once (name, _, _) -> Some (Works_out name)
  | _ -> None

(* Also of what only a finished plan has. *)
let parts = function
  | Dup (_, e) | Drop (_, e) | Release (_, e) | Open (_, _, _, _, e) -> [ e ]
  | Reuse (_, es, _) -> es
  | e -> Cases.parts e

(* Only for a constant: it has no parameters, so a variable in it is one of these too. *)
let rec stands_in_program = function
  | Gone (_, e) | Dup (_, e) -> stands_in_program e
  | Let (_, a, b) -> stands_in_program a && stands_in_program b
  | Var _ | Fixed _ | Str _ | Message _ | Plain _ | Int _ | Closure (_, [], _) -> true
  | _ -> false

type answer = Yes | No | Perhaps

(* Did an `If` go with this mark, beside those in its lost pieces?
   - `Is` and `Is_not`: a test, and the arm that is among what is lost.
   - But an `Is_not` with a stop `no_test` behind it was mostly a read of a word that another case has. Behind that everything goes, which may leave marks of its own in between. Only if
     that stop is an old one it may be the arm that stayed: `Perhaps`.
   - `Never_gives` with two pieces: both arms, since the test stops or goes away. With one piece it was a Let.
   - `No_jump`: that was a Block. *)
let took_an_if ~in_lost gone rest =
  let rec is_read = function
    | Gone ({ because = Never_gives | No_jump _ | Left_out _; _ }, rest) -> is_read rest
    | Stop why -> why = no_test
    | Let (_, Stop why, _) | Many (_, Stop why, _) -> in_lost && why = no_test
    | _ -> false
  in
  match (gone.because, gone.lost) with
  | Is _, _ :: _ -> Yes
  | Is_not _, _ :: _ -> if is_read rest then Perhaps else Yes
  | Never_gives, [ _; _ ] -> Yes
  | _ -> No

(* Whoever needs a value as an object, but gets it in words, asks for its case and makes the object. The other way round it reads the words. Only these `If` may be new, and those
   with a call in both arms. *)
let rec only_makes = function
  | Object _ | Reuse _ | Fixed _ | Plain _ | Var _ | Words _ | Part _ | Tag _ -> true
  | Stop why -> why = no_test (* an arm that nobody can come to *)
  | Let (_, a, b) | Many (_, a, b) -> only_makes a && only_makes b
  | If (_, a, b) -> only_makes a && only_makes b
  | Gone (_, e) | Dup (_, e) | Drop (_, e) | Release (_, e) | Open (_, _, _, _, e) -> only_makes e
  | _ -> false

let shown step =
  let at (pos : Place.pos) = if pos.line = 0 then "" else Printf.sprintf ", %s:%d:%d" pos.file pos.line pos.col in
  let quoted text = Place.quoted text in
  let named = function Text text -> ", at " ^ quoted text | Given -> ", at a place that the caller gives" in
  match step with
  | Calls (f, pos) -> Printf.sprintf "the call of %s%s" f (at pos)
  | Calls_value pos -> "the call of a function value" ^ at pos
  | Checks (op, place) -> Printf.sprintf "the checked %s%s" (match op with CAdd -> "+" | CSub -> "-" | CMul -> "×") (named place)
  | Checks_size place -> "the check whether an F64 got too large" ^ named place
  | Stops why -> "the stop " ^ quoted why
  | Stops_with (sign, why, place) -> Printf.sprintf "the stop %s%s" (quoted (sign ^ "…" ^ why)) (named place)
  | Asks (f, texts, pos) -> Printf.sprintf "the call of tes_%s(%s)%s" f (String.concat ", " (List.map quoted texts)) (at pos)
  | Branches -> "an if, with one of its arms,"
  | Works_out name -> "what works out the constant " ^ name ^ " only once"

(* Most steps have a place, which says nearly which one it is. One table for all functions: asking and making them was most of what this file cost. *)
module Counts = Hashtbl.Make (struct
  type t = step

  (* The general `=` took a third of the time here, and these are nearly all steps. *)
  let equal a b =
    let same (p : Place.pos) (q : Place.pos) = p == q || (p.line = q.line && p.col = q.col && String.equal p.file q.file) in
    let same_place p q = match (p, q) with Text a, Text b -> String.equal a b | Given, Given -> true | _ -> false in
    match (a, b) with
    | Calls (f, p), Calls (g, q) -> same p q && String.equal f g
    | Checks (f, p), Checks (g, q) -> f = g && same_place p q
    | Stops a, Stops b -> String.equal a b
    | Asks (f, a, p), Asks (g, b, q) -> same p q && String.equal f g && List.equal String.equal a b
    | _ -> a = b

  let at (pos : Place.pos) = (pos.line * 1021) + pos.col
  let named = function Text text -> Hashtbl.hash text | Given -> 7

  let hash = function
    | Calls (_, pos) -> at pos
    | Calls_value pos -> at pos + 1
    | Asks (f, _, pos) -> at pos + String.length f
    | Checks (_, place) | Checks_size place | Stops_with (_, _, place) -> named place
    | Stops why | Works_out why -> Hashtbl.hash why
    | Branches -> 0
end)

let counts = Counts.create 256

let of_function (before : func) (plan : func) =
  Counts.reset counts;
  let new_count step = { step; before = 0; stays = 0; lost = 0; marked = 0; pairs = 0 } in
  let branches = new_count Branches in
  let all = ref [ branches ] in
  let count step =
    match Counts.find_opt counts step with
    | Some count -> count
    | None ->
        let count = new_count step in
        Counts.add counts step count;
        all := count :: !all;
        count
  in
  let was c = c.before <- c.before + 1 and stays c = c.stays <- c.stays + 1 and lost c = c.lost <- c.lost + 1 in
  let makers = ref 0 and perhaps = ref 0 in
  let marked () = let c = count (Stops no_test) in c.marked <- c.marked + 1 in
  (* What a piece comes to first: a call, `nothing` if there is no step in it, or `other`. *)
  let nothing = new_count (Stops "") and other = new_count (Stops "") in
  let behind first next = if first == nothing then next else first in
  (* Most of what it goes through is no step, and has one or two parts or none: no list for these. *)
  let rec walk ~in_lost ~in_plan add e =
    let of_arms a b =
      if a != b then other
      else (
        if a != nothing && a != other then a.pairs <- (if in_plan then a.pairs + 1 else a.pairs - 1);
        a)
    in
    let rec go e =
      match e with
      | Var _ | Int _ | Str _ | Message _ | Plain _ | Fixed _ -> nothing
      | Jump _ -> other
      | Let (_, a, b) | Many (_, a, b) -> let first = go a in behind first (go b)
      | Block (_, a, b) -> ignore (go a); ignore (go b); other
      | If (test, a, b) ->
          add branches;
          if in_plan && only_makes a && only_makes b then incr makers;
          let first = go test in
          let a = go a in
          behind first (of_arms a (go b))
      | Length a | Part (a, _, _) | Tag (a, _) | Dup (_, a) | Drop (_, a) | Release (_, a) | Open (_, _, _, _, a) -> go a
      | Op (_, es) | Object (_, es, _) | Words es -> all es
      | Gone (gone, rest) -> (
          let went = took_an_if ~in_lost gone rest in
          (match went with
          | Yes -> lost branches; if List.for_all only_makes gone.lost && only_makes rest then incr makers
          | Perhaps -> incr perhaps
          | No -> ());
          (* With a read nothing else goes: what such a mark has there is not taken for lost. *)
          let pieces = match gone.because with Left_out _ -> [] | _ -> List.map (walk ~in_lost:true ~in_plan:true lost) gone.lost in
          match rest with
          (* Behind `Is` it is the arm that stayed, so it is an old one. *)
          | Stop why when why = no_test && (match gone.because with Is _ | Left_out _ -> false | _ -> true) -> (
              marked ();
              (* If this is an arm that nobody can come to: what it came to before. *)
              match pieces with [ piece ] -> piece | _ -> other)
          | (Let (_, Stop why, behind) | Many (_, Stop why, behind)) when in_lost && why = no_test -> marked (); ignore (go behind); other
          | _ -> (
              let rest = go rest in
              match (went, pieces) with Yes, [ piece ] -> of_arms piece rest | _ -> rest))
      | e -> (
          let first = all (parts e) in
          match step_of e with
          | None -> first
          | Some step ->
              let c = count step in
              add c;
              behind first (match step with Calls _ -> c | _ -> other))
    and all es = List.fold_left (fun first e -> let next = go e in behind first next) nothing es in
    go e
  in
  ignore (walk ~in_lost:false ~in_plan:false was before.body);
  ignore (walk ~in_lost:false ~in_plan:true stays plan.body);
  (match before.body with Once (name, _, _) when stands_in_program plan.body -> stays (count (Works_out name)) | _ -> ());
  (* Calls that are there once more, each because of a new `If`. *)
  let more = List.fold_left (fun more c -> if c.pairs <= 0 then more else more + max 0 (c.stays + c.lost - c.before)) 0 !all in
  (* So many old stops `no_test` stand under a mark now. A new one stands there only behind a read. *)
  (match Counts.find_opt counts (Stops no_test) with
  | Some c -> branches.lost <- branches.lost + min !perhaps (max 0 (min (c.before - c.stays - c.lost) (branches.before + more - branches.stays - branches.lost)))
  | None -> ());
  let fault c =
    let more = if c.step = Branches then more else 0 in
    let say what =
      let for_calls = if more = 0 then "" else Printf.sprintf ", and %d more for calls that stand in both arms now" more in
      Some (Printf.sprintf "in %s: %s %s\n  before: %d%s; in the plan: %d; in what marks say was taken out: %d" plan.name (shown c.step) what c.before for_calls (c.stays + c.marked) c.lost)
    in
    if c.stays + c.lost + c.marked < c.before + more then say "is gone, and no mark says so"
    else if c.stays + c.lost > c.before + more + (if c.step = Branches then !makers else max 0 c.pairs) then say (if c.step = Stops no_test then "is new, but does not stand directly under a mark" else "stands there more often than before")
    else None
  in
  List.filter_map fault (List.rev !all)

(* `passed`: these functions of the plan, by their place in it, have been looked at before (passed_plans.ml). The function with this name stands at the same place in `before`, and there is
   no second one. *)
let faults ?passed ~(before : func list) (plan : func list) =
  let not_passed all = match passed with None -> all | Some passed -> List.filteri (fun i _ -> not (passed i)) all in
  let before = not_passed before and plan = not_passed plan in
  let left = Texts.create (List.length before) in
  List.iter (fun (f : func) -> Texts.replace left f.name f) before;
  let one (f : func) =
    match Texts.find_opt left f.name with
    | None -> [ Printf.sprintf "in %s: the whole function is new, or stands there twice" f.name ]
    | Some was ->
        Texts.remove left f.name;
        of_function was f
  in
  let found = List.concat_map one plan in
  found @ List.filter_map (fun (f : func) -> if Texts.mem left f.name then Some (Printf.sprintf "in %s: the whole function is gone" f.name) else None) before

let check ?passed ~before plan =
  match faults ?passed ~before plan with
  | [] -> ()
  | first :: others ->
      let more = if others = [] then "" else Printf.sprintf "\n  and %d more such faults" (List.length others) in
      raise
        (Plan_check.Wrong
           (Printf.sprintf
              "something was lost on the way to the memory plan, or came into it; this is a mistake in the compiler, not in the program\n  %s%s\n\
              \  To report it: the files of the program, and all of this message." first more))
