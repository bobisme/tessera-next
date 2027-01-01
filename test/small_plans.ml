(* Random small memory plans, each of them run on every input that it can get. So it is known whether something goes wrong in one: somebody looks at a word that is 0, a value does not
   fit its table, or an object is given back twice or never. src/plan_check.ml has to say the same of all of them. If it accepts a wrong one, it has a hole; if it refuses a right one, that is a
   false alarm. In test/parts/plans.ml, and more of them with ./check plans small SEED COUNT.

   A plan gets three options as words, an object with three cases that is lent, and one that it has to give back. Some have marks (`Core.gone`): one that says something else than what
   happens there makes the plan wrong. One also says that a variable was the object in one of these two (`Left_out`): then only marks may name it. *)

open Tessera
open Core

let cases_of_object = 3
let options = 3
let shape n there = { numbers = [ (0, Int64.of_int n) ]; there; opened = [] }
let option = [ shape 0 []; shape 1 [ 1 ] ]
let value ?(first = 0) ?(last = first + 1) shapes = { first; last; shapes }

(* The parameters are objects with an object in them (`Ref`), and options, each as its number and its word. `owned`: those that the function takes over; the others are lent. *)
type plan = { func : func; kinds : kind Table.t; many : (int, shaped list) Hashtbl.t; variables : int; owned : int list; words_asked : bool (* somebody asks for the case of a word of an object *) }

let pick all = List.nth all (Random.int (List.length all))
let chance n = Random.int n = 0
let int n = Int (Int64.of_int n)
let is n x = Op (IEqual, [ Var x; int n ])

(* A few that do not fit into an int, or not into its half. Here and there one stands instead of 0, 1 or 2. *)
let large = [ 5_000_000_000L; -5_000_000_000L; 0x4000_0000_0000_0000L; Int64.min_int; Int64.max_int ]
(* For whoever only asks whether two are the same. *)
let as_int n = if n >= 0L && n < 100L then Int64.to_int n else match List.find_index (Int64.equal n) large with Some i -> 100 + i | None -> Int64.to_int n
let some_number () = if chance 5 then pick large else Int64.of_int (Random.int 3)

(* What can be used at a place. `words`: each word that may be 0, with the number that says so. `labels`: whether the object still has to be given back there. *)
type here = { numbers : int list; words : (int * int) list; labels : (int * bool) list; owes : bool }

let draw () =
  let kinds = Table.create 64 and many = Hashtbl.create 8 and next = ref 0 and labels = ref 0 and cases = ref [] and words_asked = ref false in
  let fresh kind = incr next; Table.replace kinds !next kind; !next in
  let given = List.init options (fun _ -> let n = fresh Raw in (n, fresh Maybe)) in
  let object_ = fresh Ref in
  let own = fresh Ref in
  (* A part that nobody gives back is wrong wherever two ways meet behind it, also if they only stop then. So it stays away from there. *)
  let give_back ?(alone = false) e =
    if chance 4 then
      let part = fresh Ref in
      Open (own, { size = 1; refs = [| true |]; always = true; case = 0 }, [ (0, part) ], None, if alone && chance 10 then e else Drop (part, e))
    else Drop (own, e)
  in
  let settled here e = if chance 60 then e else if here.owes then give_back ~alone:(here.labels = []) e else e in
  let look (w, _) = Length (Var w) in
  let rec go depth here =
    let deeper here = go (max 0 (depth - 1)) here in
    let ends here = settled here (match Random.int 5 with 0 -> look (pick here.words) | 1 | 2 -> let (_, n) as word = pick here.words in If (is 1 n, look word, int 0) | _ -> int 0) in
    let jumps = List.filter (fun (_, owes) -> here.owes || not owes) here.labels in
    if depth = 0 then
      if jumps <> [] && Random.bool () then let label, owes = pick jumps in if here.owes && not owes then give_back (Jump label) else Jump label
      else ends here
    else
      match Random.int 16 with
      | 0 | 1 | 2 -> If (is (Random.int 3) (pick here.numbers), deeper here, deeper here)
      | 3 | 4 | 5 ->
          incr labels;
          let label = !labels and owes = here.owes && Random.bool () in
          let inside = { here with labels = (label, owes) :: here.labels } in
          let jump () = if here.owes && not owes then give_back (Jump label) else Jump label in
          let first = if Random.bool () then If (is (Random.int 2) (pick here.numbers), If (is (Random.int 2) (pick here.numbers), deeper here, jump ()), jump ()) else deeper inside in
          Block (label, first, deeper { here with owes })
      | 6 ->
          let x = fresh Raw in
          let known () = Int (some_number ()) in
          let one = If (is (Random.int 2) (pick here.numbers), known (), known ()) in
          Let (x, (if Random.bool () then one else If (is (Random.int 2) (pick here.numbers), one, known ())), deeper { here with numbers = x :: here.numbers })
      | 7 ->
          let x = fresh Raw in
          cases := x :: !cases;
          Let (x, Tag (Var object_, cases_of_object), deeper { here with numbers = x :: here.numbers })
      | 8 | 9 -> new_value depth here
      | 10 -> two_values depth here
      | 11 -> inner_value depth here
      | 13 | 14 -> marked depth here
      | 12 when here.owes -> give_back (deeper { here with owes = false })
      | _ -> arms here
  (* One more option, made of another one. *)
  and made here =
    let w, n = pick here.words in
    let some = Words [ (if chance 3 then Var n else int 1); Var w ] and none = Words [ int 0; int 0 ] in
    let or_none test = If (test, some, none) in
    (* The other one as it is: nobody has asked which case it is. *)
    let same = Words [ Var n; Var w ] in
    match Random.int 7 with
    | 5 -> If (is (Random.int 2) (pick here.numbers), same, or_none (is 1 n))
    | 6 -> let v, m = pick here.words in If (is (Random.int 2) (pick here.numbers), same, if Random.bool () then Words [ Var m; Var v ] else none)
    | 0 -> or_none (is 1 n)
    | 1 -> If (is (Random.int 3) (pick here.numbers), or_none (is 1 n), none)
    | 2 -> If (is 1 n, or_none (is (Random.int 2) (pick here.numbers)), none)
    | 3 -> incr labels; Block (!labels, If (is 1 n, some, Jump !labels), none)
    | _ -> if chance 5 then some else or_none (is 1 n)
  and new_value depth here =
    let x = fresh Raw in
    let y = fresh Maybe in
    Hashtbl.replace many x [ value option ];
    Many ([ x; y ], made here, go (depth - 1) { here with numbers = x :: here.numbers; words = (y, x) :: here.words })
  and two_values depth here =
    let x = fresh Raw in let y = fresh Maybe in let z = fresh Raw in let u = fresh Maybe in
    Hashtbl.replace many x [ value option; value ~first:2 option ];
    let w, n = pick here.words and v, m = pick here.words in
    let both a b = Words ((if a then [ int 1; Var w ] else [ int 0; int 0 ]) @ if b then [ int 1; Var v ] else [ int 0; int 0 ]) in
    let second a = If (is 1 m, both a true, both a false) in
    let made = if chance 3 then If (is 1 n, second true, both false false) else If (is 1 n, second true, second false) in
    Many ([ x; y; z; u ], made, go (depth - 1) { here with numbers = x :: z :: here.numbers; words = (y, x) :: (u, z) :: here.words })
  (* On one way only: a value with a new object and with a word or a number that was there before. What its table says of that holds only on this way. *)
  and inner_value depth here =
    let x = fresh Raw in let y = fresh Maybe in
    let behind made here = let z = fresh Raw in Let (z, made, go (depth - 1) here) in
    let one_or_none = [ shape 0 [ 1 ]; shape 1 [ 1 ] ] in
    match Random.int 3 with
    | 0 ->
      let w, n = pick here.words in
      let z = fresh Maybe in
      Hashtbl.replace many x [ value ~last:2 [ shape 1 [ 1; 2 ] ] ];
      behind (If (is 1 n, Many ([ x; y; z ], Words [ int 1; Var w; Str "a" ], int 0), int 0)) here
    | 1 ->
        (* The first one who asks for the case stands inside. *)
        let tag = fresh Raw in
        Hashtbl.replace many x [ value one_or_none ];
        let inside = Many ([ x; y ], Let (tag, Tag (Var object_, cases_of_object), If (is 2 tag, Stop "no", Words [ Var tag; Str "a" ])), int 0) in
        behind (If (is 1 (pick here.numbers), inside, int 0)) here
    | _ ->
      let tag = fresh Raw in
      cases := tag :: !cases;
      Hashtbl.replace many x [ value one_or_none ];
      Let (tag, Tag (Var object_, cases_of_object), behind (If (is 2 tag, int 0, Many ([ x; y ], Words [ Var tag; Str "a" ], int 0))) { here with numbers = tag :: here.numbers })
  (* A mark that may be true or not: most of them stand behind a test, and speak of what it asks for. *)
  and marked depth here =
    let deeper () = go (max 0 (depth - 1)) here in
    let mark because rest = Gone ({ because; lost = [] }, rest) in
    let some = some_number in
    match Random.int 7 with
    | 6 -> left_out depth here
    | 0 -> mark (No_jump (if here.labels = [] || Random.bool () then 1000 else fst (pick here.labels))) (deeper ())
    | 1 ->
        let leaves () =
          match List.filter (fun (_, owes) -> owes = here.owes) here.labels with
          | [] -> Stop "no"
          | all -> if chance 3 then Stop "no" else Jump (fst (pick all))
        in
        mark Never_gives (If (is (Random.int 2) (pick here.numbers), leaves (), if chance 4 then deeper () else leaves ()))
    | _ ->
        let x = pick here.numbers in
        (* Nobody may ask for a case that there is not. *)
        let n = if List.mem x !cases then Int64.of_int (Random.int 3) else some () in
        let about value yes =
          let n = if chance 8 then some () else n and other = some () in
          if yes then if Random.bool () then Is { value; found = n } else Is_not { value; asked = other; found = n }
          else if chance 3 then Is { value; found = other }
          else Is_not { value; asked = n; found = other }
        in
        let value = Var (if chance 8 then pick here.numbers else x) in
        if chance 3 then
          (* Of the object: the mark names it, not the variable that has the number. *)
          let tag = fresh Raw in
          let value = Tag (Var object_, 0) and n = if List.mem n large then 0L else n in
          Let (tag, Tag (Var object_, cases_of_object), If (Op (IEqual, [ Var tag; Int n ]), mark (about value true) (deeper ()), mark (about value false) (deeper ())))
        else If (Op (IEqual, [ Var x; Int n ]), mark (about value true) (deeper ()), mark (about value false) (deeper ()))
  (* The object in `object_` or `own` is read and its case asked for. Behind that, and maybe behind the end of `own`, a mark names it as a variable that nothing reads any more. *)
  and left_out depth here =
    let mark because rest = Gone ({ because; lost = [] }, rest) in
    let word = { size = 1; refs = [| true |]; always = true; case = 0 } in
    let from = if here.owes && Random.bool () then own else object_ in
    let other = if from = own then object_ else own in
    let part = fresh Ref and tag = fresh Raw and v = fresh Ref in
    words_asked := true;
    cases := tag :: !cases;
    let n = Random.int 3 in
    let arm yes =
      let here = { here with numbers = tag :: here.numbers } in
      let gone = here.owes && chance 3 in
      let here = if gone then { here with owes = false } else here in
      let number () = Int64.of_int (Random.int 3) in
      let n = if chance 8 then number () else Int64.of_int n in
      let value = Tag (Var v, 0) in
      let because = if yes then if Random.bool () then Is { value; found = n } else Is_not { value; asked = number (); found = n } else if chance 3 then Is { value; found = number () } else Is_not { value; asked = n; found = number () } in
      let rest = go (max 0 (depth - 1)) here in
      let rest = if chance 12 then Let (fresh Raw, look (v, 0), rest) else rest in
      let rest = mark because rest in
      let rest = if chance 20 then rest else mark (Left_out (v, Part (Var (if chance 8 then other else from), (if chance 20 then 1 else 0), word))) rest in
      if gone then give_back rest else rest
    in
    Let (tag, Let (part, Part (Var from, 0, word), Tag (Var part, cases_of_object)), If (is n tag, arm true, arm false))
  (* A match of two values. The last arm has no test, as Flat and Memory leave it. Sometimes an arm is missing, or looks at the wrong word. *)
  and arms here =
    let a = pick here.words in
    let b = pick here.words in
    let with_object = chance 3 in
    let tag = if with_object then fresh Raw else snd b in
    let all = List.concat_map (fun i -> List.init (if with_object then cases_of_object else 2) (fun j -> (i, j))) [ 0; 1 ] in
    let mixed = List.map snd (List.sort compare (List.map (fun arm -> (Random.bits (), arm)) all)) in
    let mixed = if chance 5 then List.tl mixed else mixed in
    let body (i, j) =
      let look_at there word e = if there <> chance 40 then let x = fresh Raw in Let (x, look word, e) else e in
      settled here (look_at (i = 1) a (if with_object then int 0 else look_at (j = 1) b (int 0)))
    in
    let rec arms = function
      | [ last ] -> body last
      | ((i, j) as arm) :: rest -> incr labels; let label = !labels in Block (label, If (is i (snd a), If (is j tag, body arm, Jump label), Jump label), arms rest)
      | [] -> settled here (int 0)
    in
    if with_object then Let (tag, Tag (Var object_, cases_of_object), arms mixed) else arms mixed
  in
  let body = go (2 + Random.int 5) { numbers = List.map fst given; words = List.map (fun (n, w) -> (w, n)) given; labels = []; owes = true } in
  let params = List.concat_map (fun (n, w) -> [ (n, Raw); (w, Maybe) ]) given @ [ (object_, Ref); (own, Ref) ] in
  { func = { name = "f"; params; results = [ Raw ]; body }; kinds; many; variables = !next; owned = [ own ]; words_asked = !words_asked }

exception Goes_wrong
exception Stops
exception Jumped of int

(* `outside`: the caller has a holder too, and wants it to be there still. `is_there`: false for the word 0 of an option. Nobody may use that one, but its holders count too: the checker
   counts them, since it mostly does not know that the word is 0. *)
type word = Number of int | Object of thing
and thing = { mutable holders : int; part : word; outside : bool; is_there : bool; case : int }

let is_number n = function Number m -> m = n | Object _ -> false
let is_there = function Object one -> one.is_there | Number _ -> false

(* Gives whether the holders of all words that were 0 came out right too. If not, nothing goes wrong, but the checker may refuse the plan. `case`: that of all objects but those in others, `inside`: that of the object in each one that is lent, and in each that is not, `seen`: the marks that a
   run comes by, and what was there of the number that each speaks of. *)
let run ~seen plan given case inside =
  let values = Array.make (plan.variables + 1) (Number 0) and left_out = Hashtbl.create 4 and all = ref [] and is_strict = ref false in
  let thing ?(part = Number 0) ?(is_there = true) ?(case = case) outside = let one = { holders = 1; part; outside; is_there; case } in all := one :: !all; Object one in
  let start at (v, kind) =
    let bit = (given lsr at) land 1 and lent = not (List.mem v plan.owned) in
    values.(v) <- (match kind with Raw -> Number bit | Maybe -> thing ~is_there:(bit = 1) lent | Ref -> thing ~part:(thing ~case:(if lent then fst inside else snd inside) lent) lent);
    if kind = Maybe then at + 1 else at
  in
  ignore (List.fold_left start 0 plan.func.params);
  let alive = function Object one when one.is_there && one.holders > 0 -> one | _ -> raise Goes_wrong in
  let by n = function
    | Object one when not one.is_there -> if one.holders < 1 then is_strict := true; one.holders <- one.holders + n
    | word -> let one = alive word in one.holders <- one.holders + n
  in
  let rec drop word =
    by (-1) word;
    match word with Object { holders = 0; is_there = true; part = Object _ as part; _ } -> drop part | _ -> ()
  in
  let rec word e = match go e with [ one ] -> one | _ -> raise Goes_wrong
  and go e =
    match e with
    | Var v -> [ values.(v) ]
    | Int n -> [ Number (as_int n) ]
    | Str _ -> [ thing true ]
    | Tag (a, _) -> [ Number (alive (word a)).case ]
    | Length a -> ignore (alive (word a)); [ Number 5 ]
    | Part (a, _, _) -> [ (alive (word a)).part ]
    | Op (_, [ a; b ]) -> ( match (word a, word b) with Number a, Number b -> [ Number (Bool.to_int (a = b)) ] | _ -> raise Goes_wrong)
    | Words all -> List.map word all
    | Let (v, a, b) -> values.(v) <- word a; go b
    | Many (vs, a, b) ->
        let words = Array.of_list (List.map2 (fun v word -> if Table.find plan.kinds v = Maybe then option_word word else word) vs (go a)) in
        let is_right { first; last; shapes } =
          let has (shape : shape) =
            let rec objects at = first + at > last || (is_there words.(first + at) = List.mem at shape.there && objects (at + 1)) in
            List.for_all (fun (at, n) -> is_number (as_int n) words.(first + at)) shape.numbers && objects 1
          in
          List.exists has shapes
        in
        if not (List.for_all is_right (Hashtbl.find plan.many (List.hd vs))) then raise Goes_wrong;
        List.iteri (fun i v -> values.(v) <- words.(i)) vs;
        go b
    | If (a, b, c) -> if is_number 0 (word a) then go c else go b
    | Block (label, a, b) -> ( try go a with Jumped l when l = label -> go b)
    | Jump label -> raise (Jumped label)
    | Stop _ -> raise Stops
    | Dup (v, e) -> by 1 values.(v); go e
    | Drop (v, e) -> drop values.(v); go e
    | Open (v, _, [ (_, part) ], _, e) ->
        let one = alive values.(v) in
        if one.holders > 1 then by 1 one.part;
        one.holders <- one.holders - 1;
        values.(part) <- one.part;
        go e
    | Gone (({ because = Is { value; _ } | Is_not { value; _ }; _ } as mark), e) -> seen := (mark, in_mark value) :: !seen; go e
    | Gone ({ because = Left_out (v, Part (Var x, 0, _)); _ }, e) -> (
        (* The object may be gone. `v` gets no value: who uses it as if it had one goes wrong. *)
        match values.(x) with
        | Object { part = Object _ as part; _ } -> Hashtbl.replace left_out v part; go e
        | _ -> raise Goes_wrong)
    | Gone ({ because = Never_gives; _ }, e) -> ignore (go e); raise Goes_wrong
    | Gone ({ because = No_jump label; _ }, e) -> ( try go e with Jumped l when l = label -> raise Goes_wrong)
    | _ -> raise Goes_wrong
  and in_mark = function
    | Tag (Var v, _) -> ( match Option.value (Hashtbl.find_opt left_out v) ~default:values.(v) with Object { is_there = true; case; _ } -> Number case | _ -> raise Goes_wrong)
    | value -> word value
  (* A 0 that stands in the plan is an option without a holder, or with one: here it has one, so a plan that only borrows it counts as one that may be refused. *)
  and option_word = function
    | Number 0 -> thing ~is_there:false false
    | Object { is_there = false; holders; _ } as word when holders < 1 -> is_strict := true; word
    | word -> word
  in
  match go plan.func.body with
  | exception Stops -> true
  | _ ->
      let is_right one = one.holders = Bool.to_int one.outside in
      if List.exists (fun one -> one.is_there && not (is_right one)) !all then raise Goes_wrong;
      (not !is_strict) && List.for_all is_right !all

type answer = Right | Right_but_strict | Wrong

(* Of all inputs together. *)
let answer plan =
  let seen = ref [] and inside n = (n / cases_of_object, n mod cases_of_object) in
  let one answer n =
    if answer = Wrong then Wrong else match run ~seen plan (n / cases_of_object mod (1 lsl options)) (n mod cases_of_object) (inside (n / (cases_of_object lsl options))) with true -> answer | false -> Right_but_strict | exception Goes_wrong -> Wrong
  in
  let answer = Seq.fold_left one Right (Seq.init ((cases_of_object lsl options) * if plan.words_asked then cases_of_object * cases_of_object else 1) Fun.id) in
  (* What a mark says of a number, against all that the number was there. *)
  let is_true (mark, _) =
    let was n = List.exists (fun (other, m) -> other == mark && m = Number (as_int n)) !seen in
    match mark.because with
    | Is { found; _ } -> List.for_all (fun (other, m) -> other != mark || m = Number (as_int found)) !seen
    | Is_not { asked; found; _ } -> asked <> found && was found && not (was asked)
    | Never_gives | No_jump _ | Left_out _ -> true
  in
  if answer = Wrong || List.for_all is_true !seen then answer else Wrong

(* What the checker refuses. Any exception out of it is a mistake in the checker, and no refusal. *)
let faults plan =
  let modes = Hashtbl.create 1 and of_params = Hashtbl.create 1 in
  let params = plan.func.params in
  Hashtbl.replace modes "f" (Array.of_list (List.map (fun (v, _) -> List.mem v plan.owned) params));
  Hashtbl.replace of_params "f" (List.concat (List.mapi (fun i (_, kind) -> if kind = Maybe then [ value ~first:(i - 1) option ] else []) params));
  match Plan_check.faults ~shapes:{ of_params; of_results = Hashtbl.create 1; of_many = plan.many } ([ plan.func ], plan.kinds, modes) with
  | said -> Ok said
  | exception e -> Error (Printexc.to_string e)

(* `excused`: they do nothing wrong, but the checker refused them and may do so. The others with the seed, the plan and what was said of it. *)
type found = { right : int; wrong : int; excused : int; holes : (int * string * string) list; false_alarms : (int * string * string) list; ended : (int * string * string) list }

(* `right`: None if the checker may refuse it. *)
let look_with ~draw ~right seed count =
  let one found i =
    let seed = seed + i in
    Random.init seed;
    let plan = draw () in
    let with_ why others = (seed, print plan.func, why) :: others in
    match faults plan with
    | Error why -> { found with ended = with_ ("the checker ends with " ^ why) found.ended }
    | Ok said -> (
        match (said, right plan said) with
        | [], (Some true | None) -> { found with right = found.right + 1 }
        | [], Some false -> { found with holes = with_ "accepted, but it goes wrong" found.holes }
        | _, Some false -> { found with wrong = found.wrong + 1 }
        | _, None -> { found with excused = found.excused + 1 }
        | why :: _, Some true -> { found with false_alarms = with_ why found.false_alarms })
  in
  Seq.fold_left one { right = 0; wrong = 0; excused = 0; holes = []; false_alarms = []; ended = [] } (Seq.init count Fun.id)

let look = look_with ~draw ~right:(fun plan _ -> Some (answer plan <> Wrong))

(* In one line, and the smallest ones of each sort. *)
let said found =
  let few all =
    let sorted = List.sort (fun (_, a, _) (_, b, _) -> Int.compare (String.length a) (String.length b)) all in
    String.concat "" (List.map (fun (seed, plan, why) -> Printf.sprintf "seed %d: %s\n%s\n" seed why plan) (List.take 2 sorted))
  in
  Printf.sprintf "%s%s%ssmall plans: %d right ones, %d wrong ones, %d refused with an excuse, %d holes, %d false alarms, %d where the checker ends" (few found.ended) (few found.holes) (few found.false_alarms)
    found.right found.wrong found.excused (List.length found.holes) (List.length found.false_alarms) (List.length found.ended)

let is_good found = found.holes = [] && found.false_alarms = [] && found.ended = [] && found.right > 0 && found.wrong > 0
