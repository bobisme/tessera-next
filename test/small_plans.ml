(* Random small memory plans, each of them run on every input that it can get. So it is known whether something goes wrong in one: somebody looks at a word that is 0, a value does not
   fit its table, or an object is given back twice or never. src/plan_check.ml has to say the same of all of them. If it accepts a wrong one, it has a hole; if it refuses a right one, that is a
   false alarm. In test/parts/plans.ml, and more of them with ./check plans small SEED COUNT.

   A plan gets three options as words, an object with three cases that is lent, and one that it has to give back. Some have marks (`Core.gone`): one that says something else than what
   happens there makes the plan wrong. *)

open Tessera
open Core

let cases_of_object = 3
let options = 3
let shape n there = { numbers = [ (0, Int64.of_int n) ]; there }
let option = [ shape 0 []; shape 1 [ 1 ] ]
let value ?(first = 0) ?(last = first + 1) shapes = { first; last; shapes }

type plan = { func : func; kinds : kind Table.t; many : (int, shaped list) Hashtbl.t; variables : int }

let pick all = List.nth all (Random.int (List.length all))
let chance n = Random.int n = 0
let int n = Int (Int64.of_int n)
let is n x = Op (IEqual, [ Var x; int n ])

(* A few that do not fit into an int, or not into its half. Here and there one stands instead of 0, 1 or 2. *)
let large = [ 5_000_000_000L; -5_000_000_000L; 0x4000_0000_0000_0000L; Int64.min_int; Int64.max_int ]
(* For whoever only asks whether two are the same. *)
let as_int n = match List.find_index (Int64.equal n) large with Some i -> 100 + i | None -> Int64.to_int n
let some_number () = if chance 5 then pick large else Int64.of_int (Random.int 3)

(* What can be used at a place. `words`: each word that may be 0, with the number that says so. `labels`: whether the object still has to be given back there. *)
type here = { numbers : int list; words : (int * int) list; labels : (int * bool) list; owes : bool }

let draw () =
  let kinds = Table.create 64 and many = Hashtbl.create 8 and next = ref 0 and labels = ref 0 and cases = ref [] in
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
    match Random.int 6 with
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
  { func = { name = "f"; params; results = [ Raw ]; body }; kinds; many; variables = !next }

exception Goes_wrong
exception Stops
exception Jumped of int

(* A word is its number, or 1 for an object and 0 for none. `case`: that of the object. *)
let run ~seen plan given case =
  let values = Array.make (plan.variables + 1) 0 and holds = Array.make (plan.variables + 1) 0 in
  let params = List.map fst plan.func.params in
  List.iteri (fun i v -> values.(v) <- (if i < 2 * options then (given lsr (i / 2)) land 1 else 1)) params;
  let own = List.nth params ((2 * options) + 1) in
  holds.(own) <- 1;
  let drop v = if holds.(v) = 0 then raise Goes_wrong else holds.(v) <- holds.(v) - 1 in
  let rec word e =
    match e with
    | Var v -> values.(v)
    | Int n -> as_int n
    | Str _ -> 1
    | Tag _ -> case
    | Op (_, [ a; b ]) -> Bool.to_int (word a = word b)
    | Length a -> if word a = 0 then raise Goes_wrong else 5
    | Let (v, a, b) -> values.(v) <- word a; word b
    | e -> List.hd (go e)
  and go e =
    match e with
    | Words all -> List.map word all
    | Let (v, a, b) -> values.(v) <- word a; go b
    | Many (vs, a, b) ->
        let words = Array.of_list (go a) in
        let fits { first; last; shapes } =
          let is_right (shape : shape) =
            List.for_all (fun (at, n) -> words.(first + at) = as_int n) shape.numbers && List.for_all (fun at -> (words.(first + at) <> 0) = List.mem at shape.there) (List.init (last - first) succ)
          in
          List.exists is_right shapes
        in
        if not (List.for_all fits (Hashtbl.find plan.many (List.hd vs))) then raise Goes_wrong;
        List.iteri (fun i v -> values.(v) <- words.(i)) vs;
        go b
    | If (a, b, c) -> if word a = 0 then go c else go b
    | Block (label, a, b) -> ( try go a with Jumped l when l = label -> go b)
    | Jump label -> raise (Jumped label)
    | Stop _ -> raise Stops
    | Drop (v, e) -> drop v; go e
    | Gone (({ because = Is { value; _ } | Is_not { value; _ }; _ } as mark), e) -> seen := (mark, word value) :: !seen; go e
    | Gone ({ because = Never_gives; _ }, e) -> ignore (go e); raise Goes_wrong
    | Gone ({ because = No_jump label; _ }, e) -> ( try go e with Jumped l when l = label -> raise Goes_wrong)
    | Open (v, _, parts, _, e) -> drop v; List.iter (fun (_, part) -> values.(part) <- 1; holds.(part) <- 1) parts; go e
    | e -> [ word e ]
  in
  match go plan.func.body with _ -> if Array.exists (( <> ) 0) holds then raise Goes_wrong | exception Stops -> ()

let is_right plan =
  let seen = ref [] in
  let rec all n = n < 0 || ((match run ~seen plan (n / cases_of_object) (n mod cases_of_object) with () -> true | exception Goes_wrong -> false) && all (n - 1)) in
  (* What a mark says of a number, against all that the number was there. *)
  let is_true (mark, _) =
    let was n = List.exists (fun (other, m) -> other == mark && m = as_int n) !seen in
    match mark.because with
    | Is { found; _ } -> List.for_all (fun (other, m) -> other != mark || m = as_int found) !seen
    | Is_not { asked; found; _ } -> asked <> found && was found && not (was asked)
    | Never_gives | No_jump _ -> true
  in
  all ((cases_of_object lsl options) - 1) && List.for_all is_true !seen

let faults plan =
  let modes = Hashtbl.create 1 and of_params = Hashtbl.create 1 in
  let count = List.length plan.func.params in
  Hashtbl.replace modes "f" (Array.init count (fun i -> i = count - 1));
  Hashtbl.replace of_params "f" (List.init options (fun i -> value ~first:(2 * i) option));
  try Plan_check.faults ~shapes:{ of_params; of_results = Hashtbl.create 1; of_many = plan.many } ([ plan.func ], plan.kinds, modes)
  with e -> [ "it ends with " ^ Printexc.to_string e ]

type found = { right : int; wrong : int; holes : (string * string) list; false_alarms : (string * string) list (* the plan and what was said of it, the smallest ones first *) }

let look seed count =
  Random.init seed;
  let one found _ =
    let plan = draw () in
    match (faults plan, is_right plan) with
    | [], true -> { found with right = found.right + 1 }
    | _ :: _, false -> { found with wrong = found.wrong + 1 }
    | [], false -> { found with holes = (print plan.func, "accepted, but it goes wrong") :: found.holes }
    | why :: _, true -> { found with false_alarms = (print plan.func, why) :: found.false_alarms }
  in
  let found = Seq.fold_left one { right = 0; wrong = 0; holes = []; false_alarms = [] } (Seq.take count (Seq.ints 0)) in
  let sorted = List.sort (fun (a, _) (b, _) -> Int.compare (String.length a) (String.length b)) in
  { found with holes = sorted found.holes; false_alarms = sorted found.false_alarms }

(* In one line, and the smallest ones of each sort. *)
let said found =
  let few all = String.concat "" (List.map (fun (plan, why) -> Printf.sprintf "%s\n%s\n" why plan) (List.take 2 all)) in
  Printf.sprintf "%s%ssmall plans: %d right ones, %d wrong ones, %d holes, %d false alarms" (few found.holes) (few found.false_alarms) found.right found.wrong (List.length found.holes) (List.length found.false_alarms)

let is_good found = found.holes = [] && found.false_alarms = [] && found.right > 0 && found.wrong > 0
