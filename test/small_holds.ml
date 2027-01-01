(* As small_plans.ml, but about who holds what: each object counts its holders, and it is wrong to use one behind its last drop, to drop it twice, or to leave one behind. So here options are
   given back, get one more holder, or move into another value, and a value of several words has others in it, and jumps out of it. Most plans that are drawn drop what they own; some forget one, or
   drop it twice. No marks here, and no arms for two values: those are in small_plans.ml. *)

open Tessera
open Core
open Small_plans

let whole = { size = 2; refs = [| false; true |]; always = true; case = 0 }
let holder = { size = 1; refs = [| true |]; always = true; case = 0 }

(* `owned`: each hold that has to go, so one may stand there twice. `labels`: with what is owned there. *)
type here = { numbers : int list; words : (int * int) list; objects : int list; owned : int list; labels : (int * int list) list }

(* What a piece gives, and what is owned behind it. `held`: the word brings a holder along. *)
type goal = The_end | Option_ of { stays : int list; held : bool }

let staying = function The_end -> [] | Option_ { stays; _ } -> stays

let rec without_one x = function [] -> None | y :: rest when y = x -> Some rest | y :: rest -> Option.map (List.cons y) (without_one x rest)
let minus all some = List.fold_left (fun all x -> Option.bind all (without_one x)) (Some all) some

(* These parameters: an object with an object in it that is lent, one that is owned, an option that is lent, and two that are owned. *)
let lent = 1
let own = 2

(* Was something forgotten, dropped twice or used too late in the plan that was drawn last? *)
let slipped = ref false
let slip n = chance n && (slipped := true; true)

let draw () =
  slipped := false;
  let kinds = Table.create 64 and many = Hashtbl.create 8 and next = ref 0 and labels = ref 0 in
  let fresh kind = incr next; Table.replace kinds !next kind; !next in
  let drops all e =
    let one x e = if not (slip 25) then Drop (x, e) else if chance 3 then Drop (x, Drop (x, e)) else e in
    List.fold_right one all e
  in
  let extra here goal = Option.get (minus here.owned (staying goal)) in
  let look here =
    if here.objects <> [] && chance 3 then Length (Var (pick here.objects)) else let w, n = pick here.words in if chance 5 then Length (Var w) else If (is 1 n, Length (Var w), int 0)
  in
  let borrowed = ref [] in
  let jump here (label, stays) = drops (Option.get (minus here.owned stays)) (Jump label) in
  (* Behind the drop of `gone`. Here and there somebody still uses it. *)
  let still here gone =
    (* A word that was borrowed from one of them goes too, and nobody here knows from which one it was. *)
    if gone <> [] && List.exists (fun (w, _) -> List.mem w !borrowed) here.words then slipped := true;
    let there x = (not (List.mem x gone)) || slip 20 in
    { here with words = (match List.filter (fun (w, _) -> there w) here.words with [] -> slipped := true; here.words | some -> some); objects = List.filter there here.objects }
  in
  let rec go depth here goal =
    let deeper here = go (max 0 (depth - 1)) here goal in
    let test n = is (Random.int n) (pick here.numbers) in
    if depth = 0 then ends here goal
    else
      match Random.int 19 with
      | 0 | 1 | 2 -> If (test 3, deeper here, deeper here)
      | 3 | 4 | 5 ->
          incr labels;
          let label = !labels in
          let gone, some = List.partition (fun _ -> Random.bool ()) (extra here goal) in
          let stays = some @ staying goal in
          let out () = jump here (label, stays) in
          let first = if Random.bool () then deeper { here with labels = (label, stays) :: here.labels } else If (test 2, If (test 2, deeper here, out ()), out ()) in
          Block (label, first, deeper { (still here gone) with owned = stays })
      | 6 | 7 ->
          let x = fresh Raw in
          let one = If (test 2, int (Random.int 3), int (Random.int 3)) in
          Let (x, (if Random.bool () then one else If (test 2, one, int (Random.int 3))), deeper { here with numbers = x :: here.numbers })
      | 8 -> let x = fresh Raw in Let (x, Tag (Var lent, cases_of_object), deeper { here with numbers = x :: here.numbers })
      | 9 | 10 | 11 ->
          let x = fresh Raw in
          let y = fresh Maybe in
          Hashtbl.replace many x [ value option ];
          let held = Random.bool () in
          let gone, some = List.partition (fun _ -> chance 4) (extra here goal) in
          let stays = some @ staying goal in
          let made = go (Random.int depth) here (Option_ { stays; held }) in
          let here = still here gone in
          if not held then borrowed := y :: !borrowed;
          Many ([ x; y ], made, deeper { here with numbers = x :: here.numbers; words = (y, x) :: here.words; owned = (if held then y :: stays else stays) })
      | 12 -> let w, _ = pick here.words in Dup (w, deeper { here with owned = w :: here.owned })
      | 13 | 14 when extra here goal <> [] -> let x = pick (extra here goal) in Drop (x, deeper { (still here [ x ]) with owned = Option.get (minus here.owned [ x ]) })
      | 15 when List.mem own (extra here goal) ->
          let part = fresh Ref in
          let here = still here [ own ] in
          Open (own, holder, [ (0, part) ], None, deeper { here with owned = part :: Option.get (minus here.owned [ own ]); objects = part :: here.objects })
      | 17 -> one_of_two depth here goal
      | 16 -> if chance 2 then let x = fresh Raw in Let (x, look here, deeper here) else let part = fresh Ref in Let (part, Part (Var lent, 1, whole), deeper { here with objects = part :: here.objects })
      | _ ->
          let x = fresh Raw and number = pick here.numbers in
          let made = inner here number in
          (* If the number is a third one, that may be forgotten behind the value: then what is wrong there is not seen. *)
          let rest = if chance 2 then If (is 2 number, (if goal = The_end && slip 3 then int 0 else deeper here), deeper here) else deeper here in
          Let (x, (if Random.bool () then If (test 2, made, int 0) else made), rest)
  (* A word that is borrowed from one of two, nobody knows from which. Then mostly one of them goes, and somebody looks at the word. *)
  and one_of_two depth here goal =
    let x = fresh Raw in let y = fresh Maybe in
    Hashtbl.replace many x [ value option ];
    let w, n = pick here.words and v, m = pick here.words in
    borrowed := y :: !borrowed;
    let behind here = go (max 0 (depth - 1)) here goal in
    let rest =
      match List.filter (fun one -> one = w || one = v) (extra here goal) with
      | one :: _ when not (chance 3) ->
          slipped := true;
          let z = fresh Raw in
          Drop (one, Let (z, If (is 1 x, Length (Var y), int 0), behind { (still here [ one ]) with owned = Option.get (minus here.owned [ one ]) }))
      | _ -> behind { here with numbers = x :: here.numbers; words = (y, x) :: here.words }
    in
    Many ([ x; y ], If (is (Random.int 2) (pick here.numbers), Words [ Var n; Var w ], Words [ Var m; Var v ]), rest)
  (* On one way only: a value whose table says more of an older word or number than is known elsewhere. *)
  and inner here number =
    let x = fresh Raw in let y = fresh Maybe in let z = fresh Maybe in
    let w, n = pick here.words in
    let one_of_two = [ value [ shape 0 [ 1 ]; shape 1 [ 1 ] ] ] in
    match Random.int 4 with
    | 0 -> Hashtbl.replace many x [ value ~last:2 [ shape 1 [ 1; 2 ] ] ]; If (is 1 n, Many ([ x; y; z ], Words [ int 1; Var w; Str "a" ], int 0), int 0)
    | 1 when here.objects <> [] ->
        Hashtbl.replace many x [ value ~last:2 [ shape 0 [ 2 ]; shape 1 [ 1; 2 ] ] ];
        let o = pick here.objects in
        Many ([ x; y; z ], If (is 1 n, Words [ int 1; Var w; Var o ], Words [ int 0; int 0; Var o ]), int 0)
    | 2 ->
        Hashtbl.replace many x one_of_two;
        let tag = fresh Raw in
        Many ([ x; y ], Let (tag, Tag (Var lent, cases_of_object), If (is 2 tag, Words [ int 0; Str "a" ], Words [ Var tag; Str "a" ])), int 0)
    | _ ->
        (* A number that was there before and may be a third one elsewhere. *)
        Hashtbl.replace many x one_of_two;
        If (is 2 number, int 0, Many ([ x; y ], Words [ Var number; Str "a" ], int 0))
  and ends here goal =
    let usable = List.filter (fun (_, stays) -> minus here.owned stays <> None) here.labels in
    if usable <> [] && chance 2 then jump here (pick usable)
    else
      let spare = extra here goal and none = Words [ int 0; int 0 ] in
      let w, n = pick here.words in
      let same = Words [ Var n; Var w ] and some = Words [ (if chance 3 then Var n else int 1); Var w ] in
      match goal with
      | The_end -> if chance 3 then let x = fresh Raw in Let (x, look here, drops spare (int 0)) else drops spare (int 0)
      | Option_ { held = false; _ } ->
          let v, m = pick here.words in
          (* As in `still`: nobody here knows where a borrowed word came from. *)
          if List.exists (fun x -> List.mem x spare || (spare <> [] && List.mem x !borrowed)) [ w; v ] then slipped := true;
          drops spare (pick [ same; If (is 1 n, some, none); If (is (Random.int 2) (pick here.numbers), same, Words [ Var m; Var v ]); none ])
      | Option_ { held = true; _ } -> (
          match minus spare [ w ] with
          | Some rest when chance 3 = false -> drops rest (pick [ same; If (is 1 n, some, Drop (w, none)); If (is 0 n, (if Random.bool () then none else Drop (w, none)), some) ])
          | _ -> pick [ Dup (w, drops spare same); If (is 1 n, Dup (w, drops spare some), drops spare none); drops spare none; Dup (w, drops spare (If (is 1 n, some, none))) ])
  in
  let objects = List.init 2 (fun _ -> fresh Ref) in
  let given = List.init options (fun _ -> let n = fresh Raw in (n, fresh Maybe)) in
  let owned = own :: List.filteri (fun i _ -> i > 0) (List.map snd given) in
  let body = go (2 + Random.int 6) { numbers = List.map fst given; words = List.map (fun (n, w) -> (w, n)) given; objects; owned; labels = [] } The_end in
  let params = List.map (fun v -> (v, Ref)) objects @ List.concat_map (fun (n, w) -> [ (n, Raw); (w, Maybe) ]) given in
  { func = { name = "f"; params; results = [ Raw ]; body }; kinds; many; variables = !next; owned; words_asked = false }

(* A plan with a slip in it may do nothing wrong by luck, if another name has the hold then, or if two tests always agree. The checker may refuse those: see what it cannot know. *)
let look =
  let right plan said = match answer plan with Right when !slipped && said <> [] -> None | Right -> Some true | Right_but_strict -> None | Wrong -> Some false in
  look_with ~draw ~right
