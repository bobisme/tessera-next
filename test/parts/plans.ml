(* src/plan_check.ml: for each of its rules a small plan that is right, one with a hold too few and one with a hold too many. And whether backend/runtime/holds.txt
   names the functions that the runtime has. *)

open Tessera
open Core
open Harness

let find_from text at what = match Str.search_forward (Str.regexp_string what) text at with found -> Some found | exception Not_found -> None

(* v1 to v19 are objects, v20 to v39 numbers, v40 to v59 objects or 0. *)
let kinds =
  let all = Table.create 64 in
  for v = 1 to 59 do Table.replace all v (if v < 20 then Ref else if v < 40 then Raw else Maybe) done;
  all

let own takes v = ((v, Table.find kinds v), takes)
let func ?(gives = [ Raw ]) name params body = ({ name; params = List.map fst params; results = gives; body }, Array.of_list (List.map snd params))
let taken = own true
let lent = own false

let of_size size = { size; refs = Array.make size true; always = true; case = 0 }
let make = Array ([], 1, nowhere)
let holding es = Object (false, es, nowhere)
let let_ v a b = Let (v, a, b)
let drop v e = Drop (v, e)
let dup v e = Dup (v, e)
let over = Int 0L
let calls f es = Call (f, es, nowhere.pos)
let call_value f es = Apply (f, es, Raw, nowhere.pos)
let runtime f es = Runtime (f, es, nowhere)

(* What the plans call. *)
let others =
  [
    func "takes" [ taken 1 ] (drop 1 over);
    func "lends" [ lent 1 ] (Length (Var 1));
    func "both" [ taken 1; lent 2 ] (drop 1 over);
    func "value" [ taken 1; taken 2 ] (drop 1 (drop 2 over));
    func "maybe" [ lent 20 ] ~gives:[ Raw; Maybe ] (If (Var 20, Words [ Int 1L; make ], Words [ Int 0L; Int 0L ]));
    func "numbers" [ lent 20 ] ~gives:[ Raw; Raw; Maybe ] (If (Var 20, Words [ Int 1L; Var 20; make ], Words [ Int 0L; Var 20; Int 0L ]));
    func "two" [ lent 1 ] ~gives:[ Ref; Ref ] (dup 1 (dup 1 (Words [ Var 1; Var 1 ])));
  ]

let faults one =
  let all = one :: others in
  let modes = Hashtbl.create 8 in
  List.iter (fun ((f : func), takes) -> Hashtbl.replace modes f.name takes) all;
  Plan_check.faults (List.map fst all, kinds, modes)

let good name one = check name ~got:(String.concat "\n" (faults one)) ~wanted:""

(* `why`: what the refusal says, so that the plan is not refused for something else. *)
let bad name why one =
  let said = String.concat "\n" (faults one) in
  if find_from said 0 why = None then check name ~got:said ~wanted:("a refusal that says: " ^ why) else check name ~got:"" ~wanted:""

(* `plan n`: with n times the step in question. Right with `right` of them. *)
let counted name ?(right = 1) ~few ~many plan =
  good name (plan right);
  bad (name ^ ", one too few") few (plan (right - 1));
  bad (name ^ ", one too many") many (plan (right + 1))

let rec times n f e = if n = 0 then e else f (times (n - 1) f e)
let drops v n e = times n (drop v) e
let dups v n e = times n (dup v) e
let left = "that nobody gives back"
let no_hold = "has no hold of it to give"
let gone = "what it was read from may be gone"

let holds () =
  let f ?gives = func ?gives "f" in
  counted "an object that is made" ~few:left ~many:no_hold (fun n -> f [] (let_ 1 make (drops 1 n over)));
  counted "Dup" ~right:2 ~few:left ~many:no_hold (fun n -> f [] (let_ 1 make (dup 1 (drops 1 n over))));
  counted "a parameter that is taken over" ~few:left ~many:no_hold (fun n -> f [ taken 1 ] (drops 1 n over));
  counted "a parameter that is lent" ~right:0 ~few:left ~many:no_hold (fun n -> f [ lent 1 ] (if n < 0 then dup 1 over else drops 1 n over));
  counted "what is returned" ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [ lent 1 ] (dups 1 n (Var 1)));
  counted "a constant of the program" ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [] (let_ 1 (Str "a") (dups 1 n (Var 1))));
  good "nothing is counted behind a stop" (f [ taken 1 ] (Stop "no"));
  counted "a function that takes over" ~few:no_hold ~many:left (fun n -> f [ lent 1 ] (dups 1 n (calls "takes" [ Var 1 ])));
  counted "a function that borrows" ~few:left ~many:no_hold (fun n -> f [ taken 1 ] (let_ 20 (calls "lends" [ Var 1 ]) (drops 1 n over)));
  bad "lent to a function when it is gone" gone (f [ taken 1 ] (drop 1 (calls "lends" [ Var 1 ])));
  counted "taken over and lent in one call" ~right:2 ~few:gone ~many:left (fun n -> f [ lent 1 ] (let_ 2 (Array ([], 1, nowhere)) (dups 2 (n - 1) (let_ 20 (calls "both" [ Var 2; Var 2 ]) (drop 2 over)))));
  counted "several words from a call" ~few:left ~many:no_hold (fun n -> f [ lent 1 ] (Many ([ 2; 3 ], calls "two" [ Var 1 ], drop 2 (drops 3 n over))));
  counted "the runtime takes over" ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [ taken 1; lent 2 ] (dups 2 n (runtime "Array_push" [ Var 1; Var 2 ])));
  counted "the runtime borrows" ~few:left ~many:no_hold (fun n -> f [ taken 1; lent 2 ] (let_ 20 (runtime "String_equal" [ Var 1; Var 2 ]) (drops 1 n over)));
  bad "a number for an object of the runtime" "stands where an object belongs" (f [ lent 1 ] (runtime "String_equal" [ Var 1; over ]));
  bad "a function of the runtime that nobody knows" "holds.txt does not say" (f [] (runtime "nobody" []));
  bad "one that is only for clif.ml" "only for clif.ml" (f [ lent 1 ] (runtime "drop" [ Var 1 ]));
  bad "a look at an array that was written over" gone (f [ taken 1 ] (let_ 2 (runtime "Array_put" [ Var 1; over; over ]) (drop 2 (Length (Var 1)))))

let values () =
  let f ?gives = func ?gives "f" in
  counted "a function value is called" ~few:no_hold ~many:left (fun n -> f [ lent 1; taken 2 ] (dups 1 n (call_value (Var 1) [ Var 2 ])));
  counted "what a function value gets" ~few:no_hold ~many:left (fun n -> f [ taken 1; lent 2 ] (dups 2 n (call_value (Var 1) [ Var 2 ])));
  counted "what a function value takes along" ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [ lent 1 ] (dups 1 n (Closure ("value", [ Var 1 ], nowhere))));
  bad "a function value that only borrows" "does not take over" (f ~gives:[ Ref ] [ taken 1 ] (Closure ("lends", [ Var 1 ], nowhere)));
  bad "the same in a constant" "does not take over" (f ~gives:[ Ref ] [] (let_ 1 (Fixed (Function "lends")) (dup 1 (Var 1))));
  bad "one for the runtime that takes over" "takes something over" (func for_the_runtime [ taken 1 ] (drop 1 over));
  counted "put into an object" ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [ lent 1 ] (dups 1 n (holding [ Var 1 ])));
  counted "put into an object twice" ~right:2 ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [ lent 1 ] (dups 1 n (holding [ Var 1; Var 1 ])));
  counted "put into an array" ~few:no_hold ~many:left (fun n -> f ~gives:[ Ref ] [ lent 1 ] (dups 1 n (Array ([ Var 1 ], 1, nowhere))));
  bad "an object in an array of numbers" "array of numbers" (f ~gives:[ Ref ] [ taken 1 ] (Array ([ Var 1 ], 0, nowhere)));
  counted "Join only borrows" ~few:left ~many:no_hold (fun n -> f ~gives:[ Ref ] [ taken 1 ] (let_ 2 (Join ([ Var 1; Str "a" ], nowhere)) (drops 1 n (Var 2))));
  bad "an object as a number" "clif.ml takes it for a number" (f [ taken 1 ] (let_ 20 (Var 1) over));
  bad "a number as an object" "a number, but gets a hold" (f [ lent 1 ] (let_ 20 (Length (Var 1)) (dup 20 over)));
  bad "a number that is dropped" "a number, but gives a hold back" (f [ lent 1 ] (let_ 20 (Length (Var 1)) (drop 20 over)))

let parts () =
  let f ?gives = func ?gives "f" in
  let word = Part (Var 1, 0, of_size 1) in
  let opened ?memory e = Open (1, of_size 1, [ (0, 2) ], memory, e) in
  counted "a word of an object, looked at while that is there" ~few:left ~many:no_hold (fun n -> f [ taken 1 ] (let_ 2 word (let_ 20 (Length (Var 2)) (drops 1 n over))));
  counted "a word that outlives its object" ~few:gone ~many:left (fun n -> f [ taken 1 ] (let_ 2 word (dups 2 n (drop 1 (let_ 20 (Length (Var 2)) (if n = 0 then over else drop 2 over))))));
  counted "an item of an array, the same" ~few:gone ~many:left (fun n -> f [ taken 1 ] (let_ 2 (Item (Var 1, over, Ref)) (dups 2 n (drop 1 (let_ 20 (Length (Var 2)) (if n = 0 then over else drop 2 over))))));
  bad "a word of a word" gone (f [ taken 1 ] (let_ 2 word (let_ 3 (Part (Var 2, 0, of_size 1)) (drop 1 (Length (Var 3))))));
  good "a word that is read twice is one object" (f [ taken 1 ] (let_ 2 word (let_ 3 word (dup 2 (drop 1 (drop 3 over))))));
  counted "a word of an object that was taken apart" ~few:left ~many:no_hold (fun n -> f [ taken 1 ] (opened (drops 2 n over)));
  counted "taken apart" ~few:no_hold ~many:left (fun n -> f [ lent 1 ] (dups 1 n (opened (drop 2 over))));
  bad "a word taken out twice" "taken out twice" (f [ taken 1 ] (Open (1, of_size 1, [ (0, 2); (0, 3) ], None, drop 2 (drop 3 over))));
  counted "memory" ~few:left ~many:"a second time" (fun n -> f [ taken 1 ] (opened ~memory:40 (drop 2 (times n (fun e -> Release (40, e)) over))));
  let again m e = let_ m (Reuse (40, [ Var 2 ], nowhere)) e in
  good "memory used again" (f ~gives:[ Ref ] [ taken 1 ] (opened ~memory:40 (again 3 (Var 3))));
  bad "memory used again and released" "a second time" (f ~gives:[ Ref ] [ taken 1 ] (opened ~memory:40 (again 3 (Release (40, Var 3)))));
  bad "memory used twice" "a second time" (f ~gives:[ Ref ] [ taken 1 ] (opened ~memory:40 (dup 2 (again 3 (drop 3 (again 4 (Var 4)))))));
  bad "memory that is too small" "in the memory of one with 1" (f ~gives:[ Ref ] [ taken 1 ] (opened ~memory:40 (drop 2 (let_ 3 (Reuse (40, [ over; over; over; over ], nowhere)) (Var 3)))));
  bad "memory as an object" "is free memory" (f [ taken 1 ] (opened ~memory:40 (drop 2 (drop 40 over))));
  bad "an object as memory" "used as free memory" (f [ taken 1 ] (Release (1, over)))

let ways () =
  let f ?gives = func ?gives "f" in
  let test = Var 20 and number = lent 20 in
  counted "one way at the end" ~few:left ~many:no_hold (fun n -> f [ taken 1; number ] (If (test, drop 1 over, drops 1 n over)));
  counted "one of two ways that meet" ~right:0 ~few:"two ways meet" ~many:"two ways meet" (fun n ->
      f [ taken 1; number ] (dup 1 (let_ 21 (If (test, drop 1 over, if n < 0 then over else drops 1 (n + 1) over)) (drop 1 over))));
  counted "a value that is another object on each way" ~few:"has none on the other" ~many:"two ways meet" (fun n ->
      f [ lent 1; number ] (let_ 2 (If (test, make, dups 1 n (Var 1))) (drop 2 over)));
  counted "what is behind it" ~few:left ~many:no_hold (fun n -> f [ lent 1; number ] (let_ 2 (If (test, make, dup 1 (Var 1))) (drops 2 n over)));
  good "both are only lent" (f [ lent 1; lent 2; number ] (let_ 3 (If (test, Var 1, Var 2)) (Length (Var 3))));
  bad "one of both is gone" gone (f [ taken 1; lent 2; number ] (let_ 3 (If (test, Var 1, Var 2)) (drop 1 (Length (Var 3)))));
  let swapped behind = f [ taken 1; taken 2; number ] (Many ([ 3; 4 ], If (test, Words [ Var 1; Var 2 ], Words [ Var 2; Var 1 ]), behind)) in
  counted "two that change places" ~few:left ~many:no_hold (fun n -> swapped (drop 3 (drops 4 n over)));
  bad "their old names give nothing back" no_hold (swapped (drop 1 (drop 2 over)));
  let twice n = f [ taken 1; taken 2; number ] (dup 1 (times n (dup 2) (Many ([ 3; 4; 5; 6 ], If (test, Words [ Var 1; Var 1; Var 2; Var 2 ], Words [ Var 2; Var 2; Var 1; Var 1 ]), drop 3 (drop 4 (drop 5 (drop 6 over))))))) in
  counted "two that change places, each of them twice" ~few:no_hold ~many:left twice;
  bad "both at once" no_hold (swapped (drop 3 (drop 4 (drop 1 over))));
  let block a b = Block (1, a, b) in
  counted "a jump" ~few:left ~many:no_hold (fun n -> f [ taken 1; number ] (block (If (test, drop 1 over, Jump 1)) (drops 1 n over)));
  bad "two jumps with different holds" "two ways meet" (f [ taken 1; number ] (block (If (test, drop 1 (Jump 1), Jump 1)) over));
  bad "a jump to nowhere" "there is no L2" (f [] (block (Jump 2) over));
  counted "a return in the middle" ~few:left ~many:no_hold (fun n -> f [ taken 1; number ] (let_ 21 (If (test, Return (drops 1 n over), over)) (drop 1 over)));
  let cases behind = f [ lent 20 ] (Many ([ 21; 40 ], If (test, Words [ Int 1L; make ], Words [ Int 0L; Int 0L ]), behind)) in
  counted "a word that only one case has" ~few:left ~many:no_hold (fun n -> cases (drops 40 n over));
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  good "a 0 behind the test for its case" (cases (let_ 22 (If (is 1L 21, Length (Var 40), over)) (drop 40 over)));
  bad "an object or 0, taken for an object" "takes it for an object" (f [ number ] (let_ 1 (If (test, make, over)) (drop 1 over)));
  (* What was tested before is still so. The way that cannot be may be wrong. *)
  good "a test that was made before" (f [ taken 1; number ] (If (is 1L 20, If (is 1L 20, drop 1 over, over), drop 1 over)));
  bad "a test for something else" left (f [ taken 1; number ] (If (is 1L 20, drop 1 over, If (is 2L 20, over, drop 1 over))))

let functions () =
  let f ?gives = func ?gives "f" in
  let constant behind = f ~gives:[ Ref ] [] (Once ("c", behind, Ref)) in
  good "a constant that is worked out once" (constant (let_ 1 make (Var 1)));
  bad "one hold too few there" no_hold (constant (let_ 1 make (drop 1 (Var 1))));
  bad "one hold too many there" left (constant (let_ 1 make (dup 1 (Var 1))));
  let twins name params body = bad name "gets a value a second time" (f params body) in
  twins "one variable for two parameters" [ taken 1; taken 1 ] (drop 1 (drop 1 over));
  twins "the same, and both are lent" [ lent 1; lent 1 ] over;
  twins "the same with a number" [ lent 20; lent 20 ] over;
  bad "too few arguments" "gets 1 values, not 2" (f [ taken 1 ] (calls "both" [ Var 1 ]));
  bad "a variable without a value" "has no value" (f [] (Length (Var 1)));
  check "it says whose mistake it is" ~wanted:"true"
    ~got:
      (let one, takes = f [ taken 1 ] over in
       let modes = Hashtbl.create 1 in
       Hashtbl.replace modes one.name takes;
       match Plan_check.check ([ one ], kinds, modes) with
       | () -> "nothing"
       | exception Plan_check.Wrong why -> string_of_bool (find_from why 0 "a mistake in the compiler, not in the program" <> None && find_from why 0 "To report it" <> None))

(* A word that is an object in one case and 0 in another. clif.ml looks for the 0 only where the variable says so. *)
let zeros () =
  let f ?gives = func ?gives "f" in
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  let number = lent 20 and maybe vs e = Many (vs, calls "maybe" [ Var 20 ], e) in
  let zero = "may be 0" and no_object = "takes it for an object" in
  let look = Length (Var 40) in
  let words e = f [ number; lent 30 ] (maybe [ 21; 40 ] (let_ 22 e (drop 40 over))) in
  bad "a word of a call that may be 0" no_object (f [ number ] (maybe [ 21; 1 ] (drop 1 over)));
  good "dropped as what it is" (words over);
  bad "looked at without a test" zero (words look);
  good "behind the test for its case" (words (If (is 1L 21, look, over)));
  good "behind the test for the other one" (words (If (is 0L 21, over, look)));
  bad "behind a test for something else" zero (words (If (is 1L 20, look, over)));
  bad "where both ways of the test have met" zero (words (let_ 23 (If (is 1L 21, over, over)) look));
  good "the test has found the same number in another variable" (words (If (Op (IEqual, [ Var 21; Var 30 ]), If (is 1L 30, look, over), over)));
  good "a number that says what a test has found" (words (let_ 23 (If (is 1L 21, Int 7L, Int 8L)) (If (is 7L 23, look, over))));
  bad "a number that says what a test of something else has found" zero (words (let_ 23 (If (is 1L 20, Int 7L, Int 8L)) (If (is 7L 23, look, over))));
  bad "from a function value" no_object (f [ taken 2 ] (let_ 1 (Apply (Var 2, [], Maybe, nowhere.pos)) (drop 1 over)));
  bad "an item of an array" no_object (f [ lent 2 ] (let_ 1 (Item (Var 2, over, Maybe)) (Length (Var 1))));
  bad "a parameter that is returned as an object" "returned as an object" (f ~gives:[ Ref ] [ taken 40 ] (Var 40));
  bad "a parameter that is handed on as one" "which is an object there" (f [ taken 40 ] (calls "takes" [ Var 40 ]));
  bad "put into an object" zero (f ~gives:[ Ref ] [ taken 40 ] (holding [ Var 40 ]));
  bad "put into an array" zero (f ~gives:[ Ref ] [ taken 40 ] (Array ([ Var 40 ], 1, nowhere)));
  bad "given to the runtime" zero (f [ lent 40 ] (runtime "print" [ Var 40 ]));
  good "a parameter behind the test of the number in front of it" (f ~gives:[ Ref ] [ lent 21; taken 40 ] (If (is 1L 21, Var 40, Stop "no")));
  (* Nobody says how many cases there are. *)
  let after others = f [ lent 21; lent 40; lent 30 ] (Block (1, If (is 0L 30, If (is 0L 21, over, Jump 1), List.fold_left (fun rest n -> If (is n 30, over, rest)) (Jump 1) others), look)) in
  good "a way for no case that is left takes nothing away" (after [ 1L ]);
  bad "but a way for one that is not 0 does" zero (f [ lent 21; lent 40; lent 30 ] (Block (1, If (is 0L 30, If (is 0L 21, over, Jump 1), Jump 1), look)))

(* Only what is so on all ways may say that something never happens. A 0 is an object nowhere but where somebody looks for it. *)
let skipped () =
  let f ?gives = func ?gives "f" in
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  let after_three behind = f [ taken 1; lent 20 ] (If (is 0L 20, drop 1 over, let_ 21 (If (is 1L 20, Int 5L, Int 6L)) behind)) in
  counted "a number that is neither 0 nor 1" ~few:left ~many:no_hold (fun n -> after_three (If (is 1L 20, drop 1 over, drops 1 n over)));
  bad "nor is it 1 where it was asked in front of two ways" left (after_three (If (Op (INotEqual, [ Var 20; Int 1L ]), over, drop 1 over)));
  good "a way that a fact excludes" (f [ taken 1; lent 20 ] (If (is 0L 20, drop 1 over, let_ 21 (If (is 1L 20, Int 5L, Int 6L)) (If (is 0L 20, over, drop 1 over)))));
  let empty e = let_ 40 over e and nobody = "nobody looks for that" in
  bad "a 0 put into an object as one" nobody (f [] (empty (let_ 2 (holding [ Var 40 ]) (drop 2 over))));
  good "a 0 as a number there" (f [] (let_ 2 (holding [ over ]) (drop 2 over)));
  bad "into an array" nobody (f [] (empty (let_ 2 (Array ([ Var 40 ], 0, nowhere)) (drop 2 over))));
  bad "taken along by a function value" nobody (f [] (empty (let_ 2 (Closure ("value", [ Var 40 ], nowhere)) (drop 2 over))));
  bad "handed to a function value" nobody (f [ taken 2 ] (empty (call_value (Var 2) [ Var 40 ])));
  bad "pushed by the runtime" nobody (f ~gives:[ Ref ] [ taken 1 ] (empty (runtime "Array_push" [ Var 1; Var 40 ])));
  good "dropped where somebody looks" (f [] (empty (drop 40 over)));
  bad "a number 0 that is dropped" "a number, but gives a hold back" (f [] (let_ 21 over (drop 21 over)));
  bad "a number 0 that gets a hold" "a number, but gets a hold" (f [] (let_ 21 over (dup 21 over)));
  let three test = f [ lent 20 ] (Many ([ 21; 22; 40 ], calls "numbers" [ Var 20 ], let_ 23 (If (test, Length (Var 40), over)) (drop 40 over))) in
  good "a test of the first number of a value" (three (is 1L 21));
  bad "a test of the second one" "may be 0" (three (is 1L 22));
  bad "a jump behind the end" "there is no L1" (f [] (let_ 21 (Block (1, over, over)) (Jump 1)));
  bad "a constant array with another mark" "than its mark says" (f [] (let_ 1 (Fixed (Items ([ Number 5L ], 1))) over));
  bad "a constant object that is read as another one" "made with other words" (f [] (let_ 1 (Fixed (Fields [ Number 5L ])) (Length (Part (Var 1, 0, of_size 1)))))

let twice () =
  let f ?gives = func ?gives "f" in
  let second = "gets a value a second time" in
  let test = Op (IEqual, [ Var 20; Int 1L ]) and other = runtime "randomBelow" [ Int 5L ] in
  bad "a number that hides one that was tested" second (f [ taken 1; lent 20 ] (If (test, let_ 20 other (If (test, drop 1 over, over)), drop 1 over)));
  good "the same with a name of its own" (f [ taken 1; lent 20 ] (If (test, let_ 21 other (drop 1 over), drop 1 over)));
  bad "an object that hides another one" second (f [ taken 1; taken 2; lent 20 ] (let_ 3 (Var 1) (let_ 21 (If (test, let_ 3 (Var 2) (Length (Var 3)), over)) (drop 3 (drop 2 over)))));
  bad "in both ways of a test" second (f [ lent 1; lent 20 ] (If (test, let_ 21 (Length (Var 1)) over, let_ 21 (Length (Var 1)) over)));
  bad "among several words" second (f [ lent 1 ] (Many ([ 2; 2 ], calls "two" [ Var 1 ], drop 2 (drop 2 over))));
  bad "a word that is taken out" second (f [ taken 1; lent 2 ] (Open (1, of_size 1, [ (0, 2) ], None, drop 2 over)));
  bad "the memory" second (f [ taken 1; lent 40 ] (Open (1, of_size 1, [ (0, 2) ], Some 40, drop 2 (Release (40, over)))))

let layouts () =
  let f ?gives = func ?gives "f" in
  let numbers size = { (of_size size) with refs = Array.make size false } in
  let made es layout parts ?memory e = f [ taken 1 ] (let_ 2 (holding es) (Open (2, layout, parts, memory, e))) in
  let other = "made with other words" in
  good "taken apart as it was made" (made [ Var 1 ] (of_size 1) [ (0, 3) ] (drop 3 over));
  bad "an object taken out as a number" other (made [ Var 1 ] (numbers 1) [ (0, 21) ] over);
  bad "a number taken out as an object" other (f [] (let_ 2 (holding [ Int 5L ]) (Open (2, of_size 1, [ (0, 3) ], None, drop 3 over))));
  bad "more words than it has" other (made [ Var 1 ] (of_size 9) [ (0, 3) ] ~memory:40 (drop 3 (Release (40, over))));
  bad "read as something else" other (f [ taken 1 ] (let_ 2 (holding [ Var 1 ]) (let_ 21 (Part (Var 2, 0, numbers 1)) (drop 2 over))));
  good "it is the case that it was made as" (f [ taken 1 ] (let_ 2 (Object (true, [ Int 3L; Var 1 ], nowhere)) (let_ 22 (Tag (Var 2)) (let_ 21 (If (Op (IEqual, [ Var 22; Int 3L ]), over, Length (Int 0L))) (drop 2 over)))))

let marked () =
  let f ?gives = func ?gives "f" in
  let repeat item mark = f ~gives:[ Ref ] [ taken 1; lent 20 ] (runtime "Array_repeat" [ Int 3L; item; mark ]) in
  good "an object, and the mark for it" (repeat (Var 1) (Int 1L));
  bad "an object marked as a number" "stands where a number for tes_Array_repeat belongs" (repeat (Var 1) (Int 0L));
  bad "a number marked as an object" "stands where an object belongs" (f ~gives:[ Ref ] [] (runtime "Array_repeat" [ Int 3L; Int 4L; Int 1L ]));
  bad "a mark that nobody knows" "nobody knows what tells" (repeat (Var 1) (Var 20));
  good "the name of a test" (f [] (runtime "testStart" [ Str "a" ]));
  let stops place = Checked (CAdd, Int 1L, Int 2L, place) in
  good "a stop that names a text of the program" (f [] (stops (Str "a")));
  good "one that names what the caller lends" (f [ lent 1 ] (stops (Var 1)));
  bad "one that names what is gone" gone (f [ taken 1 ] (drop 1 (stops (Var 1))));
  bad "a name of a test that somebody lends" "but tes_testStart keeps it" (f [ lent 1 ] (runtime "testStart" [ Var 1 ]));
  bad "a name that somebody may free" "no text of the program" (f [ taken 1 ] (let_ 21 (runtime "testStart" [ Var 1 ]) (drop 1 over)))

(* ---- the table and the runtime ---- *)

(* The names behind `fn tes_`, and how many parameters stand there. *)
let defined text =
  let start = "fn tes_" in
  let rec go i found =
    match find_from text i start with
    | None -> found
    | Some at ->
        let from = at + String.length start in
        let open_ = String.index_from text from '(' in
        (* A parameter can be a function, with parameters of its own. *)
        let rec parameters i depth n is_empty =
          match text.[i] with
          | ')' when depth = 0 -> if is_empty then n else n + 1
          | ',' when depth = 0 -> parameters (i + 1) depth (n + 1) true
          | '(' -> parameters (i + 1) (depth + 1) n false
          | ')' -> parameters (i + 1) (depth - 1) n false
          | ' ' | '\n' -> parameters (i + 1) depth n is_empty
          | _ -> parameters (i + 1) depth n false
        in
        go open_ ((String.sub text from (open_ - from), parameters (open_ + 1) 0 0 true) :: found)
  in
  go 0 []

let table () =
  let sources folder = List.filter (fun name -> Filename.check_suffix name ".rs") (List.map (Filename.concat folder) (Array.to_list (Sys.readdir folder))) in
  let there = List.concat_map (fun path -> defined (Build.read_file path)) (List.concat_map sources [ "../backend/runtime/src"; "../backend/web/src" ]) in
  let promised = Lazy.force Plan_check.promises in
  let names list = String.concat " " (List.sort_uniq compare list) in
  let listed = Hashtbl.fold (fun name _ all -> name :: all) promised [] in
  check "functions of the runtime without a line in backend/runtime/holds.txt" ~wanted:"" ~got:(names (List.filter (fun name -> not (Hashtbl.mem promised name)) (List.map fst there)));
  check "lines there without a function in the runtime" ~wanted:"" ~got:(names (List.filter (fun name -> not (List.mem_assoc name there)) listed));
  check "names that stand there twice" ~wanted:"" ~got:(names (List.filter (fun name -> List.length (Hashtbl.find_all promised name) > 1) listed));
  let other_number (name, n) = match Hashtbl.find_opt promised name with Some (lazy (Some { Plan_check.arguments; _ })) when List.length arguments <> n -> Some name | _ -> None in
  check "lines there with another number of parameters" ~wanted:"" ~got:(names (List.filter_map other_number there))

let () = part __FILE__ ~side:"small ones" (fun () -> holds (); values (); parts (); ways (); functions (); zeros (); skipped (); twice (); layouts (); marked (); table ())
