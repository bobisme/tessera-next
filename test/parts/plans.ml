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
    func "wants" [ lent 21; lent 40 ] (If (Op (IEqual, [ Var 21; Int 1L ]), Length (Var 40), over));
    func "two" [ lent 1 ] ~gives:[ Ref; Ref ] (dup 1 (dup 1 (Words [ Var 1; Var 1 ])));
  ]

(* What Flat says of cases that travel as words: `shape n there`, a case with this number and with objects at these places. *)
let shape n there = { numbers = [ (0, n) ]; there; opened = [] }
let value ?(first = 0) ?(last = first + 1) shapes = { first; last; shapes }
let nothing = shape 0L [] and something = shape 1L [ 1 ]
let option = [ nothing; something ]

(* `params` and `results`: of f, or of whom a pair names. `many`: by the first variable. *)
let table ?(params = []) ?(results = []) ?(many = []) () =
  let made all = Hashtbl.of_seq (List.to_seq all) in
  {
    of_params = made (List.map (fun (f, shapes) -> (f, [ value shapes ])) (if List.mem_assoc "wants" params then params else ("wants", option) :: params));
    of_results = made (("numbers", [ value ~last:2 [ nothing; shape 1L [ 2 ] ] ]) :: List.map (fun (f, shapes) -> (f, [ value shapes ])) (if List.mem_assoc "maybe" results then results else ("maybe", option) :: results));
    of_many = made many;
  }

let faults ?(shapes = table ()) one =
  let all = one :: others in
  let modes = Hashtbl.create 8 in
  List.iter (fun ((f : func), takes) -> Hashtbl.replace modes f.name takes) all;
  Plan_check.faults ~shapes (List.map fst all, kinds, modes)

let good ?shapes name one = check name ~got:(String.concat "\n" (faults ?shapes one)) ~wanted:""

(* `why`: what the refusal says, so that the plan is not refused for something else. *)
let bad ?shapes name why one =
  let said = String.concat "\n" (faults ?shapes one) in
  if find_from said 0 why = None then check name ~got:said ~wanted:("a refusal that says: " ^ why) else check name ~got:"" ~wanted:""

(* `plan n`: with n times the step in question. Right with `right` of them. *)
let counted ?shapes name ?(right = 1) ~few ~many plan =
  good ?shapes name (plan right);
  bad ?shapes (name ^ ", one too few") few (plan (right - 1));
  bad ?shapes (name ^ ", one too many") many (plan (right + 1))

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
  let shapes = table ~many:[ (21, [ value option ]) ] () in
  counted ~shapes "a word that only one case has" ~few:left ~many:no_hold (fun n -> cases (drops 40 n over));
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  good ~shapes "a 0 behind the test for its case" (cases (let_ 22 (If (is 1L 21, Length (Var 40), over)) (drop 40 over)));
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
  bad "where only one of two ways has asked" zero (words (let_ 23 (If (is 1L 20, If (is 1L 21, over, Stop "no"), over)) look));
  good "the test has found the same number in another variable" (words (If (Op (IEqual, [ Var 21; Var 30 ]), If (is 1L 30, look, over), over)));
  good "a number that says what a test has found" (words (let_ 23 (If (is 1L 21, Int 7L, Int 8L)) (If (is 7L 23, look, over))));
  bad "a number that says what a test of something else has found" zero (words (let_ 23 (If (is 1L 20, Int 7L, Int 8L)) (If (is 7L 23, look, over))));
  bad "from a function value" no_object (f [ taken 2 ] (let_ 1 (Apply (Var 2, [], Maybe, nowhere.pos)) (drop 1 over)));
  bad "an item of an array" no_object (f [ lent 2 ] (let_ 1 (Item (Var 2, over, Maybe)) (Length (Var 1))));
  let shapes = table ~params:[ ("f", option) ] () in
  bad ~shapes "a parameter that is returned as an object" "returned as an object" (f ~gives:[ Ref ] [ lent 21; taken 40 ] (Var 40));
  bad ~shapes "a parameter that is handed on as one" "which is an object there" (f [ lent 21; taken 40 ] (calls "takes" [ Var 40 ]));
  bad ~shapes "put into an object" zero (f ~gives:[ Ref ] [ lent 21; taken 40 ] (holding [ Var 40 ]));
  bad ~shapes "put into an array" zero (f ~gives:[ Ref ] [ lent 21; taken 40 ] (Array ([ Var 40 ], 1, nowhere)));
  bad ~shapes "given to the runtime" zero (f [ lent 21; lent 40 ] (runtime "print" [ Var 40 ]));
  good ~shapes "a parameter behind the test of the number in front of it" (f ~gives:[ Ref ] [ lent 21; taken 40 ] (If (is 1L 21, Var 40, Stop "no")));
  (* The case of an object. Whoever asks for it says how many there are. *)
  let after others =
    let rest = List.fold_left (fun rest n -> If (is n 30, over, rest)) (Jump 1) others in
    f [ lent 21; lent 40; lent 1 ] (let_ 30 (Tag (Var 1, 2)) (Block (1, If (is 0L 30, If (is 0L 21, over, Jump 1), rest), look)))
  in
  good ~shapes "a way for no case that is left takes nothing away" (after [ 1L ]);
  bad ~shapes "but a way for one that is not 0 does" zero (after []);
  let last_of cases =
    let made = Words [ Int 1L; make ] and none = Words [ Int 0L; over ] in
    f [ lent 1 ] (let_ 30 (Tag (Var 1, cases)) (Many ([ 21; 40 ], If (is 0L 30, made, If (is 1L 30, made, none)), let_ 22 look (drop 40 over))))
  in
  let shapes = table ~many:[ (21, [ value option ]) ] () in
  bad ~shapes "the last of three arms, which has no test" zero (last_of 3);
  good ~shapes "a third arm for an object with two cases" (last_of 2);
  bad "a case that the type does not have" "is case 3 of its type" (f [] (let_ 2 (Object (true, [ Int 3L ], nowhere)) (let_ 22 (Tag (Var 2, 3)) (drop 2 over))));
  (* Below another case the same word can be of another type. *)
  good "one word, asked for as two types" (f [ lent 20; lent 1 ] (If (is 0L 20, If (Op (IEqual, [ Tag (Var 1, 2); Int 1L ]), over, over), If (Op (IEqual, [ Tag (Var 1, 5); Int 4L ]), over, over))))

(* The table of cases in words: it is right, or refused. *)
let tables () =
  let f ?gives = func ?gives "f" in
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  let no_shape = "the table has no such shape" and no_table = "no table says when" and zero = "may be 0" in
  let look_behind n e = let_ 22 (If (is n 21, Length (Var 40), over)) e in
  let made = If (Var 20, Words [ Int 1L; make ], Words [ Int 0L; over ]) in
  let too_early = [ shape 0L [ 1 ]; something ] and other_number = [ nothing; shape 2L [ 1 ] ] and one_less = [ something ] and one_more = [ nothing; shape 0L [ 1 ]; something ] in
  let wrong = [ ("a word there too early", too_early); ("a wrong number of a case", other_number); ("a shape missing", one_less) ] in
  (* Words of a Many. *)
  let many n = f [ lent 20 ] (Many ([ 21; 40 ], made, look_behind n (drop 40 over))) in
  let of_many shapes = table ~many:[ (21, [ value shapes ]) ] () in
  good ~shapes:(of_many option) "many: right" (many 1L);
  bad ~shapes:(of_many option) "many: the other case" zero (many 0L);
  bad "many: no entry" no_table (many 1L);
  bad ~shapes:(of_many one_more) "many: one shape too many" zero (many 0L);
  List.iter (fun (name, shapes) -> bad ~shapes:(of_many shapes) ("many: " ^ name) no_shape (many 0L)) wrong;
  bad ~shapes:(of_many option) "many: a number that nobody knows" no_shape (f [ lent 20 ] (Many ([ 21; 40 ], Words [ Var 20; over ], drop 40 over)));
  (* Results: refused in the function that gives them, used by another one. *)
  let results n = f [ lent 20 ] (Many ([ 21; 40 ], calls "maybe" [ Var 20 ], look_behind n (drop 40 over))) in
  let of_results shapes = table ~results:[ ("maybe", shapes) ] () in
  good "results: right" (results 1L);
  bad "results: the other case" zero (results 0L);
  bad ~shapes:(let all = table () in Hashtbl.remove all.of_results "maybe"; all) "results: no entry" no_table (results 1L);
  bad ~shapes:(of_results one_more) "results: one shape too many" zero (results 0L);
  List.iter (fun (name, shapes) -> bad ~shapes:(of_results shapes) ("results: " ^ name) "in maybe: a case travels as the words" (results 0L)) wrong;
  (* Parameters: refused where they are handed over. *)
  let params n word = f [] (let_ 40 word (let_ 22 (calls "wants" [ Int n; Var 40 ]) (drop 40 over))) in
  let of_params shapes = table ~params:[ ("wants", shapes) ] () in
  good "parameters: right" (params 1L make);
  good "parameters: right, the other case" (params 0L over);
  bad "parameters: a case without its word" no_shape (params 1L over);
  bad "parameters: a word that the case does not have" no_shape (params 0L make);
  bad ~shapes:(let all = table () in Hashtbl.remove all.of_params "wants"; all) "parameters: no entry" no_table (params 0L over);
  bad ~shapes:(of_params [ nothing; shape 1L []; something ]) "parameters: one shape too many" ("in wants: v40 " ^ zero) (params 1L over);
  List.iter (fun (name, shapes) -> bad ~shapes:(of_params shapes) ("parameters: " ^ name) no_shape (if shapes = other_number then params 1L make else params 0L over)) wrong;
  (* A value that goes on as it is. *)
  let on_with n = f ~gives:[ Raw; Maybe ] [ lent 20 ] (Many ([ 21; 40 ], calls "maybe" [ Var 20 ], If (is n 21, Words [ Var 21; Var 40 ], drop 40 (Words [ Int 5L; over ])))) in
  let gives shapes = table ~results:[ ("f", shapes) ] () in
  good ~shapes:(gives [ shape 5L []; something ]) "a value goes on in one of two shapes" (on_with 1L);
  bad ~shapes:(gives [ shape 5L []; something ]) "and in the wrong one" no_shape (on_with 0L);
  good ~shapes:(gives (shape 7L [] :: option)) "a value with more shapes than it can have" (f ~gives:[ Raw; Maybe ] [ lent 20 ] (calls "maybe" [ Var 20 ]));
  bad ~shapes:(gives too_early) "a value of a call that has other shapes" no_shape (f ~gives:[ Raw; Maybe ] [ lent 20 ] (calls "maybe" [ Var 20 ]));
  bad ~shapes:(gives option) "the word of another value" no_shape
    (f ~gives:[ Raw; Maybe ] [ lent 20 ] (Many ([ 21; 40 ], calls "maybe" [ Var 20 ], Many ([ 23; 41 ], calls "maybe" [ over ], drop 40 (Words [ Var 21; Var 41 ])))));
  (* Two values: the last of four arms has no test. *)
  let pair without_ab last =
    let arm a b l rest = Block (l, If (is a 21, If (is b 22, without_ab, Jump l), Jump l), rest) in
    f [ lent 21; lent 40; lent 22; lent 41 ] (arm 0L 0L 1 (arm 0L 1L 2 (if last then arm 1L 0L 3 (let_ 23 (Length (Var 40)) (Length (Var 41))) else let_ 23 (Length (Var 40)) (Length (Var 41)))))
  in
  let shapes = { (table ()) with of_params = Hashtbl.of_seq (List.to_seq [ ("wants", [ value option ]); ("f", [ value option; value ~first:2 option ]) ]) } in
  good ~shapes "the last of four arms" (pair over true);
  bad ~shapes "an arm that is missing" ("v41 " ^ zero) (pair over false);
  (* An object and a value in words: (0, None), (1, None), and the last arm has no test. *)
  let with_object cases =
    let arm n l rest = Block (l, If (is n 30, If (is 0L 21, over, Jump l), Jump l), rest) in
    f [ lent 21; lent 40; lent 1 ] (let_ 30 (Tag (Var 1, cases)) (arm 0L 1 (arm 1L 2 (Length (Var 40)))))
  in
  let shapes = table ~params:[ ("f", option) ] () in
  good ~shapes "an object and a case in words, the last arm" (with_object 2);
  bad ~shapes "an object with one case more" zero (with_object 3);
  (* Many matches in front of it, which have nothing to do with it. With 400 of them it took 2 s when each made twice as many ways, or stayed in all that is known. *)
  let calls_before n rest =
    let one i rest = Many ([ 1000 + (3 * i); 1001 + (3 * i) ], calls "maybe" [ Var 20 ], let_ (1002 + (3 * i)) (If (is 1L (1000 + (3 * i)), Int 1L, Int 2L)) (drop (1001 + (3 * i)) rest)) in
    for i = 0 to n - 1 do List.iter (fun (v, kind) -> Table.replace kinds (v + (3 * i)) kind) [ (1000, Raw); (1001, Maybe); (1002, Raw) ] done;
    List.fold_right one (List.init n Fun.id) rest
  in
  let last =
    let arm a b l without rest = Block (l, If (is a 21, If (is b 22, without, Jump l), Jump l), rest) in
    Many ([ 21; 40 ], calls "maybe" [ Var 20 ], Many ([ 22; 41 ], calls "maybe" [ Var 20 ],
      let_ 23 (arm 0L 0L 1 over (arm 0L 1L 2 over (arm 1L 0L 3 over (let_ 24 (Length (Var 40)) (Length (Var 41)))))) (drop 40 (drop 41 over))))
  in
  List.iter (fun n -> good (Printf.sprintf "%d matches in front of the last of four arms" n) (f [ lent 20 ] (calls_before n last))) [ 4; 9; 100 ];
  (* A wrong table, and the first one who reads it is the caller. *)
  let wrong_for name why shapes =
    bad ~shapes:{ (table ()) with of_params = Hashtbl.of_seq (List.to_seq [ ("wants", [ shapes ]) ]) } ("parameters: " ^ name) why (params 1L make);
    bad ~shapes:{ (table ()) with of_results = Hashtbl.of_seq (List.to_seq [ ("maybe", [ shapes ]) ]) } ("results: " ^ name) why (results 1L)
  in
  wrong_for "an object for a number" "in its " (value [ { numbers = [ (1, 1L) ]; there = []; opened = [] } ]);
  wrong_for "one word too many" "has a wrong entry for its " (value ~last:2 option);
  (* A case in a case. Its number stands where another case has a number of its own. *)
  let nested = [ { numbers = [ (0, 0L); (1, 0L) ]; there = []; opened = [] }; { numbers = [ (0, 0L); (1, 1L) ]; there = [ 2 ]; opened = [] }; { numbers = [ (0, 1L) ]; there = [ 2 ]; opened = [] } ] in
  let read inner = Block (1, If (is 0L 21, If (is 1L 22, over, Jump 1), Jump 1), Block (2, If (is 0L 21, If (is inner 22, over, Jump 2), Jump 2), Length (Var 40))) in
  let params shapes = { (table ()) with of_params = Hashtbl.of_seq (List.to_seq [ ("wants", [ value option ]); ("f", [ value ~last:2 shapes ]) ]) } in
  let one = [ lent 21; lent 22; lent 40 ] in
  good ~shapes:(params nested) "a case in a case, and the last arm without a test" (f one (read 0L));
  bad ~shapes:(params nested) "a case in a case that no arm takes" zero (f one (read 2L));
  let own = List.map (fun shape -> if shape.numbers = [ (0, 1L) ] then { shape with there = []; opened = [] } else shape) nested in
  bad ~shapes:(params own) "the number of the inner case alone, which is just a number in another one" zero (f one (If (is 1L 22, Length (Var 40), over)));
  good ~shapes:(params own) "both numbers" (f one (If (is 0L 21, If (is 1L 22, Length (Var 40), over), over)));
  (* And a table that speaks of something else. *)
  let entry = "has a wrong entry" in
  let is_wrong name why value = bad ~shapes:(table ~many:[ (21, [ value ]) ] ()) name why (many 1L) in
  is_wrong "a table with more words than there are" entry (value ~last:2 option);
  is_wrong "a table without a shape" entry (value []);
  is_wrong "a table that takes an object for a number" "takes a number for an object" (value [ { numbers = [ (1, 1L) ]; there = []; opened = [] } ]);
  is_wrong "a table that takes a number for an object" "takes a number for an object" (value [ { numbers = []; there = [ 0 ]; opened = [] } ]);
  bad "a function value with a case in words" "has a case in words" (f ~gives:[ Ref ] [] (Closure ("wants", [], nowhere)))

(* Two cases with 70 numbers that go together, the first with the first and so on: more boxes than `most_boxes`. An object is there in all of them, or in all but one, and nobody tests for it.
   So no box may be left out. Where two ways meet their order turns round, so whoever keeps only the first 64 loses each second one of 6 to 16: two neighbors of them are asked for. *)
let too_many_boxes () =
  let all = List.init 70 Fun.id in
  let plan without =
    let words i = Words [ Int (Int64.of_int i); Int (Int64.of_int i); (if i = without then over else make) ] in
    let made = List.fold_right (fun i rest -> If (Op (IEqual, [ Var 20; Int (Int64.of_int i) ]), words i, rest)) (List.filter (( > ) 69) all) (words 69) in
    func "f" [ lent 20 ] (Many ([ 21; 22; 40 ], made, let_ 23 (Length (Var 40)) (drop 40 over)))
  in
  let shapes without =
    let one there i = shape (Int64.of_int i) (there i) in
    table ~many:[ (21, [ value ~last:0 (List.map (one (fun _ -> [])) all); value ~first:1 (List.map (one (fun i -> if i = without then [] else [ 1 ])) all) ]) ] ()
  in
  good ~shapes:(shapes (-1)) "70 cases that go with 70 others" (plan (-1));
  List.iter (fun without -> bad ~shapes:(shapes without) (Printf.sprintf "and number %d has no object" without) "v40 may be 0" (plan without)) [ 11; 12 ]

(* Only what is so on all ways may say that something never happens. A 0 is an object nowhere but where somebody looks for it. *)
let skipped () =
  let f ?gives = func ?gives "f" in
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  let after_three behind = f [ taken 1; lent 20 ] (If (is 0L 20, drop 1 over, let_ 21 (If (is 1L 20, Int 5L, Int 6L)) behind)) in
  counted "a number that is neither 0 nor 1" ~few:left ~many:no_hold (fun n -> after_three (If (is 1L 20, drop 1 over, drops 1 n over)));
  bad "nor is it 1 where it was asked in front of two ways" left (after_three (If (Op (INotEqual, [ Var 20; Int 1L ]), over, drop 1 over)));
  let three = If (is 0L 20, Int 0L, If (is 1L 20, Int 1L, Int 2L)) in
  let last n = f [ taken 1; lent 20 ] (let_ 21 three (If (is 0L 21, drop 1 over, If (is n 21, drop 1 over, If (is 2L 21, drop 1 over, over))))) in
  good "a number that is one of three" (last 1L);
  bad "one of them is forgotten" left (last 5L);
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
  good "a test of the number of the case" (three (is 1L 21));
  bad "a test of another number of the value" "may be 0" (three (is 1L 22));
  bad "a jump behind the end" "there is no L1" (f [] (let_ 21 (Block (1, over, over)) (Jump 1)));
  bad "a constant array with another mark" "than its mark says" (f [] (let_ 1 (Fixed (Items ([ Number 5L ], 1))) over));
  bad "a constant object that is read as another one" "made with other words" (f [] (let_ 1 (Fixed (Fields [ Number 5L ])) (Length (Part (Var 1, 0, of_size 1)))))

(* Why a piece is gone. *)
let reasons () =
  let f ?gives = func ?gives "f" in
  let is n v = Op (IEqual, [ Var v; Int n ]) in
  let tag v = Tag (Var v, 2) in
  (* In a mark. It does not say how many cases there are. *)
  let mark_of v = Tag (Var v, 0) in
  let mark because rest = Gone ({ because; lost = [] }, rest) in
  let is_not ?(rest = over) value asked found = mark (Is_not { value; asked; found }) rest and only ?(rest = over) value found = mark (Is { value; found }) rest in
  let no_test = "no test has excluded that" and cannot = "but it cannot be that" and nobody_says = "nothing here says so" in
  let numbers = [ lent 20; lent 21 ] in
  let behind_1 e = f numbers (If (is 1L 20, e, over)) and behind_not_1 e = f numbers (If (is 1L 20, over, e)) in
  good "is not: a test has said so" (behind_1 (is_not (Var 20) 2L 1L));
  good "is not: a test has excluded it" (behind_not_1 (is_not (Var 20) 1L 0L));
  bad "is not: no test" no_test (f numbers (is_not (Var 20) 2L 1L));
  bad "is not: another variable" no_test (behind_1 (is_not (Var 21) 2L 1L));
  bad "is not: another number" no_test (behind_not_1 (is_not (Var 20) 2L 0L));
  bad "is not: what was found is excluded" cannot (behind_1 (is_not (Var 20) 2L 3L));
  bad "is not: what was found is what was asked" "also that it is that" (behind_1 (is_not (Var 20) 1L 1L));
  bad "is not: on one of two ways only" no_test (f numbers (let_ 22 (If (is 1L 20, If (is 1L 21, over, Stop "no"), over)) (is_not (Var 20) 2L 1L)));
  good "is: a test has said so" (behind_1 (only (Var 20) 1L));
  bad "is: another variable" nobody_says (behind_1 (only (Var 21) 1L));
  bad "is: another number" cannot (behind_1 (only (Var 20) 2L));
  bad "is: a test for something else" nobody_says (behind_not_1 (only (Var 20) 0L));
  (* Numbers that do not fit into half an int, or not into a whole one. The first two are the same in the lower 63 bits. *)
  (* Wrong wherever somebody comes by. *)
  let never = Length (Var 59) in
  let large n =
    let shown = Int64.to_string n in
    good (shown ^ ": a test has said so") (f numbers (If (is n 20, only (Var 20) n, over)));
    good (shown ^ ": it is not another one") (f numbers (If (is n 20, is_not (Var 20) 0L n, is_not (Var 20) n 0L)));
    good (shown ^ ": two tests, and what cannot be needs not be right") (f numbers (If (is n 20, If (is n 20, over, never), over)));
    bad (shown ^ ": 0 is another one") cannot (f numbers (If (is n 20, only (Var 20) 0L, over)));
    bad (shown ^ ": the other way round") cannot (f numbers (If (is 0L 20, only (Var 20) n, over)));
    bad (shown ^ ": nobody has asked") nobody_says (f numbers (only (Var 20) n));
    good (shown ^ ": it stands there") (f [] (only (Int n) n))
  in
  List.iter large [ Int64.min_int; 0x8000_0000L; 5_000_000_000L; -5_000_000_000L; 0x0800_0000_0000_0000L; 0x4000_0000_0000_0000L; Int64.max_int ];
  let order op a b = Op (op, [ a; b ]) in
  let sorted = [ Int64.min_int; -0x4000_0000_0000_0000L; -5_000_000_000L; 0L; 5_000_000_000L; 0x3fff_ffff_ffff_ffffL; 0x4000_0000_0000_0000L; Int64.max_int ] in
  List.iteri (fun i a -> List.iteri (fun j b ->
      let one op yes = f numbers (If (is a 20, If (order op (Var 20) (Int b), (if yes then over else never), if yes then never else over), over)) in
      good (Printf.sprintf "%Ld < %Ld" a b) (one ILess (i < j));
      good (Printf.sprintf "%Ld ≤ %Ld" a b) (one ILessEqual (i <= j));
      bad (Printf.sprintf "%Ld < %Ld, the wrong way" a b) "has no value" (one ILess (i >= j))) sorted) sorted;
  good "is: a number that stands there" (f [] (only (Int 2L) 2L));
  bad "is: another one stands there" cannot (f [] (only (Int 3L) 2L));
  good "a mark in front of a test" (f numbers (If (is 1L 20, If (only ~rest:(is 1L 21) (Var 20) 1L, over, over), over)));
  bad "the same, and not true" nobody_says (f numbers (If (only ~rest:(is 1L 21) (Var 20) 1L, over, over)));
  good "a mark that nothing reaches" (f numbers (If (over, only (Var 20) 7L, over)));
  bad "a variable that nobody knows" "has no value" (f [] (only (Var 20) 7L));
  bad "an object as a number" "as of a number" (f [ lent 1 ] (only (Var 1) 7L));
  bad "the case of a number" "asks for the case of v20" (f numbers (only (mark_of 20) 7L));
  bad "something else" "which is no variable" (f [ lent 1 ] (only (Length (Var 1)) 7L));
  (* A case in words: the table says how many there are. *)
  let shapes = table ~params:[ ("f", option) ] () in
  let words e = f [ lent 21; lent 40 ] (If (is 1L 21, over, e)) in
  good ~shapes "a case in words, the only one that is left" (words (only (Var 21) 0L));
  bad ~shapes "a case in words, another one" cannot (words (only (Var 21) 1L));
  bad ~shapes "a case in words, without a test" nobody_says (f [ lent 21; lent 40 ] (only (Var 21) 0L));
  (* The case of an object, which may be gone. *)
  let case_of_1 yes no = f [ taken 1 ] (let_ 30 (tag 1) (drop 1 (If (is 1L 30, yes, no)))) in
  good "only one of two cases is left" (case_of_1 over (only (mark_of 1) 0L));
  good "the case of an object that is gone" (case_of_1 (only (mark_of 1) 1L) (is_not (mark_of 1) 1L 0L));
  bad "the case of an object, another number" cannot (case_of_1 (only (mark_of 1) 0L) over);
  let nobody_asked = "but nobody has asked for that" in
  bad "the case of an object, without a test" nobody_asked (f [ lent 1 ] (only (mark_of 1) 0L));
  bad "only a read says which case it is" nobody_asked (f [ lent 1 ] (let_ 21 (Length (Part (Var 1, 1, { size = 2; refs = [| false; true |]; always = false; case = 1 }))) (only (mark_of 1) 1L)));
  bad "a test for the case on one of two ways only" nobody_says (f [ lent 1; lent 20 ] (let_ 21 (If (is 1L 20, let_ 30 (tag 1) (If (is 1L 30, over, Stop "no")), over)) (only (mark_of 1) 1L)));
  (* One word that is asked for as two types, below two cases of something else. *)
  let two_types mark_2 mark_5 = f [ lent 20; lent 1 ] (If (is 0L 20, let_ 30 (tag 1) (If (is 1L 30, over, mark_2)), let_ 31 (Tag (Var 1, 5)) (If (is 1L 31, over, mark_5)))) in
  good "one word of two types: the last of two cases, and one that is not the first of five" (two_types (only (mark_of 1) 0L) (is_not (mark_of 1) 1L 4L));
  bad "one word of two types: what holds of two cases is no answer for five" no_test (two_types over (is_not (mark_of 1) 4L 0L));
  bad "one word of two types: it is not the last of five" nobody_says (two_types over (only (mark_of 1) 0L));
  good "the case of an object that is made here" (f [] (let_ 2 (Object (true, [ Int 3L; Int 5L ], nowhere)) (drop 2 (only (mark_of 2) 3L))));
  (* It says how many cases there are. *)
  bad "only one case is left, but it is another one" cannot (case_of_1 over (only (mark_of 1) 2L));
  bad "two of three are left" nobody_says (f [ lent 1 ] (let_ 30 (Tag (Var 1, 3)) (If (is 1L 30, over, only (mark_of 1) 0L))));
  good "a mark behind a test for each case, where nothing comes" (f [ lent 1 ] (let_ 30 (tag 1) (If (is 1L 30, over, If (is 0L 30, over, only (mark_of 1) 7L)))));
  (* What goes on behind the mark. *)
  let never = mark Never_gives in
  good "never gives: a stop" (f [ taken 1 ] (never (Stop "no")));
  good "never gives: a jump, a return" (f numbers (Block (1, let_ 22 (If (is 1L 20, never (Jump 1), never (Return over))) over, over)));
  bad "never gives: it does, as the end of the function" "but it gives one" (f [] (never over));
  bad "never gives: it does, for a variable" "but it gives one" (f [] (let_ 22 (never over) over));
  bad "never gives: on one of two ways it does" "but it gives one" (f numbers (never (If (is 1L 20, Stop "no", over))));
  let no_jump l = mark (No_jump l) in
  good "no jump" (f [] (no_jump 1 over));
  good "no jump there, but to another label" (f [] (Block (2, no_jump 1 (Jump 2), over)));
  bad "no jump: there is one" "nothing jumps to L1, but something does" (f numbers (no_jump 1 (If (is 1L 20, Jump 1, over))));
  bad "no jump: there is one, in a test" "nothing jumps to L1, but something does" (f numbers (If (no_jump 1 (If (is 1L 20, Jump 1, is 1L 21)), over, over)));
  (* A read that is left out: v2 was word 0 of v1, and only marks name v2. *)
  let word = { size = 2; refs = [| true; false |]; always = true; case = 0 } in
  let left ?(v = 2) ?(x = 1) ?(i = 0) ?(layout = word) rest = mark (Left_out (v, Part (Var x, i, layout))) rest in
  (* The word of v1 is read as v3 and its case asked for: here it is 1, and there 0. *)
  let asked ?(params = [ lent 1 ]) ?(between = Fun.id) yes no = f params (let_ 30 (let_ 3 (Part (Var 1, 0, word)) (tag 3)) (between (If (is 1L 30, yes, no)))) in
  let was n = only (mark_of 2) n in
  good "left out: a mark names it" (asked (left (was 1L)) (left (is_not (mark_of 2) 1L 0L)));
  good "left out: nobody names it" (asked (left over) over);
  good "left out: in front of a test" (asked (If (left (only ~rest:(is 1L 30) (mark_of 2) 1L), over, over)) over);
  good "left out: its object is gone" (asked ~params:[ taken 1 ] ~between:(drop 1) (left (was 1L)) over);
  good "left out: its object is gone, and its memory is another one" (asked ~params:[ taken 1 ] ~between:(fun e -> Open (1, word, [ (0, 4) ], Some 40, drop 4 (Release (40, e)))) (left (was 1L)) over);
  good "left out: a word of one that is left out" (f [ lent 1 ] (let_ 30 (let_ 3 (Part (Var 1, 0, word)) (let_ 4 (Part (Var 3, 0, word)) (tag 4))) (If (is 1L 30, left (left ~v:5 ~x:2 (only (mark_of 5) 1L)), over))));
  good "left out: one after the other" (asked (let_ 22 (left (was 1L)) (left (was 1L))) over);
  bad "left out: another case" cannot (asked (left (was 0L)) over);
  bad "left out: nobody has asked" nobody_asked (f [ lent 1 ] (left (was 1L)));
  bad "left out: a word of another object" nobody_asked (asked ~params:[ lent 1; lent 6 ] (left ~x:6 (was 1L)) over);
  let two = of_size 2 in
  bad "left out: another word" nobody_asked (f [ lent 1 ] (let_ 30 (let_ 3 (Part (Var 1, 0, two)) (tag 3)) (If (is 1L 30, left ~i:1 ~layout:two (was 1L), over))));
  bad "left out: a word that is a number" "gets a number" (asked (left ~i:1 over) over);
  bad "left out: a number that is none" "clif.ml takes it for" (asked (left ~v:22 over) over);
  bad "left out: a word that is not there" "it has no such word" (asked (left ~i:2 over) over);
  bad "left out: a word in front of the first" "it has no such word" (asked (left ~i:(-1) over) over);
  bad "left out: of a number" "was word 0 of v20, but that is" (f numbers (left ~x:20 over));
  bad "left out: of free memory" "free memory" (f [ taken 1 ] (Open (1, word, [ (0, 4) ], Some 40, drop 4 (left ~x:40 (Release (40, over))))));
  bad ~shapes "left out: of one that may be 0" "that may be 0" (f [ lent 21; lent 40 ] (left ~x:40 over));
  bad ~shapes "left out: the same, behind the wrong test" "that may be 0" (f [ lent 21; lent 40 ] (If (is 1L 21, over, left ~x:40 over)));
  good ~shapes "left out: the same, behind the test" (f [ lent 21; lent 40 ] (If (is 1L 21, left ~x:40 over, over)));
  bad "left out: of an object that was made otherwise" "made with other words" (f [] (let_ 1 (holding [ Int 5L; Int 5L ]) (drop 1 (left over))));
  bad "left out: of one that nobody knows" "v6 is used where it has no value" (asked (left ~x:6 over) over);
  bad "left out: no read" "which is no word of a variable" (f [ lent 1 ] (mark (Left_out (2, Length (Var 1))) over));
  (* It has no value, whoever asks. *)
  let only_marks = "only marks ask for it" in
  bad "left out: and read" only_marks (asked (left (Length (Var 2))) over);
  bad "left out: and a word of it read" only_marks (asked (left (Part (Var 2, 1, word))) over);
  bad "left out: and its case asked for" only_marks (asked (left (tag 2)) over);
  bad "left out: and given back" only_marks (asked (left (drop 2 over)) over);
  bad "left out: and held" only_marks (asked (left (dup 2 over)) over);
  bad "left out: and handed on" only_marks (asked (left (calls "lends" [ Var 2 ])) over);
  bad "left out: and given a name" only_marks (asked (left (let_ 4 (Var 2) over)) over);
  bad "left out: and used in a test" only_marks (asked (If (left (is 1L 2), over, over)) over);
  bad "left out: and it gets a value" "gets a value a second time" (asked (left (let_ 2 (Part (Var 1, 0, word)) over)) over);
  bad "left out: and it has a value" "but it has a value" (f [ lent 1; lent 2 ] (left over));
  bad "left out: twice" "but it has a value" (asked (left (left over)) over);
  bad "left out: named behind the piece with the mark" "v2 is used where it has no value" (asked (let_ 22 (left over) (was 1L)) over);
  bad "left out: named on the other way" "v2 is used where it has no value" (asked (left (was 1L)) (was 0L))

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
  bad "the memory" second (f [ taken 1 ] (let_ 40 (Str "a") (Open (1, of_size 1, [ (0, 2) ], Some 40, drop 2 (Release (40, over))))))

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
  good "it is the case that it was made as" (f [ taken 1 ] (let_ 2 (Object (true, [ Int 3L; Var 1 ], nowhere)) (let_ 22 (Tag (Var 2, 4)) (let_ 21 (If (Op (IEqual, [ Var 22; Int 3L ]), over, Length (Int 0L))) (drop 2 over)))))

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

let runtime_table () =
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

(* A value is made on one way only, and what its table says of its words must not be believed on the other ones. *)
let on_one_way () =
  let zero = "may be 0" and is n x = Op (IEqual, [ Var x; Int n ]) in
  let table shapes last = table ~params:[ ("f", option) ] ~many:[ (23, [ value ~last shapes ]) ] () in
  let params = [ lent 21; lent 40; lent 1 ] in
  let f = func "f" params in
  let with_it = table [ shape 1L [ 1; 2 ] ] 2 in
  let put = Many ([ 23; 41; 42 ], Words [ Int 1L; Var 40; Str "a" ], over) in
  bad ~shapes:with_it "a word that one way has put into a value where it is there" zero (f (let_ 25 (If (is 1L 21, put, over)) (Length (Var 40))));
  good ~shapes:with_it "the same, behind the test" (f (let_ 25 (If (is 1L 21, put, over)) (If (is 1L 21, Length (Var 40), over))));
  (* The same with a number that was there before: on the way that made the value it is 1, on the others it may be 0. *)
  let put = Many ([ 23; 41 ], Words [ Var 21; Str "a" ], over) in
  bad ~shapes:{ (table [ shape 1L [ 1 ] ] 1) with of_params = Hashtbl.of_seq (Seq.return ("wants", [ value option ])) } "a number that one way has put into a value where it is 1" no_hold
    (func "f" [ lent 21; lent 1 ] (let_ 25 (If (is 1L 21, put, over)) (If (is 0L 21, drop 1 over, over))));
  (* Passed on as it is, without a test. From then on the new number says what the old one says. *)
  let copied body = func "f" [ lent 21; lent 40; lent 22 ] (Many ([ 23; 41 ], If (is 1L 22, Words [ Var 21; Var 40 ], If (is 1L 21, Words [ Int 1L; Var 40 ], Words [ over; over ])), body)) in
  let shapes = table option 1 in
  good ~shapes "an option that is passed on as it is" (copied (If (is 1L 23, Length (Var 40), over)));
  bad ~shapes "the same, and the wrong arm looks at it" zero (copied (If (is 0L 23, Length (Var 40), over)));
  let always = table [ shape 0L [ 1 ]; shape 1L [ 1 ] ] 1 in
  let first_two = Many ([ 23; 41 ], let_ 24 (Tag (Var 1, 3)) (If (is 2L 24, Stop "no", Words [ Var 24; Str "a" ])), over) in
  let then_ last = f (let_ 25 (If (is 1L 21, first_two, over)) (let_ 26 (Tag (Var 1, 3)) (If (is 2L 26, last, over)))) in
  bad ~shapes:always "one way asks for the case of an object and goes on with two of three" zero (then_ (Length (Var 40)));
  good ~shapes:always "the same, and the third one does nothing wrong" (then_ over);
  bad ~shapes:with_it "a type without cases" "had 0 cases" (f (let_ 24 (Tag (Var 1, 0)) over));
  bad ~shapes:with_it "a test for a case that the type does not have" "none with that number" (f (let_ 24 (Tag (Var 1, 2)) (If (is 2L 24, over, over))))

(* Two cases share a word, with an object of another type in each (bn-fez5). v1 is that word and v21 the number of the case. *)
let as_what () =
  let layout ?(case = -1) refs = { size = List.length refs; refs = Array.of_list refs; always = case < 0; case = max 0 case } in
  let low = layout [ true; false ] and high = layout [ false; false; false ] in
  let is n x = Op (IEqual, [ Var x; Int n ]) in
  let cases some = List.mapi (fun n opened -> { (shape (Int64.of_int n) []) with opened = (match opened with Some all -> [ (1, all) ] | None -> []) }) some in
  let of_params some = table ~params:[ ("f", cases some) ] () and of_results some = table ~results:[ ("f", cases some) ] () in
  let f body = func "f" [ lent 21; lent 1 ] body and read = Part (Var 1, 1, low) in
  let first yes = If (is 0L 21, yes, over) and other = "it is another object" in
  let both = of_params [ Some [ low ]; Some [ high ] ] in
  good ~shapes:both "a word is read behind the test of its case" (f (first read));
  bad ~shapes:both "in front of the test" other (f read);
  bad ~shapes:both "behind the test of the other case" other (f (If (is 0L 21, over, read)));
  let opens e = func "f" [ lent 21; taken 1 ] e and open_ = Open (1, low, [], None, over) in
  good ~shapes:both "it is taken apart behind the test" (opens (If (is 0L 21, open_, drop 1 over)));
  bad ~shapes:both "it is taken apart in front of the test" other (opens open_);
  bad ~shapes:(of_params [ Some [ low ]; Some [] ]) "in the other case nobody looks into it" other (f read);
  good ~shapes:(of_params [ Some [ low ]; None ]) "of the other case nothing is known" (f read);
  good ~shapes:(of_params [ Some [ low ]; Some [ high; low ] ]) "both cases have it" (f read);
  let three = of_params [ Some [ low ]; Some [ low ]; Some [ high ] ] in
  good ~shapes:three "two of three cases are left, and both have it" (f (If (is 2L 21, over, read)));
  bad ~shapes:three "two of three are left, and one has another" other (f (If (is 0L 21, over, read)));
  (* The same table, asked where a value is made. *)
  let gives ?(params = [ lent 2 ]) body = func "f" params ~gives:[ Raw; Ref ] body in
  let made = dup 2 (holding [ Var 2; over ]) in
  let results = of_results [ Some [ low ]; Some [ high ]; Some [] ] in
  let one n e = gives (Words [ Int n; e ]) in
  good ~shapes:results "an object is made for its case" (one 0L made);
  bad ~shapes:results "an object is made for another case" other (one 1L made);
  good ~shapes:results "nobody looks into it" (one 2L made);
  let tagged = of_results [ Some [ layout ~case:1 [ false; false ]; layout ~case:2 [ false; false ] ]; Some [ layout ~case:3 [ false; false ] ] ] in
  let numbered n = Object (true, [ Int n; over ], nowhere) in
  good ~shapes:tagged "a case of an object" (one 0L (numbered 2L));
  bad ~shapes:tagged "another case of an object with as many words" other (one 0L (numbered 3L));
  (* A value that is passed on. *)
  let shapes = let all = cases [ Some [ low ]; Some [ high ] ] in table ~params:[ ("f", all) ] ~results:[ ("f", all) ] ~many:[ (23, [ value all ]) ] () in
  let passes body = gives ~params:[ lent 21; lent 1 ] body in
  good ~shapes "a value is passed on as it is" (passes (dup 1 (Words [ Var 21; Var 1 ])));
  good ~shapes "the word goes on behind the test" (passes (If (is 1L 21, dup 1 (Words [ Int 1L; Var 1 ]), Stop "no")));
  bad ~shapes "the word goes on as that of the other case" other (passes (If (is 1L 21, dup 1 (Words [ Int 0L; Var 1 ]), Stop "no")));
  bad ~shapes "it goes on without a test" other (passes (dup 1 (Words [ Int 0L; Var 1 ])));
  let again body = f (Many ([ 23; 2 ], dup 1 (Words [ Var 21; Var 1 ]), drop 2 body)) in
  let shapes = let all = cases [ Some [ low ]; Some [ high ] ] in table ~params:[ ("f", all) ] ~many:[ (23, [ value all ]) ] () in
  good ~shapes "it has another name, and the test asks for the new number" (again (If (is 0L 23, read, over)));
  bad ~shapes "it has another name, and nobody has asked" other (again read);
  (* What is known of a value on one way says nothing of an object that others can meet as well: a word of an object, one that was there before. It stays what it was. *)
  let outer = layout [ true; false ] in
  let into ?(many = [ Some [ low ]; Some [ low ]; Some [ high ] ]) first second = table ~params:[ ("f", cases [ Some [ low ]; None ]) ] ~many:[ (23, [ value (cases many) ]) ] (), Many ([ 23; 3 ], If (is 8L 22, first, second), drop 3 over) in
  let put n v = dup v (Words [ Int n; Var v ]) in
  let word n v = let_ v (Part (Var 1, 0, outer)) (put n v) in
  let g params body = func "f" params body in
  let reads = let_ 6 (Part (Var 1, 0, outer)) (Part (Var 6, 1, low)) in
  let own_type, tied = into (word 0L 4) (word 1L 5) in
  let on_two = [ lent 1; lent 22 ] in
  let not_f = { own_type with of_params = (table ()).of_params } in
  good ~shapes:not_f "a word of an object is read again behind a value that it went into" (g on_two (let_ 25 tied reads));
  good ~shapes:not_f "the same, on the other way" (g on_two (If (is 7L 22, tied, reads)));
  good ~shapes:not_f "the same, the other way first" (g on_two (If (is 7L 22, reads, tied)));
  let _, tied = into (put 0L 1) (put 1L 1) in
  good ~shapes:not_f "a parameter goes into a value, and is read behind it" (g on_two (let_ 25 tied (Part (Var 1, 1, low))));
  good ~shapes:own_type "the same with a parameter that is a word of a value, behind its test" (g [ lent 21; lent 1; lent 22 ] (If (is 0L 21, let_ 25 tied (Part (Var 1, 1, low)), over)));
  bad ~shapes:{ own_type with of_params = both.of_params } "it is not known better behind the other value" other (g [ lent 21; lent 1; lent 22 ] (If (is 0L 21, let_ 25 tied over, Part (Var 1, 1, low))));
  let _, tied = into (put 0L 5) (put 1L 5) in
  good ~shapes:{ not_f with of_many = (table ~many:[ (23, [ value (cases [ Some [ high ]; Some [ high ]; Some [ low ] ]) ]) ] ()).of_many } "an object that was made here goes into a value, and is read behind it"
    (g on_two (let_ 5 (holding [ over; over; over ]) (let_ 25 tied (let_ 26 (Part (Var 5, 1, high)) (drop 5 over)))));
  good ~shapes:not_f "what a call gave goes into a value, and is read behind it" (g on_two (Many ([ 5; 6 ], calls "two" [ Var 1 ], let_ 25 tied (let_ 26 (Part (Var 5, 1, low)) (drop 5 (drop 6 over))))));
  (* The number is an older one, or stands there, and only the word is new. *)
  let joined tag body = func "f" [ lent 21; lent 1; lent 2; lent 22 ] (Many ([ 23; 3 ], If (is 7L 22, dup 1 (Words [ tag; Var 1 ]), dup 2 (Words [ tag; Var 2 ])), body)) in
  let shapes = table ~params:[ ("f", cases [ None; None ]) ] ~many:[ (23, [ value (cases [ Some [ low ]; Some [ high ] ]) ]) ] () in
  let reads l = let_ 24 (Part (Var 3, 1, l)) (drop 3 over) and gone = drop 3 over in
  bad ~shapes "an older number and a new word, in front of the test" other (joined (Var 21) (reads low));
  good ~shapes "the same, behind the test" (joined (Var 21) (If (is 0L 23, reads low, gone)));
  good ~shapes "the same, behind a test of the older name" (joined (Var 21) (If (is 0L 21, reads low, gone)));
  bad ~shapes "a known number and a new word of another case" other (joined (Int 1L) (reads low));
  good ~shapes "a known number and a new word of this case" (joined (Int 1L) (reads high));
  let number = { (shape 0L []) with opened = [ (0, [ low ]) ] } in
  bad ~shapes:(table ~params:[ ("f", [ number ]) ] ()) "a number that is opened" "takes a number for an object" (f over)

(* The compiler itself asks both checkers, and no mark comes out: src/planned.ml. *)
let in_compiler () =
  let f body = { name = "f"; params = [ (1, Ref) ]; results = [ Raw ]; body } in
  let marked lost rest = Gone ({ because = Is { value = Int 2L; found = 2L }; lost }, rest) in
  let approved before body =
    let modes = Hashtbl.of_seq (List.to_seq [ ("f", [| false |]) ]) in
    match Planned.approved ~before:[ f before ] ~shapes:(table ()) ([ f body ], kinds, modes) with
    | [ g ], _, _ -> print g
    | _ -> "another number of functions"
    | exception Plan_check.Wrong why -> why
  in
  let has name what got = check name ~wanted:what ~got:(if find_from got 0 what <> None then what else got) in
  let right = Length (Var 1) and wrong = Tag (Var 1, 0) in
  check "a plan without marks comes out of it" ~wanted:(print (f right)) ~got:(approved right (marked [] right));
  has "the compiler asks the checker of plans" "had 0 cases" (approved wrong wrong);
  (* `f` comes into the loop `l`. *)
  let again = Let (21, Call ("f", [ Var 1 ], nowhere.pos), Call ("l", [ Var 1; Var 20 ], nowhere.pos)) in
  let l = { name = "l"; params = [ (1, Ref); (20, Raw) ]; results = [ Raw ]; body = If (Var 20, again, Int 0L) } in
  let filled ?store body =
    let modes = Hashtbl.of_seq (List.to_seq [ ("f", [| false |]); ("l", [| false; false |]) ]) in
    let was = !Plan_check.on in
    Plan_check.on := true;
    Planned.passed := Option.map (fun file -> { Passed_plans.file; version = lazy "1"; writes = true }) store;
    Fun.protect ~finally:(fun () -> Plan_check.on := was; Planned.passed := None) @@ fun () ->
    match Planned.with_loops_filled (fun () -> 39) ~shapes:(table ()) ([ l; f body ], kinds, modes) with
    | [ l ] -> String.concat " " (Cases.look l).calls
    | _ -> "another number of functions"
    | exception Plan_check.Wrong why -> why
  in
  check "a right function in a loop" ~wanted:"l" ~got:(filled right);
  has "the compiler asks the checker of plans once more when a loop has got a function" "had 0 cases" (filled wrong);
  (* Also if what passed is written down, as the command does it. *)
  let store = Filename.concat folder "filled" in
  check "the same with a store: a right one" ~wanted:"l" ~got:(filled ~store right);
  List.iter (fun name -> has ("the same with a store: a wrong one" ^ name) "had 0 cases" (filled ~store wrong)) [ ""; ", once more" ];
  has "the compiler asks what is lost" "stands there more often than before" (approved right (marked [ Stop "no" ] right))

(* Random ones, each run on every input. More of them with ./check plans small, and 20,000 before a landing (`plans` in once.py). So not in ./check all, which has no room for them. *)
let small () =
  let good = "as it should be" in
  let plans name found = check name ~wanted:good ~got:(if Small_plans.is_good found then good else Small_plans.said found) in
  plans "random small plans: what is said of them, and what happens" (Small_plans.look 1 2500);
  plans "random small plans about who holds what" (Small_holds.look 1 2500);
  (* Not the plan, but what the passes make of a program: ./check plans passes. *)
  let found = Small_passes.look 1 220 in
  check "random small programs do the same behind the passes" ~wanted:good ~got:(if found.faults = [] then good else Small_passes.said found)

(* A value that is only a word of a case, behind a number that says which case it is. What follows stands behind that read, so it knows the case too. It did not: the arm for the
   other case stayed, and its array was taken out of the object in front of the test for it (bn-2jjf, bn-10sk: two sizes of the same). From ./check plans passes 900379. *)
let known_behind_a_value () =
  let objects = of_size 2 in
  let word case = Part (Var 1, 1, { size = 2; refs = [| false; true |]; always = false; case }) in
  let case_is v n yes no = Let (v, Tag (Var 1, 2), If (Op (IEqual, [ Var v; Int n ]), yes, no)) in
  let made es = Object (false, es, nowhere) and items n = Array ([ n; Int 7L ], 0, nowhere) in
  let f other =
    { name = "f"; params = [ (1, Ref) ]; results = [ Raw ];
      body =
        Let (20, case_is 30 0L (Int 0L) (Stop "another case"),
          If (Op (IEqual, [ Var 20; Int 0L ]),
            Let (2, If (Int 1L, Let (3, word 0, Let (4, Part (Var 3, 1, objects), Var 4)), Stop "never"),
              Block (0,
                case_is 31 1L (Let (5, word 1, Let (6, Part (Var 5, 1, other), Let (7, Runtime ("Array_put", [ Var 6; Int 0L; Int 2L ], nowhere), Jump 0)))) (Stop "first"),
                case_is 32 1L (Let (8, word 1, Let (9, Part (Var 8, 1, other), Let (22, Length (Var 9), Stop "second")))) (Stop "third"))),
            Stop "never")) }
  in
  let main other_object =
    { name = entry; params = []; results = [ Raw ];
      body =
        Let (21, Length (Runtime ("cli_args", [], nowhere)),
          Let (14,
            If (Op (IEqual, [ Var 21; Int 0L ]),
              Let (11, items (Var 21), Let (12, items (Var 21), Let (13, made [ Var 11; Var 12 ], Object (true, [ Int 0L; Var 13 ], nowhere)))),
              Let (15, items (Var 21), Let (16, other_object, Object (true, [ Int 1L; Var 16 ], nowhere)))),
            Let (23, Call ("f", [ Var 14 ], nowhere.pos), Int 0L))) }
  in
  let same name other_object other =
    let ask name = check name ~got:(Option.value ~default:"" (Small_passes.why_not { functions = [ main other_object; f other ]; last = 50; inputs = [ 0; 1 ] })) ~wanted:"" in
    ask name;
    (* Not in words: then no word is sure, so each is read behind its test. *)
    let was = !Flat.on in
    Flat.on := false;
    Fun.protect ~finally:(fun () -> Flat.on := was) (fun () -> ask (name ^ ", as an object"))
  in
  let three = { size = 3; refs = [| false; true; false |]; always = true; case = 0 } in
  same "a case that is known behind a value, the other one has an object of another type" (made [ Int 5L; Var 15; Int 6L ]) three;
  same "a case that is known behind a value, the other one has as many words" (made [ Int 5L; Var 15 ]) { size = 2; refs = [| false; true |]; always = true; case = 0 }

(* The same where the read itself says which case it is, and the other case has more words: the compiler ended, since it looked for the last of them in the smaller one
   (bn-10sk). From ./check plans passes 776969; `f` is only planned. *)
let known_behind_a_read () =
  let case_is v n yes no = Let (v, Tag (Var 9, 2), If (Op (IEqual, [ Var v; Int n ]), yes, no)) in
  let word i case refs = Part (Var 9, i, { size = Array.length refs; refs; always = false; case }) in
  let f =
    { name = "f"; params = [ (9, Ref); (10, Ref) ]; results = [ Ref ];
      body =
        Let (11, case_is 30 1L (Int 0L) (Stop "a"),
          If (Op (IEqual, [ Var 11; Int 0L ]),
            Let (17, If (Op (IEqual, [ Int 2L; Int 9L ]), Stop "b", Let (15, word 1 1 [| false; true |], Let (16, Part (Var 15, 1, { (of_size 2) with refs = [| false; true |] }), Var 16))),
              Let (22, Part (Var 10, 0, of_size 1),
                Let (24, case_is 31 0L (Int 0L) (Stop "c"),
                  If (Op (IEqual, [ Var 24; Int 0L ]),
                    Let (26, Runtime ("Array_push", [ Var 17; Int 2L ], nowhere),
                      Let (27, If (Op (IEqual, [ Var 22; Int 0L ]), word 2 0 [| false; false; true |], Stop "d"), Object (false, [ Int 2L ], nowhere))),
                    Stop "e")))),
            (* Needs the value whole, so it stays an object and is not in words. *)
            Object (false, [ Var 9; Var 10 ], nowhere))) }
  in
  let main = { name = entry; params = []; results = [ Raw ]; body = Int 0L } in
  check "a case that is known behind a read, the other one has more words"
    ~got:(Option.value ~default:"" (Small_passes.why_not { functions = [ main; f ]; last = 50; inputs = [ 0 ] })) ~wanted:""

(* The Err of one Result goes on as that of another one, whose Ok holds something else. *)
let errors_handed_on () =
  let text =
    "type Why ← ⟨text: String, line: I64⟩\nnumber(n: I64) → Result I64 Why ← if n > 9 then number(n - 9) else if n > 3 then Err(⟨text: f\"{n}\", line: n⟩) else Ok(n)\n"
    ^ "words(n: I64) → Result (Array String) Why ← if n > 99 then words(n - 99) else Ok([f\"{number(n)?}\"])\n"
    ^ "test \"a\"\n  assert words(5) = Err(⟨text: \"5\", line: 5⟩)\n"
  in
  match mistakes "errors.tes" text with
  | Error found -> check "an Err handed on" ~got:found ~wanted:"a good program"
  | Ok program ->
      let { Lower.code; last } = Lower.tests_lowered program in
      let next = ref last and shapes = Planned.no_shapes () in
      let plan = Memory.placed ~shapes code (fun () -> incr next; !next) in
      check "an Err handed on: it is known as what each object is opened" ~got:(string_of_int (fst (Opened_as.unknown shapes))) ~wanted:"0";
      check "the plan of an Err handed on" ~got:(match Plan_check.faults ~shapes plan with [] -> "" | first :: _ -> first) ~wanted:""

(* The table that Flat gives for cases in cases, in a program with all kinds of them. Asked for here, since ./check planted runs without TESSERA_CHECK_PLAN. *)
let cases_in_cases () =
  match mistakes "nested_cases.tes" (Build.read_file "good/nested_cases.tes") with
  | Error found -> check "cases in cases" ~got:found ~wanted:"a good program"
  | Ok program ->
      let { Lower.code; last } = Lower.tests_lowered program in
      let next = ref last and shapes = Planned.no_shapes () in
      let plan = Memory.placed ~shapes code (fun () -> incr next; !next) in
      let nested = Hashtbl.fold (fun _ all n -> if List.exists (fun one -> List.exists (fun shape -> List.length shape.numbers > 1) one.shapes) all then n + 1 else n) in
      check "cases in cases travel as words" ~got:(string_of_bool (nested shapes.of_params (nested shapes.of_results 0) > 4)) ~wanted:"true";
      check "it is known as what each object in them is opened" ~got:(string_of_int (fst (Opened_as.unknown shapes))) ~wanted:"0";
      check "the plan of cases in cases" ~got:(match Plan_check.faults ~shapes plan with [] -> "" | first :: _ -> first) ~wanted:""

(* `readText` gives a case as two words, and one of them is a text in both cases: that says the table for what a function gives. In the place of its call the two variables have to say it. *)
let case_in_a_loop () =
  match mistakes "reads.tes" "main(input: String) → String\n  uses fs.read\n  ← f\"{all(0..<3, i ↦ std.fs.readText(f\"{i}\") = Ok(f\"{i}\"))} {std.fs.readText(input) = Ok(\"\")}\"\n" with
  | Error found -> check "a case in a loop" ~got:found ~wanted:"a good program"
  | Ok program ->
      let { Lower.code; last } = Lower.run_lowered program in
      let next = ref last and shapes = Planned.no_shapes () in
      let fresh () = incr next; !next in
      let functions, kinds, modes = Memory.placed ~shapes code fresh in
      let filled = In_loops.program fresh ~shapes (functions, kinds) in
      let said () = match Plan_check.faults ~shapes (filled, kinds, modes) with [] -> "" | first :: _ -> first in
      check "a case that a function gives in the place of its call" ~got:(if filled == functions then "no function came into a loop" else said ()) ~wanted:""

(* Good programs whose plans the checker has refused. Asked for here, since ./check does not look at plans by itself. *)
let right_plans () =
  (* `with_marks_in_objects`: with marks, and with records in objects. *)
  let right ?(with_marks_in_objects = false) file =
    Flat.on := not with_marks_in_objects;
    Fun.protect ~finally:(fun () -> Flat.on := true) @@ fun () ->
    match mistakes file (Build.read_file ("good/" ^ file)) with
    | Error found -> check file ~got:found ~wanted:"a good program"
    | Ok program ->
        let { Lower.code; last } = Lower.tests_lowered program in
        let plan before =
          let next = ref last and shapes = Planned.no_shapes () in
          (Memory.placed ?before ~shapes code (fun () -> incr next; !next), shapes)
        in
        let found, shapes = plan (if with_marks_in_objects then Some ignore else None) in
        check ("the plan of " ^ file) ~got:(match Plan_check.faults ~shapes found with [] -> "" | first :: _ -> first) ~wanted:"";
        if with_marks_in_objects then
          let code (functions, _, _) = List.map (fun (f : Core.func) -> { f with body = Core.without_marks f.body }) functions in
          check ("marks change nothing in the plan of " ^ file) ~got:(string_of_bool (code found = code (fst (plan None)))) ~wanted:"true"
  in
  (* So much hangs together that the checker has to forget some of it (`few_boxes`): which words are there is the last that may go. *)
  right "many_shapes.tes";
  (* Values of one type, and some of them are new and the others from outside: the table has more shapes for these. *)
  right "known_case.tes";
  right "functions_in_a_case.tes";
  right "function_in_place.tes";
  List.iter (right ~with_marks_in_objects:true) [ "left_out_read.tes"; "left_out_in_turn.tes"; "left_out_renamed.tes"; "left_out_never_runs.tes"; "left_out_no_use.tes" ]

(* `held` gets the same case with an object of two types in it, as toArray does with the states of its streams. So the table must not say that there is only one
   of them. *)
let types_in_one_case () =
  let layout ?(case = 0) refs = { size = Array.length refs; refs; always = case = 0; case } in
  let some = layout ~case:1 [| false; true |] in
  let held =
    { name = "held"; params = [ (1, Ref) ]; results = [ Ref ];
      body = let_ 20 (Tag (Var 1, 2)) (If (Op (IEqual, [ Var 20; Int 1L ]), let_ 2 (Part (Var 1, 1, some)) (Var 2), make)) }
  in
  let given v v_case es rest = let_ v (holding es) (let_ v_case (Object (true, [ Int 1L; Var v ], nowhere)) rest) in
  let main =
    { name = "main"; params = [ (21, Raw) ]; results = [ Ref; Ref ];
      body =
        let_ 3 make
          (given 4 5 [ Var 3; Var 21 ]
             (given 6 7 [ Var 21; Var 21; Var 21 ] (let_ 8 (Call ("held", [ Var 5 ], nowhere.pos)) (let_ 9 (Call ("held", [ Var 7 ], nowhere.pos)) (Words [ Var 8; Var 9 ]))))) }
  in
  let next = ref 100 and shapes = Planned.no_shapes () in
  let plan = Memory.placed ~shapes [ held; main ] (fun () -> incr next; !next) in
  check "one case with objects of two types: it is in words" ~got:(string_of_bool (Hashtbl.find_opt shapes.of_params "held" <> Some [])) ~wanted:"true";
  check "one case with objects of two types" ~got:(String.concat "\n" (Plan_check.faults ~shapes plan)) ~wanted:""

(* The place that a stop names travels as a number, also through the copy of a function that gets a lambda. Only loops that are not joined have one that hands it on. *)
let place_in_a_copy () =
  match mistakes "place.tes" "main(input: String) → String ←\n  xs ← [1, length(input)]\n  f\"{sum(xs × [2, 3])}\"\n" with
  | Error found -> check "a place in a copy" ~got:found ~wanted:"a good program"
  | Ok program ->
      Lower.joins := false;
      let { Lower.code; last } = Fun.protect ~finally:(fun () -> Lower.joins := true) (fun () -> Lower.run_lowered program) in
      let next = ref last and shapes = Planned.no_shapes () in
      let plan = Memory.placed ~shapes code (fun () -> incr next; !next) in
      check "a place in a copy" ~got:(match Plan_check.faults ~shapes plan with [] -> "" | first :: _ -> first) ~wanted:""

(* A value that is a pair of one type on one way and of another one on the other, and here somebody reads both. The compiler makes no such code today: who reads the state of a stream is
   a function of its own. Then nothing may travel as words, so `Flat` leaves all as it is. *)
let two_types () =
  let record refs = { size = Array.length refs; refs; always = true; case = 0 } and some = { size = 2; refs = [| false; true |]; always = false; case = 1 } in
  let f other refs =
    let length v = If (Op (IEqual, [ Tag (Var v, 2); Int 1L ]), Let (v + 1, Part (Var v, 1, some), Length (Var (v + 1))), Int 0L) in
    let read = Let (20, Part (Var 9, 0, record refs), length 20) in
    let both = Let (9, If (Var 1, Object (false, [ Int 7L; Var 2 ], nowhere), other), Let (22, Part (Var 9, 0, record [| false; true |]), If (Op (IEqual, [ Var 22; Int 7L ]), Int 1L, read))) in
    { name = "f"; params = [ (1, Raw); (2, Ref) ]; results = [ Raw ]; body = Let (5, If (Var 1, Object (true, [ Int 1L; Var 2 ], nowhere), Plain 0), Let (8, length 5, both)) }
  in
  let unchanged name f =
    let kinds = Table.create 16 and next = ref 100 in
    List.iter (fun (v, kind) -> Table.replace kinds v kind) [ (1, Raw); (2, Ref); (5, Ref); (6, Ref); (8, Raw); (9, Ref); (20, Ref); (21, Ref); (22, Raw) ];
    let got = match Flat.program (fun () -> incr next; !next) kinds (Hashtbl.create 1) ~given:(Table.create 1) [ f ] with [ g ] -> print g | _ -> "another number of functions" | exception e -> Printexc.to_string e in
    check name ~got ~wanted:(print f)
  in
  unchanged "as many words, of another kind" (f (Object (false, [ Var 5; Int 2L ], nowhere)) [| true; false |]);
  unchanged "more words" (f (Object (false, [ Var 5; Int 2L; Int 3L ], nowhere)) [| true; false; false |])

(* src/opened_as.ml by itself: each way on which a value flows, and what is no longer known if two types meet. *)
let flows () =
  let number = Var 21 and nowhere_ v = (v, Ref) in
  let record es = Object (false, es, nowhere) and case n es = Object (true, Int (Int64.of_int n) :: es, nowhere) in
  let either a b = If (number, a, b) in
  let gives = { name = "gives"; params = [ (21, Raw) ]; results = [ Ref ]; body = If (number, Return (case 4 []), either (case 2 [ number ]) (either (case 3 [ number; number ]) (Block (0, Jump 0, Plain 0)))) } in
  let only_2 = { size = 2; refs = [| false; false |]; always = false; case = 2 } in
  let steps =
    [
      (3, Call ("gives", [ number ], nowhere.pos)); (4, Case (Var 3, only_2));
      (* As many words, of another kind; the one with an object in it comes second, and then first. *)
      (5, record [ number; number ]); (6, record [ Var 1; number ]); (7, either (Var 5) (Var 6));
      (8, record [ number; number ]); (10, record [ Var 2; number ]); (11, either (Var 10) (Var 8));
      (22, Call ("gets", [ Int 0L; Var 1 ], nowhere.pos));
      (* A case that comes to a group of which nothing is known any more. *)
      (9, record [ number ]); (12, either (Var 11) (case 1 [ Var 9 ]));
      (13, record [ Var 14; number ]); (15, Part (Var 13, 0, { size = 2; refs = [| true; false |]; always = true; case = 0 })); (16, Part (Var 15, 0, of_size 1));
    ]
  in
  let uses = { name = "uses"; params = (21, Raw) :: List.map nowhere_ [ 1; 2; 14 ]; results = [ Ref ]; body = List.fold_right (fun (v, e) rest -> Let (v, e, rest)) steps (Var 13) } in
  let gets = { name = "gets"; params = [ (18, Ref); (19, Ref) ]; results = [ Raw ]; body = Int 0L } in
  let found = Opened_as.read kinds [ gives; gets; uses ] in
  let shown n =
    let one layout =
      let words = String.concat "" (List.map (fun is_object -> if is_object then "o" else "n") (Array.to_list layout.refs)) in
      if layout.always then "record " ^ words else Printf.sprintf "case %d %s" layout.case words
    in
    match Opened_as.layouts n with None -> "unknown" | Some [] -> "nobody looks" | Some all -> String.concat ", " (List.sort compare (List.map one all))
  in
  let of_variable v = Option.get (Opened_as.of_variable found v) in
  let is name n wanted = check ("as what it is opened: " ^ name) ~got:(shown n) ~wanted in
  is "what a function gives, on all its ways" (Option.get (Opened_as.of_result found "gives")) "case 0 n, case 2 nn, case 3 nnn, case 4 n";
  is "a parameter that gets no variable" (Option.value ~default:(of_variable 7) (Opened_as.of_variable found 18)) "nobody looks";
  is "what a call gives" (of_variable 3) "case 0 n, case 2 nn, case 3 nnn, case 4 n";
  is "one case of it goes on" (of_variable 4) "case 2 nn";
  is "two types" (of_variable 7) "unknown";
  is "what stands in the second of them" (of_variable 1) "unknown";
  is "two types, the other way round" (of_variable 11) "unknown";
  is "what stands in the first of them" (of_variable 2) "unknown";
  is "a group with such a value in it" (of_variable 12) "unknown";
  is "what stands in a case that came later" (of_variable 9) "unknown";
  is "a word that is read is the one that was put in" (of_variable 14) "record o";
  check "as what it is opened: no words of two types" ~got:(if Opened_as.words (Some (of_variable 11)) Opened_as.product = None then "none" else "some") ~wanted:"none"

let () = part __FILE__ ~side:"small ones" (fun () -> two_types (); on_one_way (); as_what (); if planted <> None || not everything then small (); in_compiler (); holds (); values (); parts (); ways (); functions (); zeros (); cases_in_cases (); case_in_a_loop (); place_in_a_copy (); right_plans (); types_in_one_case (); errors_handed_on (); flows (); known_behind_a_value (); known_behind_a_read (); tables (); too_many_boxes (); skipped (); reasons (); twice (); layouts (); marked (); runtime_table ())
