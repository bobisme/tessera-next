(* src/lost.ml: small functions as they were and as they came out, some with a step that is gone or came twice, and the good forms of each. *)

open Tessera
open Core
open Harness

let at line = { Place.file = "a.tes"; line; col = 3 }
let func ?(name = "f") body = { name; params = [ (1, Raw) ]; results = [ Raw ]; body }
let zero = Int 0L

(* The variable does not matter: a plan has other numbers. *)
let next = ref 100
let behind steps last = List.fold_right (fun step rest -> incr next; Let (!next, step, rest)) steps last

let call ?(line = 1) f = Call (f, [ Var 1 ], at line)
let value = Apply (Var 1, [], Raw, at 1)
let add ?(op = CAdd) place = Checked (op, Var 1, Int 1L, place)
let line_1 = Message "line 1: "
let runtime ?(line = 1) f es = Runtime (f, es, { nowhere with pos = at line })
let never = Stop no_test
let marked ?(because = Never_gives) lost rest = Gone ({ because; lost }, rest)

let faults before plan = String.concat "\n" (Lost.faults ~before plan)
let good name before plan = check name ~got:(faults [ func before ] [ func plan ]) ~wanted:""

(* `says`: all of these, so that it is not refused for something else. *)
let refused name says got =
  let has word = match Str.search_forward (Str.regexp_string word) got 0 with _ -> true | exception Not_found -> false in
  match List.filter (fun word -> not (has word)) says with
  | [] when got <> "" -> check name ~got:"" ~wanted:""
  | missing -> check name ~got ~wanted:("a refusal that says: " ^ String.concat " … " missing)

let bad name says before plan = refused name ("in f: " :: says) (faults [ func before ] [ func plan ])

let gone = "is gone, and no mark says so"
let doubled = "more often than before"

(* The same for each step: it may stay, or go with a mark, and not go without one, come twice, or both stay and go. *)
let each name step shown =
  let was = behind [ step ] zero in
  good (name ^ " that stays") was was;
  good (name ^ " that a mark has") was (marked [ step ] zero);
  good (name ^ ", in a mark within a mark") was (marked [ marked [ behind [ step ] zero ] zero ] zero);
  good (name ^ ", one stays and one goes") (behind [ step; step ] zero) (marked [ step ] was);
  bad (name ^ " that is lost") [ shown; gone; "before: 1; in the plan: 0; in what marks say was taken out: 0" ] was zero;
  bad (name ^ ", one of two") [ shown; gone; "before: 2; in the plan: 1" ] (behind [ step; step ] zero) was;
  bad (name ^ " that is doubled") [ shown; doubled ] was (behind [ step; step ] zero);
  bad (name ^ " that stays, though a mark has it") [ shown; doubled ] was (marked [ step ] was);
  bad (name ^ " that is new") [ shown; doubled; "before: 0" ] zero was

let steps () =
  each "a call" (call "g") "the call of g, a.tes:1:3 ";
  each "a function value" value "the call of a function value, a.tes:1:3 ";
  each "a checked addition" (add line_1) "the checked +, at \"line 1: \" ";
  each "one with the place of the caller" (add ~op:CMul (Var 1)) "the checked ×, at a place that the caller gives ";
  each "a stop" (Stop "no") "the stop \"no\" ";
  each "a stop with numbers" (StopNumbers (line_1, Var 1, " > ", zero, "!")) "the stop \" > …!\", at \"line 1: \" ";
  each "a check of an F64" (Finite (Var 1, line_1)) "the check whether an F64 got too large, at \"line 1: \" ";
  each "a stop of the runtime" (runtime "stop" [ line_1; Message "no" ]) "the call of tes_stop(\"line 1: \", \"no\"), a.tes:1:3 ";
  each "something printed" (runtime "print" [ Var 1 ]) "the call of tes_print(), a.tes:1:3 "

(* What tells two steps apart. *)
let others () =
  let instead name shown a b = bad name [ shown; gone ] a b; bad (name ^ ", the other way") [ doubled ] a b in
  instead "another function" "the call of g," (call "g") (call "h");
  instead "the same one from another line" "a.tes:1:3" (call "g") (call ~line:2 "g");
  instead "another operation" "the checked +" (add line_1) (add ~op:CSub line_1);
  instead "an addition at another place" "line 1" (add line_1) (add (Message "line 2: "));
  instead "a stop for another reason" "the stop \"no\"" (Stop "no") (Stop "yes");
  instead "another function of the runtime" "tes_print" (runtime "print" [ Var 1 ]) (runtime "failed" [ Var 1 ]);
  good "other variables" (Let (2, call "g", Checked (CAdd, Var 2, Var 1, line_1))) (Let (9, Call ("g", [ Var 8 ], at 1), Checked (CAdd, Var 9, Int 5L, line_1)))

(* What only a finished plan has around the steps. *)
let plans () =
  let layout = { size = 1; refs = [| true |]; always = true; case = 0 } in
  let around e = Dup (1, Drop (1, Open (1, layout, [ (0, 2) ], Some 3, Release (3, e)))) in
  let was = behind [ Object (false, [ call "g" ], nowhere) ] zero in
  good "behind Dup, Drop, Open and Release, and in memory that is used again" was (around (behind [ Reuse (3, [ call "g" ], nowhere) ] zero));
  bad "a call that is new in there" [ "the call of g"; doubled ] zero (around (call "g"));
  let two = If (call "test", call "a", call "b") in
  good "a test that gives no value, and both arms" two (marked [ call "a"; call "b" ] (call "test"));
  bad "an arm that went, and the call in its test with it, which the mark does not have" [ "the call of test"; gone ] two (marked ~because:(Is { value = Var 1; found = 0L }) [ call "a" ] (call "b"));
  good "a text of a number, which stands in the program instead" (runtime "I64_text" [ Int 6L ]) (Fixed (Text "6"))

let no_tests () =
  let new_ = [ "the stop \"" ^ no_test; "is new, but does not stand directly under a mark" ] in
  good "a new stop directly under a mark" (call "g") (marked [ call "g" ] never);
  good "under two marks" (behind [ call "g" ] (call "h")) (marked [ call "g" ] (marked [ call "h" ] never));
  let value = Let (5, never, call "h") in
  let was = behind [ call "g" ] (call "h") in
  good "in a lost piece, as the value of the step behind its mark" was (marked [ marked [ call "g" ] value ] never);
  bad "the same in the plan itself" new_ was (marked [ call "g" ] value);
  bad "in a lost piece, but without a mark of its own" new_ (call "h") (marked [ value ] never);
  bad "a call behind it that is doubled" [ "the call of h"; doubled ] was (marked [ marked [ call "g" ] value; call "h" ] never);
  good "one that was there" (If (Var 1, never, zero)) (If (Var 1, never, zero));
  good "one that went with a mark" (If (Var 1, never, zero)) (marked ~because:(Is { value = Var 1; found = 0L }) [ never ] zero);
  bad "a new stop without a mark" new_ (If (Var 1, zero, zero)) (If (Var 1, never, zero));
  bad "one that does not stand directly under it" new_ (call "g") (marked [ call "g" ] (behind [ zero ] never));
  bad "a second one" new_ (If (Var 1, never, zero)) (If (Var 1, never, never));
  bad "one that is lost" [ "the stop \"" ^ no_test; gone ] (If (Var 1, never, zero)) zero;
  bad "another new stop, also under a mark" [ "the stop \"no\""; doubled ] (call "g") (marked [ call "g" ] (Stop "no"))

(* Nothing in the arms can stop or does anything, so only the number of the tests shows it. *)
let branches () =
  let lost = [ "an if, with one of its arms,"; gone ] in
  let is = Is { value = Var 1; found = 1L } and is_not = Is_not { value = Var 1; asked = 2L; found = 1L } in
  let one = Int 1L and two = Int 2L in
  let test a b = If (Op (IEqual, [ Var 1; one ]), a, b) in
  let was = test one two in
  good "a test that stays" was was;
  good "one that a mark took" was (marked ~because:is [ two ] one);
  good "the same for another case" was (marked ~because:is_not [ one ] two);
  bad "a test that is gone without a mark" lost was one;
  bad "a mark for a test without the arm" lost was (marked ~because:is [] one);
  good "the arm that stays is a stop that a pattern is known to fit" (test never two) (marked ~because:is [ two ] never);
  bad "a new one there" [ "the stop \"" ^ no_test; "is new" ] (test one two) (marked ~because:is [ two ] never);
  good "the same for another case" (test two never) (marked ~because:is_not [ two ] never);
  bad "a test beside it" lost (test two (test one never)) (marked ~because:is_not [ two ] never);
  bad "one of two tests" lost (test was two) (marked ~because:is [ two ] one);
  good "one within the lost arm" (test one was) (marked ~because:is [ was ] one);
  good "both arms of a test that gives no value" (If (Stop "no", one, two)) (marked [ one; two ] (Stop "no"));
  bad "one piece behind a stop was no test" lost (If (Stop "no", one, two)) (marked [ two ] (Stop "no"));
  bad "a label is no test" lost was (marked ~because:(No_jump 1) [ two ] one);
  let left = Left_out (9, Part (Var 1, 0, { size = 1; refs = [| true |]; always = true; case = 0 })) in
  bad "a read that is left out is no test" lost was (marked ~because:left [ two ] one);
  bad "it takes nothing else with it" [ "the call of g"; gone ] (behind [ call "g" ] zero) (marked ~because:left [ behind [ call "g" ] zero ] zero);
  let read = Part (Var 1, 1, { size = 2; refs = [| false; false |]; always = false; case = 2 }) in
  let behind_read = behind [ read ] zero in
  good "a read of another case" behind_read (marked ~because:is_not [ behind_read ] never);
  bad "it takes no test along" lost (Let (9, was, behind_read)) (marked ~because:is_not [ behind_read ] never);
  bad "nor if a mark stands in between" lost (Let (9, was, behind_read)) (marked ~because:is_not [ behind_read ] (marked [ zero ] never));
  good "a test, and what is left is such a read" (test behind_read one) (marked ~because:is [ one ] (marked ~because:is_not [ behind_read ] never));
  let packs = If (Var 2, Plain 0, Object (true, [ one; Var 3 ], nowhere)) in
  let words plan = Many ([ 2; 3 ], call "half", plan) in
  good "a value in words that has to be an object" (call "half") (words packs);
  bad "a new test for something else" [ "an if"; doubled ] (call "half") (words was);
  bad "two new ones" [ "an if"; doubled ] (call "half") (Let (9, words was, packs));
  good "a new test whose answer is known" (call "half") (words (marked ~because:(Is { value = Var 2; found = 1L }) [ Plain 0 ] (Object (true, [ one; Var 3 ], nowhere))))

(* Whoever hands over the words of an object does it behind the test of its case. *)
let both_arms () =
  let test a b = If (Op (IEqual, [ Var 1; Int 1L ]), a, b) in
  let layout = { size = 2; refs = [| false; true |]; always = false; case = 1 } in
  let g = call "g" and read = Part (Var 1, 1, layout) and is = Is { value = Var 1; found = 1L } in
  let chain = test (behind [ read ] g) (test (Drop (1, g)) g) in
  good "a call behind the test of each case" g chain;
  good "and what is done with its result" (behind [ g; call "h" ] zero) (behind [ chain; call "h" ] zero);
  good "one case is known by then" g (test (behind [ read ] g) (marked ~because:is [ g ] g));
  good "one that cannot be is a read that nobody comes to" g (test (marked ~because:(Is_not { value = Var 1; asked = 1L; found = 2L }) [ behind [ read ] g ] never) g);
  good "the words come out of the test" g (Many ([ 2; 3 ], test (behind [ read ] (Words [ Int 1L; Var 9 ])) (Words [ zero; zero ]), g));
  bad "it stands there twice in an arm" [ "the call of g"; doubled ] g (test (behind [ g ] g) g);
  let makes = test (Object (true, [ Int 1L; zero ], nowhere)) (Plain 0) in
  good "a test that was there, with the call in both arms" (behind [ test g g ] zero) (behind [ test g g; makes ] zero);
  good "and one more in one of them" (test g g) (test g (test g g));
  bad "that one is no reason for one more" [ "the call of g"; doubled ] (behind [ test g g ] zero) (behind [ test g (behind [ g ] g); makes ] zero);
  bad "nor if it went with a mark" [ "the call of g"; doubled ] (behind [ test g g ] zero) (behind [ marked ~because:is [ g ] (behind [ g ] g); makes ] zero);
  bad "another step in front of it in one arm" [ "the call of g"; doubled ] (behind [ call "h" ] g) (test (behind [ call "h" ] g) g);
  bad "another call in one arm" [ "the call of h"; doubled ] g (test g (call "h"));
  bad "the same function from another line" [ "the call of g, a.tes:2:3"; doubled ] g (test g (call ~line:2 "g"));
  bad "nothing in one arm" [ "an if"; doubled ] g (test g zero);
  bad "it is not there any more" [ "the call of g"; gone ] g (test zero zero);
  bad "another test went for the new one" [ "an if"; "before: 1, and 1 more for calls that stand in both arms now; in the plan: 1"; gone ] (Let (9, test zero (Int 1L), g)) (test g g);
  bad "one of two calls that were there went, and the test with it" [ "the call of g"; gone ] (test g g) g;
  bad "one test more than calls" [ "an if"; doubled ] g (test (test g g) (Let (9, test zero (Int 1L), g)))

let constants () =
  let once e = Once ("c", e, Raw) in
  let made = Array ([ Int 1L ], 0, nowhere) and fixed = Fixed (Items ([ Number 1L ], 0)) in
  good "a constant that is worked out once" (once (call "g")) (once (call "g"));
  good "one that stands in the program now" (once made) (Let (2, fixed, Dup (2, Var 2)));
  bad "one that is worked out each time" [ "what works out the constant c only once"; gone ] (once made) made;
  bad "one that stands in the program, but a call in it is lost" [ "the call of g"; gone ] (once (behind [ call "g" ] made)) fixed;
  bad "one that was none" [ "the constant c only once"; doubled ] (call "g") (once (call "g"))

let functions () =
  let f = func (call "g") and g = func ~name:"g" zero in
  check "two functions" ~got:(faults [ f; g ] [ g; f ]) ~wanted:"";
  refused "a function that is gone" [ "in g: the whole function is gone" ] (faults [ f; g ] [ f ]);
  refused "one that is new" [ "in g: the whole function is new" ] (faults [ f ] [ f; g ]);
  refused "one that is there twice" [ "in g: the whole function is new, or stands there twice" ] (faults [ f; g ] [ f; g; g ]);
  refused "a call that went into another function" [ "in f: the call of g"; gone; "in g: the call of g"; doubled ] (faults [ f; g ] [ { f with body = zero }; { g with body = call "g" } ]);
  Lost.check ~before:[ f; g ] [ f; g ];
  match Lost.check ~before:[ f; g ] [ { f with body = zero } ] with
  | () -> check "it says whose mistake it is" ~got:"nothing" ~wanted:"a refusal"
  | exception Plan_check.Wrong why -> refused "it says whose mistake it is" [ "a mistake in the compiler, not in the program"; "in f: the call of g"; "and 1 more"; "To report it" ] why

(* Random functions, of which a pass takes out something here and there: with a mark all is well, and if one of the marks is missing it is not. *)
let random () =
  Random.init 1;
  let chance n = Random.int n = 0 in
  let rec draw depth =
    if depth = 0 || chance 8 then if chance 6 then never else if chance 3 then (incr next; call ~line:!next "g") else zero
    else if chance 3 then (incr next; Let (!next, (if chance 2 then call "h" else Length (Var 1)), draw (depth - 1)))
    else If (Op (IEqual, [ Var 1; Int 1L ]), draw (depth - 1), draw (depth - 1))
  in
  (* `forgets`: this test loses its mark. Not a read, and not a test whose lost arm has an old stop: see what lost.ml cannot see. For the same reason no two calls of g look the same. *)
  let marks = ref 0 and forgets = ref (-1) in
  let mark because lost rest = let mine = !marks in incr marks; if mine = !forgets then rest else marked ~because lost rest in
  let read = Is_not { value = Var 1; asked = 1L; found = 2L } in
  let rec pass e =
    match e with
    | If (_, yes, no) when chance 3 ->
        let because = if chance 2 then Is { value = Var 1; found = Int64.of_int (Random.int 2) } else read in
        let stays, goes = arms because yes no in
        (if Cases.exists (( = ) never) goes then marked ~because else mark because) [ goes ] (pass stays)
    | Let (_, Length _, _) when chance 3 -> marked ~because:read [ e ] never
    | If (test, yes, no) -> let yes = pass yes in If (test, yes, pass no)
    | Let (v, a, b) -> Let (v, a, pass b)
    | Call _ when chance 3 -> If (Op (IEqual, [ Var 2; zero ]), pass e, behind [ Length (Var 1) ] e)
    | e -> e
  in
  let wrong = ref [] and forgotten = ref 0 in
  for _ = 1 to 500 do
    let before = func (draw (1 + Random.int 5)) and seed = Random.bits () in
    let made n = marks := 0; forgets := n; Random.init seed; func (pass before.body) in
    let plan = made (-1) in
    let count = !marks in
    let said = faults [ before ] [ plan ] in
    if said <> "" then wrong := (said ^ "\n" ^ print before ^ print plan) :: !wrong;
    if count > 0 then (
      let plan = made (seed mod count) in
      incr forgotten;
      if faults [ before ] [ plan ] = "" then wrong := ("a mark is missing, and nobody says so\n" ^ print before ^ print plan) :: !wrong)
  done;
  check "random functions with marks" ~got:(match List.sort (fun a b -> Int.compare (String.length a) (String.length b)) !wrong with [] -> "" | first :: _ -> Printf.sprintf "%d wrong: %s" (List.length !wrong) first) ~wanted:"";
  check "some of them have marks" ~got:(string_of_bool (!forgotten > 100)) ~wanted:"true"

let () = part __FILE__ ~side:"small ones" (fun () -> random (); steps (); others (); plans (); no_tests (); branches (); both_arms (); constants (); functions ())
