(* Which small functions stand in a loop in the place of their calls (notes/in-loops.md): programs in Core, and what is called in them afterwards. That they still do the same, random ones
   say in plans.ml and ./check plans passes. *)

open Tessera
open Core
open Harness

let int n = Int (Int64.of_int n)
let call name es = Call (name, es, nowhere.pos)
let func name body = { name; params = [ (1, Raw) ]; results = [ Raw ]; body }

(* A value of `pieces`, an odd number: the parameter and some additions. Its variables are the same in each function, as no program has them: only In_loops looks at these. *)
let rec value pieces = if pieces < 3 then Var 1 else Op (ISub, [ value (pieces - 2); int 1 ])

(* One thing behind the other, then `last`. *)
let steps all last = List.fold_right (fun e rest -> Let (2, e, rest)) all last
let round name all = If (Op (IEqual, [ Var 1; int 0 ]), int 0, steps all (call name [ Op (ISub, [ Var 1; int 1 ]) ]))
let of_1 name = call name [ Var 1 ]
let loop name calls = func name (round name (List.map of_1 calls))
let small ?(calls = []) name pieces = func name (steps (List.map of_1 calls) (value pieces))

(* Each function with all that it still calls, or the names of those that are left if they call nobody. *)
let calls_of (f : func) =
  let found = ref [] in
  let rec go e = (match e with Call (name, _, _) -> found := name :: !found | _ -> ()); List.iter go (In_loops.below e) in
  go f.body;
  List.rev !found

let filled functions =
  let next = ref 100 and kinds = Table.create 16 in
  List.iter (fun v -> Table.replace kinds v Raw) [ 1; 2 ];
  In_loops.program (fun () -> incr next; !next) ~shapes:(Planned.no_shapes ()) (functions, kinds)

let said functions = String.concat "; " (List.map (fun (f : func) -> String.concat " " ((f.name ^ ":") :: calls_of f)) functions)
let pieces functions = List.fold_left (fun n f -> n + (In_loops.look f).size) 0 functions

let all () =
  let same name functions wanted = check ("functions in loops: " ^ name) ~got:(said (filled functions)) ~wanted in
  let main = func "main" (of_1 "l") in
  same "a small one comes in, and is gone if nobody else calls it" [ main; loop "l" [ "a" ]; small "a" 9 ] "main: l; l: l";
  same "it stays for the others" [ func "main" (steps [ of_1 "a" ] (of_1 "l")); loop "l" [ "a"; "a" ]; small "a" 9 ] "main: a l; l: l; a:";
  same "and for who has it as a value" [ func "main" (steps [ Closure ("a", [], nowhere) ] (of_1 "l")); loop "l" [ "a" ]; small "a" 9 ] "main: l; l: l; a:";
  same "also in a constant" [ func "main" (steps [ Fixed (Fields [ Function "a" ]) ] (of_1 "l")); loop "l" [ "a" ]; small "a" 9 ] "main: l; l: l; a:";
  same "with what it calls" [ main; loop "l" [ "a" ]; small ~calls:[ "b"; "b" ] "a" 9; small "b" 9 ] "main: l; l: l";
  same "not where there is no loop" [ func "main" (of_1 "a"); small ~calls:[ "b" ] "a" 9; small "b" 9 ] "main: a; a: b; b:";
  same "nor in a loop around another one" [ main; loop "l" [ "a"; "m" ]; small ~calls:[ "k" ] "m" 9; loop "k" [ "a" ]; small "a" 9 ] "main: l; l: a m l; m: k; k: k; a:";
  same "nor one that calls itself in the middle" [ main; loop "l" [ "a"; "b" ]; func "a" (If (Var 1, Let (2, of_1 "a", Var 2), Var 1)); small "b" 9 ] "main: l; l: a b l; a: a; b:";
  (* Each round that waits keeps what stands in it on the stack. *)
  let again_behind step = func "l" (If (Op (IEqual, [ Var 1; int 0 ]), int 0, Let (2, step, Let (3, of_1 "a", of_1 "l")))) in
  same "nor in one that waits for itself" [ main; again_behind (of_1 "l"); small "a" 9 ] "main: l; l: l a l; a:";
  same "also if others call it" [ main; again_behind (If (Var 1, Let (2, of_1 "b", Stop "no"), int 0)); small "a" 9; small ~calls:[ "l" ] "b" 9 ] "main: l; l: b a l; a:; b: l";
  let apply = Apply (Var 1, [ Var 1 ], Raw, nowhere.pos) and value name = func "main" (Let (2, Closure (name, [], nowhere), of_1 "l")) in
  same "or a function that it does not know" [ value "b"; again_behind apply; small "a" 9; small ~calls:[ "l" ] "b" 9 ] "main: l; l: a l; a:; b: l";
  same "but not if that one never comes back" [ value "b"; again_behind apply; small "a" 9; small "b" 9 ] "main: l; l: l; b:";
  let ends = If (Op (ILess, [ Var 1; int 0 ]), Let (2, of_1 "a", Stop "no"), int 0) in
  same "nobody waits for what the program says when it stops" [ main; func "l" (round "l" [ ends ]); small "a" 9 ] "main: l; l: a l; a:";
  let said_by_a = Runtime ("stop", [ of_1 "a"; of_1 "a" ], nowhere) in
  same "nor for the words of that" [ main; func "l" (steps [ said_by_a ] (of_1 "l")); small "a" 9 ] "main: l; l: a a l; a:";
  let two_ways = If (Op (ILess, [ Var 1; int 0 ]), Let (2, of_1 "a", Var 2), int 0) in
  same "one that always stops comes in, and the way to it stays as it is" [ main; func "l" (round "l" [ two_ways ]); func "a" (Stop "no") ] "main: l; l: l";
  same "a large one is not copied" [ main; loop "l" [ "a"; "a" ]; small "a" 101 ] "main: l; l: a a l; a:";
  same "one place less is none" [ main; loop "l" [ "a"; "a" ]; small "a" 99 ] "main: l; l: l";
  same "a larger one only moves" [ main; loop "l" [ "a" ]; small "a" 399 ] "main: l; l: l";
  same "but a loop has room for so much" [ main; loop "l" [ "a"; "b" ]; small "a" 301; small "b" 301 ] "main: l; l: b l; b:";
  (* `a` alone would fit, but not with `b` at three places in it. The program itself is large, and so has room enough. *)
  let calls_all = func "main" (steps (List.map of_1 [ "large"; "a"; "b" ]) (of_1 "l")) in
  same "also with what stands there already" [ calls_all; loop "l" [ "c"; "b"; "a" ]; small "c" 201; small "b" 31; small ~calls:[ "b"; "b"; "b" ] "a" 85; small "large" 20001 ]
    "main: large a b l; l: a l; b:; a: b b b; large:";
  (* Each loop would get a copy of its own, and the last one the function itself. *)
  let loops = List.init 9 (fun i -> Printf.sprintf "l%d" i) in
  same "the program has room for so much, and the smallest ones come first"
    (func "main" (steps (List.map of_1 loops) (int 0)) :: List.map (fun name -> loop name [ "a"; "b" ]) loops @ [ small "a" 91; small "b" 21 ])
    "main: l0 l1 l2 l3 l4 l5 l6 l7 l8; l0: a l0; l1: a l1; l2: a l2; l3: a l3; l4: a l4; l5: a l5; l6: a l6; l7: a l7; l8: a l8; a:";
  let two = { name = "a"; params = [ (1, Raw); (2, Raw) ]; results = [ Raw ]; body = Op (ISub, [ Var 1; Var 2 ]) } in
  let text = match filled [ main; func "l" (round "l" [ call "a" [ call "x" []; call "y" [] ] ]); two ] with [ _; l ] -> print l | all -> said all in
  let at what = match Str.search_forward (Str.regexp_string what) text 0 with at -> at | exception Not_found -> -1 in
  check "functions in loops: the arguments come from left to right" ~got:(if 0 <= at "x()" && at "x()" < at "y()" then "" else text) ~wanted:"";
  (* Each calls the one in front of it twice: 2^12 copies, if somebody forgot to count. The loop calls them all, so the smaller ones are there already when a larger one is asked for. *)
  let name i = Printf.sprintf "a%d" i in
  let chain = small (name 0) 3 :: List.init 12 (fun i -> small ~calls:[ name i; name i ] (name (i + 1)) ((2 * i) + 3)) in
  let grown = filled ((main :: loop "l" (List.init 13 name) :: chain)) in
  check "functions in loops: each calls another one twice" ~got:(string_of_bool (pieces grown < 1000)) ~wanted:"true"

let () = part __FILE__ ~side:"small ones" all
