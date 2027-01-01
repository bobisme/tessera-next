(* src/passed_plans.ml: functions that passed the checks of the plan are not looked at again. What is in a key, and what the file does. *)

open Tessera
open Core
open Harness

let pos line = { Place.file = "a.tes"; line; col = 3 }
let mark line = { nowhere with pos = pos line }
let layout refs = { size = List.length refs; refs = Array.of_list refs; always = true; case = 0 }
let low = layout [ true; false ]

(* What there is to know of a program: f, and g, which it calls. *)
type all = { body : exp; was : exp; kind : kind; takes : bool; gives : kind; shapes : shape list; version : string; first : int; line : int; name : string; runtime : bool }

let shape n opened = { numbers = [ (0, n) ]; there = []; opened = [ (1, opened) ] }

(* f takes an object over, and v is the first of its variables. It lends it to g and drops it. *)
let lends v call = Let (v + 5, call, Drop (v, Var (v + 5)))

let base =
  let v = 1 in
  let call = Call ("g", [ Var v ], pos 5) in
  { body = lends v call; was = call; kind = Ref; takes = false; gives = Raw; shapes = [ shape 0L [ low ]; shape 1L [] ]; version = "1"; first = v; line = 5; name = "g"; runtime = false }

let func name params results body = { name; params; results; body }

let own_name all = if all.runtime then for_the_runtime else "f"

let program all =
  let kinds = Table.create 8 in
  List.iter (fun v -> Table.replace kinds v (if v = all.first then all.kind else Raw)) (List.init 20 (fun i -> all.first + i));
  let g = func all.name [ (all.first + 10, Ref) ] [ all.gives ] (if all.takes then Drop (all.first + 10, Int 0L) else Int 0L) in
  Table.replace kinds (all.first + 10) Ref;
  let params = [ (all.first, all.kind) ] in
  let f body = func (own_name all) params [ Raw ] body in
  let modes = Hashtbl.of_seq (List.to_seq [ (own_name all, [| true |]); (all.name, [| all.takes |]) ]) in
  let shapes = { (Planned.no_shapes ()) with of_many = Hashtbl.of_seq (List.to_seq [ (all.first + 1, [ { first = 0; last = 1; shapes = all.shapes } ]) ]) } in
  ([ f all.was; { g with body = Int 0L } ], shapes, ([ f all.body; g ], kinds, modes))

let key all =
  let before, shapes, ((_, kinds, _) as plan) = program all in
  match fst (Passed_plans.keys ~version:all.version ~before ~shapes ~kinds (Plan_check.signatures ~shapes plan)) with Some one :: _ -> one | _ -> failwith "no key"

(* The same where its loops were filled: nobody asks what it was. *)
let keys_of_filled all =
  let _, shapes, ((_, kinds, _) as plan) = program all in
  List.map (function Some one -> one | None -> failwith "no key") (fst (Passed_plans.keys ~version:all.version ~shapes ~kinds (Plan_check.signatures ~shapes plan)))

let key_of_filled all = List.hd (keys_of_filled all)

let keys () =
  let v = 1 in
  let g = Call ("g", [ Var v ], pos 5) in
  let is n e = Gone ({ because = Is { value = Int n; found = n }; lost = [ Int 3L ] }, e) in
  let many = Many ([ v + 1; v + 2 ], Words [ Int 0L; Var v ], Int 0L) in
  let both body = { base with body; was = body } in
  (* Two variables are known in front of the mark, so that it can name each of them. *)
  let left ?(of_ = 5) ?(x = 0) ?(i = 0) ?(l = low) () =
    let mark = Gone ({ because = Left_out (v + of_, Part (Var (v + x), i, l)); lost = [] }, Int 0L) in
    let behind e = Let (v + 3, Int 1L, Let (v + 4, Int 1L, Let (v + 5, Int 1L, e))) in
    { base with body = behind mark; was = behind (Int 0L) }
  in
  let no_jump l = { base with body = Block (1, Block (2, Gone ({ because = No_jump l; lost = [] }, Int 0L), Int 0L), Int 0L) } in
  let large ?(case = 5000) ?(at = -1) () = { base with body = Open (v, { size = 40; refs = Array.init 40 (fun i -> i = at); always = false; case }, [], None, Int 0L) } in
  let runtime f here in_front = { base with body = Runtime (f, here, mark 5); was = Runtime (f, in_front, mark 5) } in
  let found n found = { base with body = Gone ({ because = Is { value = Int n; found }; lost = [ Int 3L ] }, base.body) } in
  let variants =
    [
      ("the same", base);
      ("another number", both (Drop (v, Int 7L)));
      ("another number that is large", both (Drop (v, Int 0x4000_0000_0000_0007L)));
      ("one hold more", { base with body = Dup (v, base.body) });
      ("one hold less", { base with body = g });
      ("what was in front", { base with was = Let (v + 3, Checked (CAdd, Int 1L, Int 2L, Message "m"), g) });
      ("a checked sum", (let sum = Let (v + 3, Checked (CAdd, Int 1L, Int 2L, Message "m"), g) in both sum));
      ("a checked sum, and in front it named another place", (let sum m = Let (v + 3, Checked (CAdd, Int 1L, Int 2L, Message m), Let (v + 4, Checked (CAdd, Int 1L, Int 2L, Message "m"), g)) in { base with body = sum "m"; was = sum "n" }));
      ("two checked sums", (let sum m = Let (v + 3, Checked (CAdd, Int 1L, Int 2L, Message m), Let (v + 4, Checked (CAdd, Int 1L, Int 2L, Message "m"), g)) in both (sum "m")));
      ("another place in front", { base with was = Call ("g", [ Var v ], pos 6) });
      (* lost.ml asks to which call both arms of an `If` come first. *)
      ("a call in front of a test", { base with was = Let (v + 3, g, If (Int 1L, Int 1L, Int 2L)) });
      ("in the test", { base with was = If (g, Int 1L, Int 2L) });
      ("in one arm", { base with was = If (Int 1L, g, Int 2L) });
      ("in the other one", { base with was = If (Int 1L, Int 1L, g) });
      ("behind both", { base with was = Let (v + 3, If (Int 1L, Int 1L, Int 2L), g) });
      ("behind a label", { base with was = Block (1, g, Int 2L) });
      ("behind a jump", { base with was = Let (v + 3, Jump 1, g) });
      ("a call, and then one with a place", (let h = Checked (CAdd, Int 1L, Int 2L, Message "m") in { base with was = Let (v + 3, g, h) }));
      ("a call for it", { base with was = Checked (CAdd, g, Int 2L, Message "m") });
      ("a call for a call", { base with was = Call ("g", [ g ], pos 5) });
      ("two calls", { base with was = Let (v + 3, g, g) });
      ("a call without a place in front of one that has one", (let two = Let (v + 3, Call ("g", [ Var v ], nowhere.pos), g) in both two));
      ("and in front of the passes it had one in another file", (let two pos = Let (v + 3, Call ("g", [ Var v ], pos), g) in { base with body = two nowhere.pos; was = two { nowhere.pos with file = "b.tes" } }));
      ("the kind of a parameter", { base with kind = Maybe });
      ("a callee takes over", { base with takes = true });
      ("a callee gives an object", { base with gives = Ref });
      ("the version", { base with version = "2" });
      ("a mark", { base with body = is 1L base.body });
      ("a mark with another reason", { base with body = is 2L base.body });
      ("a mark that is not true", { base with body = Gone ({ because = Is { value = Int 1L; found = 2L }; lost = [ Int 3L ] }, base.body) });
      ("a mark that has lost something else", { base with body = Gone ({ because = Is { value = Int 1L; found = 1L }; lost = [ Stop "no" ] }, base.body) });
      ("a read that is left out", left ());
      ("another variable that is left out", left ~of_:4 ());
      ("a read of another object that is left out", left ~x:3 ());
      ("a read of another word that is left out", left ~i:1 ());
      ("a read with another layout that is left out", left ~l:(layout [ false; false ]) ());
      ("a read of another case that is left out", left ~l:{ low with always = false; case = 1 } ());
      ("a value", both many);
      ("a value with another number in its table", { (both many) with shapes = [ shape 2L [ low ]; shape 1L [] ] });
      ("a value with a shape less", { (both many) with shapes = [ shape 0L [ low ] ] });
      ("a value whose object is opened as another one", { (both many) with shapes = [ shape 0L [ layout [ false; false ] ]; shape 1L [] ] });
      ("a value of whose object nothing is known", { (both many) with shapes = [ shape 0L [ low ]; { (shape 1L []) with opened = [] } ] });
      ("a value with a word that is there", { (both many) with shapes = [ { (shape 0L [ low ]) with there = [ 1 ] }; shape 1L [] ] });
      ("a value with another word that is there", { (both many) with shapes = [ { (shape 0L [ low ]) with there = [ 2 ] }; shape 1L [] ] });
      ("another variable", both (Let (v + 3, Int 1L, Let (v + 4, Int 1L, Drop (v, Var (v + 3))))));
      ("the other one", both (Let (v + 3, Int 1L, Let (v + 4, Int 1L, Drop (v, Var (v + 4))))));
      ("a function that the runtime calls", { base with runtime = true });
      ("the value of a function value", both (Apply (Var v, [], Raw, pos 5)));
      ("an object from a function value", both (Apply (Var v, [], Ref, pos 5)));
      ("no jump", no_jump 1);
      ("no jump to another label", no_jump 2);
      ("the same", { base with body = Op (IEqual, [ Int 1L; Int 2L ]) });
      ("not the same", { base with body = Op (INotEqual, [ Int 1L; Int 2L ]) });
      (* The same in the lower 63 bits. *)
      ("a large number", both (Drop (v, Int Int64.max_int)));
      ("one below 0", both (Drop (v, Int (-1L))));
      ("a large layout", large ());
      ("a large layout of another case", large ~case:5001 ());
      ("a large layout with another word among the first", large ~at:3 ());
      ("a large layout with another word among the last", large ~at:38 ());
      ("a call of the runtime", runtime "print" [] []);
      ("a call of another function of the runtime", runtime "stop" [] []);
      ("with a text in the plan", runtime "print" [ Str "a" ] []);
      ("with one text in both", runtime "print" [ Str "a" ] [ Str "a" ]);
      ("with another one in the plan", runtime "print" [ Str "b" ] [ Str "a" ]);
      ("a function in a constant", { base with body = Fixed (Fields [ Function "f" ]) });
      ("another function in a constant", { base with body = Fixed (Fields [ Function "g" ]) });
      ("with a text in front of it", runtime "print" [] [ Str "a" ]);
      ("a body that is worked out once", { base with was = Once ("c", Int 1L, Raw) });
      ("only a part of it is", { base with was = Let (v + 3, Once ("c", Int 1L, Raw), Int 1L) });
      (* Bit 62 came through the digest as it was: see `digest`. *)
      ("found 0, is 0", found 0L 0L);
      ("found something else", found 0x4000_0000_0000_0000L 0x4000_0000_4000_0000L);
      ("a stop", both (Stop "no"));
      ("the stop that is known not to come", both (Stop no_test));
      ("a layout", both (Open (v, low, [], None, Int 0L)));
      ("another layout", both (Open (v, layout [ false; false ], [], None, Int 0L)));
      ("another word of it", both (Open (v, low, [ (1, v + 3) ], None, Int 0L)));
      ("its memory", both (Open (v, low, [], Some (v + 3), Release (v + 3, Int 0L))));
    ]
  in
  (* Of what has no plan in front of it (`Drop`) there is no key: there stands the same without it. *)
  let rec bare = function
    | Drop (_, e) | Dup (_, e) | Release (_, e) | Open (_, _, _, _, e) -> bare e
    | Let (v, a, b) -> Let (v, bare a, bare b)
    | e -> e
  in
  let seen = Hashtbl.create 32 in
  let one (name, all) =
    let key = key { all with was = bare all.was } in
    (match Hashtbl.find_opt seen key with Some other -> check ("a key of its own: " ^ name) ~got:("that of: " ^ other) ~wanted:"" | None -> ());
    Hashtbl.replace seen key name
  in
  List.iter one variants;
  (* With filled loops: what the plan says counts as before, and what was in front of it does not. None of these keys is one of the others. Which text it is says nothing to plan_check.ml. *)
  let only_texts = [ "with another one in the plan"; "a checked sum, and in front it named another place"; "two checked sums" ] in
  let filled = Hashtbl.create 32 in
  let one (name, all) =
    let key = key_of_filled all and plan = { all with was = Int 0L } in
    (match Hashtbl.find_opt seen key with Some other -> check ("filled loops have a key of their own: " ^ name) ~got:("that of: " ^ other) ~wanted:"" | None -> ());
    if not (List.mem name only_texts) then (
      (match Hashtbl.find_opt filled key with Some (other, was) when was <> plan -> check ("filled loops: " ^ name) ~got:("the key of: " ^ other) ~wanted:"" | _ -> ());
      check ("filled loops, and something else in front: " ^ name) ~got:(string_of_bool (key_of_filled { all with was = Stop "no" } = key)) ~wanted:"true";
      Hashtbl.replace filled key (name, plan))
  in
  List.iter one variants;
  let same name all = check ("the same key: " ^ name) ~got:(string_of_bool (key all = key base)) ~wanted:"true" in
  let moved = 40 in
  let call line v = Call ("g", [ Var v ], pos line) in
  same "variables with other numbers" { base with first = moved; body = lends moved (call 5 moved); was = call 5 moved };
  same "lines that have moved" { base with body = lends v (call 9 v); was = call 9 v };
  same "a function that has another number at its end" (let call = Call ("g#7", [ Var v ], pos 5) in { base with name = "g#7"; body = lends v call; was = call });
  (* The tables of f itself and of g, for what goes in and what comes out. *)
  let with_tables name change =
    let before, shapes, ((_, kinds, _) as plan) = program base in
    let signatures = List.map (fun (one : Plan_check.signature) -> if one.func.name = name then change one else one) (Plan_check.signatures ~shapes plan) in
    List.hd (fst (Passed_plans.keys ~version:"1" ~before ~shapes ~kinds signatures))
  in
  let table = [ { first = 0; last = 1; shapes = [ shape 0L [ low ] ] } ] in
  let found = List.concat_map (fun name -> [ with_tables name (fun one -> { one with given = table }); with_tables name (fun one -> { one with gives = table }) ]) [ "f"; "g" ] in
  check "a table more for what goes in or comes out" ~got:(string_of_int (List.length (List.sort_uniq compare (Some (key base) :: found)))) ~wanted:"5";
  (* A function that stands somewhere else, or twice, is looked at each time: lost.ml relies on that. *)
  let before, shapes, ((plan, kinds, modes) as whole) = program base in
  let count before plan = List.length (List.filter Option.is_some (fst (Passed_plans.keys ~version:"1" ~before ~shapes ~kinds (Plan_check.signatures ~shapes (plan, kinds, modes))))) in
  ignore whole;
  check "functions with a key" ~wanted:"2, 0 in another order, 0 if one is there twice, 1 if one is gone"
    ~got:(Printf.sprintf "%d, %d in another order, %d if one is there twice, %d if one is gone" (count before plan) (count (List.rev before) plan) (count (before @ [ List.hd before ]) (plan @ [ List.hd plan ])) (count [ List.hd before ] plan))

(* `Passed_plans.add`: rows of words that differ a little have other keys. The words that differ have one bit or two that are another one, in the first of them. *)
let digest () =
  let open Passed_plans in
  let words from all = sum_of from (fun () -> List.iter add all) in
  let bits = List.concat (List.init 63 (fun i -> (1 lsl i) :: List.init i (fun j -> (1 lsl i) lor (1 lsl j)))) in
  Random.init 1;
  let number () = Int64.to_int (Random.bits64 ()) in
  let starts = List.init 8 (fun i -> if i = 0 then nothing else { a = number (); b = number () }) in
  let x = 0 and y = 32 and same = ref 0 and fits = ref 0 in
  List.iter (fun d ->
      (* `between`: words that are the same in both. The next one that differs can only hide what differs in `a`, and with this one it does. So no other one has to be tried. *)
      let hides between start =
        let one = words start (x :: between) and other = words start ((x lxor d) :: between) in
        let hide = one.a lxor other.a in
        if words one [ y ] = words other [ y lxor hide ] then incr same;
        hide
      in
      ignore (hides [ 17 ] nothing);
      (* With two in between it is not certain for each state, but so for this one. *)
      ignore (hides [ 17; 33 ] nothing);
      (* Nor is it known without the state what has to be hidden. *)
      let all = List.map (hides []) starts in
      if List.length (List.sort_uniq Int.compare all) < 8 then incr fits) bits;
  check "keys: another word is hidden by the next one that differs" ~got:(string_of_int !same) ~wanted:"0";
  check "keys: what the next one has to be is the same from two starts" ~got:(string_of_int !fits) ~wanted:"0"

(* Nothing about the file ends a build. That `close` fails cannot be had without strace, but one that is closed already fails too. *)
let trouble () =
  let file = Filename.concat folder "closed" in
  let said work = match Passed_plans.with_file file [ Unix.O_WRONLY; Unix.O_CREAT ] work with n -> string_of_int n | exception e -> Printexc.to_string e in
  check "a file that cannot be closed" ~got:(said (fun it -> Unix.close it; 7)) ~wanted:"7";
  check "the same behind another error" ~got:(said (fun it -> Unix.close it; raise (Sys_error "first"))) ~wanted:(Printexc.to_string (Sys_error "first"));
  (* With the program itself that is below the limit, but the file of 1,024 blocks is not. *)
  let program = Filename.concat folder "limited.tes" and cache = Filename.concat folder "limited" in
  Build.write_file program "main(input: String) → String ← input\n";
  let run () = (Build.execute "/bin/bash" [ "-c"; "ulimit -f 600; TESSERA_KEEP_CODE=1 TESSERA_CHECK_PLAN=1 XDG_CACHE_HOME=\"$1\" exec ../bin/main.exe clif \"$2\""; "bash"; cache; program ]).code in
  let first = run () in
  let there = match Unix.stat (Filename.concat cache "tessera/plans/passed") with { st_size; _ } -> st_size > 0 && st_size < Passed_plans.size | exception Unix.Unix_error _ -> false in
  check "a file that may not get so large" ~got:(Printf.sprintf "%d %d, cut off: %b" first (run ()) there) ~wanted:"0 0, cut off: true"

let store () =
  let file = Filename.concat folder "passed" in
  let version = ref "1" and writes = ref true in
  let built all =
    let before, shapes, plan = program all in
    Planned.passed := Some { file; version = lazy !version; writes = !writes };
    Fun.protect ~finally:(fun () -> Planned.passed := None) (fun () -> match Planned.approved ~before ~shapes plan with _ -> "passed" | exception Plan_check.Wrong _ -> "refused")
  in
  let is_kept all = match Build.try_read file with Error _ -> false | Ok _ -> Passed_plans.mem (Passed_plans.read file) (key { all with version = !version }) in
  let is name all wanted = check ("what is kept of plans: " ^ name) ~got:(let said = built all in said ^ if is_kept all then ", kept" else ", not kept") ~wanted in
  let clif all = let _, _, (functions, kinds, _) = program all in Clif.program (functions, kinds) in
  is "a right plan" base "passed, kept";
  is "once more" base "passed, kept";
  (* A wrong plan with the text for Cranelift that a right one had: only the table is another one, and that has no code. *)
  let read shapes = let read_of end_ = Many ([ 2; 3 ], Words [ Int 0L; Object (false, [ Var 1; Int 5L ], nowhere) ], end_ (Part (Var 3, 1, low))) in { base with was = read_of (fun e -> e); body = read_of (fun e -> Let (6, e, Drop (3, Var 6))); shapes } in
  let kinds_right all = let before, shapes, (plan, kinds, modes) = program all in Table.replace kinds 3 Ref; (before, shapes, (plan, kinds, modes)) in
  let built_with all =
    let before, shapes, plan = kinds_right all in
    Planned.passed := Some { file; version = lazy !version; writes = true };
    Fun.protect ~finally:(fun () -> Planned.passed := None) (fun () -> match Planned.approved ~before ~shapes plan with _ -> "passed" | exception Plan_check.Wrong _ -> "refused")
  in
  let right = read [ shape 0L [ low ] ] and wrong = read [ shape 0L [ layout [ false; false ] ] ] in
  let right_table = right and wrong_table = wrong in
  check "two plans with one text for Cranelift" ~got:(string_of_bool (clif right = clif wrong)) ~wanted:"true";
  check "the right one, the wrong one, and once more" ~got:(String.concat " " (List.map built_with [ right; right; wrong; wrong; right ])) ~wanted:"passed passed refused refused passed";
  (* f lends its object to g and drops it. If g takes it over, f is wrong, though nothing in f has changed. *)
  is "a callee that takes over from now on" { base with takes = true } "refused, not kept";
  is "and lends again" base "passed, kept";
  version := "2";
  check "another version of the checker knows nothing" ~got:(string_of_bool (is_kept base)) ~wanted:"false";
  is "it looks at it itself" base "passed, kept";
  version := "3";
  writes := false;
  is "without writing" base "passed, not kept";
  writes := true;
  (* The second look, at functions with filled loops. It asks only whether the plan is right, so what passes there may still have lost something. *)
  version := "4";
  let kept_as key all = match Build.try_read file with Error _ -> false | Ok _ -> Passed_plans.mem (Passed_plans.read file) (key { all with version = !version }) in
  let looked_at (_, shapes, plan) =
    Planned.passed := Some { file; version = lazy !version; writes = !writes };
    Fun.protect ~finally:(fun () -> Planned.passed := None) (fun () -> match Planned.look_at_filled ~asked:(fun f -> f.name = "f") ~shapes plan with () -> "passed" | exception Plan_check.Wrong _ -> "refused")
  in
  let filled all =
    let said = looked_at (program all) in
    Printf.sprintf "%s, kept: %b, for the first look: %b" said (kept_as key_of_filled all) (kept_as key all)
  in
  let is_filled name all wanted = check ("what is kept of filled loops: " ^ name) ~got:(filled all) ~wanted in
  let lost = { base with was = Let (4, Stop "no", base.was) } and wrong = { base with takes = true } in
  is_filled "a plan that has lost something is right for it" lost "passed, kept: true, for the first look: false";
  is "the first look refuses it all the same" lost "refused, not kept";
  check "what is kept of filled loops: nobody has looked at g" ~wanted:"false" ~got:(string_of_bool (kept_as (fun all -> List.nth (keys_of_filled all) 1) lost));
  check "what is kept of filled loops: only the table is another one" ~wanted:"passed refused refused" ~got:(String.concat " " (List.map (fun all -> looked_at (kinds_right all)) [ right_table; wrong_table; wrong_table ]));
  is_filled "a wrong plan" wrong "refused, kept: false, for the first look: false";
  is_filled "a wrong plan once more" wrong "refused, kept: false, for the first look: false";
  version := "5";
  is "a right plan at the first look" base "passed, kept";
  check "what is kept of filled loops: the first look does not count" ~got:(string_of_bool (kept_as key_of_filled base)) ~wanted:"false";
  is_filled "it is looked at again" base "passed, kept: true, for the first look: true";
  version := "3";
  (* Whatever the file is, the answer is the same, and a file of ours stands there again. *)
  is "written again" base "passed, kept";
  let good = Build.read_file file and wrong = { base with takes = true } in
  let damaged name text = Build.write_file file text; is (name ^ ", a wrong plan") wrong "refused, not kept"; is (name ^ ", a right plan") base "passed, kept" in
  damaged "an empty file" "";
  damaged "cut off" (String.sub good 0 70_000);
  damaged "longer" (good ^ "more");
  damaged "all other bits" (String.map (fun c -> Char.chr (255 - Char.code c)) good);
  damaged "only one value" (String.make (String.length good) '\007');
  let stands what = Sys.remove file; what () in
  let quietly name = check ("what is kept of plans: " ^ name) ~got:(built wrong ^ " " ^ built base) ~wanted:"refused passed" in
  stands (fun () -> Unix.mkdir file 0o755);
  quietly "a folder in its place";
  Unix.rmdir file;
  Unix.mkfifo file 0o600;
  quietly "a pipe in its place";
  Sys.remove file;
  Unix.symlink "/nowhere/passed" file;
  quietly "a link to nothing";
  Sys.remove file;
  (* A full group: the last one that came is there, and none of the others is another one. *)
  let kept = Passed_plans.read file in
  let one i = { Passed_plans.a = 0x5000 + (i lsl 40); b = i + 1 } in
  for i = 0 to 99 do Passed_plans.keep kept (one i); if not (Passed_plans.mem kept (one i)) then check "a full group" ~got:"what came last is not there" ~wanted:"" done;
  check "a full group: 16 stay" ~wanted:"true" ~got:(string_of_bool (let stay = List.length (List.filter (fun i -> Passed_plans.mem kept (one i)) (List.init 100 Fun.id)) in stay <= 16 && stay > 0));
  check "half of a key is none" ~got:(string_of_bool (Passed_plans.mem kept { (one 99) with b = 7777 })) ~wanted:"false"

(* The command uses the file, and with TESSERA_KEEP_CODE=0 it does not. *)
let command () =
  Keys.with_cache @@ fun _ ->
  let file = Filename.concat (Build.cache_folder "plans") "passed" and program = Filename.concat folder "small.tes" in
  Build.write_file program "main(input: String) → String ← input\n";
  let was name = Option.value ~default:"" (Sys.getenv_opt name) in
  let check_plan = was "TESSERA_CHECK_PLAN" and keep = was "TESSERA_KEEP_CODE" in
  let run ~on ~keep =
    Unix.putenv "TESSERA_CHECK_PLAN" on;
    Unix.putenv "TESSERA_KEEP_CODE" keep;
    let code = (Build.execute "../bin/main.exe" [ "clif"; program ]).code in
    let there = Sys.file_exists file in
    if there then Sys.remove file;
    Printf.sprintf "%d %b" code there
  in
  Fun.protect
    ~finally:(fun () -> Unix.putenv "TESSERA_CHECK_PLAN" check_plan; Unix.putenv "TESSERA_KEEP_CODE" keep)
    (fun () ->
      check "who writes down what passed" ~wanted:"asked: 0 true, not asked: 0 false, TESSERA_KEEP_CODE=0: 0 false, old: 0 false"
        ~got:(let asked = run ~on:"1" ~keep:"1" in let not_asked = run ~on:"0" ~keep:"1" in let none = run ~on:"1" ~keep:"0" in Printf.sprintf "asked: %s, not asked: %s, TESSERA_KEEP_CODE=0: %s, old: %s" asked not_asked none (run ~on:"1" ~keep:"old")))

(* One thing changed in functions of real plans: test/changed_plans.ml. 50,000 of them, in all programs of good/, with ./check plans random 1 10000. *)
let random () =
  let lowered path = match mistakes path (Build.read_file path) with Ok program -> Lower.tests_lowered program | Error why -> failwith why in
  let found = Changed_plans.look 1 400 (List.map lowered [ "good/opened_early.tes"; "good/left_out_read.tes" ]) in
  check "one thing changed in a plan" ~got:(if Changed_plans.is_good found then "" else Changed_plans.said found) ~wanted:""

let () = part __FILE__ ~side:"small ones" (fun () -> keys (); digest (); trouble (); store (); command (); random ())
