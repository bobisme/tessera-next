(* The type checker in Tessera. *)

open Tessera
open Harness

(* The type checker in Tessera: files/checked*.tes, with everything that it knows so far, and all programs of refused/, against OCaml. To build it and compare costs
   9 G, more than the suite has left. So here only its types are checked. ./check checker does the rest, with more programs. It reads the whole
   library, so only natively. *)
let checker = "../programs/compiler/src/checker.tes"

(* A form that is new in OCaml is no difference, and hides none beside it. *)
let new_forms () =
  let compare what ~whole ~each got wanted =
    let found = Checked_same.nothing () and text = "type A\n== 1:1 function f\n  1\n== 2:1 function g\n  2\n" in
    Checked_same.compare_one ~quiet:true found what ~kept:(fun _ -> "") { Checked.file = "main.tes"; text; whole; each } got;
    check what ~got:(Printf.sprintf "%d the same, %d not built, %d different" found.same found.missing found.differ) ~wanted
  in
  let f = "type A\n== 1:1 function f\n  3\n== 2:1 function g\n  2\n" and new_ = Some "sums" in
  compare "a new form in one definition" ~whole:None ~each:[ new_; None ] f "1 the same, 1 not built, 0 different";
  compare "a mistake beside a new form" ~whole:None ~each:[ None; new_ ] f "1 the same, 0 not built, 1 different";
  compare "a new form that Tessera refuses" ~whole:None ~each:[ new_; None ] "type A\n== 1:1 function f\n  1:9: + does not work\n== 2:1 function g\n  2\n" "1 the same, 0 not built, 1 different";
  compare "a new form that Tessera does not know" ~whole:None ~each:[ new_; None ] "type A\n== 1:1 function f\n  1:9: not built here yet: sums\n== 2:1 function g\n  2\n" "1 the same, 1 not built, 0 different";
  compare "a new form in all of the file" ~whole:new_ ~each:[ None; None ] f "1 the same, 1 not built, 0 different";
  compare "a new form that Tessera cannot read" ~whole:new_ ~each:[] "1:1: what is this" "0 the same, 0 not built, 1 different";
  compare "a new form that Tessera reads and does not know" ~whole:new_ ~each:[] "1:1: not built here yet: sums" "0 the same, 1 not built, 0 different"

(* The same for the two parsers, ./check tree. *)
let new_forms_in_trees () =
  let said code text = if code = 0 then { Eval.out = text; err = ""; code } else { Eval.out = ""; err = text; code } in
  let compare what ~form ocaml tessera wanted =
    check ("two trees: " ^ what) ~got:(match Trees.verdict ~form ~ocaml tessera with Same -> "the same" | Not_built form -> "not built: " ^ form | Different -> "different") ~wanted
  in
  let tree = said 0 "1:1 constant x\n" and refused = said 1 "1:9: a row compares exactly\n" and unknown = said 1 "1:9: not built here yet: sums\n" and other = said 1 "1:9: expected a value\n" in
  compare "one form" ~form:None tree tree "the same";
  compare "Tessera does not know a form" ~form:None tree unknown "not built: sums";
  compare "another message" ~form:None refused other "different";
  compare "another message for a form that is new" ~form:(Some "±") refused other "not built: ±";
  compare "Tessera refuses what is right" ~form:(Some "±") tree other "different";
  compare "Tessera takes what is wrong" ~form:(Some "±") refused tree "different"

let checker_with_words () =
  new_forms ();
  new_forms_in_trees ();
  (* That checker learns nothing new until the language has settled (Bob, 2026-12-30), so nothing sets this at the moment. *)
  if Sys.getenv_opt "TESSERA_COMPARE_CHECKERS" = None then (
    (* Its 6,000 lines cost 0.8 G, and nobody runs them. So only ./check all asks whether they still compile, which ./finish runs before a landing. *)
    if everything then check checker ~got:(match mistakes checker (Build.read_file checker) with Ok _ -> "good" | Error found -> found) ~wanted:"good")
  else
    let own name = { Pieces.name; files = Option.value (Pieces.small_program name) ~default:[ (Pieces.main, Build.read_file name) ] } in
    let own = List.map own [ "files/checked.tes"; "files/checked_match.tes"; "files/checked_ways.tes"; "files/checked/src/checked_files.tes"; "files/checked_lambdas.tes"; "files/checked/src/checked_functions.tes"; "files/checked_short.tes"; "files/checked_promises.tes"; "files/checked_properties.tes" ] in
    let programs = own @ List.map (fun (name, text) -> { Pieces.name; files = Pieces.split text }) (Pieces.refused ()) in
    let folder i = Printf.sprintf "program %d" i in
    let files = [ ("broken", "f(a: Text) → I64 ← ?\n"); ("prelude", Prelude_text.text); ("limited", "a(xs: Array I64 [3]) → I64 ← xs[0]\n"); ("small", "half(n: I64) → I64\n  requires n > 0\n  ← n\nhalves(n: I64) → I64 ← half(n) + half(0)\n") ] in
    with_files files @@ fun where ->
    List.iteri (fun i program -> Pieces.write (Filename.concat where (folder i)) program) programs;
    let paths = List.mapi (fun i _ -> Filename.concat (folder i) Pieces.main) programs in
    (* `checker check` against the compiler: a few programs that show the order of the messages, the lines and the codes. *)
    let shown = List.filter (fun (name, _) -> String.starts_with ~prefix:"refused/messages.txt" name) (Pieces.refused ()) in
    let shown = List.mapi (fun i (_, text) -> (Printf.sprintf "shown %d" i, Pieces.split text)) shown in
    List.iter (fun (name, files) -> Pieces.write (Filename.concat where name) { Pieces.name; files }) shown;
    let places = "nowhere.tes" :: "" :: List.map (fun (name, _) -> Filename.concat name Pieces.main) shown in
    (* An outcome, since this runs in a process of its own. *)
    let outside base =
      let one path =
        match Checked_same.from_outside ~compiler:"../bin/main.exe" ~command:base ~library:(Filename.concat where "prelude") (Filename.concat where path) with
        | Checked_same.Same -> None
        | Not_built -> Some (path ^ " is not built")
        | Different text -> Some text
      in
      (* What the checker does not know, and what it says that nobody has looked for. *)
      let unknown = show (Build.execute base [ "check"; Filename.concat where "prelude"; Filename.concat where "limited" ]) in
      let is_said = String.starts_with ~prefix:"not asked: lengths and limits in types, hints\n" unknown && String.ends_with ~suffix:"(code 3)" unknown in
      let wrong = List.filter_map one places @ if is_said then [] else [ unknown ] in
      { Eval.out = String.concat "\n" wrong; err = ""; code = 0 }
    in
    let others base _ =
      outside base
      :: List.map (fun paths -> Build.execute base (List.map (Filename.concat where) paths)) [ "prelude" :: paths; [ "prelude" ]; [ "small" ] ]
    in
    let judge = function
      | [ (outside : Eval.outcome); o; library; small ] when o.code = 0 && library.code = 0 && small.code = 0 ->
          let found = Checked_same.nothing () in
          let answers = Checked_same.answers o.out in
          if List.length answers <> List.length programs then "not one answer for each program"
          else
            let missing = List.map2 (fun program got -> Checked_same.compare_program found program got; found.missing) programs answers in
            let is_whole i = snd (Checked_same.split_blocks [] (Checked_same.lines (List.nth answers i))) <> [] in
            (* So that it cannot say "not built here yet" to more and more of them. *)
            if found.differ > 0 then Printf.sprintf "%d different" found.differ
            else if outside.out <> "" then outside.out
            else if not (String.ends_with ~suffix:"== together\n  4:34: half requires n > 0, but n = 0\n" small.out) then "a broken promise inside of a library is not seen"
            else if (Checked_same.compare_library ~kept:(fun _ -> "the library") library.out).differ > 0 then "the library as a file is different"
            else if Checked_same.not_listed library.out <> ([], []) then "what waits in the library is not what waiting_in_library lists"
            else if Checked_same.new_forms found <> [] then "Tessera calls a form not built that waiting_forms does not list"
            else if Checked_same.wrongly_lacking library.out found <> [] then "a function of the library is not known, although its forms are"
            else if List.nth missing (List.length own - 1) > 0 then "one of files/checked*.tes is not handled completely"
            (* A mistake in the form of a file hides all the rest of it. *)
            else if not (List.for_all is_whole (List.mapi (fun i _ -> i) own)) then "one of files/checked*.tes cannot be read"
            else if found.whole < 870 then Printf.sprintf "only %d handled completely" found.whole
            else ""
      | outcomes -> all show outcomes
    in
    words where checker ~words_files:files
      [ ([], "usage: checker [mistakes] LIBRARY FILE ..., checker check LIBRARY FILE\n(code 2)"); ([ "nothing" ], "reading nothing: NotFound\n(code 1)"); ([ "broken" ], "the library: 1:6: there is no type Text\n(code 1)") ]
      ~others ~judge ""

let () = part __FILE__ checker_with_words
