(* What does tessera check --fix make of a program? fixed.txt: a program, its files behind === NAME if there are several, and behind -- what it says, the files that are
   another text then, with | in front of each line, and what is left. *)

open Tessera

let main = "main.tes"

(* A disk that has only these files. *)
let checker files =
  let read path = Option.to_result ~none:(Checked.no_such_file path) (List.assoc_opt path files) in
  let run (disk : Build.disk) =
    match Files.program ~package:Manifest.somewhere ~read:disk.read main (Result.get_ok (disk.read main)) with
    | Ok _, texts -> ([], texts)
    | Error found, texts -> (found, texts)
    | exception Syntax.Mistake (pos, why) -> ([ (pos, why) ], [ (main, List.assoc main files) ])
  in
  Fix.checker run { Build.disk with read }

let said text =
  let files = Pieces.split text in
  let check, read = checker files in
  let last, made, news = Fix.fixed ~path:main ~read check in
  let mistake front ((pos : Syntax.pos), why) = Printf.sprintf "%s %s:%d:%d: %s" front pos.file pos.line pos.col why in
  let changed (file, text) = ("wrote " ^ file) :: List.map (fun line -> "| " ^ line) (String.split_on_char '\n' (String.trim text)) in
  let first = check [] in
  let json = Fix.json ~all:false ~path:main ~read check first ~hints:[] ~older:0 in
  let count word = List.length (Str.split_delim (Str.regexp_string word) json) - 1 in
  String.concat "\n"
    (List.map (fun (one : Fix.made) -> Printf.sprintf "%s:%d:%d: %s" one.at.file one.at.line one.at.col one.what) made
    @ List.concat_map changed (List.sort compare last.changed)
    @ List.map (fun one -> mistake (if List.mem one news then "seen only now:" else "left:") one) last.mistakes
    @ (if last.mistakes = [] then [ "good" ] else [])
    @ [ Printf.sprintf "--json: %d places, %d with a repair, --fix makes %d" (count "\"line\"" - count "\"endLine\"") (count "\"repair\"") (count "\"fix\": true") ])

(* Somebody saves a file while the repairs are made: then none is written, not even the other one. *)
let meanwhile folder =
  let file name = Filename.concat folder name in
  List.iter (fun name -> Build.write_file (file name) "old\n") [ "a.tes"; "b.tes" ];
  let said = ref "" in
  let write disk =
    said := "";
    let state = { Fix.changed = [ (file "a.tes", "new\n"); (file "b.tes", "new\n") ]; texts = [ (file "a.tes", "old\n"); (file "b.tes", "old\n"); (file "c.tes", "old\n") ]; mistakes = [] } in
    match Fix.write ~read:(fun _ -> Some "old\n") ~disk ~say:(fun text -> said := !said ^ text) state with
    | Ok () -> !said
    | Error why -> !said ^ why
  in
  let only name = { Build.disk with read = (fun path -> Ok (if path = file name then "another\n" else "old\n")) } in
  let refused = List.map (fun name -> write (only name)) [ "b.tes"; "c.tes" ] in
  let untouched = Build.read_file (file "a.tes") ^ Build.read_file (file "b.tes") in
  let written = write { Build.disk with read = (fun _ -> Ok "old\n") } in
  let without text = Str.global_replace (Str.regexp_string (folder ^ "/")) "" text in
  without (String.concat "\n" (refused @ [ untouched ^ written ^ Build.read_file (file "a.tes") ^ Build.read_file (file "b.tes") ]))

(* Lists that are cut say so. *)
let cut () =
  let text = "type A ← ⟨x: I64⟩\n" ^ String.concat "" (List.init 25 (fun i -> Printf.sprintf "f%d(a: A) → I64 ← missing(a.x)\n" i)) ^ String.concat "" (List.init 55 (fun i -> Printf.sprintf "g%d(a: A) → I64 ← missing%d(a.x)\n" i i)) in
  let check, read = checker [ (main, text) ] in
  let state = check [] in
  let count word json = List.length (Str.split_delim (Str.regexp_string word) json) - 1 in
  let one all =
    let json = Fix.json ~all ~path:main ~read check state ~hints:[] ~older:3 in
    let flat = String.concat "" (String.split_on_char '\n' json) in
    let number name = if Str.string_match (Str.regexp (".*\"" ^ name ^ "\": \\([0-9]+\\)")) flat 0 then Str.matched_group 1 flat else "none" in
    Printf.sprintf "%d messages, %d places, more: %s and %s; %s older" (count "\"message\"" json) (count "\"line\"" json) (number "moreMistakes") (if count "\"morePlaces\": 5" json = 1 then "5" else "0") (number "olderHints")
  in
  one false ^ "\n" ^ one true
