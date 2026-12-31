(* Lines and definitions about something else, other names, and another order of the definitions change nothing in what Proven says. A verdict that depends on
   them would come and go with every edit somewhere else. *)

open Tessera

let helpers =
  "aboveElse(n: I64) → (r: I64)\n  ensures r > n\n  ← n + 1\n\
   needElse(n: I64) → I64\n  requires 0 ≤ n\n  ← n\n\
   atElse(xs: Array I64, i: I64) → I64\n  requires 0 ≤ i < length(xs)\n  ← xs[i]\n"

(* What stands here has no name and no value in common with the function. *)
let lines n =
  let one k =
    match k mod 4 with
    | 0 -> Printf.sprintf "  _ ← needElse(max(aboveElse(1000), %d))\n" k
    | 1 -> Printf.sprintf "  _ ← atElse([aboveElse(2000), ..Array.repeat(aboveElse(1000), 7), %d], min(aboveElse(1000), 1))\n" k
    | 2 -> Printf.sprintf "  _ ← if aboveElse(%d) = aboveElse(2000) then needElse(aboveElse(2000) - 2000) else 0\n" k
    | _ -> Printf.sprintf "  _ ← needElse(modulo(aboveElse(1000), %d) + aboveElse(3000) × aboveElse(3000))\n" (k + 1)
  in
  String.concat "" (List.init n one)

(* Splits in front of each line that begins without a space. *)
let definitions text =
  let add found line = match found with last :: others when line = "" || line.[0] = ' ' -> (last ^ line ^ "\n") :: others | _ -> (line ^ "\n") :: found in
  List.rev (List.fold_left add [] (String.split_on_char '\n' (String.trim text)))

(* f of f(n: I64) → …, and low0 of low0: I64[0..] ← 3 *)
let name_of definition =
  let rec last i = if i < String.length definition && Spelling.is_name definition.[i] then last (i + 1) else i in
  String.sub definition 0 (last 0)

(* Behind the ← of each function that has a block, as many as `many` says for its name. *)
let with_lines many text =
  let one definition = Str.replace_first (Str.regexp "^  ←\n") ("  ←\n" ^ lines (many (name_of definition))) definition in
  String.concat "" (List.map one (definitions text))

(* For each definition the conditions in it, from top to bottom, with what was said of them, and the lengths and limits in types that would be refused. *)
let verdicts text =
  let calls = ref [] and through = ref [] in
  Check.let_through := Some through;
  match Fun.protect ~finally:(fun () -> Check.let_through := None) @@ fun () -> Files.program ~on_call:(fun call -> calls := call :: !calls) ~read:(fun _ -> Error "no file") "p.tes" text with
  | Error ((pos, why) :: _), _ -> Error (Printf.sprintf "%d: %s" pos.line why)
  | Error [], _ -> Error "?"
  | Ok _, _ ->
      let around = Hashtbl.create 1000 in
      let note line definition =
        let count = List.length (String.split_on_char '\n' definition) - 1 in
        for i = line to line + count - 1 do Hashtbl.replace around i (name_of definition) done;
        line + count
      in
      ignore (List.fold_left note 1 (definitions text));
      let one (c : Proven.call) =
        if String.ends_with ~suffix:"Else" (List.hd (String.split_on_char ' ' c.words)) then None
        else Some (Hashtbl.find around c.at.line, (c.words, if c.is_proven then "proven" else if c.is_too_much then "too much" else "unsaid"))
      in
      let limit ((at : Syntax.pos), why) =
        let has words = match Str.search_forward (Str.regexp_string words) why 0 with _ -> true | exception Not_found -> false in
        (Hashtbl.find around at.line, ("a length or limit", if has "too much to work out" then "too much" else if has "handed on by its name" then "handed on" else if has "nothing says" then "unsaid" else "never"))
      in
      let by_place (a : Proven.call) (b : Proven.call) = compare (a.at.line, a.at.col, a.words) (b.at.line, b.at.col, b.words) in
      Ok (List.stable_sort (fun (a, _) (b, _) -> compare a b) (List.filter_map one (List.sort by_place !calls) @ List.map limit (List.sort compare !through)))

let difference before after =
  let rec go = function
    | (name, (words, a)) :: xs, (_, (_, b)) :: ys -> if a = b then go (xs, ys) else Printf.sprintf "in %s, %s: %s, but then %s" name words a b
    | [], [] -> "the same"
    | _ -> "not as many conditions"
  in
  go (before, after)

(* The names that end with a number, so nothing of the library: n12 becomes x7n12, with a letter that hangs on the name. The definitions keep theirs. No \b behind the
   number: for Str, ⟩ begins with a letter. *)
let renamed text =
  let own = List.map name_of (definitions text) in
  let other name = Printf.sprintf "%c%d%s" (Char.chr (97 + (Hashtbl.hash name mod 26))) (Hashtbl.hash name mod 7) name in
  Str.global_substitute (Str.regexp "\\b[a-z]+[0-9]+") (fun all -> let name = Str.matched_string all in if List.mem name own then name else other name) text

(* Always in the same other order. *)
let shuffled text = List.map snd (List.sort compare (List.map (fun d -> (Hashtbl.hash (d, 1), d)) (definitions text)))

(* Gives how many conditions there were, how many of them proven, and what is not steady. `alone`: each change by itself, to see which one it was. *)
let changes ?(alone = false) ~many text =
  match verdicts text with
  | Error why -> Error why
  | Ok before ->
      let again name text =
        match verdicts text with
        | Error why -> Some (name ^ ": refused, " ^ why)
        | Ok after -> ( match difference before after with "the same" -> None | found -> Some (name ^ ": " ^ found))
      in
      let all =
        if alone then [ again "lines about something else" (helpers ^ with_lines many text); again "definitions in another order" (String.concat "" (shuffled (helpers ^ text))); again "other names" (renamed text) ]
        else [ again "other lines, names and order" (String.concat "" (shuffled (helpers ^ with_lines many (renamed text)))) ]
      in
      Ok (List.length before, List.length (List.filter (fun (_, (_, said)) -> said = "proven") before), List.filter_map Fun.id all)

(* The twenty examples of notes/lengths-design.md, and two more. The prover of 2026-12-28 lost the first of these behind 40 lines and
   the second behind 320: so many stand there in ./check steady. *)
let examples = "files/examples.tes"
let some name = if List.mem name [ "e02"; "e14" ] then 60 else 10

(* ./check steady SEED COUNT, and a few in the suite. Without the tests of the program: nobody runs it. *)
let random ?alone seed rounds =
  let all = ref 0 and good = ref 0 and wrong = ref [] in
  for round = seed to seed + rounds - 1 do
    Random.init round;
    let text = Proven_random.program () in
    let end_ = Str.search_forward (Str.regexp "^test ") text 0 in
    match changes ?alone ~many:(fun _ -> 20) (String.sub text 0 end_) with
    | Error _ -> ()
    | Ok (n, proven, found) ->
        all := !all + n;
        good := !good + proven;
        wrong := !wrong @ List.map (Printf.sprintf "program %d, %s" round) found
  done;
  (Printf.sprintf "%d programs, %d conditions, %d proven" rounds !all !good, !good, !wrong)
