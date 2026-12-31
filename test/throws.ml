(* ./check throws SEED SECONDS: does the compiler end with an exception? Changes the programs of test/, programs/ and the guide at random, checks each, with the proofs behind the hints, and
   makes the text for Cranelift of the good ones and of their tests. It does not see what the hints are written with (hints.ml), nor Cranelift and the linker. What counts is only that it has an answer: a list of mistakes, or code. Too long is one of 5 seconds. *)

open Tessera
open Changes

exception Too_long

let files folder ending = List.filter_map (fun name -> if Filename.check_suffix name ending then Some (Filename.concat folder name) else None) (List.sort compare (Array.to_list (Sys.readdir folder)))

(* Path and text of each. In the lists a program stands below == and its name, up to the first line with --. *)
let sources () =
  let listed path =
    let part text =
      let lines = match String.split_on_char '\n' text with _ :: lines -> lines | [] -> [] in
      let rec own = function line :: rest when not (String.starts_with ~prefix:"-- " line || String.starts_with ~prefix:"++ " line) -> line :: own rest | _ -> [] in
      ("p.tes", String.concat "\n" (own lines) ^ "\n")
    in
    List.map part (List.tl (Str.split_delim (Str.regexp "^== ") (Build.read_file path)))
  in
  let whole path = (path, Build.read_file path) in
  let rec below folder =
    List.concat_map
      (fun name ->
        let path = Filename.concat folder name in
        if Sys.is_directory path then below path else if Filename.check_suffix path ".tes" then [ whole path ] else [])
      (List.sort compare (Array.to_list (Sys.readdir folder)))
  in
  List.map whole (files "." ".tes" @ files "good" ".tes") @ List.concat_map listed ([ "guide.txt" ] @ files "refused" ".txt" @ files "stops" ".txt") @ below "../programs"

(* From one bracket to the one that closes it, or one word. *)
let chunk text =
  try_some (fun () ->
      let n = String.length text in
      if n = 0 then None
      else
        let from = Random.int n in
        if String.contains "([{" text.[from] then
          let rec last i depth =
            if i >= n || i - from > 200 then None
            else
              let depth = if String.contains "([{" text.[i] then depth + 1 else if String.contains ")]}" text.[i] then depth - 1 else depth in
              if depth = 0 then Some (from, i + 1 - from) else last (i + 1) depth
          in
          last from 0
        else
          let all = pieces text in
          if all = [||] then None else let one = all.(Random.int (Array.length all)) in Some (one.from, one.size))

let odd =
  [ "_"; "[]"; "()"; "None"; "Some(None)"; "Err(())"; "9223372036854775807"; "-9223372036854775808"; "9223372036854775808"; "4611686018427387904"; "1e308"; "\"\""; "'a'"; ".."; ".0"; ".7"; "?"; "x ↦ x"; "(a, b) ↦ a";
    "self"; "self.a"; "std"; "std.fs"; "std.date.Date"; "Array"; "Array a"; "Option (Option a)"; "I64[0..]"; "Array I64 [n]"; "[n]"; "type"; "match"; "if"; "else"; "for"; "guard"; "is"; "∈"; "+"; "="; "≤"; "⟨"; "⟩"; "⟨..⟩"; "{";
    "|"; "←"; "→"; "↦"; ","; ":"; "\n"; "\n  "; "f\"{"; "}"; "stop(\"\")"; "impossible(\"\")"; "debug"; "pub "; "where Eq a"; "requires"; "ensures"; "uses fs"; "shrinks n"; "Dict"; "Set"; "Stream" ]

let splice all text =
  Option.bind (chunk text) (fun (from, size) ->
      let other =
        if chance 3 then Some (pick odd)
        else
          let other = if chance 2 then text else snd (pick all) in
          Option.map (fun (from, size) -> String.sub other from size) (chunk other)
      in
      Option.map (fun other -> String.sub text 0 from ^ (if chance 4 then String.sub text from size ^ " " else "") ^ other ^ String.sub text (from + size) (String.length text - from - size)) other)

let more_definitions all text =
  let block = pick (definitions (snd (pick all))) in
  Some (behind text (if chance 4 then pick own else block))

let change all text =
  let one = pick [ splice all; splice all; splice all; change_piece; change_piece; swap_parts; swap_parts; drop_line; more_definitions all; definitions_swapped; add_condition ] in
  Option.value ~default:text (try one text with Not_found | Invalid_argument _ -> None)

let guarded work =
  let timer seconds = ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = seconds }) in
  timer 5.0;
  let said =
    try work () with
    | Too_long -> Types.trying := false; Types.undo := []; "too long"
    | Syntax.Mistake _ -> "refused behind the check"
    | e -> let where = Printexc.get_backtrace () in "throws " ^ Printexc.to_string e ^ "\n" ^ where
  in
  timer 0.0;
  said

let look path text =
  guarded (fun () ->
      let read other = if other = path then Ok text else Build.try_read other in
      let on_call _ = () and on_dropped _ = () and on_unused _ = () in
      match Files.program ~on_call ~on_dropped ~on_unused ~read path text with
      | Error [], _ -> "throws nothing, but refuses without a word"
      | Error _, _ -> "refused"
      | Ok program, _ ->
          let tests = Lower.all_tests program in
          ignore (Clif.program (Lower.test_program tests ~unchanged:0));
          if Lower.can_run program then ignore (Clif.program (Lower.run program));
          "good")

(* What stands in the message, without numbers and names, so that one mistake is shown once. *)
let kind said = Str.global_replace (Str.regexp "[0-9]+") "N" (String.concat "\n" (List.take 4 (String.split_on_char '\n' said)))

let () =
  Printexc.record_backtrace true;
  let seed = int_of_string Sys.argv.(1) and seconds = float_of_string Sys.argv.(2) in
  Random.init seed;
  Sys.set_signal Sys.sigvtalrm (Signal_handle (fun _ -> raise Too_long));
  let all = sources () in
  let seen = Hashtbl.create 16 and counts = Hashtbl.create 8 in
  let count what = Hashtbl.replace counts what (1 + Option.value ~default:0 (Hashtbl.find_opt counts what)) in
  let small = List.filter (fun (_, text) -> String.length text < 4000) all in
  let bad = ref 0 in
  let try_one (path, text) =
    let said = look path text in
    let first = List.hd (String.split_on_char '\n' said) in
    if String.starts_with ~prefix:"throws" said || first = "too long" then (
      count (if first = "too long" then first else "throws");
      incr bad;
      let key = if first = "too long" then "too long " ^ path else kind said in
      if not (Hashtbl.mem seen key) then (
        Hashtbl.replace seen key ();
        let file = Printf.sprintf "%s/throws-%d-%d.tes" (Filename.dirname Sys.executable_name) seed (Hashtbl.length seen) in
        Build.write_file file text;
        Printf.printf "%s: %s\n  %s\n%!" path file (String.concat "\n  " (List.take 7 (String.split_on_char '\n' said)))))
    else count first
  in
  List.iter try_one all;
  while Sys.time () < seconds do
    let path, text = if chance 8 then pick all else pick small in
    let rec go n text = if n = 0 then text else go (n - 1) (change all text) in
    try_one (path, go (1 + Random.int 3) text)
  done;
  Hashtbl.iter (fun what n -> Printf.printf "%s: %d  " what n) counts;
  Printf.printf "\n%d kinds of mistakes\n" (Hashtbl.length seen);
  if !bad > 0 then exit 1
