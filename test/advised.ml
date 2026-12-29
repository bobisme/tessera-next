(* Is the advice for a dropped state any good? Does what it says to a program, as somebody who reads it would. After that the program has to be a good one,
   and without this hint. Each program of advised.txt has one hint. *)

open Tessera

let hints_of text =
  let found = ref [] in
  let on_dropped one = found := one :: !found in
  match Files.program ~on_dropped ~read:(fun _ -> Error "no such file") "main.tes" text with
  | Ok _, _ -> Ok (List.rev !found)
  | Error ((pos, why) :: _), _ -> Error (Printf.sprintf "%d:%d: %s" pos.line pos.col why)
  | Error [], _ -> Error "refused"
  | exception Syntax.Mistake (pos, why) -> Error (Printf.sprintf "%d:%d: %s" pos.line pos.col why)

exception No_way of string

let word text = Str.regexp ("\\b" ^ Str.quote text ^ "\\b")

(* The last _ of this pattern, and what stands before and behind it. Str takes the first byte of ⟩ for a letter. *)
let around_blank text =
  let is_name i = i >= 0 && i < String.length text && (match text.[i] with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) in
  let rec go i = if i < 0 then raise (No_way ("no _ in " ^ text)) else if text.[i] = '_' && not (is_name (i - 1) || is_name (i + 1)) then i else go (i - 1) in
  let i = go (String.length text - 1) in
  (String.sub text 0 i, Str.string_after text (i + 1))

let fill words text = let before, behind = around_blank text in before ^ words ^ behind

(* A line in two parts, behind the first of these signs. *)
let cut signs line =
  match Str.search_forward (Str.regexp (String.concat "\\|" (List.map Str.quote signs))) line 0 with
  | i -> (String.sub line 0 i, String.sub line i (String.length line - i))
  | exception Not_found -> raise (No_way ("no " ^ String.concat " or " signs ^ " in " ^ line))

(* The text with the line `at` made anew, and with `other` done to the lines of the same function behind it. *)
let change text at line other =
  let rec go i inside = function
    | [] -> []
    | one :: rest when i = at -> line one @ go (i + 1) true rest
    | one :: rest ->
        let inside = inside && String.starts_with ~prefix:" " one in
        (if inside then other i one else one) :: go (i + 1) inside rest
  in
  String.concat "\n" (go 1 false (String.split_on_char '\n' text))

let matched pattern text = if Str.string_match (Str.regexp pattern) text 0 then Some (fun i -> Str.matched_group i text) else None

(* The patterns end here. In `_ ← …` and in `… → …`. *)
let ends = [ " ← "; " → "; " else "; " then "; " ∧ " ]

let named text (hint : Dropped.t) =
  let at = hint.at.line in
  let use fresh line = Str.replace_first (word hint.old) fresh line in
  let behind fresh i line = if i = hint.used.line then use fresh line else line in
  (* Behind the pattern of an arm, the old one can stand in the same line. *)
  let same fresh rest = if hint.used.line = at then use fresh rest else rest in
  let front_and_rest line =
    match Str.search_forward (Str.regexp_string " is ") line 0 with
    | i -> let front, rest = cut ends (Str.string_after line (i + 4)) in (String.sub line 0 (i + 4), front, rest)
    | exception Not_found -> let front, rest = cut ends line in ("", front, rest)
  in
  match matched "write \\(.*\\) in place of \\(_\\|the _ for .*\\), and use \\(.*\\)$" hint.name_it with
  | Some part ->
      let words = part 1 in
      let fresh = part 3 in
      (* In these programs the state is the last one. *)
      let line one =
        let before, front, rest = front_and_rest one in
        [ before ^ fill words front ^ same fresh rest ]
      in
      change text at line (behind fresh)
  | None -> (
      match matched "write \\(.*\\) in place of _, and take the new .* out of it with match$" hint.name_it with
      | Some part ->
          let fresh = part 1 in
          let line one = [ fill fresh one; Printf.sprintf "  taken ← match %s" fresh; "    Ok(one) → one"; Printf.sprintf "    Err(_) → %s" hint.old ] in
          change text at line (behind "taken")
      | None when String.starts_with ~prefix:"give the case with the new" hint.name_it ->
          let line one =
            let front, rest = cut ends one in
            List.map (fun choice -> "  " ^ fill "new" (String.trim choice) ^ same "new" rest) (Str.split (Str.regexp_string " | ") front)
          in
          change text at line (behind "new")
      | None -> raise (No_way hint.name_it))

let meant text (hint : Dropped.t) =
  let at = hint.at.line in
  let places = Str.split (Str.regexp_string " and ") in
  let instead all line =
    List.fold_left
      (fun line one -> match matched "\\(.*\\) in place of \\(.*\\)$" one with Some part -> let way = part 1 in Str.global_replace (word (part 2)) way line | None -> raise (No_way one))
      line all
  in
  match matched "\\(.*\\) ← …, and \\(.*\\)$" hint.mean_it with
  | Some part ->
      let name = part 1 and all = places (part 2) in
      change text at (fun one -> [ "  " ^ name ^ snd (cut [ " ← " ] one) ]) (fun _ line -> instead all line)
  | None -> (
      match matched "\\([^ ]*\\) ← \\((*\\)\\([^(]*\\)(…)\\??\\(.*\\)$" hint.mean_it with
      | Some part ->
          let name = part 1 and opening = part 2 and callee = part 3 and way = part 4 in
          let line one =
            let call = Str.string_after (snd (cut [ " ← " ] one)) (String.length " ← ") in
            if not (String.starts_with ~prefix:(callee ^ "(") call) then raise (No_way (call ^ " is no call of " ^ callee));
            [ Printf.sprintf "  %s ← %s%s%s" name opening call way ]
          in
          change text at line (fun _ line -> line)
      | None -> (
          match matched "\\(Ok\\|Some\\)(\\(.*\\)), and \\(.*\\)$" hint.mean_it with
          | Some part ->
              let head = part 1 and name = part 2 and all = places (part 3) in
              let line one =
                let before, from = cut [ head ^ "(" ] one in
                [ Printf.sprintf "%s%s(%s)%s" before head name (instead all (snd (cut ends from))) ]
              in
              change text at line (fun _ line -> instead all line)
          | None -> raise (No_way hint.mean_it)))

(* The advice, and what is wrong with it. *)
let said text =
  match hints_of text with
  | Error why -> why
  | Ok [ hint ] ->
      let attempt name words change =
        if words = "" then []
        else
          let wrong =
            match change text hint with
            | exception No_way why -> " BUT nobody can do that: " ^ why
            | exception Not_found -> " BUT nobody can do that"
            | changed when changed = text -> " BUT nothing has changed"
            | changed -> ( match hints_of changed with Ok [] -> "" | Ok _ -> " BUT the hint is still there:\n" ^ changed | Error why -> " BUT " ^ why ^ "\n" ^ changed)
          in
          [ name ^ words ^ wrong ]
      in
      String.concat "\n" (attempt "" hint.name_it named @ attempt "old: " hint.mean_it meant)
  | Ok all -> Printf.sprintf "%d hints" (List.length all)
