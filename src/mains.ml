(* What to write for a main that cannot be run. *)

open Types
open Typed

let forms = "a main is one of main(input: String) → String, main() → Unit and main() → Result Unit e"

let is_main text i = i + 4 <= String.length text && String.sub text i 4 = "main" && (i = 0 || not (Spelling.is_name text.[i - 1] || (text.[i - 1] = '.' && not (i > 1 && text.[i - 2] = '.')))) && (i + 4 = String.length text || not (Spelling.is_name text.[i + 4]))

(* The text with another name for main, wherever it stands. *)
let renamed name text =
  let out = Buffer.create (String.length text) in
  let rec go i =
    if i < String.length text then
      if is_main text i then (Buffer.add_string out name; go (i + 4)) else (Buffer.add_char out text.[i]; go (i + 1))
  in
  go 0;
  Buffer.contents out

let has_word word text =
  let size = String.length word in
  let rec from i = i + size <= String.length text && (String.sub text i size = word || from (i + 1)) in
  from 0

(* A main that calls the one that stands there, which is called `name` from then on. *)
let around (f : func) name =
  let is_text ty = look ty = Types.string in
  let shown value ty = if is_text ty then value else Printf.sprintf "f\"{%s}\"" value in
  let uses effects = match List.sort_uniq compare effects with [] -> "" | effects -> "\n  uses " ^ String.concat ", " effects in
  match (List.map snd f.params, look f.result) with
  | [], Con ("Result", [ good; bad ]) ->
      let words = Types.show bad in
      let kinds = match look bad with Con (name, _) when is_kinds name -> String.split_on_char '|' (String.sub words 1 (String.length words - 2)) |> List.map String.trim | _ -> [ words ] in
      let all = match List.filter (( <> ) "IOError") kinds with [] -> "IOError" | others -> "(" ^ String.concat " | " ("IOError" :: others) ^ ")" in
      Printf.sprintf "main() → Result Unit %s%s\n  ← std.io.print(%s)" all (uses ("stdout" :: f.uses)) (shown (name ^ "()?") good)
  | [], result -> Printf.sprintf "main() → Result Unit IOError%s\n  ← std.io.print(%s)" (uses ("stdout" :: f.uses)) (shown (name ^ "()") result)
  | types, result ->
      let read ty = Printf.sprintf "must(%s.fromJson(input))" (match look ty with Con (_, _ :: _) -> "(" ^ Types.show ty ^ ")" | _ -> Types.show ty) in
      let first, given =
        match types with
        | [ one ] -> ("", if is_text one then "input" else read one)
        | _ ->
            let names = String.concat ", " (List.mapi (fun i _ -> Printf.sprintf "input%d" (i + 1)) types) in
            (Printf.sprintf "\n  (%s) ← %s" names (read (Tuple types)), names)
      in
      let call = Printf.sprintf "%s(%s)" name given in
      let call, good = match result with Con ("Result", [ good; _ ]) -> (Printf.sprintf "must(%s)" call, look good) | _ -> (call, result) in
      (* It prints by itself. *)
      let first, value = if good = Types.unit then (Printf.sprintf "%s\n  _ ← %s" first call, "\"\"") else (first, shown call good) in
      Printf.sprintf "main(input: String) → String%s\n  ←%s%s%s" (uses f.uses) first (if first = "" then " " else "\n  ") value

(* Printed, a function would be only the word function, and an Err in there would look like a success. *)
let rec says_little ty =
  match look ty with
  | Fun _ -> true
  | Con (_, parts) | Tuple parts -> List.exists says_little parts
  | Var _ | Unknown _ -> false

let hides_an_error ty = match look ty with Con ("Result", _) -> true | Con ("Option", [ inside ]) -> (match look inside with Con ("Result", _) -> true | _ -> false) | _ -> false

(* `is_good`: is this text a program that runs? Only then it is shown. *)
let advice ~is_good (f : func) text =
  let name = List.find_opt (fun name -> not (has_word name text)) [ "answer"; "result"; "ownMain"; "formerMain" ] in
  let written = Option.map (fun name -> (name, around f name)) name in
  let value = match look f.result with Con ("Result", [ good; _ ]) -> good | _ -> f.result in
  let is_plain = not (says_little value || match look f.result with Con ("Result", _) -> hides_an_error value | _ -> hides_an_error f.result) in
  match written with
  | Some (name, wrapper) when is_plain && is_good (wrapper ^ "\n\n" ^ renamed name text) ->
      let reads = match f.params with [] -> "" | [ (_, ty) ] when look ty = Types.string -> "" | [ _ ] -> ". It reads its input as JSON" | _ -> ". It reads its input as a list in JSON" in
      let stops = match (f.params, look f.result) with _ :: _, Con ("Result", _) -> ". An Err ends the program with the code 101" | _ -> "" in
      Printf.sprintf "%s. Call this one %s, and write in front of it what stands here%s%s:\n\n%s\n" forms name reads stops wrapper
  | _ -> forms ^ "\n"
