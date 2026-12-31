(* tessera check --fix and tessera check --json: the repairs that a message says in full, with nothing to choose.

   A repair is read from the message, so what stands here is never another one than what people read. By itself --fix makes only those that cannot change what somebody
   has decided: the errors behind → Result T _, an effect that is missing in a function that is neither pub nor main and whose callers all have it, the type in front of a
   case that one type alone has, and spelling with one meaning. All of it happens in memory. Each round checks the program once and makes all repairs that its messages say;
   where one brings a new mistake, its whole definition goes back to what it was. Only spelling may bring new ones to light: before it nobody could read the file, so they
   were there already. *)

open Syntax

type edit = { from : int; until : int; put : string } (* bytes of the text *)

type kind = Spelling | Case | Errors | Effects

type repair = { edits : edit list; kind : kind; by_itself : bool; words : string }

(* ---- places in a text ---- *)

let stands text word i = i >= 0 && i + String.length word <= String.length text && String.sub text i (String.length word) = word

(* Where each line begins. *)
let lines_of text =
  let found = ref [ 0 ] in
  String.iteri (fun i c -> if c = '\n' then found := (i + 1) :: !found) text;
  Array.of_list (List.rev !found)

let is_inside_rune c = Char.code c land 0xC0 = 0x80

(* The byte at this place; None if the text has none there. *)
let offset ?lines text (pos : pos) =
  let lines = match lines with Some lines -> lines | None -> lines_of text in
  let n = String.length text in
  let rec column i left =
    if left = 0 then Some i
    else if i >= n || text.[i] = '\n' then None
    else
      let rec next k = if k < n && is_inside_rune text.[k] then next (k + 1) else k in
      column (next (i + 1)) (left - 1)
  in
  if pos.line < 1 || pos.col < 1 || pos.line > Array.length lines then None else column lines.(pos.line - 1) (pos.col - 1)

let place_of file text at =
  let line = ref 1 and start = ref 0 and col = ref 1 in
  for i = 0 to at - 1 do if text.[i] = '\n' then (incr line; start := i + 1) done;
  for i = !start to at - 1 do if not (is_inside_rune text.[i]) then incr col done;
  { file; line = !line; col = !col }

let in_order edits = List.stable_sort (fun a b -> compare (a.from, a.until) (b.from, b.until)) edits

(* None of these overlap. *)
let apply text edits =
  let out = Buffer.create (String.length text + 100) in
  let last = List.fold_left (fun last one -> Buffer.add_substring out text last (one.from - last); Buffer.add_string out one.put; one.until) 0 (in_order edits) in
  Buffer.add_substring out text last (String.length text - last);
  Buffer.contents out

(* Where did this byte of the new text stand in the old one? What an edit has written stands where the edit begins. *)
let before edits at =
  let rec go moved = function
    | one :: rest when at >= one.from + moved ->
        if at < one.from + moved + String.length one.put then `Written one.from else go (moved + String.length one.put - (one.until - one.from)) rest
    | _ -> `Old (at - moved)
  in
  go 0 (in_order edits)

(* ---- what a message says ---- *)

let behind text i = String.sub text i (String.length text - i)

let rec find word text i = if i + String.length word > String.length text then None else if stands text word i then Some i else find word text (i + 1)

let between front last text =
  Option.bind (find front text 0) (fun i ->
      let from = i + String.length front in
      if last = "" then Some (behind text from) else Option.map (fun until -> String.sub text from (until - from)) (find last text from))

let rec split sign text = match find sign text 0 with None -> [ text ] | Some i -> String.sub text 0 i :: split sign (behind text (i + String.length sign))

let is_name word = word <> "" && String.for_all (fun c -> Spelling.is_name c || c = '.') word

let starts prefix text = String.starts_with ~prefix text

let last_part name = List.hd (List.rev (String.split_on_char '.' name))

(* The word that stands here, with dots in it. *)
let word_at text i =
  let rec go k = if k < String.length text && (Spelling.is_name text.[k] || text.[k] = '.') then go (k + 1) else k in
  String.sub text i (go i - i)

let needed message = Option.map (fun some -> List.map String.trim (String.split_on_char ',' some)) (between "its signature needs 'uses " "'" message)

let case text at message =
  match (between "nothing here says the type of this case; write " "" message, between "the type of this value is not known here; write " "" message) with
  | None, None -> None
  | Some full, _ | _, Some full ->
      let full = Option.value (between "" "(" full) ~default:full in
      let old = word_at text at in
      if is_name full && full <> old && last_part full = last_part old then
        Some { edits = [ { from = at; until = at + String.length old; put = full } ]; kind = Case; by_itself = true; words = Printf.sprintf "%s → %s" old full }
      else None

(* (A | B) are two errors. *)
let parts ty =
  let n = String.length ty in
  if n > 1 && ty.[0] = '(' && ty.[n - 1] = ')' && find " | " ty 0 <> None then split " | " (String.sub ty 1 (n - 2)) else [ ty ]

(* What stands in front of these errors, if `ty` ends with them. A message names them in an order of its own. *)
let front_of known ty =
  let n = String.length ty - String.length known in
  let sorted ty = List.sort compare (parts ty) in
  if n >= 0 && (n = 0 || ty.[n - 1] = ' ') && sorted (behind ty n) = sorted known then Some (String.sub ty 0 n) else None

(* The error that a function hands on, although its signature says `known`. It says so in one of three ways. *)
let missing known message =
  match between "? hands on an error of type " ", but this function returns " message with
  | Some ty -> (
      match between ", but this function returns " "" message with
      | Some returns when front_of known (List.hd (split "; write " returns)) <> None -> Some ty
      | _ -> None)
  | None -> (
      match Option.map (split ", got ") (between "expected " "" message) with
      | Some [ wanted; got ] -> (
          let got = List.hd (split "; " got) in
          match front_of known wanted with
          | Some "" -> Some got
          | Some front when (starts "Result " front || starts "Stream " front) && starts front got -> Some (behind got (String.length front))
          | _ -> None)
      | _ -> None)

let written = function [] -> "_" | [ one ] when not (String.contains one ' ') -> one | errors -> "(" ^ String.concat " | " errors ^ ")"

let spelling text at message =
  let made edits words = Some { edits; kind = Spelling; by_itself = true; words } in
  if starts "unexpected &, write ∧" message then if stands text "&&" at && not (stands text "&&&" at) then made [ { from = at; until = at + 2; put = "∧" } ] "&& → ∧" else None
  else if starts "in a pattern a record has no name in front; leave out " message then
    let name = word_at text at in
    let until = at + String.length name in
    if name <> "" && stands text "⟨" until then made [ { from = at; until; put = "" } ] (Printf.sprintf "%s⟨ → ⟨ in a pattern" name) else None
  else if starts "the cases of a result stand on lines of their own below ensures" message then (
    let n = String.length text in
    let start = if at = 0 then 0 else match String.rindex_from_opt text (at - 1) '\n' with Some i -> i + 1 | None -> 0 in
    let blanks from = let rec go i = if i < n && text.[i] = ' ' then go (i + 1) else i in go from - from in
    let rec back i = if i > start && text.[i - 1] = ' ' then back (i - 1) else i in
    let here = blanks start in
    let depth = here + if stands text "ensures" (start + here) then 2 else 4 in
    let ending = if start > 1 && stands text "\r\n" (start - 2) then "\r\n" else "\n" in
    let column = ref 0 in
    for i = start to at - 1 do if not (is_inside_rune text.[i]) then incr column done;
    (* The other cases stand below the first one, and go with it. *)
    let rec below from found =
      match String.index_from_opt text from '\n' with
      | Some i when i + 1 < n && blanks (i + 1) >= !column && not (stands text "\n" (i + 1 + blanks (i + 1))) ->
          below (i + 1) ({ from = i + 1; until = i + 1 + !column; put = String.make depth ' ' } :: found)
      | _ -> found
    in
    made (({ from = back at; until = at; put = ending ^ String.make depth ' ' }) :: below at []) "the cases below ensures on lines of their own")
  else None

(* ---- the definitions of a file ---- *)

type def = {
  starts : int;
  mutable ends : int;
  name : string; (* "" for what is no function *)
  is_ours : bool; (* a function that is neither pub nor main: who calls it stands in this file *)
  uses : (string * int) list;
  arrow : (int * bool * int) option; (* the ← behind the signature, whether it is the first on its line, and its column *)
  slot : int option; (* the _ in → Result T _ *)
  is_open : bool; (* the signature ends with a _, if only for a type that stands twice *)
}

let expand one = if one = "fs" then [ "fs.read"; "fs.write"; "fs.remove" ] else [ one ]

let says def = List.concat_map (fun (one, _) -> expand one) def.uses

(* The edit that brings these effects into a signature. *)
let more_effects text def more =
  let more = List.filter (fun one -> not (List.mem one (says def))) more in
  let rank one = Option.value (List.find_index (( = ) (List.hd (expand one))) Syntax.effects) ~default:0 in
  let sorted = List.sort (fun a b -> compare (rank a) (rank b)) in
  if more = [] then None
  else
    match (def.uses, def.arrow) with
    | (_, from) :: _, _ ->
        let last, at = List.nth def.uses (List.length def.uses - 1) and names = List.map fst def.uses in
        let until = at + String.length last in
        (* In the order that the compiler has for them, if these stand so. *)
        if String.sub text from (until - from) = String.concat ", " names && sorted names = names then Some { from; until; put = String.concat ", " (sorted (names @ more)) }
        else Some { from = until; until; put = String.concat "" (List.map (( ^ ) ", ") more) }
    | [], Some (from, is_first, col) ->
        let words = "uses " ^ String.concat ", " (sorted more) in
        let ending = if from - col > 0 && stands text "\r\n" (from - col - 1) then "\r\n" else "\n" in
        Some { from; until = from; put = (if is_first then words ^ ending ^ String.make (col - 1) ' ' else words ^ " ") }
    | [], None -> None

let definitions file text =
  let lines = lines_of text in
  let at pos = Option.value (offset ~lines text pos) ~default:0 in
  let one = function
    | Function { name; pub; uses; pos; _ } -> Some (pos, Some (name, pub, uses))
    | Constant { pos; _ } | RecordType { pos; _ } | CaseType { pos; _ } | Alias { pos; _ } | RowTest { pos; _ } | BlockTest { pos; _ } | Property { pos; _ } -> Some (pos, None)
    | File _ | Package _ | Type_named _ | Offer _ -> None
  in
  let all = List.sort (fun ((a : pos), _) ((b : pos), _) -> compare (a.line, a.col) (b.line, b.col)) (List.filter_map one (Parser.program file text)) in
  let tokens = Lexer.read file text in
  let next = ref 0 in
  let is_before (one : Lexer.lexeme) (pos : pos) = (one.at.line, one.at.col) < (pos.line, pos.col) in
  let signature (pos : pos) =
    while !next < Array.length tokens && is_before tokens.(!next) pos do incr next done;
    let rec go i depth found =
      if i >= Array.length tokens then None
      else
        let one = tokens.(i) in
        match one.token with
        | SIGN "←" when depth = 0 -> Some (List.rev found, one)
        | SIGN ("(" | "[" | "⟨" | "{") -> go (i + 1) (depth + 1) ((depth, one) :: found)
        | SIGN (")" | "]" | "⟩" | "}") -> go (i + 1) (depth - 1) ((depth - 1, one) :: found)
        | _ -> go (i + 1) depth ((depth, one) :: found)
    in
    go !next 0 []
  in
  (* A _ anywhere else is a type that the caller chooses, and if it stands twice, both are the same. *)
  let slot tokens =
    let rec result = function (0, { Lexer.token = SIGN "→"; _ }) :: rest -> rest | _ :: rest -> result rest | [] -> [] in
    let rec until_clause = function
      | (0, { Lexer.token = LOWER ("where" | "uses" | "requires" | "ensures" | "shrinks"); _ }) :: _ | [] -> []
      | one :: rest -> one :: until_clause rest
    in
    let is_open (_, (one : Lexer.lexeme)) = one.token = LOWER "_" in
    let result = until_clause (result tokens) in
    let ends = match List.rev result with last :: _ -> is_open last | [] -> false in
    ( ends,
    match result with
    | (_, { Lexer.token = UPPER ("Result" | "Stream"); _ }) :: (_ :: _ :: _ as rest) when List.length (List.filter is_open tokens) = 1 -> (
        match List.hd (List.rev rest) with 0, ({ Lexer.token = LOWER "_"; _ } as one) -> Some (at one.at) | _ -> None)
    | _ -> None )
  in
  let one (pos, it) =
    let starts = at pos and ends = String.length text in
    match it with
    | None -> { starts; ends; name = ""; is_ours = false; uses = []; arrow = None; slot = None; is_open = false }
    | Some (name, pub, uses) ->
        let found = signature pos in
        let is_open, slot = match found with Some (tokens, _) -> slot tokens | None -> (false, None) in
        {
          starts; ends; name;
          is_ours = (not pub) && name <> "main";
          uses = List.map (fun (one, pos) -> (one, at pos)) uses;
          arrow = Option.map (fun (_, (arrow : Lexer.lexeme)) -> (at arrow.at, arrow.first, arrow.at.col)) found;
          slot; is_open;
        }
  in
  let defs = Array.of_list (List.map one all) in
  Array.iteri (fun i def -> if i + 1 < Array.length defs then def.ends <- defs.(i + 1).starts) defs;
  defs

(* All words of a definition but those in comments. What stands in a text counts too: rather one too many. *)
let words_of text def =
  let found = Hashtbl.create 32 in
  let rec go i quoted =
    if i < def.ends then
      match text.[i] with
      | '\n' -> go (i + 1) false
      | '"' | '\'' -> go (i + 1) true
      | '#' when not quoted -> go (Option.value (String.index_from_opt text i '\n') ~default:def.ends) false
      | c when Spelling.is_name c ->
          let rec stop k = if k < def.ends && Spelling.is_name text.[k] then stop (k + 1) else k in
          let k = stop i in
          Hashtbl.replace found (String.sub text i (k - i)) ();
          go k quoted
      | _ -> go (i + 1) quoted
  in
  go def.starts false;
  found

(* ---- the program, with what has changed so far only in memory ---- *)

type state = { changed : (string * string) list; texts : (string * string) list; mistakes : (pos * string) list }

(* `run disk`: the program checked with this disk. Each file is read once, so all of it is about the same texts. *)
let checker run (disk : Build.disk) =
  let known = Hashtbl.create 64 in
  let read path =
    match Hashtbl.find_opt known path with
    | Some found -> found
    | None -> let found = disk.read path in Hashtbl.replace known path found; found
  in
  let check changed =
    let read path = match List.assoc_opt path changed with Some text -> Ok text | None -> read path in
    let mistakes, texts = run { disk with read } in
    { changed; texts; mistakes }
  in
  (check, fun path -> match Hashtbl.find_opt known path with Some (Ok text) -> Some text | _ -> None)

let text_of state file = match List.assoc_opt file state.changed with Some text -> Some text | None -> List.assoc_opt file state.texts

(* Of the own package alone, whose files all lie in one folder. A link leads to a file that is not ours, or to one that is there already; only the one that was asked for may be a link. *)
let is_own ~path file =
  file = path
  || Filename.dirname file = Filename.dirname path
     && match (Build.real file, Build.real (Filename.dirname file)) with Some real, Some folder -> real = Filename.concat folder (Filename.basename file) | _ -> true

(* Nothing is said that was not said before, and something no longer. Lines can have moved, so the places do not count. *)
let is_better before after =
  let words state = List.sort compare (List.map (fun ((pos : pos), why) -> (pos.file, why)) state.mistakes) in
  let rec within a b = match (a, b) with [], _ -> true | _, [] -> false | x :: a', y :: b' -> if x = y then within a' b' else compare x y > 0 && within a b' in
  List.compare_lengths after.mistakes before.mistakes < 0 && within (words after) (words before)

(* `span`: the definition around it, for the errors behind a _: many messages can lead there. *)
type made = { at : pos; what : string; kind : kind; edits : edit list; span : int * int }

(* ---- --fix: spelling ---- *)

(* No checker is needed: the lexer or behind it the parser has to get further than before, and the next mistake may be another one. *)
let spelled ~path state =
  let mistake file text =
    match Lexer.read file text with
    | exception Mistake (pos, why) -> Some (0, pos, why)
    | _ -> ( match Parser.program file text with _ -> None | exception Mistake (pos, why) -> Some (1, pos, why))
  in
  (* All && below this one that stand in no text and in no comment for sure, so that a file with thousands is not read thousands of times. *)
  let others text at =
    let n = String.length text in
    let rec go i is_sure found =
      if i >= n then found
      else
        match text.[i] with
        | '\n' -> go (i + 1) true found
        | '"' | '\'' | '#' -> go (i + 1) false found
        | '&' ->
            let rec stop k = if k < n && text.[k] = '&' then stop (k + 1) else k in
            let k = stop i in
            go k is_sure (if is_sure && k = i + 2 then { from = i; until = k; put = "∧" } :: found else found)
        | _ -> go (i + 1) is_sure found
    in
    match String.index_from_opt text at '\n' with Some i -> List.rev (go i true []) | None -> []
  in
  let one (changed, made) (file, text) =
    let rec go text now made =
      match now with
      | None -> (text, made)
      | Some (stage, (pos : pos), why) -> (
          match Option.bind (offset text pos) (fun at -> Option.map (fun found -> (at, found)) (spelling text at why)) with
          | None -> (text, made)
          | Some (at, found) -> (
              let more = if stage = 0 then others text at else [] in
              let changed = apply text (found.edits @ more) in
              match mistake file changed with
              | Some (next, (then_ : pos), _) when (next, then_.line, then_.col) <= (stage, pos.line, pos.col) -> (text, made)
              | next ->
                  let note edits at = { at; what = found.words; kind = Spelling; edits; span = (0, 0) } in
                  go changed next (List.rev_append (List.map (fun one -> note [ one ] (place_of file text one.from)) more) (note found.edits pos :: made))))
    in
    if not (is_own ~path file) then (changed, made)
    else
      let now, made = go text (mistake file text) made in
      ((if now = text then changed else (file, now) :: List.remove_assoc file changed), made)
  in
  let all = List.map (fun (file, text) -> (file, Option.value (text_of state file) ~default:text)) state.texts in
  List.fold_left one (state.changed, []) all

(* ---- --fix: all else, round by round ---- *)

type file = { text : string; defs : def array; words : (string, unit) Hashtbl.t Lazy.t array }

(* What a definition gets. All edits are about the text at the beginning. *)
type work = { file : string; def : def; mutable errors : string list; mutable effects : string list; mutable cases : (edit * string) list; mutable is_given_up : bool; mutable turn : int }

let most_rounds = 100

let improved ~path check state =
  let files = Hashtbl.create 16 and works = Hashtbl.create 64 and turn = ref 0 in
  let file name =
    match Hashtbl.find_opt files name with
    | Some found -> found
    | None ->
        let found =
          match text_of state name with
          | Some text when is_own ~path name -> (
              match definitions name text with
              | defs -> Some { text; defs; words = Array.map (fun def -> lazy (words_of text def)) defs }
              | exception Mistake _ -> None)
          | _ -> None
        in
        Hashtbl.replace files name found;
        found
  in
  let work_of name i def =
    match Hashtbl.find_opt works (name, i) with
    | Some work -> work
    | None -> let work = { file = name; def; errors = []; effects = []; cases = []; is_given_up = false; turn = 0 } in Hashtbl.replace works (name, i) work; work
  in
  let text_at name = (Option.get (file name)).text in
  let edits_of work =
    List.concat
      [
        (match work.def.slot with Some from when work.errors <> [] -> [ { from; until = from + 1; put = written work.errors } ] | _ -> []);
        Option.to_list (more_effects (text_at work.file) work.def work.effects);
        List.map fst work.cases;
      ]
  in
  let is_edited work = work.errors <> [] || work.effects <> [] || work.cases <> [] in
  let all_works () = Hashtbl.fold (fun _ work found -> work :: found) works [] in
  let edited () = List.filter is_edited (all_works ()) in
  let edits_in name = List.concat_map (fun work -> if work.file = name then edits_of work else []) (edited ()) in
  let index defs at =
    let rec go i = if i < 0 then None else if defs.(i).starts <= at then Some i else go (i - 1) in
    go (Array.length defs - 1)
  in
  (* Of each message: its definition, its byte in the text of now, and where that stood. *)
  let placed now =
    let seen = Hashtbl.create 8 in
    let in_file name =
      match Hashtbl.find_opt seen name with
      | Some found -> found
      | None ->
          let found = Option.map (fun one -> let text = Option.value (text_of now name) ~default:one.text in (one, text, lines_of text, edits_in name)) (file name) in
          Hashtbl.replace seen name found;
          found
    in
    List.map
      (fun (((pos : pos), why) as message) ->
        match in_file pos.file with
        | None -> (message, None)
        | Some (one, text, lines, edits) -> (
            match offset ~lines text pos with
            | None -> (message, None)
            | Some at ->
                let old, is_written = match before edits at with `Old old -> (old, false) | `Written from -> (from, true) in
                (message, Option.map (fun i -> (work_of pos.file i one.defs.(i), one.words.(i), text, at, old, is_written, why)) (index one.defs old))))
      now.mistakes
  in
  let first = Hashtbl.create 64 in
  List.iter (fun (((pos : pos), why), place) -> match place with Some (_, _, _, _, old, _, _) -> Hashtbl.replace first (pos.file, why, old) () | None -> Hashtbl.replace first (pos.file, why, -1) ()) (placed state);
  let begin_ work = incr turn; work.turn <- !turn in
  (* What this message lets us do, if anything. *)
  let action (work, _, text, at, old, is_written, why) =
    if work.is_given_up then None
    else
      let known = written work.errors in
      match if work.def.slot = None then None else missing known why with
      | Some ty ->
          let more = List.filter (fun one -> not (List.mem one work.errors)) (parts ty) in
          if more = [] then None else Some (`Errors, fun () -> begin_ work; work.errors <- work.errors @ List.filter (fun one -> not (List.mem one work.errors)) more)
      | None -> (
          match needed why with
          | Some some ->
              let more = List.filter (fun one -> not (List.mem one (says work.def) || List.mem one work.effects)) some in
              if work.def.is_ours && more <> [] && more_effects (text_at work.file) work.def more <> None then
                Some (`Effects, fun () -> begin_ work; work.effects <- work.effects @ List.filter (fun one -> not (List.mem one work.effects)) more)
              else None
          | None -> (
              match case text at why with
              | Some { edits = [ one ]; words; _ } when not is_written && not (List.exists (fun (other, _) -> other.from = old) work.cases) ->
                  let edit = { one with from = old; until = old + (one.until - one.from) } in
                  Some (`Case, fun () -> begin_ work; if not (List.exists (fun (other, _) -> other.from = old) work.cases) then work.cases <- (edit, words) :: work.cases)
              | _ -> None))
  in
  let give_up work = work.errors <- []; work.effects <- []; work.cases <- []; work.is_given_up <- true in
  let names_it words work = work.def.name <> "" && Hashtbl.mem words (last_part work.def.name) in
  (* The functions with a _ at the end of their signature, by the words in them. *)
  let open_ones =
    lazy
      (let known = Hashtbl.create 256 in
       List.iter
         (fun (name, _) ->
           Option.iter (fun one -> Array.iteri (fun i def -> if def.is_open then let work = work_of name i def in Hashtbl.iter (fun word () -> Hashtbl.add known word work) (Lazy.force one.words.(i))) one.defs) (file name))
         state.texts;
       known)
  in
  (* While nobody knows the errors of one of them, nobody knows those of who calls it, also through others: a list would be too short. *)
  let hang_on stuck =
    let reached = Hashtbl.create 64 in
    let rec go = function
      | [] -> []
      | work :: rest when Hashtbl.mem reached (work.file, work.def.starts) -> go rest
      | work :: rest -> Hashtbl.replace reached (work.file, work.def.starts) (); work :: go (Hashtbl.find_all (Lazy.force open_ones) (last_part work.def.name) @ rest)
    in
    go stuck
  in
  (* The functions of the file that name it and do not say all that it says now. *)
  let lacks_a_caller work =
    work.effects <> []
    &&
    let one = Option.get (file work.file) in
    let found = ref false in
    Array.iteri
      (fun i def ->
        if def.name <> "" && def != work.def && names_it (Lazy.force one.words.(i)) work then
          let has = says def @ (work_of work.file i def).effects in
          if not (List.for_all (fun one -> List.mem one has) work.effects) then found := true)
      one.defs;
    !found
  in
  let guesses = ref 0 in
  let rec round n =
    let works = edited () in
    let names = List.sort_uniq compare (List.map (fun work -> work.file) works) in
    let changed = List.fold_left (fun changed name -> (name, apply (text_at name) (edits_in name)) :: List.remove_assoc name changed) state.changed names in
    let now = if works = [] then state else check changed in
    let all = placed now in
    let actions = if n >= most_rounds then [] else List.filter_map (fun (_, place) -> Option.bind place action) all in
    (* The errors first: with them, many a case needs no type in front of it. *)
    let chosen = match List.filter (fun (kind, _) -> kind = `Errors) actions with [] -> actions | errors -> errors in
    if chosen <> [] then (List.iter (fun (_, act) -> act ()) chosen; round (n + 1))
    else
      let is_new (((pos : pos), why), place) =
        match place with
        | None -> not (Hashtbl.mem first (pos.file, why, -1))
        | Some (work, _, _, _, old, is_written, _) -> is_written || (not (Hashtbl.mem first (pos.file, why, old))) || List.exists (fun (one, _) -> one.from = old) work.cases
      in
      let news = List.filter is_new all in
      let own = List.filter_map (fun (_, place) -> match place with Some (work, _, _, _, _, _, _) when is_edited work -> Some work | _ -> None) news in
      (* A new one elsewhere comes from a definition that is named there. *)
      let named =
        List.concat_map (fun (_, place) -> match place with Some (work, words, _, _, _, _, _) when not (is_edited work) -> List.filter (names_it (Lazy.force words)) works | _ -> []) news
      in
      let stuck =
        if List.for_all (fun work -> work.errors = []) works then []
        else
          (* Any mistake that is left in one can hide errors behind it. *)
          List.filter (fun work -> work.errors <> []) (hang_on (List.filter_map (fun (_, place) -> match place with Some (work, _, _, _, _, _, _) when work.def.is_open -> Some work | _ -> None) all))
      in
      let lacking = List.filter lacks_a_caller works in
      let bad = own @ named @ stuck @ lacking in
      if bad <> [] then (List.iter give_up bad; round n)
      else if news <> [] && works <> [] then (
        (* It was hidden by the mistakes that are gone. With the last of them it is hidden again. *)
        incr guesses;
        List.iter give_up (if !guesses > 5 then works else [ List.hd (List.sort (fun a b -> compare b.turn a.turn) works) ]);
        round n)
      else now
  in
  let last = round 0 in
  if last == state || not (is_better state last) then (state, [])
  else
    let made work =
      let text = text_at work.file in
      let one kind what (edit : edit) = { at = place_of work.file text edit.from; what; kind; edits = [ edit ]; span = (work.def.starts, work.def.ends) } in
      List.concat
        [
          (match work.def.slot with Some from when work.errors <> [] -> [ one Errors ("_ → " ^ written work.errors) { from; until = from + 1; put = written work.errors } ] | _ -> []);
          (match more_effects text work.def work.effects with Some edit -> [ one Effects (Printf.sprintf "%s uses %s" work.def.name (String.concat ", " work.effects)) edit ] | None -> []);
          List.map (fun (edit, words) -> one Case words edit) work.cases;
        ]
    in
    (last, List.concat_map made (edited ()))

let fixed ~path ~read check =
  let first = check [] in
  (* A file is known only when those that name it can be read. *)
  let rec readable state made =
    let changed, more = spelled ~path state in
    if more = [] then (state, made) else readable (check changed) (more @ made)
  in
  let state, spelled = readable first [] in
  let last, others = improved ~path check state in
  let all = List.stable_sort (fun a b -> compare (a.at.file, a.at.line, a.at.col) (b.at.file, b.at.line, b.at.col)) (List.rev spelled @ others) in
  (* In the one look, if the file had it before. What cannot be read has none. *)
  let laid_out file text =
    let formatted text = try Some (Fmt.text file text) with Mistake _ | Fmt.Cannot _ -> None in
    match read file with
    | Some before when formatted before = Some before -> Option.value (formatted text) ~default:text
    | _ -> text
  in
  let changed = List.filter (fun (file, text) -> read file <> Some text) last.changed in
  let nice = List.map (fun (file, text) -> (file, laid_out file text)) changed in
  let last =
    if nice = changed then { last with changed }
    else
      let after = check nice in
      let words state = List.sort compare (List.map snd state.mistakes) in
      if words after = words last then after else { last with changed }
  in
  let before = List.map (fun ((pos : pos), why) -> (pos.file, why)) first.mistakes in
  let news = if spelled = [] then [] else List.filter (fun ((pos : pos), why) -> not (List.mem (pos.file, why) before)) last.mistakes in
  (last, all, news)

(* Writes all files, or none if one of them is no longer as it was read. Says each as soon as it stands there. *)
let write ~read ~(disk : Build.disk) ~say state =
  let is_same (file, _) = match read file with Some text -> disk.read file = Ok text | None -> true in
  match List.find_opt (fun one -> not (is_same one)) (state.changed @ state.texts) with
  | Some (file, _) -> Error (file ^ " has changed meanwhile, so nothing is written")
  | None ->
      let rec go = function
        | [] -> Ok ()
        | (file, text) :: rest -> (
            match Fmt.write file ~before:(Option.get (read file)) text with
            | () -> say (file ^ ": written\n"); go rest
            | exception Unix.Unix_error (why, _, _) -> Error (Printf.sprintf "%s: %s, so it stays as it was" file (Unix.error_message why))
            | exception (Sys_error why | Failure why) -> Error (Printf.sprintf "%s: %s, so it stays as it was" file why))
      in
      go (List.sort compare state.changed)

(* ---- --json ---- *)

let most_messages = 50
let most_places = 20

(* One message for all places where it is the same: a name that is missing in 30 of them is one mistake. *)
let grouped all =
  let known = Hashtbl.create 64 and order = ref [] in
  List.iter
    (fun ((_, why) as one) ->
      match Hashtbl.find_opt known why with
      | Some places -> places := one :: !places
      | None -> Hashtbl.replace known why (ref [ one ]); order := why :: !order)
    all;
  List.rev_map (fun why -> (why, List.rev !(Hashtbl.find known why))) !order

(* Names of files can have any bytes, and a message can name any character of a program. *)
let json_text text =
  let out = Buffer.create (String.length text + 2) in
  let rec go i =
    if i < String.length text then (
      let found = String.get_utf_8_uchar text i in
      (match Uchar.to_int (Uchar.utf_decode_uchar found) with
      | 0x22 -> Buffer.add_string out "\\\""
      | 0x5C -> Buffer.add_string out "\\\\"
      | 0x0A -> Buffer.add_string out "\\n"
      | c when c < 0x20 || c = 0x7F -> Printf.bprintf out "\\u%04x" c
      | _ -> Buffer.add_utf_8_uchar out (Uchar.utf_decode_uchar found));
      go (i + Uchar.utf_decode_length found))
  in
  go 0;
  "\"" ^ Buffer.contents out ^ "\""

let json ~all ~path ~read check state ~hints ~older =
  let cut most list = if all then (list, 0) else (List.take most list, max 0 (List.length list - most)) in
  let place (pos : pos) = Printf.sprintf "\"file\": %s, \"line\": %d, \"col\": %d" (json_text pos.file) pos.line pos.col in
  let edit file text one =
    let from = place_of file text one.from and until = place_of file text one.until in
    Printf.sprintf "{\"line\": %d, \"col\": %d, \"endLine\": %d, \"endCol\": %d, \"text\": %s}" from.line from.col until.line until.col (json_text one.put)
  in
  (* What --fix would do: it is done in memory. *)
  let made = if state.mistakes = [] then [] else let _, made, _ = fixed ~path ~read check in made in
  let defs = Hashtbl.create 8 in
  let definitions file text =
    match Hashtbl.find_opt defs file with Some found -> found | None -> let found = try definitions file text with Mistake _ -> [||] in Hashtbl.replace defs file found; found
  in
  let repair text ((pos : pos), why) =
    Option.bind (offset text pos) (fun at ->
        let here (one : made) = one.at.file = pos.file in
        match spelling text at why with
        | Some found -> Some (List.exists (fun one -> here one && one.kind = Spelling && one.at = pos) made, found.edits)
        | None -> (
            match case text at why with
            | Some found -> Some (List.exists (fun one -> here one && one.edits = found.edits) made, found.edits)
            | None ->
                let within one = fst one.span <= at && at < snd one.span in
                if needed why = None then Option.map (fun one -> (true, one.edits)) (List.find_opt (fun one -> here one && one.kind = Errors && within one && missing "_" why <> None) made)
                else
                  let around = Array.fold_left (fun found def -> if def.starts <= at then Some def else found) None (definitions pos.file text) in
                  (* All that --fix gives it, if it does: that can be more than this message says. *)
                  match List.find_opt (fun one -> here one && one.kind = Effects && within one) made with
                  | Some one -> Some (true, one.edits)
                  | None -> Option.bind around (fun def -> if def.name = "" then None else Option.map (fun one -> (false, [ one ])) (more_effects text def (Option.get (needed why))))))
  in
  let at ((pos : pos), why) =
    let said =
      match if is_own ~path pos.file then Option.bind (text_of state pos.file) (fun text -> Option.map (fun found -> (text, found)) (repair text (pos, why))) else None with
      | None -> ""
      | Some (text, (by_fix, edits)) -> Printf.sprintf ", \"repair\": {\"fix\": %b, \"edits\": [%s]}" by_fix (String.concat ", " (List.map (edit pos.file text) (in_order edits)))
    in
    Printf.sprintf "{%s%s}" (place pos) said
  in
  let list found =
    let shown, left = cut most_messages (grouped found) in
    let one (why, places) =
      let shown, left = cut most_places places in
      Printf.sprintf "\n  {\"message\": %s, \"places\": [%s], \"morePlaces\": %d}" (json_text why) (String.concat ", " (List.map at shown)) left
    in
    (String.concat "," (List.map one shown), left)
  in
  let mistakes, more = list state.mistakes and hints, more_hints = list hints in
  Printf.sprintf "{\"good\": %b,\n \"mistakes\": [%s], \"moreMistakes\": %d,\n \"hints\": [%s], \"moreHints\": %d, \"olderHints\": %d}\n" (state.mistakes = []) mistakes more hints more_hints older
