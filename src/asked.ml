(* What does the check of one file ask of the others? Then it has to be checked anew only if one of these answers is another one: notes/kept-by-name.md, piece 2.

   All that a file sees of others stands in tables, and the tables say here what they are asked for (`watch`), also if it is only how many items they have. So whoever writes a new question
   somewhere in the checker has nothing to do for it, unless he asks what no table of these holds, or takes `length_unheard`. What is asked is a file, for any name in it, also one that is not there. Only one question goes to all files at once: does some type have a function of this name? There
   the asker says what he wants to know (`owner`, `first`). *)

type set = {
  files : (string, unit) Hashtbl.t;
  owners : (string, unit) Hashtbl.t; (* is there a type of another file with a function of this name that this file may call? *)
  firsts : (string, unit) Hashtbl.t; (* and one that takes the type first? *)
  mutable whole : bool; (* it went through a whole table *)
}

(* `signature`: what its names and constants hang on, so that whoever asks for these hangs on it too. `body`: all of it. *)
type t = {
  own : string;
  signature : set;
  body : set;
  mutable is_signature : bool;
  mutable heard : string array; (* most questions come again soon: names that were heard, at the place that their hash says *)
}

let set () = { files = Hashtbl.create 16; owners = Hashtbl.create 16; firsts = Hashtbl.create 16; whole = false }
let places = 256
let start own = { own; signature = set (); body = set (); is_signature = false; heard = Array.make places "" }

(* What was heard for a body only counts no more. It is a safeguard: whatever a constant sees of a file comes to it through one that it asks by name, and that one hangs on it. *)
let turn t for_signature =
  if for_signature && not t.is_signature then t.heard <- Array.make places "";
  t.is_signature <- for_signature

(* Of the file that is looked at now. *)
let now : t option ref = ref None

let within asked work =
  let before = !now in
  now := asked;
  Fun.protect work ~finally:(fun () -> now := before)

(* The names of the file itself, or the value of a constant. *)
let for_signature work =
  match !now with
  | None -> work ()
  | Some t ->
      let before = t.is_signature in
      turn t true;
      Fun.protect work ~finally:(fun () -> turn t before)

(* A function that no other file sees. *)
let for_body work =
  match !now with
  | Some t when t.is_signature ->
      turn t false;
      Fun.protect work ~finally:(fun () -> turn t true)
  | _ -> work ()

let is_for_signature () = match !now with Some t -> t.is_signature | None -> true

(* What a file has found out once, it does not ask again. But what was found out for a body only has to be asked anew for the value of a constant: others hang on that. *)
let once table key work =
  let for_signature = is_for_signature () in
  match Hashtbl.find_opt table key with
  | Some (found, heard) when heard || not for_signature -> found
  | _ ->
      let found = work () in
      Hashtbl.replace table key (found, for_signature);
      found

let[@inline] note what =
  match !now with
  | None -> ()
  | Some t ->
      what t.body;
      if t.is_signature then what t.signature

let file name =
  match !now with
  | Some t when name <> "" && name <> t.own ->
      let add set = if not (Hashtbl.mem set.files name) then Hashtbl.replace set.files name () in
      add t.body;
      if t.is_signature then add t.signature
  | _ -> ()

let owner name = note (fun set -> Hashtbl.replace set.owners name ())
let first name = note (fun set -> Hashtbl.replace set.firsts name ())
let whole () = note (fun set -> set.whole <- true)

(* A name of the file itself, or of the library: most are one of these. *)
let is_near own id =
  let n = String.length own and size = String.length id in
  let rec is_own i = i = n || (String.unsafe_get id i = String.unsafe_get own i && is_own (i + 1)) in
  let rec has_file i = i < size && (String.unsafe_get id i = '/' || has_file (i + 1)) in
  (n > 0 && size > n && String.unsafe_get id n = '/' && is_own 0) || not (has_file 0)

(* report/Row, and all files in (moves/Problem | markdown@inline/Lost). *)
let rec files_of id =
  if Types.is_kinds id then
    List.iter (fun word -> let word = String.concat "" (String.split_on_char '(' word) in if String.contains word '/' then files_of word) (String.split_on_char ' ' id)
  else match String.index_opt id '/' with Some i -> file (String.sub id 0 i) | None -> ()

let id one hash =
  match !now with
  | None -> ()
  | Some t ->
      let place = hash land (places - 1) in
      if Array.unsafe_get t.heard place != one then (
        Array.unsafe_set t.heard place one;
        if not (is_near t.own one) then files_of one)

(* Everything is there also without a file in front: the names of the library, and of the file that the compiler was given, which nobody else uses. *)
let watch_ids table = Hashtbl.hear table ~one:id ~all:whole
let watch_file table one = Hashtbl.hear table ~one:(fun _ _ -> file one) ~all:(fun () -> file one)

(* What is kept of it, under the digest of the text of the file alone. *)
type kept = { files : string list; owners : string list; firsts : string list; whole : bool }
type questions = { signature : kept; body : kept }

(* In an order that does not depend on tables. *)
let questions (t : t) =
  let sorted table = List.sort compare (List.of_seq (Hashtbl.to_seq_keys table)) in
  let one (set : set) = { files = sorted set.files; owners = sorted set.owners; firsts = sorted set.firsts; whole = set.whole } in
  { signature = one t.signature; body = one t.body }

(* As one text: Marshal gives each short text a place of its own in the shared heap, which costs more than all the rest. *)
let to_text (t : t) =
  let { signature; body } = questions t in
  let one kept = [ String.concat "\n" kept.files; String.concat "\n" kept.owners; String.concat "\n" kept.firsts; (if kept.whole then "all" else "") ] in
  String.concat "\000" (one signature @ one body)

let of_text text =
  let words = function "" -> [] | part -> String.split_on_char '\n' part in
  match List.map words (String.split_on_char '\000' text) with
  | [ files; owners; firsts; all; files'; owners'; firsts'; all' ] ->
      { signature = { files; owners; firsts; whole = all <> [] }; body = { files = files'; owners = owners'; firsts = firsts'; whole = all' <> [] } }
  | _ -> invalid_arg "Asked.of_text"
