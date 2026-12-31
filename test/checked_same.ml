(* What the checker in Tessera says to a program, against the one in OCaml (checked.ml): file by file, definition by definition. What is not built there yet is counted, and is no
   difference; nor is a difference where OCaml has met a form that is new (src/not_in_tessera.ml), unless Tessera refuses
   there what is right: it has to say that it does not know the form. For compare_checked.ml and the suite. *)

open Tessera

let rec split_blocks header = function
  | [] -> (List.rev header, [])
  | line :: _ as lines when String.starts_with ~prefix:"== " line -> (List.rev header, blocks lines)
  | line :: rest -> split_blocks (line :: header) rest

and blocks = function
  | [] -> []
  | title :: rest ->
      let rec go body = function line :: _ as lines when String.starts_with ~prefix:"== " line -> (List.rev body, lines) | line :: rest -> go (line :: body) rest | [] -> (List.rev body, []) in
      let body, rest = go [] rest in
      (title, body) :: blocks rest

let marker = Str.regexp "^ *\\([^ :]+:\\)?[0-9]+:[0-9]+: not built here yet: \\(.*\\)$"
let not_built = function [ line ] when Str.string_match marker line 0 -> Some (Str.matched_group 2 line) | _ -> None

(* A message without its place: alone, or in front of what was found. *)
let message = function line :: _ when Str.string_match (Str.regexp "^ *\\([^ :]+:\\)?[0-9]+:[0-9]+: \\(.*\\)$") line 0 -> Some (Str.matched_group 2 line) | _ -> None

type found = {
  mutable same : int; (* definitions *)
  mutable missing : int;
  mutable refused : int; (* of the same ones: a message *)
  mutable whole : int; (* files of which nothing is missing *)
  mutable differ : int;
  why : (string, int) Hashtbl.t; (* what is not built, and how often *)
  lacking : (string, int) Hashtbl.t; (* what Tessera would need of the library, for a call *)
  said : (string, int) Hashtbl.t;
  marked : (string, int) Hashtbl.t; (* forms that are new in OCaml: definitions with one, and how many of them differ *)
  differing : (string, int) Hashtbl.t;
}

let nothing () = { same = 0; missing = 0; refused = 0; whole = 0; differ = 0; why = Hashtbl.create 16; lacking = Hashtbl.create 16; said = Hashtbl.create 64; marked = Hashtbl.create 4; differing = Hashtbl.create 4 }
let count table key n = Hashtbl.replace table key (n + Option.value ~default:0 (Hashtbl.find_opt table key))

let lines text = List.filter (( <> ) "") (String.split_on_char '\n' text)

(* What Tessera says of all files together: whether it was not asked at all; and both without the places where a call needs a function of
   the library with a form that is not built there yet, which Tessera says there. *)
let together wanted got =
  let lacking line = Option.is_some (not_built [ line ]) in
  let place line = Str.global_replace (Str.regexp "^ *\\([0-9]+:[0-9]+\\):.*$") "\\1" line in
  let missing = List.map place (List.filter lacking got) in
  let rest = List.filter (fun line -> not (List.mem (place line) missing)) in
  (got = [ "  not asked, since a form in this program is not built here yet" ], List.filter_map (fun line -> not_built [ line ]) got, rest wanted, rest got)

(* One file. `kept`: writes the program down for whoever wants to look at a difference, and says where. *)
let compare_one ?(quiet = false) found name ~kept { Checked.file; text = wanted; whole; each } got =
  let differs title a b =
    found.differ <- found.differ + 1;
    if found.differ <= 4 && not quiet then (
      let rec first = function x :: a, y :: b -> if x = y then first (a, b) else (x, y) | x :: _, [] -> (x, "nothing") | [], y :: _ -> ("nothing", y) | [], [] -> ("", "") in
      let x, y = first (a, b) in
      Printf.printf "%s, %s, %s\n  in %s\n  OCaml   %s\n  Tessera %s\n%!" name file title (kept found.differ) x y)
  in
  let before = found.differ and missing = found.missing and not_asked = ref false in
  let same body =
    found.same <- found.same + 1;
    Option.iter (fun text -> found.refused <- found.refused + 1; count found.said text 1) (message body)
  in
  let not_yet why = found.missing <- found.missing + 1; count found.why why 1 in
  (* The two are not the same. *)
  let differs form title a b =
    match form with
    | Some form -> count found.differing form 1; not_yet (form ^ " (new in OCaml)")
    | None -> differs title a b
  in
  Option.iter (fun form -> count found.marked form 1) whole;
  let header, all = split_blocks [] (lines wanted) and header', all' = split_blocks [] (lines got) in
  (match not_built header' with
  | Some why -> not_yet why
  (* As below: a mistake in Tessera's words, where OCaml finds none. *)
  | None when header <> header' -> differs (if message header = None && message header' <> None then None else whole) "names and types" header header'
  | None when List.length all <> List.length all' -> differs whole "how many definitions" [ string_of_int (List.length all) ] [ string_of_int (List.length all') ]
  | None ->
      if all = [] && header <> [] then same header;
      let forms = if List.length each = List.length all then each else List.map (fun _ -> None) all in
      List.iter2
        (fun ((title, body), form) (title', body') ->
          if whole = None then Option.iter (fun form -> count found.marked form 1) form;
          (* It is no definition, and is counted only if it says something. *)
          let is_together = title = "== together" in
          let unknown, lacking, body, body' = if is_together then together body body' else (false, [], body, body') in
          if unknown || lacking <> [] then not_asked := true;
          List.iter (fun why -> count found.lacking why 1) lacking;
          let form = if form = None then whole else form in
          (* A mistake in Tessera's words, where OCaml finds none. *)
          let form = if message body = None && message body' <> None then None else form in
          if title <> title' then differs form title [ title ] [ title' ]
          else if unknown then ()
          else match not_built body' with
            | Some why -> not_yet why
            | None -> if body = body' then (if not is_together || message body <> None then same body) else differs form title body body')
        (List.combine all forms) all');
  if found.differ = before && found.missing = missing && not !not_asked then found.whole <- found.whole + 1

(* The library as a file, from `checker LIBRARY`. *)
let compare_library ?(whole = None) ~kept got =
  let found = nothing () in
  compare_one found "the library" ~kept { Checked.file = "prelude.tes"; text = Checked.library_text (); whole; each = [] } got;
  found

(* What Tessera does not know yet, by name: a definition that it says this of is not compared, so a new one must not go by unseen. Take out what is built. *)
let waiting_in_library : string list = []

let waiting_forms = [ "lengths and limits in types"; "±"; "requires below a type"; "shrinks" ]

let missing_in library =
  let last title = List.hd (List.rev (String.split_on_char ' ' title)) in
  List.filter_map (fun (title, body) -> Option.map (fun _ -> last title) (not_built body)) (snd (split_blocks [] (lines library)))

(* Names that wait without standing in the list, and those that stand there although nothing is missing. *)
let not_listed library =
  let missing = missing_in library in
  (List.filter (fun name -> not (List.mem name waiting_in_library)) missing, List.filter (fun name -> not (List.mem name missing)) waiting_in_library)

let new_forms found =
  let is_known why = List.mem why waiting_forms || String.ends_with ~suffix:" (new in OCaml)" why in
  List.filter (fun why -> not (is_known why)) (List.of_seq (Hashtbl.to_seq_keys found.why))

(* Functions of the library that a call needs, and that Tessera calls not built, although it knows all forms in them. `library`: what `checker LIBRARY` said. *)
let wrongly_lacking library found =
  let missing = missing_in library in
  let name why = Str.global_replace (Str.regexp "^what \\.?\\| does$") "" why in
  List.filter (fun name -> not (List.mem name missing)) (List.map name (List.of_seq (Hashtbl.to_seq_keys found.lacking)))

(* What `tessera check` and `checker check` print of the mistakes in this program, and their exit codes. `compiler`: the first command. *)
type outside = Same | Not_built | Different of string

let from_outside ~compiler ~command ~library path =
  let wanted = Build.execute compiler [ "check"; path ] and got = Build.execute command [ "check"; library; path ] in
  if got.code = 3 then Not_built
  else if (wanted.err, wanted.code) = (got.err, got.code) then Same
  else
    let show (o : Eval.outcome) = Printf.sprintf "%s(code %d)" o.err o.code in
    Different (Printf.sprintf "%s\n--- OCaml\n%s\n--- Tessera\n%s" path (show wanted) (show got))

(* The answers of `checker LIBRARY FILE ...`, one for each program, and of that one for each of its files: its name and what is said. *)
let answers out =
  let start = Str.regexp "^---- .*\n" in
  List.filter_map (function Str.Text text -> Some text | Str.Delim _ -> None) (Str.full_split start out)

let files_of answer =
  let name title = String.trim (String.sub title 3 (String.length title - 3)) in
  let rec go = function
    | Str.Delim title :: Str.Text text :: rest -> (name title, text) :: go rest
    | Str.Delim title :: rest -> (name title, "") :: go rest
    | Str.Text text :: rest -> ("in front of the first file", text) :: go rest
    | [] -> []
  in
  go (Str.full_split (Str.regexp "^-- .*\n") answer)

(* `last_only`: its other files are programs of their own, so they only have to be the same, and do not count again. *)
let compare_program ?(last_only = false) found (program : Pieces.program) answer =
  let read path = Option.to_result ~none:(Checked.no_such_file path) (List.assoc_opt path program.files) in
  let wanted = if program.files = [] then Checked.of_program ~read:Build.try_read program.name (Build.read_file program.name) else Checked.of_program ~package:Manifest.somewhere ~read Pieces.main (List.assoc Pieces.main program.files) in
  let kept n =
    if program.files = [] then program.name
    else
      let folder = Printf.sprintf "/tmp/opencode/tessera-checked-%d-%d" (Unix.getpid ()) n in
      Pieces.write folder program;
      Filename.concat folder Pieces.main
  in
  (* It was written into a folder for Tessera, and OCaml has it in memory. *)
  let without_folder text = if program.files = [] then text else Str.global_replace (Str.regexp "\\(cannot read the file of self\\.[^:\n]*: \\)[^:\n]*/") "\\1" text in
  let got = List.map (fun (name, text) -> (name, without_folder text)) (files_of answer) in
  let names = List.map (fun (one : Checked.said) -> one.file) wanted in
  (* Files with a new form that Tessera cannot read, each with its message: then it says nothing of the others. *)
  let is_new = List.exists (fun (one : Checked.said) -> one.whole <> None) wanted in
  let not_read =
    match got with
    | [ (_, text) ] when is_new && List.length names > 1 ->
        let all = List.map (fun line -> not_built [ line ]) (lines text) in
        if List.mem None all then None else List.nth_opt (List.filter_map Fun.id all) 0
    | _ -> None
  in
  if not_read <> None then (
    found.missing <- found.missing + 1;
    count found.why (Option.get not_read) 1)
  else if names <> List.map fst got then (
    found.differ <- found.differ + 1;
    if found.differ <= 4 then Printf.printf "%s\n  in %s\n  OCaml's files   %s\n  Tessera's files %s\n%!" program.name (kept found.differ) (String.concat " " names) (String.concat " " (List.map fst got)))
  else
    let last = List.length got - 1 in
    List.iteri
      (fun i (one, (_, got)) ->
        if i = last || not last_only then compare_one found program.name ~kept one got
        else (
          let apart = nothing () in
          compare_one apart program.name ~kept one got;
          found.differ <- found.differ + apart.differ))
      (List.combine wanted got)
