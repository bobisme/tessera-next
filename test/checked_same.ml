(* What the checker in Tessera says to a program, against the one in OCaml (checked.ml): definition by definition. What is not built there yet is counted, and is no
   difference; nor is a difference where OCaml has met a form that is new (src/not_in_tessera.ml). For compare_checked.ml and the suite. *)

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

let marker = Str.regexp "^ *[0-9]+:[0-9]+: not built here yet: \\(.*\\)$"
let not_built = function [ line ] when Str.string_match marker line 0 -> Some (Str.matched_group 1 line) | _ -> None

(* A message alone, without its place. *)
let message = function [ line ] when Str.string_match (Str.regexp "^ *[0-9]+:[0-9]+: \\(.*\\)$") line 0 -> Some (Str.matched_group 1 line) | _ -> None

type found = {
  mutable same : int; (* definitions *)
  mutable missing : int;
  mutable refused : int; (* of the same ones: a message *)
  mutable whole : int; (* programs of which nothing is missing *)
  mutable differ : int;
  why : (string, int) Hashtbl.t; (* what is not built, and how often *)
  said : (string, int) Hashtbl.t;
  marked : (string, int) Hashtbl.t; (* forms that are new in OCaml: definitions with one, and how many of them differ *)
  differing : (string, int) Hashtbl.t;
}

let nothing () = { same = 0; missing = 0; refused = 0; whole = 0; differ = 0; why = Hashtbl.create 16; said = Hashtbl.create 64; marked = Hashtbl.create 4; differing = Hashtbl.create 4 }
let count table key n = Hashtbl.replace table key (n + Option.value ~default:0 (Hashtbl.find_opt table key))

let lines text = List.filter (( <> ) "") (String.split_on_char '\n' text)

let compare_one ?wanted ?(quiet = false) found name text got =
  let { Checked.text = wanted; whole; each } = match wanted with Some said -> said | None -> Checked.of_text text in
  let differs title a b =
    found.differ <- found.differ + 1;
    if found.differ <= 4 && not quiet then (
      let rec first = function x :: a, y :: b -> if x = y then first (a, b) else (x, y) | x :: _, [] -> (x, "nothing") | [], y :: _ -> ("nothing", y) | [], [] -> ("", "") in
      let x, y = first (a, b) in
      let kept = Printf.sprintf "/tmp/opencode/tessera-checked-%d-%d.tes" (Unix.getpid ()) found.differ in
      Build.write_file kept text;
      Printf.printf "%s, %s\n  in %s\n  OCaml   %s\n  Tessera %s\n%!" name title kept x y)
  in
  let before = found.differ and missing = found.missing in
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
  | None when header <> header' -> differs whole "names and types" header header'
  | None when List.length all <> List.length all' -> differs whole "how many definitions" [ string_of_int (List.length all) ] [ string_of_int (List.length all') ]
  | None ->
      if all = [] && header <> [] then same header;
      let forms = if List.length each = List.length all then each else List.map (fun _ -> None) all in
      List.iter2
        (fun ((title, body), form) (title', body') ->
          if whole = None then Option.iter (fun form -> count found.marked form 1) form;
          let form = if form = None then whole else form in
          if title <> title' then differs form title [ title ] [ title' ]
          else match not_built body' with Some why -> not_yet why | None -> if body = body' then same body else differs form title body body')
        (List.combine all forms) all');
  if found.differ = before && found.missing = missing then found.whole <- found.whole + 1

(* The answers of `checker LIBRARY FILE ...`, one for each file. *)
let answers out =
  let start = Str.regexp "^---- .*\n" in
  List.filter_map (function Str.Text text -> Some text | Str.Delim _ -> None) (Str.full_split start out)
