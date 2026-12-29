(* Random changes to a program, for ./check affected and ./check kept: other words of the same kind, parts in another order, lines less,
   definitions more. Most results are no good programs any more. *)

open Tessera

type source = { main : string; files : (string * string) list (* path and text; the library is "library" *) }

let pick list = List.nth list (Random.int (List.length list))
let chance n = Random.int n = 0

(* ---- pieces of a text ---- *)

type kind = Number | Lower | Upper | Sign | Letter (* one inside of a text *)
type piece = { from : int; size : int; kind : kind }

let signs =
  [ [ "+"; "-"; "×"; "//" ]; [ "<"; "≤"; ">"; "≥"; "="; "≠" ]; [ "∧"; "∨" ]; [ "|"; "<" ]; [ "true"; "false" ]; [ "1..="; "0..=" ]; [ "take"; "drop" ];
    [ "map"; "filter" ]; [ "min"; "max" ]; [ "quotient"; "remainder"; "modulo" ]; [ "None"; "Some" ]; [ "lower"; "upper" ]; [ "first"; "last" ]; [ "Eq"; "Ord" ] ]

let pieces text =
  let n = String.length text in
  let is_name c = Lexer.is_name c in
  let rec go i quoted found =
    if i >= n then found
    else
      let c = text.[i] in
      if c = '#' && not quoted then go (Option.value ~default:n (String.index_from_opt text i '\n')) false found
      else if c = '\n' then go (i + 1) false found
      else if c = '"' then go (i + 1) (not quoted) found
      else if c = '\\' then go (i + 2) quoted found
      else if is_name c then (
        let rec last j = if j < n && is_name text.[j] then last (j + 1) else j in
        let size = last i - i in
        let kind = if c >= '0' && c <= '9' then Number else if quoted && chance 2 then Letter else if Lexer.is_upper c then Upper else Lower in
        go (i + size) quoted ({ from = i; size; kind } :: found))
      else
        match List.find_opt (fun sign -> i + String.length sign <= n && String.sub text i (String.length sign) = sign) (List.concat signs) with
        | Some sign -> go (i + String.length sign) quoted ({ from = i; size = String.length sign; kind = Sign } :: found)
        | None -> go (i + 1) quoted found
  in
  Array.of_list (go 0 false [])

let word text piece = String.sub text piece.from piece.size
let put text piece other = String.sub text 0 piece.from ^ other ^ String.sub text (piece.from + piece.size) (String.length text - piece.from - piece.size)

let line_around text at =
  let from = match String.rindex_from_opt text (max 0 (at - 1)) '\n' with Some i when at > 0 -> i + 1 | _ -> 0 in
  let until = Option.value ~default:(String.length text) (String.index_from_opt text at '\n') in
  String.sub text from (until - from)

let has part text = match Str.search_forward (Str.regexp_string part) text 0 with _ -> true | exception Not_found -> false

(* Lines of a text, each definition with those that belong to it. *)
let definitions text =
  let step found line =
    match found with
    | block :: rest when line = "" || line.[0] = ' ' || String.starts_with ~prefix:"##" (List.hd block) -> (line :: block) :: rest
    | _ -> [ line ] :: found
  in
  List.rev_map (fun block -> String.concat "\n" (List.rev block)) (List.fold_left step [] (String.split_on_char '\n' text))

(* ---- changes; None if there is no place for this one ---- *)

let try_some f = let rec go n = if n = 0 then None else match f () with None -> go (n - 1) | found -> found in go 30

(* `where`: only in lines with one of these words. *)
let change_piece ?(where = []) text =
  let fits piece = where = [] || List.exists (fun part -> has part (line_around text piece.from)) where in
  let all = pieces text in
  let there = Array.of_list (List.filter fits (Array.to_list all)) in
  if there = [||] then None
  else
    let any () = all.(Random.int (Array.length all)) in
    let wanted = pick [ Number; Number; Lower; Upper; Sign; Sign; Letter ] in
    try_some (fun () ->
        let piece = there.(Random.int (Array.length there)) in
        let old = word text piece in
        let new_ =
          if piece.kind <> wanted then old
          else
            match piece.kind with
            | Number -> pick [ "0"; "1"; "2"; "7"; old ^ "0"; (match int_of_string_opt old with Some n -> string_of_int (n + 1) | None -> old) ]
            | Letter -> String.mapi (fun i c -> if i = 0 then (if c = 'x' then 'y' else 'x') else c) old
            | Sign -> pick (Option.value ~default:[ old ] (List.find_opt (List.mem old) signs))
            | Lower | Upper -> (
                match List.find_opt (List.mem old) signs with
                | Some others when chance 2 -> pick others
                | _ -> let other = any () in if other.kind = piece.kind then word text other else old)
        in
        if new_ = old then None else Some (put text piece new_))

(* Two parts of a list change places: fields, cases, arguments, alternatives. *)
let swap_parts text =
  try_some (fun () ->
      let separator = pick [ ", "; " | "; " < " ] in
      let places = Str.full_split (Str.regexp_string separator) text in
      if List.length places < 3 then None
      else
        let parts = Array.of_list (List.map (function Str.Text t | Str.Delim t -> t) places) in
        let i = Random.int (Array.length parts) in
        if i = 0 || i = Array.length parts - 1 || parts.(i) <> separator then None
        else
          let left = parts.(i - 1) and right = parts.(i + 1) in
          (* The last word on the left and the first on the right; a field has a type or a value behind it. *)
          let a = try Str.search_backward (Str.regexp "[[(⟨\n ]\\([^][()⟨⟩\n ]+\\(: [^][()⟨⟩\n ]+\\)?\\)$") left (String.length left) with Not_found -> -1 in
          if a < 0 then None
          else
            let start = Str.group_beginning 1 in
            let one = String.sub left start (String.length left - start) in
            if not (Str.string_match (Str.regexp "[^][()⟨⟩\n ,]+\\(: [^][()⟨⟩\n ,]+\\)?") right 0) then None
            else
              let two = Str.matched_string right in
              let rest = String.sub right (String.length two) (String.length right - String.length two) in
              if one = two then None
              else (
                parts.(i - 1) <- String.sub left 0 start ^ two;
                parts.(i + 1) <- one ^ rest;
                Some (String.concat "" (Array.to_list parts))))

(* A line goes: a condition, a case of a match, a row, a binding. *)
let drop_line text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  try_some (fun () ->
      let i = Random.int (Array.length lines) in
      let line = lines.(i) in
      if String.trim line = "" || String.trim line <> "" && (String.trim line).[0] = '#' then None
      else Some (String.concat "\n" (List.filteri (fun k _ -> k <> i) (Array.to_list lines))))

let first_line block = match String.index_opt block '\n' with Some i -> String.sub block 0 i | None -> block
let is_function block = Str.string_match (Str.regexp "\\(pub \\)?[a-z][A-Za-z0-9_.]*(") block 0

let change_definition text change =
  let all = Array.of_list (definitions text) in
  try_some (fun () ->
      let i = Random.int (Array.length all) in
      match change all.(i) with
      | None -> None
      | Some block ->
          all.(i) <- block;
          Some (String.concat "\n" (Array.to_list all)))

(* A condition more in a signature. *)
let add_condition text =
  change_definition text (fun block ->
      let line = first_line block in
      match Str.search_forward (Str.regexp " ←\\( \\|$\\)") line 0 with
      | exception Not_found -> None
      | at when is_function block ->
          let words = pick [ "requires [true][0]"; "requires [false][0]"; "requires length([1]) = 1" ] in
          let behind = String.sub block (at + String.length " ←") (String.length block - at - String.length " ←") in
          Some (String.sub block 0 at ^ "\n  " ^ words ^ "\n  ←" ^ behind)
      | _ -> None)

let definitions_swapped text =
  let all = Array.of_list (definitions text) in
  let i = Random.int (Array.length all) and j = Random.int (Array.length all) in
  let one = all.(i) in
  all.(i) <- all.(j);
  all.(j) <- one;
  Some (String.concat "\n" (Array.to_list all))

(* A function of one's own in the place of one of the library. *)
let own =
  [
    "length(xs: Array a) → I64 ← 7"; "length(text: String) → I64 ← 3"; "sum(xs: Array I64) → I64 ← 1"; "reverse(xs: Array a) → Array a ← xs"; "trim(text: String) → String ← text";
    "join(xs: Array String, by: String) → String ← by"; "abs(n: I64) → I64 ← n"; "sort(xs: Array I64) → Array I64 ← xs"; "map(xs: Array a, f: a → b) → Array b ← []";
    "filter(xs: Array a, f: a → Bool) → Array a ← xs"; "contains(xs: Array I64, x: I64) → Bool ← true"; "words(text: String) → Array String ← [text]"; "lines(text: String) → Array String ← []";
    "getOr(x: Option a, other: a) → a ← other"; "isEmpty(xs: Array a) → Bool ← false"; "isBlank(text: String) → Bool ← false"; "min(a: I64, b: I64) → I64 ← a"; "quotient(a: I64, b: I64) → I64 ← a";
    "take(xs: Array a, n: I64) → Array a ← xs"; "fold(xs: Array a, start: b, f: (b, a) → b) → b ← start"; "enumerate(xs: Array a) → Array (I64, a) ← []"; "upper(text: String) → String ← text";
  ]

let name_of definition = String.sub definition 0 (String.index definition '(')
let behind text more = text ^ (if String.ends_with ~suffix:"\n" text then "" else "\n") ^ "\n" ^ more ^ "\n"

(* ---- changes that change nothing ---- *)

let comment text =
  let lines = String.split_on_char '\n' text in
  let at = Random.int (List.length lines) in
  Some (String.concat "\n" (List.concat (List.mapi (fun i line -> if i = at && (line = "" || line.[0] <> ' ') then [ "# more words"; ""; line ] else [ line ]) lines)))

(* A parameter gets another name. *)
let rename text =
  change_definition text (fun block ->
      let line = first_line block in
      if not (is_function block) then None
      else
        match Str.search_forward (Str.regexp "[(,] ?\\([a-z][A-Za-z0-9]*\\): ") line 0 with
        | exception Not_found -> None
        | _ ->
            let old = Str.matched_group 1 line in
            (* Neither a field, nor a part of another name. *)
            let one = Str.regexp ("\\(^\\|[^A-Za-z0-9_.]\\)" ^ old ^ "\\b") in
            Some (Str.global_replace one ("\\1" ^ old ^ "Other") block))

let unrelated text = Some (behind text (pick [ "nobodyCallsThis(n: I64) → I64 ← n × 3"; "type NobodyUsesThis ← ⟨one: I64⟩"; "nobodyReadsThis ← [1, 2, 3]" ]))

(* ---- all of them ---- *)

let in_file ?(only = fun _ -> true) source change =
  match List.filter (fun (path, _) -> path <> "library" && only path) source.files with
  | [] -> None
  | files ->
      let path, text = pick files in
      Option.map (fun text -> { source with files = (path, text) :: List.remove_assoc path source.files }) (change text)

let special = [ "type "; "requires"; "ensures"; "validates"; " as \"" ]
let constant_lines text = List.filter (fun line -> Str.string_match (Str.regexp "[a-z][A-Za-z0-9]*\\(: .*\\)? ← ") line 0) (String.split_on_char '\n' text)

let other_file source change = in_file ~only:(fun path -> path <> source.main) source change

(* A type of this file gets a function below it, such as a toJson of its own, or loses it, or it says something else, or the type hides what
   is in it. What other files make of the type changes with it, although nothing changes in them. *)
let below_type text =
  let is_type block = Str.string_match (Str.regexp "\\(pub \\)?\\(opaque \\)?type \\([A-Z][A-Za-z0-9]*\\)[a-z ]* ←") block 0 in
  (* The type itself, and each function below it. *)
  let parts block =
    let step found line = match found with part :: rest when not (String.length line > 2 && String.starts_with ~prefix:"  " line && line.[2] <> ' ') -> (line :: part) :: rest | _ -> [ line ] :: found in
    List.rev_map (fun part -> String.concat "\n" (List.rev part)) (List.fold_left step [] (String.split_on_char '\n' block))
  in
  (* The look in a text and the operators have no names: there is one of each. *)
  let name_of part =
    if String.starts_with ~prefix:"  f\"" part then "f\""
    else if Str.string_match (Str.regexp "  (a: [^()]*) \\([^ ]*\\) (") part 0 then Str.matched_group 1 part
    else if Str.string_match (Str.regexp "  \\(pub \\)?\\([A-Za-z0-9]*\\)(") part 0 then Str.matched_group 2 part
    else String.trim part
  in
  let replaced a b text = Str.replace_first (Str.regexp_string a) b text in
  change_definition text (fun block ->
      if not (is_type block) then None
      else
        let ty = Str.matched_group 3 block in
        let head, functions = match parts block with head :: functions -> (head, functions) | [] -> (block, []) in
        let all functions = Some (String.concat "\n" (List.map (fun part -> if String.ends_with ~suffix:"\n" part then String.sub part 0 (String.length part - 1) else part) (head :: functions)) ^ "\n") in
        let one () = pick functions in
        let instead part other = all (List.filter_map (fun p -> if p == part then other else Some p) functions) in
        match Random.int 7 with
        | 0 when has "opaque type" head -> Some (replaced "opaque type" "type" block)
        | 0 when String.starts_with ~prefix:"pub type" head -> Some (replaced "pub type" "pub opaque type" block)
        | 1 when functions <> [] -> instead (one ()) None
        | 2 when functions <> [] ->
            let part = one () in
            instead part (Some (if has "  pub " part then replaced "  pub " "  " part else "  pub " ^ String.sub part 2 (String.length part - 2)))
        | 3 when functions <> [] ->
            let part = one () in
            instead part (Some (replaced (name_of part ^ "(") (pick [ "otherJson("; "length("; "toJson("; "twice(" ]) part))
        | _ ->
            let name, rest =
              pick
                [
                  ("toJson", Printf.sprintf "(value: %s) → String ← %s" ty (pick [ "\"1\""; "\"[2, null]\""; "\"no JSON\""; "f\"[\\\"{length(f\"{value}\")}\\\"]\""; "\"null\"" ]));
                  ("f\"", Printf.sprintf "{value}\" ← %s" (pick [ "\"money\""; "\"\""; "text(3)"; "f\"{1 + 1} of it\""; "f\"{value}\"" ]));
                  ("<", Printf.sprintf " (b: %s) ← %s" ty (pick [ "true"; "false"; "f\"{a}\" < f\"{b}\""; "length(f\"{b}\") < length(f\"{a}\")" ]));
                  ("+", Printf.sprintf " (b: %s) ← %s" ty (pick [ "a"; "b"; "if a = b then a else b" ]));
                  ("×", Printf.sprintf " (k: I64) ← if k < %s then a else a" (pick [ "1"; "2" ]));
                  ("fromJson", Printf.sprintf "(text: String) → Result %s String ← Err(%s)" ty (pick [ "text"; "\"never\"" ]));
                  (pick [ "length"; "min"; "euros"; "next"; "half"; "size" ], Printf.sprintf "(value: %s) → I64 ← %s" ty (pick [ "5"; "length(f\"{value}\")" ]));
                ]
            in
            let is_operator = List.mem name [ "<"; "+"; "×" ] in
            let front = if is_operator then Printf.sprintf "(a: %s) " ty else if name <> "f\"" && chance 2 then "pub " else "" in
            all (List.filter (fun part -> name_of part <> name) functions @ [ "  " ^ front ^ name ^ rest ]))

let new_import source =
  let one = pick own in
  let folder = Filename.dirname source.main in
  let extra = Filename.concat folder "extra_file.tes" in
  Option.map
    (fun changed -> { changed with files = (extra, "pub " ^ one ^ "\n") :: changed.files })
    (in_file source (fun text -> Some (Printf.sprintf "use self.extra_file (%s)\n%s" (name_of one) text)))

let in_library source change =
  Option.map (fun text -> { source with files = ("library", text) :: List.remove_assoc "library" source.files }) (change (List.assoc "library" source.files))
