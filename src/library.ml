(* tessera show std, std.csv, std.csv.rows: the library from its own text, lib/prelude.tes, so nothing is written twice. What is `pub` there has a line ## in front, and right
   below a function stands its example: lines with a # and the last one with a ⇒, or none if it prints, asks or starts something. test/parts/library_shown.ml runs those with a ⇒ and checks the others. *)

type item = {
  name : string;  (** fs.readText, Array.map, min *)
  is_type : bool;
  about : string;
  signature : string list;  (** as a program writes it; behind the first line where, uses, requires and ensures *)
  example : string list;
}

(* In this order. The words behind the name in tessera show std. *)
let groups =
  [
    ("Array", "items in a row");
    ("String", "texts");
    ("Rune", "one character");
    ("Dict", "a value for each key");
    ("Set", "items, each once");
    ("Option", "a value or none");
    ("Result", "a good value or an error");
    ("I64", "whole numbers");
    ("F64", "numbers with a fraction");
    ("Stream", "items one at a time, such as the lines of a large file");
    ("Bytes", "a piece of any file");
    ("std.fs", "files and folders");
    ("std.io", "output");
    ("std.cli", "the words behind the program, and how it ends");
    ("std.env", "variables of the environment");
    ("std.csv", "tables with commas");
    ("std.date", "days");
    ("std.time", "the clock");
    ("std.process", "other programs");
    ("std.task", "several at a time, and cleaning up");
    ("std.http", "asking a server (proposed)");
    ("std.hash", "checksums");
    ("std.random", "random numbers");
  ]

(* What a program writes in another way than the library: the compiler hands over the rest. Of the names behind it only these are looked at, though they have no pub. *)
let written =
  [
    ("F64.pi", "F64.pi: F64");
    ("io.printAll", "io.printAll(lines: Stream String e) → Result Unit (IOError | e)");
    ("Json.fromJson", "Config.fromJson(text: String) → Result Config JsonError");
    ("Json.fromJsonStrict", "Config.fromJsonStrict(text: String) → Result Config JsonError");
    ("csv.fromCsv", "(Array Sale).fromCsv(text: String) → Result (Array Sale) csv.CsvError");
    ("csv.fromCsvStrict", "(Array Sale).fromCsvStrict(text: String) → Result (Array Sale) csv.CsvError");
    ("csv.fromCsvRows", "Sale.fromCsvRows(lines: Stream String e) → Stream (csv.RowOf Sale) (csv.RowsError e)");
    ("csv.fromCsvEach", "Sale.fromCsvEach(lines: Stream String e) → Stream (Result (csv.RowOf Sale) csv.CsvError) (csv.RowsError e)");
  ]

let starts prefix text = String.starts_with ~prefix text
let behind prefix text = String.sub text (String.length prefix) (String.length text - String.length prefix)
let last name = snd (Common.split_name name)

let until sign text =
  let n = String.length sign and size = String.length text in
  let rec is_here i k = k = n || (text.[i + k] = sign.[k] && is_here i (k + 1)) in
  let rec go i = if i + n > size then text else if is_here i 0 then String.sub text 0 i else go (i + 1) in
  go 0

(* csv.Row is std.csv.Row in a program. fs.read and fs.write are effects. *)
let in_program =
  let full one =
    if not (String.contains one '.') then one
    else match String.split_on_char '.' one with
    | first :: next :: _ when List.mem first Common.modules && next <> "" && one <> "fs.read" && one <> "fs.write" -> "std." ^ one
    | _ -> one
  in
  let is_name c = c = '.' || Spelling.is_name c in
  fun text ->
    let out = Buffer.create (String.length text + 16) and n = String.length text in
    let rec go i =
      if i < n then
        if is_name text.[i] then (
          let rec stop j = if j < n && is_name text.[j] then stop (j + 1) else j in
          let j = stop i in
          Buffer.add_string out (full (String.sub text i (j - i)));
          go j)
        else (Buffer.add_char out text.[i]; go (i + 1))
    in
    go 0;
    Buffer.contents out

let items_of text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let count = Array.length lines in
  let line i = if i >= 0 && i < count then lines.(i) else "" in
  let rec while_ holds i = if i < count && holds (line i) then while_ holds (i + 1) else i in
  let between a b = List.init (max 0 (b - a)) (fun i -> line (a + i)) in
  let names_written = List.map (fun (name, _) -> name ^ "(") written in
  let one i =
    let is_pub = starts "pub " (line i) in
    if not (is_pub || (line i <> "" && (line i).[0] <> ' ' && (line i).[0] <> '#' && List.exists (fun name -> starts name (line i)) names_written)) then None
    else
    let rest = if is_pub then behind "pub " (line i) else line i in
    let is_opaque = starts "opaque " rest in
    let rest = if is_opaque then behind "opaque " rest else rest in
    let is_type = starts "type " rest in
    let rest = if is_type then behind "type " rest else rest in
    let name = List.hd (String.split_on_char ' ' (until "(" rest)) in
      let next = while_ (starts "  ") (i + 1) in
      let first_doc = let rec up i = if starts "## " (line (i - 1)) then up (i - 1) else i in up i in
      (* Programs do not see the fields of a record without a rule, but for a few (Scope.seen_shape). *)
      let is_closed = String.ends_with ~suffix:"⟩" rest && until " ← ⟨" rest <> rest && next = i + 1 && not (Common.is_readable name) in
      (* Programs have other names for these groups of types, and none for what can be a table. *)
      let as_program = function
        | "  where Sum a" -> Some "  where Num a"
        | "  where toCsv a" -> None
        | one when starts "  where OrdKey " one -> Some ("  where Ord " ^ behind "  where OrdKey " one)
        | one -> Some one
      in
      let signature =
        if is_type then
          if is_opaque || is_closed then [ "type " ^ until " ←" rest ] else
            let lines = ("type " ^ rest) :: List.map (fun one -> until "  #" one) (between (i + 1) next) in
            match lines with
            (* The cases stand below each other, each with a | in front. *)
            | first :: second :: others when String.ends_with ~suffix:"←" first && starts "  | " second -> first :: ("  " ^ behind "  | " second) :: others
            | lines -> lines
        else
          let further = List.filter (fun one -> not (starts "  ←" one)) (between (i + 1) (while_ (fun one -> starts "  " one && not (starts "  ←" one)) (i + 1))) in
          let head = Option.value (List.assoc_opt name written) ~default:(until " ←" rest) in
          (* A body that begins in the first line has nothing of the signature below it. *)
          if List.mem_assoc name written then head :: List.filter (starts "  uses ") further else if until " ←" rest <> rest then [ head ] else head :: List.filter_map as_program further
      in
      let example = List.map (behind "# ") (between next (while_ (starts "# ") next)) in
      let about = String.concat " " (List.map (behind "## ") (between first_doc i)) in
      (* An effect such as fs.remove is no function. *)
      let written one = if starts "  uses " one then one else in_program one in
      Some { name; is_type; about = in_program about; signature = List.map written signature; example }
  in
  List.filter_map one (List.init count Fun.id)

let items = lazy (items_of Prelude_text.text)

(* std.fs, Array, or "" for what stands for every type. *)
let group_of item =
  match (item.name, String.index_opt item.name '.') with
  | "toCsv", _ -> "std.csv"
  | name, None -> if List.mem_assoc name groups then name else ""
  | name, Some i -> (
      match String.sub name 0 i with "Json" -> "" | first -> if List.mem first Common.modules then "std." ^ first else first)

let of_group group = List.filter (fun item -> group_of item = group) (Lazy.force items)

(* ---- as text ---- *)

let one_line item = String.concat " " (List.map String.trim item.signature)

(* In the list of Array: map(xs, f: a → b) → Array b. The first argument says itself which one is meant. *)
let short ?(whole = true) group item =
  let effects = List.filter_map (fun one -> let one = String.trim one in if starts "uses " one || (whole && starts "requires " one) then Some ("  " ^ one) else None) item.signature in
  if item.is_type then one_line item
  else
    let head = List.hd item.signature in
    (* Array.map(xs: Array a, f: … *)
    let front = until ": " head in
    let typ = until ")" (until "," (behind front head)) in
    let parts = String.split_on_char ' ' (if starts ": " typ then behind ": " typ else "") in
    (if not (starts (group ^ ".") head && front <> head && String.contains front '(' && List.hd parts = group) then head
     else if List.for_all (fun one -> String.length one = 1) (List.tl parts) then behind (group ^ ".") front ^ behind (front ^ typ) head
     else behind (group ^ ".") head)
    ^ String.concat "" effects

let first_sentence about =
  let rec go i =
    if i + 2 >= String.length about then about else if (about.[i] = '.' || about.[i] = '?') && about.[i + 1] = ' ' && Spelling.is_upper about.[i + 2] then String.sub about 0 (i + 1) else go (i + 1)
  in
  go 0

(* trim(text), as one writes it: the names of the parameters say what goes where. *)
let call_of item =
  let head = short ~whole:false (group_of item) item in
  match String.index_opt head '(' with
  | None -> until ": " head
  | Some i ->
      let n = String.length head in
      let rec go i depth ~in_name found now =
        if i >= n then List.rev found
        else
          match head.[i] with
          | ')' when depth = 0 -> List.rev (String.trim now :: found)
          | ',' when depth = 0 -> go (i + 1) 0 ~in_name:true (String.trim now :: found) ""
          | ':' when depth = 0 -> go (i + 1) 0 ~in_name:false found now
          | c -> go (i + 1) (match c with '(' | '[' -> depth + 1 | ')' | ']' -> depth - 1 | _ -> depth) ~in_name found (if in_name then now ^ String.make 1 c else now)
      in
      Printf.sprintf "%s(%s)" (String.sub head 0 i) (String.concat ", " (go (i + 1) 0 ~in_name:true [] ""))

(* Behind a message: a word of another language, or for strings.Split and std.string.trim the function that needs no word in front. *)
let by_plain_name =
  lazy
    (let found = Hashtbl.create 500 in
     List.iter (fun item -> if not item.is_type then Hashtbl.add found (Other_words.plain (last item.name)) item) (List.rev (Lazy.force items));
     found)

let hint (asked : Other_words.asked) =
  let front, name = Other_words.split asked.word in
  let calls_of items = List.sort_uniq compare (List.map call_of items) in
  match Other_words.hint asked with
  | "" when front = "" && not (String.contains name '/') -> (
      (* is_empty and flat_map: the words of the library, but written as elsewhere. *)
      let found = List.filter (fun item -> last item.name <> name) (Hashtbl.find_all (Lazy.force by_plain_name) (Other_words.plain name)) in
      let good = List.filter (fun item -> group_of item = asked.first) found in
      match calls_of (if good <> [] || (asked.first <> "" && not (List.exists (fun item -> group_of item = "") found)) then good else found) with
      | [] -> ""
      | calls -> "; write " ^ String.concat " or " (List.filteri (fun i _ -> i < 4) calls))
  | "" when Other_words.is_module (if starts "std." front then behind "std." front else front) -> (
      let front = if starts "std." front then behind "std." front else front in
      let is_for_it item = Other_words.first_behind front <> "?" || group_of item = "" || starts "std." (group_of item) in
      let calls = calls_of (List.filter is_for_it (Hashtbl.find_all (Lazy.force by_plain_name) (Other_words.plain name))) in
      match match List.filter (fun call -> not (starts "std." call)) calls with [] -> calls | plain -> plain with
      | [] -> ""
      | calls -> "; write " ^ String.concat " or " (List.filteri (fun i _ -> i < 3) calls))
  | hint -> hint

(* A list of more than this is one that nobody reads for a single name, so there the names say it alone. *)
let most_bytes = 3500

let list_of ~all group =
  let found = of_group group in
  let with_words = List.map (fun item -> if item.about = "" then short group item else Printf.sprintf "%s  # %s" (short group item) (if all then item.about else first_sentence item.about)) found in
  let whole = String.concat "\n" with_words in
  let head = Printf.sprintf "# %s: %s. One of them with an example: tessera show %s" group (List.assoc group groups) (let one = List.find (fun item -> not item.is_type) found in if starts "std." group then "std." ^ one.name else one.name) in
  if all || String.length whole <= most_bytes then head ^ "\n" ^ whole ^ "\n" else Printf.sprintf "%s. What each does and requires: --all\n%s\n" head (String.concat "\n" (List.map (short ~whole:false group) found))

let shown item =
  (if item.about = "" then "" else "# " ^ item.about ^ "\n") ^ String.concat "\n" item.signature ^ "\n" ^ if item.example = [] then "" else "# for example\n" ^ String.concat "\n" item.example ^ "\n"

let overview () =
  let most = 9 in
  let one (group, words) =
    let names = List.map (fun item -> last item.name) (List.filter (fun item -> item.name <> group) (of_group group)) in
    let some = List.filteri (fun i _ -> i < most) names in
    Printf.sprintf "%s  # %s: %s%s" group words (String.concat ", " some) (if List.length names > most then Printf.sprintf " and %d more" (List.length names - most) else "")
  in
  Printf.sprintf "# The library. All of one line below: tessera show std.fs. One name, with an example: tessera show readText\n%s\n# without a word in front: %s\n" (String.concat "\n" (List.map one groups))
    (String.concat ", " (List.map (fun item -> last item.name) (of_group "")))

(* ---- what is asked for ---- *)

type found = Overview | Group of string | Items of item list | Near of string list

let find asked =
  let all = Lazy.force items in
  let name = if starts "std." asked then behind "std." asked else asked in
  if name = "std" then Overview
  else
    match List.find_opt (fun (group, _) -> List.mem (String.lowercase_ascii group) [ String.lowercase_ascii name; "std." ^ String.lowercase_ascii name ]) groups with
    | Some (group, _) -> Group group
    | None -> (
        match List.filter (fun item -> item.name = name) all with
        | _ :: _ as found -> Items found
        | [] -> (
            match List.filter (fun item -> last item.name = name) all with
            | _ :: _ as found -> Items found
            | [] ->
                (* std.fs.readFile: first in std.fs, and there also what begins in the same way. *)
                let front, own = Common.split_name name in
                let there = List.filter (fun item -> front <> "" && fst (Common.split_name item.name) = front) all in
                let same a b = let rec go i = if i < String.length a && i < String.length b && a.[i] = b.[i] then go (i + 1) else i in go 0 in
                let close item =
                  let other = last item.name in
                  let far = Nearest.distance (String.lowercase_ascii own) (String.lowercase_ascii other) in
                  let is_start = String.length own >= 3 && same own other = String.length own in
                  (* len is String.length before it is ln. *)
                  if is_start then Some (0, item)
                  else if far <= max 1 (String.length own / 3) then Some (far, item)
                  else if same own other >= 4 then Some (far + 10, item)
                  else None
                in
                let near from = List.stable_sort (fun (a, _) (b, _) -> compare a b) (List.filter_map close from) in
                let full item = if List.mem (List.hd (String.split_on_char '.' item.name)) Common.modules then "std." ^ item.name else item.name in
                let once names = List.fold_right (fun one rest -> one :: List.filter (( <> ) one) rest) names [] in
                Near (List.filteri (fun i _ -> i < 3) (once (List.map (fun (_, item) -> full item) (if there = [] then near all else near there))))))

let has name = match find name with Near _ -> false | _ -> true

let json item =
  let text = Syntax.quoted in
  Printf.sprintf "{\"name\": %s, \"kind\": %s, \"signature\": %s, \"about\": %s, \"example\": %s}"
    (text (in_program item.name)) (text (if item.is_type then "type" else "value")) (text (String.concat "\n" item.signature)) (text item.about) (text (String.concat "\n" item.example))

(* Where to look for such a name: std.fs for std.fs.exists. *)
let place_of name =
  let front = fst (Common.split_name name) in
  match find front with Group group when front <> "" -> group | _ -> "std"

(* Behind the message that a package has no such name. *)
let nearest name =
  match (find name, place_of name) with
  | _ when hint (Other_words.ask name) <> "" -> hint (Other_words.ask name)
  | Near (_ :: _ as near), _ -> "; the nearest in the library: " ^ String.concat ", " near
  | Near [], place when place <> "std" -> Printf.sprintf "; all that the library has there: tessera show %s" place
  | _ -> ""

(* Whether it was found, and the text. *)
let answer ?(missing = []) ?(behind = []) ~all ~as_json name =
  let one = Syntax.quoted name in
  let missing = if missing = [] then "" else Printf.sprintf ", \"missing\": [%s]" (String.concat ", " (List.map (fun one -> Syntax.quoted one) missing)) in
  let list items = Printf.sprintf "{\"name\": %s, \"library\": [%s]%s}" one (String.concat ", " (List.map json items)) missing in
  match find name with
  | Overview -> (true, if as_json then list (Lazy.force items) else overview ())
  | Group group -> (true, if as_json then list (of_group group) else list_of ~all group)
  | Items found ->
      (* size is there for a grid, and elsewhere it is the length. *)
      let others = List.filter (fun (one : Other_words.t) -> not (List.exists (fun item -> group_of item = "" || List.mem (group_of item) one.first) found)) (if String.contains name '.' then [] else Other_words.find (Other_words.ask ~is_there:true name)) in
      let line (one : Other_words.t) = Printf.sprintf "# %s of other languages %s: %s\n" name (Other_words.for_words one) (Other_words.said one) in
      (true, if as_json then list found else String.concat "\n" (List.map shown found) ^ if others = [] then "" else "\n" ^ String.concat "" (List.map line others))
  | Near _ when Other_words.find (Other_words.ask name) <> [] ->
      let found = Other_words.find (Other_words.ask name) in
      let why = Printf.sprintf "the library has no %s" name in
      let line (one : Other_words.t) =
        let what = String.concat ": " (List.filter (( <> ) "") [ Other_words.for_words one; one.but ]) in
        if what = "" then one.write else Printf.sprintf "%s  # %s" one.write what
      in
      (false, if as_json then Printf.sprintf "{\"name\": %s, \"missing\": [%s]}" one (String.concat ", " (List.map (fun one -> Syntax.quoted one) ((why ^ Other_words.hint (Other_words.ask name)) :: behind)))
        else Printf.sprintf "# %s. Write\n%s\n%s" why (String.concat "\n" (List.map line found)) (String.concat "" (List.map (Printf.sprintf "# %s\n") behind)))
  | Near near ->
      let why = Printf.sprintf "the library has no %s%s" name (match near with _ when hint (Other_words.ask name) <> "" -> hint (Other_words.ask name) | [] -> "; all of it: tessera show " ^ place_of name | _ -> "; the nearest: " ^ String.concat ", " near) in
      (false, if as_json then Printf.sprintf "{\"name\": %s, \"missing\": [%s]}" one (String.concat ", " (List.map (fun one -> Syntax.quoted one) (why :: behind))) else String.concat "" (List.map (Printf.sprintf "# %s\n") (why :: behind)))
