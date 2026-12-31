(* From the file that the compiler was given to all files of its program: `use self.report` is report.tes in the same folder, the src/ of a package. *)

open Syntax

let ending = ".tes"

(* ---- the types of a package ---- *)

type place = { file : string; pub : bool; only_case : bool (* type Cents ← Cents(I64) *); at : pos }

(* The types that a text declares, found without reading it as a program, and whether it has a line `use self.`. Each begins at the left edge, and goes on in
   lines that do not. *)
let declared file path text =
  let n = String.length text in
  let rec line_end i = if i < n && text.[i] <> '\n' then line_end (i + 1) else i in
  (* Over spaces, comments and the ends of lines, as long as this definition goes on: n if it ends here. *)
  let rec skip i =
    if i >= n then n
    else
      match text.[i] with
      | ' ' | '\r' -> skip (i + 1)
      | '#' -> skip (line_end i)
      | '\n' -> next_line (i + 1)
      | _ -> i
  and next_line i =
    if i >= n then n else match text.[i] with ' ' | '\n' | '\r' -> skip i | '#' -> skip (line_end i) | _ -> n
  in
  let rec same word k i = k = String.length word || (i + k < n && text.[i + k] = word.[k] && same word (k + 1) i) in
  let rec name i = if i < n && Spelling.is_name text.[i] then name (i + 1) else i in
  let is_word word i = same word 0 i && name i = i + String.length word in
  (* Behind this word, if it stands here. *)
  let behind word i = if is_word word i then Some (skip (i + String.length word)) else None in
  let found = ref [] and uses = ref false in
  let rec arrow i = if i >= n then n else if same "←" 0 i then skip (i + String.length "←") else arrow (skip (i + 1)) in
  let rec closed depth i =
    if i >= n then n else match text.[i] with '(' -> closed (depth + 1) (skip (i + 1)) | ')' -> if depth = 1 then skip (i + 1) else closed (depth - 1) (skip (i + 1)) | _ -> closed depth (skip (i + 1))
  in
  (* ← Cents(I64), and no | behind it *)
  let is_only own i =
    let i = arrow i in
    let i = if i < n && text.[i] = '|' then skip (i + 1) else i in
    is_word own i
    &&
    let i = i + String.length own in
    let i = if i < n && text.[i] = '(' then closed 0 i else skip i in
    i >= n || text.[i] <> '|'
  in
  let typ number start pub i =
    let last = name i in
    if last > i && Spelling.is_upper text.[i] then (
      let own = String.sub text i (last - i) in
      let line = ref number and left = ref start in
      for k = start to i - 1 do if text.[k] = '\n' then (incr line; left := k + 1) done;
      found := (own, { file; pub; only_case = is_only own last; at = { file = path; line = !line; col = i - !left + 1 } }) :: !found)
  in
  let definition number i =
    let pub, from = match behind "pub" i with Some next -> (true, next) | None -> (false, i) in
    if from < n then
      match behind "use" from with
      | Some next -> if same "self." 0 next then uses := true
      | None -> (
          let from = if pub then Option.value ~default:from (behind "opaque" from) else from in
          match if from < n then behind "type" from else None with Some next when next < n -> typ number i pub next | _ -> ())
  in
  let rec go number i =
    if i < n then (
      (match text.[i] with 'p' | 't' | 'u' -> definition number i | _ -> ());
      go (number + 1) (line_end i + 1))
  in
  go 1 0;
  (List.rev !found, !uses)

type package = { all : (string, place) Hashtbl.t; (* by name, the first file last *) is_old : bool (* somebody still has a line `use self.` *) }

(* `files`: the names of all files of the package. *)
let index ~read files =
  let all = Hashtbl.create 64 and is_old = ref false in
  let one file =
    match read file with
    | Error _ -> ()
    | Ok (path, text) ->
        let types, uses = declared file path text in
        if uses then is_old := true;
        List.iter (fun (name, place) -> Hashtbl.add all name place) types
  in
  List.iter one (List.sort_uniq compare files);
  { all; is_old = !is_old }

(* A type with pub has a name that no other type of the package has: then it stands alone everywhere. *)
let twice package =
  let names = List.sort_uniq compare (List.of_seq (Hashtbl.to_seq_keys package.all)) in
  let one name =
    match List.rev (Hashtbl.find_all package.all name) with
    | [] | [ _ ] -> None
    | all -> (
        match List.partition (fun place -> place.pub) all with
        | [], _ -> None
        | first :: others, own ->
            let second = List.hd (others @ own) in
            Some (second.at, Printf.sprintf "%s is a type of self.%s already (line %d), and a type with pub stands alone in all files of a package; give one of them another name" name first.file first.at.line))
  in
  if package.is_old then [] else List.filter_map one names

type loaded = {
  sources : Check.source list; (* each behind those that it uses *)
  texts : (string * string) list; (* path and contents of each file, for messages *)
  mistakes : (pos * string) list;
  types : package Lazy.t; (* of all files beside the first one *)
}

(* `read` gives the contents of a file, or why there are none.

   `keep`: what is found out about files is kept, and used if it is there already. But only if the program has at least so many bytes: for a
   small one, checking the library takes longer than all the rest.

   `package`: what is around a folder. Tests with files that are nowhere on the disk say it themselves, and then also which there are, such as report.tes: `files`, asked for only if somebody needs a type of another file. *)
let load ?(keep = max_int) ?package ?files ~read path text =
  let bytes = ref 0 in
  let is_large () = !bytes >= keep in
  (* What each file offers, together with those that it uses. *)
  let offers = Hashtbl.create 16 in
  let folder = String.sub path 0 (String.length path - String.length (Filename.basename path)) in
  let sources = ref [] and texts = ref [] and mistakes = ref [] in
  let mistake pos message = mistakes := (pos, message) :: !mistakes in
  let given = package in
  let package = match package with Some found -> found | None -> Manifest.around ~read folder in
  (match package with
  | Package (path, text) -> (
      match Manifest.read path text with
      | _ -> ()
      | exception Mistake (pos, message) ->
          texts := [ (path, text) ];
          mistake pos message)
  | None_here _ -> ());
  let is_told = ref false in
  let seen = Hashtbl.create 16 in
  let base = Filename.basename path in
  let first = if Filename.check_suffix base ending then Filename.chop_suffix base ending else base in
  (* Reading a file twice would give two answers if somebody writes it now. *)
  let known = Hashtbl.create 16 in
  let read_once file =
    match Hashtbl.find_opt known file with
    | Some answer -> answer
    | None ->
        let answer = if file = first then Ok text else read (folder ^ file ^ ending) in
        Hashtbl.replace known file answer;
        answer
  in
  let types =
    lazy
      (match package with
      | None_here _ -> { all = Hashtbl.create 1; is_old = true }
      | Package _ ->
          let files = match files with Some files -> files () | None when given <> None -> [] | None -> ( try Array.to_list (Sys.readdir (if folder = "" then "." else folder)) with Sys_error _ -> []) in
          let names = List.filter_map (fun name -> if Filename.check_suffix name ending && name.[0] <> '.' then Some (Filename.chop_suffix name ending) else None) files in
          index ~read:(fun file -> Result.map (fun text -> (folder ^ file ^ ending, text)) (read_once file)) (first :: names))
  in
  let of_library name =
    let library = (fst (Lazy.force !Check.library_now)).Scope.library in
    Hashtbl.mem library.types name && not (Hashtbl.mem library.hidden ("type " ^ name))
  in
  (* The file of each type that stands alone in this one. *)
  let alone own wanted =
    let one (name, pos) =
      if of_library name then None
      else
        let there = List.filter (fun place -> place.file <> own) (List.rev (Hashtbl.find_all (Lazy.force types).all name)) in
        match (List.filter (fun place -> place.pub) there, there) with
        | [ place ], _ -> Some (name, place.file, pos)
        | [], [] -> None
        | [], place :: _ -> mistake pos (Printf.sprintf "%s has no pub in %s.tes, so other files cannot use it" name place.file); None
        | all, _ ->
            mistake pos (Printf.sprintf "%s is a type of %s; write one of them in full" name (String.concat " and " (List.map (fun place -> Printf.sprintf "self.%s.%s" place.file name) all)));
            None
    in
    List.filter_map one wanted
  in
  (* `chain`: the files on the way here, the last one first. *)
  let rec visit chain name path text =
    texts := (path, text) :: !texts;
    bytes := !bytes + String.length text;
    match with_header path text with
    | exception Mistake (pos, message) -> mistake pos message
    | header, uses, wanted, definitions ->
        let alone = alone (List.hd chain) wanted in
        let uses = List.fold_left (fun uses (_, file, pos) -> if List.mem_assoc file uses then uses else uses @ [ (file, pos) ]) uses alone in
        List.iter (fun (other, pos) -> follow chain pos other) uses;
        let alone = List.map (fun (name, file, _) -> (name, file)) alone in
        let uses = List.map fst uses in
        let others = lazy (List.concat_map (fun other -> [ other; Lazy.force (Hashtbl.find offers other) ]) uses) in
        Hashtbl.replace offers name (lazy (Kept.digest ((Lazy.force header).Kept.offers :: Lazy.force others)));
        (* Asked for when all files are there. Where the types that stand alone are need not be in it: if one moves, the files that offer it are others. *)
        let key = lazy (if is_large () then Some (Kept.digest ([ Lazy.force !Kept.compiler; name; path; text ] @ Lazy.force others)) else None) in
        let outline = lazy (Kept.outline (Lazy.force header)) in
        sources := { Check.name; path; text = Digest.string text; uses; alone; definitions; outline; signatures = lazy (Lazy.force header).Kept.signatures; key } :: !sources
  and with_header path text =
    let large = is_large () in
    let key = lazy (Kept.digest [ Lazy.force !Kept.compiler; path; text ]) in
    match if large then Kept.read_header (Lazy.force key) else None with
    | Some header -> (Lazy.from_val header, header.uses, header.types, lazy (Parser.program path text))
    | None ->
        let parts = Parser.parts path text in
        let header () =
          let header = Kept.header parts in
          if large then Kept.save_header (Lazy.force key) header;
          header
        in
        (Lazy.from_fun header, Kept.uses parts, Kept.types parts, Lazy.from_val (List.map fst parts))
  and follow chain pos other =
    let other_path = folder ^ other ^ ending in
    match package with
    | None_here why ->
        (* Once is enough, whatever else the file wants to use. *)
        if not !is_told then mistake pos why;
        is_told := true
    | Package _ ->
    if other = List.hd chain then mistake pos (Printf.sprintf "this file is self.%s itself: its own names have nothing in front" other)
    else if List.mem other chain then
      mistake pos (Printf.sprintf "files that use each other in a circle are not built yet: %s" (String.concat " → " (List.rev (other :: chain))))
    else if not (Hashtbl.mem seen other) then
      match read_once other with
      | Ok text ->
          Hashtbl.replace seen other ();
          visit (other :: chain) other other_path text
      | Error why -> mistake pos (Printf.sprintf "cannot read the file of self.%s: %s" other why)
  in
  visit [ first ] "" path text;
  (* Said for the whole package, whether this program uses the two types or not. *)
  let is_old text = snd (declared first path text) in
  if (match package with Package _ -> true | None_here _ -> false) && not (is_old text) then
    List.iter
      (fun ((pos : pos), message) ->
        if not (List.mem_assoc pos.file !texts) then Option.iter (fun text -> texts := (pos.file, text) :: !texts) (Result.to_option (read pos.file));
        mistake pos message)
      (twice (Lazy.force types));
  { sources = List.rev !sources; texts = !texts; mistakes = List.rev !mistakes; types }

(* The checked program or all mistakes, and the texts of the files. *)
let program ?helpers ?keep ?package ?files ?whole ?on_call ?on_dropped ?on_unused ~read path text =
  let { sources; texts; mistakes; types } = load ?keep ?package ?files ~read path text in
  (* Cents(250) where nothing says the type, and the type is in a file that this one does not name: which one, only the whole package knows. *)
  let with_type (pos, message) =
    let only place = place.pub && place.only_case in
    match String.split_on_char ' ' message with
    | [ "there"; "is"; "no"; "case"; name ] when List.exists only (Hashtbl.find_all (Lazy.force types).all name) -> (pos, Printf.sprintf "nothing here says the type of this case; write %s.%s" name name)
    | _ -> (pos, message)
  in
  let checked = if mistakes = [] then Result.map_error (List.map with_type) (Check.program ?helpers ?whole ?on_call ?on_dropped ?on_unused ~file:path sources) else Error mistakes in
  (checked, texts)
