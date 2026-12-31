(* From the file that the compiler was given to all files of its program: `self.report.total` is `total` in report.tes in the same folder, the src/ of a package. *)

open Syntax

let ending = ".tes"

(* ---- the types of a package ---- *)

type place = { file : string; pub : bool; only_case : bool (* type Cents ← Cents(I64) *); opaque : bool; at : pos }

(* The types that a text declares, found without reading it as a program. Each begins at the left edge, and goes on in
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
  let found = ref [] in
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
  let typ number start pub opaque i =
    let last = name i in
    if last > i && Spelling.is_upper text.[i] then (
      let own = String.sub text i (last - i) in
      let line = ref number and left = ref start in
      for k = start to i - 1 do if text.[k] = '\n' then (incr line; left := k + 1) done;
      found := (own, { file; pub; opaque; only_case = is_only own last; at = { file = path; line = !line; col = i - !left + 1 } }) :: !found)
  in
  let definition number i =
    let pub, from = match behind "pub" i with Some next -> (true, next) | None -> (false, i) in
    if from < n then
      let opaque, from = match if pub then behind "opaque" from else None with Some next -> (true, next) | None -> (false, from) in
      match if from < n then behind "type" from else None with Some next when next < n -> typ number i pub opaque next | _ -> ()
  in
  let rec go number i =
    if i < n then (
      (match text.[i] with 'p' | 't' -> definition number i | _ -> ());
      go (number + 1) (line_end i + 1))
  in
  go 1 0;
  List.rev !found

(* By name, the first file last. `files`: the names of all files of the package. *)
let index ~read files =
  let all = Hashtbl.create 64 in
  let one file =
    match read file with
    | Error _ -> ()
    | Ok (path, text) -> List.iter (fun (name, place) -> Hashtbl.add all name place) (declared file path text)
  in
  List.iter one (List.sort_uniq compare files);
  all

(* A type with pub has a name that no other type of the package has: then it stands alone everywhere. *)
let twice types =
  let names = List.sort_uniq compare (List.of_seq (Hashtbl.to_seq_keys types)) in
  let one name =
    match List.rev (Hashtbl.find_all types name) with
    | [] | [ _ ] -> None
    | all -> (
        match List.partition (fun place -> place.pub) all with
        | [], _ -> None
        | first :: others, own ->
            let second = List.hd (others @ own) in
            Some (second.at, Printf.sprintf "%s is a type of self.%s already (line %d), and a type with pub stands alone in all files of a package; give one of them another name" name first.file first.at.line))
  in
  List.filter_map one names

type loaded = {
  sources : Check.source list; (* each behind those that it uses *)
  texts : (string * string) list; (* path and contents of each file, for messages *)
  mistakes : (pos * string) list;
  types_of : string -> (string, place) Hashtbl.t Lazy.t; (* of all files of this package; of the program, "", beside the first one *)
  usable : string -> string list; (* the packages that this one may name *)
  offered : string -> (string, unit) Hashtbl.t; (* what a file such as money@lib offers, Amount.of too; nothing if it cannot be read *)
  packages : (string * string) list; (* those that it uses, also through others, with the folders of their files *)
  rights : Permissions.rights option; (* what they may do; None: there are none *)
  keep_headers : unit -> unit; (* of files with a mistake somewhere. The check keeps those of all others, with what they have asked *)
}

(* `read` gives the contents of a file, or why there are none.

   `keep`: what is found out about files is kept, and used if it is there already. But only if the program has at least so many bytes: for a
   small one, checking the library takes longer than all the rest.

   `package`: what is around a folder. Tests with files that are nowhere on the disk say it themselves, and then also which there are, such as report.tes: `files`, asked for only if somebody needs a type of another file.

   `also`: files of the package that belong to it as though this text named them, for tessera show.

   `disk`: from there come the packages that it uses, and what they may do. *)
let load ?(keep = max_int) ?(disk = Build.disk) ?package ?files ?(also = []) ~read path text =
  let bytes = ref 0 in
  let is_large () = !bytes >= keep in
  (* What each file offers, together with those that it uses. *)
  let offers = Hashtbl.create 16 in
  let folder = String.sub path 0 (String.length path - String.length (Filename.basename path)) in
  let sources = ref [] and texts = ref [] and mistakes = ref [] and without_header = ref [] in
  let mistake pos message = mistakes := (pos, message) :: !mistakes in
  let given = package in
  let package = match package with Some found -> found | None -> Manifest.around ~read folder in
  (* What is in `texts`: a list of thousands would be gone through for each file. *)
  let has_text = Hashtbl.create 16 in
  let noted path text = if not (Hashtbl.mem has_text path) then (Hashtbl.replace has_text path (); texts := (path, text) :: !texts) in
  let family, rights =
    match package with
    | None_here _ -> ([], None)
    | Package (toml, text) -> (
        (* A mistake in there is shown with its line. *)
        let read_texts = ref [ (toml, text) ] in
        let on_text path text = read_texts := (path, text) :: !read_texts in
        match
          let family = Manifest.family ~disk ~on_text toml (Manifest.read toml text) in
          let others = List.map fst (List.tl family) in
          if others = [] then (family, None)
          else
            let file = Filename.concat (Filename.dirname toml) Manifest.permissions_file in
            let all =
              if Manifest.is_something_else file then error { file; line = 1; col = 1 } "this is no file with text"
              else
                (* Asked for also if it is not there: later it can be. *)
                match disk.read file with
                | Ok text -> on_text file text; Manifest.permissions file text
                | Error _ when not (Sys.file_exists file) -> Hashtbl.create 1
                | Error why -> error { file; line = 1; col = 1 } "%s" why
            in
            let known name (one : Manifest.permission) = if not (List.mem name others) then error one.from "%s" (Manifest.unknown "package" name others) in
            Hashtbl.iter known all;
            (family, Some { Permissions.file; all })
        with
        | found -> found
        | exception Mistake (pos, message) ->
            List.iter (fun (path, text) -> noted path text) (List.rev !read_texts);
            mistake pos message;
            ([], None))
  in
  let members = Hashtbl.create 8 in
  List.iter (fun (name, one) -> Hashtbl.replace members name one) (match family with own :: others -> ("", snd own) :: others | [] -> []);
  let packages = match family with _ :: others -> List.map (fun (name, (one : Manifest.member)) -> (name, one.source)) others | [] -> [] in
  (* Of a package, "" for that of the program: the folder of its files, and the packages that it may name. *)
  let folder_of package = if package = "" then folder else match Hashtbl.find_opt members package with Some (one : Manifest.member) -> one.source | None -> folder in
  let may_name package = match Hashtbl.find_opt members package with Some one -> List.map (fun (wish : Manifest.dependency) -> wish.package) one.manifest.dependencies | None -> [] in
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
        let answer =
          if file = first then Ok text
          else match Types.split_package file with
            | "", _ -> read (folder ^ file ^ ending)
            | package, own -> disk.read (folder_of package ^ own ^ ending)
        in
        Hashtbl.replace known file answer;
        answer
  in
  let has_package = match package with Package _ -> true | None_here _ -> false in
  let types_of own =
    lazy
      (match package with
      | None_here _ -> Hashtbl.create 1
      | Package _ ->
          let folder = folder_of own in
          let files =
            match files with
            | Some files when own = "" -> files ()
            | None when own = "" && given <> None -> []
            | _ -> disk.sources_in folder
          in
          let names = List.filter_map (fun name -> if Filename.check_suffix name ending && name.[0] <> '.' then Some (Filename.chop_suffix name ending) else None) files in
          index ~read:(fun file -> Result.map (fun text -> (folder ^ file ^ ending, text)) (read_once (Types.in_package own file))) (if own = "" then first :: names else names))
  in
  let types = types_of "" in
  let types_of_others = Hashtbl.create 4 in
  let types_of own =
    if own = "" then types
    else
      match Hashtbl.find_opt types_of_others own with
      | Some found -> found
      | None -> let found = types_of own in Hashtbl.replace types_of_others own found; found
  in
  let of_library name =
    let library = (fst (Lazy.force !Check.library_now)).Scope.library in
    Hashtbl.mem library.types name && not (Hashtbl.mem library.hidden ("type " ^ name))
  in
  (* The file of each type that stands alone in this one. *)
  let alone file wanted =
    let package, own = Types.split_package file in
    let types = types_of package in
    let one (name, pos) =
      if of_library name then None
      else
        let there = List.filter (fun place -> place.file <> own) (List.rev (Hashtbl.find_all (Lazy.force types) name)) in
        match (List.filter (fun place -> place.pub) there, there) with
        | [ place ], _ -> Some (name, Types.in_package package place.file, pos)
        | [], [] -> None
        | [], place :: _ -> mistake pos (Printf.sprintf "%s has no pub in %s.tes, so other files cannot use it" name place.file); None
        | all, _ ->
            mistake pos (Printf.sprintf "%s is a type of %s%s; one of them needs another name" name (String.concat " and " (List.map (fun place -> "self." ^ place.file) all)) (if package = "" then "" else " in the package " ^ package));
            None
    in
    List.filter_map one wanted
  in
  (* `chain`: the files on the way here, the last one first. `on_way`: the same without an order, since the way can be as long as the program has files. *)
  let on_way = Hashtbl.create 64 in
  let rec visit chain name path text =
    noted path text;
    bytes := !bytes + String.length text;
    let package = fst (Types.split_package name) in
    let packages = may_name package in
    match with_header packages path text with
    | exception Mistake (pos, message) -> mistake pos message
    | header, asked, keep_header, uses, wanted, definitions ->
        let uses = List.map (fun (file, pos) -> ((if String.contains file Types.package_sign then file else Types.in_package package file), pos)) uses in
        (* The tests of a package are there for its owner. *)
        let is_test = function RowTest _ | BlockTest _ | Property _ -> true | _ -> false in
        let definitions = if package = "" then definitions else lazy (List.filter (fun one -> not (is_test one)) (Lazy.force definitions)) in
        let alone = alone (List.hd chain) wanted in
        let also = if name = "" then List.map (fun file -> (file, { file = path; line = 1; col = 1 })) also else [] in
        let named = Hashtbl.create 16 in
        let is_new (file, _) = (not (Hashtbl.mem named file)) && (Hashtbl.replace named file (); true) in
        let uses = List.filter is_new (uses @ also @ List.map (fun (_, file, pos) -> (file, pos)) alone) in
        Hashtbl.replace on_way (List.hd chain) ();
        List.iter (fun (other, pos) -> follow chain pos other) uses;
        Hashtbl.remove on_way (List.hd chain);
        let alone = List.map (fun (name, file, _) -> (name, file)) alone in
        let uses = List.map fst uses in
        let others = lazy (List.concat_map (fun other -> [ other; Lazy.force (Hashtbl.find offers other) ]) uses) in
        Hashtbl.replace offers name (lazy (Kept.digest ((Lazy.force header).Kept.offers :: Lazy.force others)));
        (* That of a package which is used, or which its owner checks. In a program that has a lib.tes beside main.tes it is a file like any other. *)
        let is_lib = if package = "" then name = "" && first = "lib" && has_package else snd (Types.split_package name) = "lib" in
        (* Asked for when all files are there. If a type that stands alone moves, the file that had it answers something else, so `uses` and `alone` are there only to be sure. *)
        let own_key = lazy (if is_large () then Some (Kept.own_digest ([ name; path; text; string_of_bool is_lib ] @ uses @ List.concat_map (fun (name, file) -> [ name; file ]) alone)) else None) in
        let offers = lazy (Lazy.force header).Kept.offers and below = lazy (Kept.digest (Lazy.force others)) in
        let keep_asked found = if found <> "" && Lazy.force asked <> found then keep_header { (Lazy.force header) with asked = found } in
        let outline = lazy (Kept.outline (Lazy.force header)) in
        let index = lazy (Lazy.force header).Kept.index in
        sources := { Check.name; path; is_lib; text = Digest.string text; uses; alone; definitions; outline; index; signatures = lazy (Lazy.force header).Kept.signatures; own_key; asked; keep_asked; offers; below; key = None } :: !sources
  and with_header packages path text =
    let large = is_large () in
    let key = lazy (Kept.own_digest (path :: text :: packages)) in
    let is_kept = ref false in
    let keep_header header = is_kept := true; Kept.save_header (Lazy.force key) header in
    match if large then Kept.read_header (Lazy.force key) else None with
    | Some header -> is_kept := true; (Lazy.from_val header, Lazy.from_val header.asked, keep_header, header.uses, header.types, lazy (Parser.program ~packages path text))
    | None ->
        let parts = Parser.parts ~packages path text in
        let header = lazy (Kept.header parts) in
        without_header := (fun () -> if large && not !is_kept then keep_header (Lazy.force header)) :: !without_header;
        (* The first files are read before it is known that the program is large. *)
        let asked () = if large || not (is_large ()) then "" else match Kept.read_header (Lazy.force key) with Some header -> header.asked | None -> "" in
        (header, Lazy.from_fun asked, keep_header, Kept.uses parts, Kept.types parts, Lazy.from_val (List.map fst parts))
  and follow chain pos other =
    let own, file = Types.split_package other in
    let other_path = folder_of own ^ file ^ ending in
    match package with
    | None_here why ->
        (* Once is enough, whatever else the file wants to use. *)
        if not !is_told then mistake pos why;
        is_told := true
    | Package _ ->
    if other = List.hd chain then mistake pos (Printf.sprintf "this file is self.%s itself: its own names have nothing in front" file)
    else if Hashtbl.mem on_way other then
      mistake pos (Printf.sprintf "files that use each other in a circle are not built yet: %s" (String.concat " → " (List.rev_map (fun one -> snd (Types.split_package one)) (other :: chain))))
    else if not (Hashtbl.mem seen other) then
      match read_once other with
      | Ok text ->
          Hashtbl.replace seen other ();
          visit (other :: chain) other other_path text
      | Error why when own <> "" && file = "lib" && own <> fst (Types.split_package (List.hd chain)) -> mistake pos (Printf.sprintf "the package %s offers nothing, since its src/lib.tes cannot be read: %s" own why)
      | Error why -> mistake pos (Printf.sprintf "cannot read the file of self.%s: %s" file why)
  in
  visit [ first ] "" path text;
  (* Each file is parsed once, however many names are missing. *)
  let known_offers = Hashtbl.create 4 in
  let offered file =
    match Hashtbl.find_opt known_offers file with
    | Some found -> found
    | None ->
        let package, own = Types.split_package file in
        let found = Hashtbl.create 64 in
        let one = function
          | Offer { name; _ } | Function { name; pub = true; _ } | Constant { name; pub = true; _ } | RecordType { name; pub = true; _ } | CaseType { name; pub = true; _ } | Alias { name; pub = true; _ } -> Hashtbl.replace found name ()
          | _ -> ()
        in
        Result.iter (fun text -> try List.iter one (Parser.program ~packages:(may_name package) (folder_of package ^ own ^ ending) text) with Mistake _ -> ()) (read_once file);
        Hashtbl.replace known_offers file found;
        found
  in
  (* Said for the whole package, whether this program uses the two types or not. *)
  List.iter
    (fun ((pos : pos), message) ->
      if not (List.mem_assoc pos.file !texts) then Option.iter (fun text -> texts := (pos.file, text) :: !texts) (Result.to_option (read pos.file));
      mistake pos message)
    (twice (Lazy.force types));
  { sources = List.rev !sources; texts = !texts; mistakes = List.rev !mistakes; types_of; usable = may_name; offered; packages; rights; keep_headers = (fun () -> List.iter (fun keep -> keep ()) !without_header) }

(* The checked program or all mistakes, and the texts of the files. *)
let program ?helpers ?keep ?disk ?package ?files ?wanted ?on_call ?on_dropped ?on_unused ?on_untried ~read path text =
  Hashtbl.reset Scope.locals_at;
  Hashtbl.reset Scope.questions;
  let { sources; texts; mistakes; types_of; usable; offered; packages; rights; keep_headers } = load ?keep ?disk ?package ?files ~read path text in
  let package_at (pos : pos) = match List.find_opt (fun (_, folder) -> String.starts_with ~prefix:folder pos.file) packages with Some (package, _) -> package | None -> "" in
  (* Does its src/lib.tes offer this name? And the function `below` that type? *)
  let offers package ?below name =
    let has file name = Hashtbl.mem (offered (Types.in_package package file)) name in
    has "lib" name && match below with None -> true | Some own -> List.exists (fun place -> has place.file (name ^ "." ^ own)) (Hashtbl.find_all (Lazy.force (types_of package)) name)
  in
  (* What has no type in front in a file: a constant or a function cannot have the name of a package that the file uses. *)
  let own_names = Hashtbl.create 4 in
  let own_names path =
    match Hashtbl.find_opt own_names path with
    | Some found -> found
    | None ->
        let found = Hashtbl.create 64 in
        let one = function Constant { name; _ } -> Hashtbl.replace found name "value" | Function { name; _ } -> Hashtbl.replace found name "function" | _ -> () in
        List.iter (fun (source : Check.source) -> if source.path = path then List.iter one (Lazy.force source.definitions)) sources;
        Hashtbl.replace own_names path found;
        found
  in
  (* A name that this file does not have, but the whole package or one that it may use: only here all of them are known, whether the file names them elsewhere or not. *)
  let found_elsewhere ((pos : pos), message) =
    let package = package_at pos in
    let taken full =
      match Hashtbl.find_opt (own_names pos.file) (List.hd (String.split_on_char '.' full)) with
      | Some what -> Some what
      | None -> Option.bind (Hashtbl.find_opt Scope.locals_at pos) (fun locals -> Scope.taken_by_local locals full)
    in
    let write why = function [] -> (pos, message) | all -> (pos, why ^ Scope.instead ~taken all) in
    let in_packages ?below name = List.filter_map (fun other -> if offers other ?below name then Some (other ^ "." ^ name) else None) (usable package) in
    match String.split_on_char ' ' message with
    | [ "there"; "is"; "no"; "case"; name ] -> (
        let only = List.filter (fun place -> place.pub && place.only_case) in
        let here = only (Hashtbl.find_all (Lazy.force (types_of package)) name) in
        let there = List.concat_map (fun other -> if offers other name then List.map (fun place -> (other, place)) (only (Hashtbl.find_all (Lazy.force (types_of other)) name)) else []) (usable package) in
        match (List.find_opt (fun place -> place.opaque) here, here, List.partition (fun (_, place) -> place.opaque) there) with
        | Some place, _, _ -> (pos, Printf.sprintf "%s is opaque: only %s.tes knows what is in it" name place.file)
        | None, _ :: _, _ -> (pos, Printf.sprintf "nothing here says the type of this case; write %s.%s" name name)
        | None, [], ((other, _) :: _, []) -> (pos, Printf.sprintf "%s.%s is opaque: only the package %s knows what is in it" other name other)
        | None, [], (_, there) -> write "nothing here says the type of this case" (List.map (fun (other, _) -> other ^ "." ^ name) there))
    | [ "there"; "is"; "no"; ("type" | "function" | "value"); name ] -> write message (in_packages name)
    | [ "there"; "is"; "no"; name ] -> (
        match String.split_on_char '.' name with
        | [ typ; own ] when Spelling.is_upper typ.[0] -> write message (List.map (fun full -> full ^ "." ^ own) (in_packages ~below:own typ))
        | _ -> (pos, message))
    | _ -> (pos, message)
  in
  (* json.parse of somebody who has a json.tes beside it: self.json.parse is meant, and the message says that. *)
  let is_own_file (pos : pos) word =
    match String.index_opt word '.' with
    | Some i ->
        let folder = String.sub pos.file 0 (String.length pos.file - String.length (Filename.basename pos.file)) in
        Result.is_ok (read (folder ^ String.sub word 0 i ^ ending))
    | None -> false
  in
  let with_place ((pos : pos), message) =
    match (found_elsewhere (pos, message), Hashtbl.find_opt Scope.questions pos) with
    | (_, said), Some one when said = message && one.message = message && not (is_own_file pos one.word || (List.mem (fst (Other_words.split one.word)) Common.modules && Library.has ("std." ^ one.word))) -> (
        match Library.hint { Other_words.word = one.word; first = one.first; is_there = one.is_there } with "" -> (pos, message) | hint -> (pos, one.instead ^ hint))
    | found, _ -> found
  in
  let checked = if mistakes = [] then Result.map_error (List.map with_place) (Check.program ?helpers ?wanted ?on_call ?on_dropped ?on_unused ?on_untried ~packages ?rights ~file:path sources) else Error mistakes in
  keep_headers ();
  (* A package calls its own types as it writes them: Block, not markdown.Block. *)
  let own_words ((pos : pos), message) =
    match List.find_opt (fun (_, folder) -> String.starts_with ~prefix:folder pos.file) packages with
    | None -> (pos, message)
    | Some (package, _) ->
        let front = package ^ "." and n = String.length message in
        let k = String.length front in
        let is_there i = i + k < n && String.sub message i k = front && Spelling.is_upper message.[i + k] && (i = 0 || not (Spelling.is_name message.[i - 1] || message.[i - 1] = '.')) in
        let out = Buffer.create n in
        let rec go i = if i < n then if is_there i then go (i + k) else (Buffer.add_char out message.[i]; go (i + 1)) in
        go 0;
        (pos, Buffer.contents out)
  in
  let checked = if packages = [] then checked else Result.map_error (List.map own_words) checked in
  (checked, texts)
