(* Does tessera show name all who call a function, and nobody else? For each pub function of these packages it is given another name.
   Alone: then each definition breaks that says the old name, and these have to be the ones that show names, as text and as --json.
   Together with all places that show names: then the package has to check again, so no place is missing, not even a second one in the same definition.

   callers_say.exe FOLDER... *)

open Tessera
open Show

let keep = max_int
let new_name = "renamedByATest"

(* The name at this place or behind it on its line, changed. Columns count characters. *)
let renamed ?(new_name = new_name) name lines ((line, col) : int * int) =
  let text = lines.(line - 1) in
  let skipped = Array.sub (Letters.runes text) 0 (col - 1) in
  let from = String.length (String.concat "" (Array.to_list (Array.map Syntax.utf8 skipped))) in
  let n = String.length text and k = String.length name in
  let is_name i = i >= 0 && i < n && Spelling.is_name text.[i] in
  let rec go i =
    if i + k > n then false
    else if String.sub text i k = name && (not (i >= 5 && String.sub text (i - 5) 5 = "self." (* a file *))) && (not (is_name (i - 1))) && not (is_name (i + k)) then (
      lines.(line - 1) <- String.sub text 0 i ^ new_name ^ String.sub text (i + k) (n - i - k);
      true)
    else go (i + 1)
  in
  go from

(* The mistakes of the whole package if these files have other lines. *)
let mistakes_with t texts =
  let root = t.folder ^ "(all).tes" in
  let read path = if path = root then Ok "" else match Hashtbl.find_opt texts path with Some lines -> Ok (String.concat "\n" (Array.to_list lines)) | None -> Build.try_read path in
  let loaded = Files.load ~keep ~disk:{ Build.disk with read } ~also:t.files ~read root "" in
  if loaded.mistakes <> [] then loaded.mistakes
  else match Check.program ~packages:loaded.packages ?rights:loaded.rights ~file:root loaded.sources with Ok _ -> [] | Error mistakes -> mistakes

(* The mistakes of the whole package with these places changed, by the definition around each. *)
let broken t name places =
  let texts = Hashtbl.create 8 in
  let lines path = match Hashtbl.find_opt texts path with Some lines -> lines | None -> let lines = Array.copy (source t (Hashtbl.find t.names path)).lines in Hashtbl.replace texts path lines; lines in
  (* From the right, so that the columns of the others stay. *)
  let places = List.sort (fun a b -> compare b a) (List.sort_uniq compare places) in
  let lost = List.filter (fun (path, line, col) -> not (renamed name (lines path) (line, col))) places in
  (lost, mistakes_with t texts)

let by t (at : Syntax.pos) =
  match List.find_opt (fun (_, _, (offer : Syntax.pos)) -> offer.line = at.line && at.file = t.folder ^ "lib.tes") (offers_of t) with
  | Some _ -> Printf.sprintf "%s:%d" at.file at.line
  | None -> ( match holder t at with Some item -> Printf.sprintf "%s:%d" item.path item.first | None -> Printf.sprintf "%s:%d" at.file at.line)

(* What the answer says, from outside: the places in its text, and in its JSON. *)
let places_in_json text =
  let found = ref [] in
  let one = Str.regexp "{\"file\": \"\\([^\"]*\\)\", \"line\": \\([0-9]+\\), \"\\(in\\|test\\)\":" in
  let rec go from = match Str.search_forward one text from with
    | at -> found := (Str.matched_group 1 text, int_of_string (Str.matched_group 2 text)) :: !found; go (at + 1)
    | exception Not_found -> ()
  in
  go 0;
  List.sort_uniq compare !found

let places_in_text path text =
  let behind = ref false in
  let place = Str.regexp "^# \\([^ :]*\\):\\([0-9]+\\) " and offered = Str.regexp "^# offered in \\([^ :]*\\):\\([0-9]+\\);" in
  let one line =
    let found () = Some ((match Str.matched_group 1 line with "" -> path | other -> other), int_of_string (Str.matched_group 2 line)) in
    if Str.string_match offered line 0 then found ()
    else if String.starts_with ~prefix:"# called at" line || line = "# tests" then (behind := true; None)
    else if line = "" then (behind := false; None)
    else if !behind && Str.string_match place line 0 then found ()
    else None
  in
  List.sort_uniq compare (List.filter_map one (String.split_on_char '\n' text))

let check_one t item =
  let name = snd (Common.split_name item.own) and id = id_of item in
  let found = answer t item in
  let lib = List.filter_map (fun (file, own, (at : Syntax.pos)) -> if Option.fold ~none:false ~some:(fun file -> file ^ "/" ^ own = id) file then Some (at.file, at.line, at.col) else None) (offers_of t) in
  let own = (item.path, item.first, 1) in
  let used = List.filter_map (fun one -> if one.id = id && not one.made then Some one.at else None) (references t) in
  (* The name stands above the rows of its test, not in them. *)
  let rows, code = List.partition (fun at -> match holder t at with Some { d = RowTest { name; _ }; file; _ } -> file = item.file && name = item.own | _ -> false) used in
  let headers = List.filter_map (fun at -> Option.map (fun (test : item) -> (test.path, test.first, 1)) (holder t at)) rows in
  (* In a row can stand another call of the same function. *)
  let rows = List.filter_map (fun (at : Syntax.pos) -> let lines = Array.copy (source t (Hashtbl.find t.names at.file)).lines in if renamed name lines (at.line, at.col) then Some (at.file, at.line, at.col) else None) rows in
  let places = List.map (fun (at : Syntax.pos) -> (at.file, at.line, at.col)) code @ headers @ rows @ lib in
  let complaints = ref [] in
  let say format = Printf.ksprintf (fun text -> complaints := text :: !complaints) format in
  let words list = String.concat ", " (List.map (fun (path, line) -> Printf.sprintf "%s:%d" path line) list) in
  let shown = List.sort_uniq compare (List.map (fun (one : place) -> (one.path, one.line)) (found.callers @ found.tests @ if lib = [] then [] else Option.to_list found.offered)) in
  let in_json = places_in_json (json ~all:true found) and in_text = places_in_text item.path (show ~all:true found) in
  let offered_here = if lib = [] then Option.to_list (Option.map (fun (one : place) -> (one.path, one.line)) found.offered) else [] in
  let without = List.filter (fun one -> not (List.mem one offered_here && not (List.mem one shown))) in
  if without in_json <> shown then say "--json names %s, not %s" (words in_json) (words shown);
  if without in_text <> shown then say "the text names %s, not %s" (words in_text) (words shown);
  (* Behind a wrong offer nothing of lib.tes is looked at. *)
  let mistakes = snd (broken t name [ own ]) @ if lib = [] then [] else snd (broken t name (own :: lib)) in
  let broken_by = List.sort_uniq compare (List.map (fun (at, _) -> by t at) mistakes) in
  let shown_by = List.sort_uniq compare (List.map (fun (path, line) -> by t { Syntax.file = path; line; col = 1 }) shown) in
  let only a b = String.concat ", " (List.filter (fun one -> not (List.mem one b)) a) in
  (* Its own body breaks at its first mistake too, if it calls itself. *)
  if broken_by <> shown_by then say "breaks, but is not shown: [%s]; shown, but does not break: [%s]" (only broken_by shown_by) (only shown_by broken_by);
  let lost, left = broken t name (own :: places) in
  if lost <> [] then say "the name does not stand at %s" (String.concat ", " (List.map (fun (path, line, col) -> Printf.sprintf "%s:%d:%d" path line col) lost));
  List.iteri (fun i ((at : Syntax.pos), why) -> if i < 3 then say "with all places changed: %s:%d:%d: %s" at.file at.line at.col why) left;
  (List.length shown, List.map (fun why -> Printf.sprintf "%s:%d %s: %s" item.path item.first item.own why) (List.rev !complaints))

(* Who makes a value of a type. A record gets one more field: then all break that write one out, and nobody else but patterns; ⟨..old, n: 1⟩ stays good.
   A case gets another name: then all break that make it or ask for it. *)
let check_type t item =
  let changed change =
    let lines = Array.copy (source t item.file).lines in
    change lines;
    let texts = Hashtbl.create 1 in
    Hashtbl.replace texts item.path lines;
    List.map (fun (at, _) -> by t at) (mistakes_with t texts)
  in
  let one_more lines =
    let rec go n = match Str.search_forward (Str.regexp_string "⟨") lines.(n) 0 with
      | at -> let k = at + String.length "⟨" and line = lines.(n) in lines.(n) <- String.sub line 0 k ^ new_name ^ ": I64, " ^ String.sub line k (String.length line - k)
      | exception Not_found -> go (n + 1)
    in
    go (item.first - 1)
  in
  let broken = match item.d with
    | RecordType _ -> changed one_more
    | CaseType { cases; _ } -> List.concat_map (fun (one : Syntax.variants) -> changed (fun lines -> ignore (renamed ~new_name:"RenamedByATest" one.case lines (one.cpos.line, one.cpos.col)))) cases
    | _ -> []
  in
  let own = Printf.sprintf "%s:%d" item.path item.first in
  let broken = List.filter (fun one -> one <> own) (List.sort_uniq compare broken) in
  let found = answer t item in
  let shown = List.sort_uniq compare (List.map (fun (one : place) -> by t { Syntax.file = one.path; line = one.line; col = 1 }) (found.makers @ found.tests)) in
  let item_at place =
    match List.rev (String.split_on_char ':' place) with
    | line :: path -> around (source t (Hashtbl.find t.names (String.concat ":" (List.rev path)))) (int_of_string line)
    | [] -> None
  in
  let text_at place = Option.fold ~none:"" ~some:(fun (other : item) -> String.concat "\n" (List.init (other.last - other.first + 1) (fun i -> line_of (source t other.file) (other.first + i)))) (item_at place) in
  let is_spread place = match Str.search_forward (Str.regexp "⟨[ \n]*\\.\\.") (text_at place) 0 with _ -> true | exception Not_found -> false in
  (* The mistake in a constant is said where that stands, and who uses it is not looked at any further. *)
  let bad_constants = List.filter_map (fun place -> match item_at place with Some ({ d = Constant _; _ } as other) -> Some (id_of other) | _ -> None) broken in
  let stops_before place = List.exists (fun one -> List.mem one.id bad_constants && by t one.at = place) (references t) in
  (* A pattern with these fields or this case, or a case behind `is`. *)
  let rec is_apart (p : Syntax.pattern) =
    match (p.p, item.d) with
    | PRecord fields, RecordType { fields = own; _ } -> List.for_all (fun (name, _) -> List.mem_assoc name own) fields || List.exists (fun (_, p) -> is_apart p) fields
    | PRecord fields, _ -> List.exists (fun (_, p) -> is_apart p) fields
    | PCase (name, parts), CaseType { cases; _ } -> List.exists (fun (one : Syntax.variants) -> one.case = snd (Common.split_name name)) cases || List.exists is_apart parts
    | (PCase (_, parts) | PTuple parts | POr parts), _ -> List.exists is_apart parts
    | PArray (a, rest, b), _ -> List.exists is_apart (a @ Option.to_list rest @ b)
    | _ -> false
  in
  let takes_apart place =
    let of_params = List.exists (fun (one : Syntax.param) -> is_apart one.name) in
    let in_expr (e : Syntax.expr) =
      match e.e with
      | Lambda (params, _) -> of_params params
      | Match (_, arms) -> List.exists (fun (arm : Syntax.arm) -> is_apart arm.pattern) arms
      | Let ({ target; _ }, _) | Is (_, target) | For (target, _, _, _) -> is_apart target
      | _ -> false
    in
    let rec in_statement = function
      | Syntax.Assert (e, _) -> List.exists in_expr (inside e)
      | Bind { target; value; _ } -> is_apart target || List.exists in_expr (inside value)
      | Rounds (p, e, body, _) -> is_apart p || List.exists in_expr (inside e) || List.exists in_statement body
    in
    match item_at place with
    | Some { d = Function { params; body; _ }; _ } -> of_params params || List.exists in_expr (inside body)
    | Some { d = Constant { value; _ }; _ } -> List.exists in_expr (inside value)
    | Some { d = BlockTest { body; _ } | Property { body; _ }; _ } -> List.exists in_statement body
    | _ -> false
  in
  let missing = List.filter (fun one -> not (List.mem one shown || takes_apart one)) broken in
  let too_many = List.filter (fun one -> not (List.mem one broken || is_spread one || stops_before one)) shown in
  let say words = function [] -> [] | all -> [ Printf.sprintf "%s %s: %s %s" own item.own words (String.concat ", " all) ] in
  (List.length shown, say "breaks, but show does not name it:" missing @ say "show names it, but it does not break:" too_many)

let types t = List.concat_map (fun file -> List.filter (fun item -> match item.d with RecordType _ | CaseType _ -> true | _ -> false) (Array.to_list (source t file).items)) t.files

let functions t =
  let is_one item = match item.d with Function { pub = true; _ } -> let name = snd (Common.split_name item.own) in Spelling.is_name name.[0] && not (List.mem name [ "main"; "toJson"; "fromJson"; "toText"; "make" ]) | _ -> false in
  List.concat_map (fun file -> List.filter is_one (Array.to_list (source t file).items)) t.files

(* Can the text of each definition be pasted: is it the same definition alone? What stands below a type has another name at the left edge, so of that only that it is one. *)
let not_pasted t =
  let one file =
    let source = source t file in
    let read text = List.filter (fun d -> own_name d <> None) (Parser.program ~placed:false ~packages:(List.map fst t.packages) "" text) in
    let wanted = read (String.concat "\n" (Array.to_list source.lines)) in
    let differs (item : item) d =
      (* + 0 "" below a type *)
      if Syntax.is_unnamed (snd (Common.split_name item.own)) then None else
      let text = snd (text_of_item t item) in
      let left line = String.sub line (min item.indent (String.length line)) (String.length line - min item.indent (String.length line)) in
      match read (String.concat "\n" (List.map left (String.split_on_char '\n' text))) with
      | [ found ] -> if found = d || item.indent > 0 then None else Some "it is another one"
      | all -> Some (Printf.sprintf "these are %d definitions" (List.length all))
      | exception Syntax.Mistake (at, why) -> Some (Printf.sprintf "%d:%d: %s" at.line at.col why)
    in
    List.concat (List.map2 (fun item d -> match differs item d with Some why -> [ Printf.sprintf "%s:%d %s cannot be pasted: %s" item.path item.first item.own why ] | None -> []) (Array.to_list source.items) wanted)
  in
  List.concat_map one t.files

(* What show says of all names with nothing that is kept, and what is wrong with that if it is used. *)
let when_kept file =
  let _, t = load ~keep ~disk:Build.disk file in
  let names = List.sort_uniq compare (List.concat_map (fun one -> Array.to_list (listed t one).names) t.files) in
  let wanted = String.concat "\n" (List.map (fun name -> snd (said t ~all:true ~as_json:false ~file:None name)) names) in
  fun () ->
    let found = snd (answers ~all:true ~keep:0 ~disk:Build.disk ~file:None names) in
    let rec first a b = match (a, b) with a :: x, b :: y when a = b -> first x y | a, b -> "with what is kept: " ^ String.concat "\n" (List.take 5 b) ^ "\nand without: " ^ String.concat "\n" (List.take 5 a) in
    if found = wanted then [] else [ first (String.split_on_char '\n' wanted) (String.split_on_char '\n' found) ]

(* How many functions and places, and what is wrong. *)
let package folder =
  let _, t = load ~keep ~disk:Build.disk (Some folder) in
  if t.program = None || t.dark <> [] then (0, 0, [ folder ^ ": it does not check" ])
  else
    let results = List.map (check_one t) (functions t) @ List.map (check_type t) (types t) in
    (List.length results, List.fold_left (fun sum (n, _) -> sum + n) 0 results, not_pasted t @ List.concat_map snd results)
