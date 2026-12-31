(* Rewrites programs for the rule of notes/cases-with-types.md: a case is made with its type in front, Edge.Skip, and stands alone in a pattern.
   The names are looked up in the tables that the compiler has of each file, so a word in a text or a comment stays as it is. Function bodies are
   not checked, so programs with mistakes, as in test/refused/, are rewritten too.

   For a branch from before the rule: merge main first, then `dune build ./bench/with_types.exe` and
   `./limited ./_build/default/bench/with_types.exe FILE...` with the .tes files, the lists in test/ and the .md files of that branch, and `./check`.
   It can go once all branches are over.

     with_types.exe [--dry] FILE.tes ...   each with all files that it uses
     with_types.exe [--dry] FILE.txt ...   lists of small programs: == name, the program, -- what is said; the columns there move along
                                           a program with a message about a case written without its type is left as it is
     with_types.exe [--dry] FILE.md ...    the blocks between ```tessera and ```, if they compile by themselves
     with_types.exe [--dry] --library FILE

   Running it again changes nothing. *)

open Tessera
open Types
open Syntax
open Scope
open Type_names
open Declarations

let dry = ref false
let counts = Hashtbl.create 16
let seen = Hashtbl.create 1000
(* Files of several programs once. In a list each program is main.tes, so `place` has its name in there. *)
let place = ref ""
let count (pos : pos) what =
  if not (Hashtbl.mem seen (!place, pos)) then (
    Hashtbl.replace seen (!place, pos) ();
    Hashtbl.replace counts what (1 + Option.value ~default:0 (Hashtbl.find_opt counts what)))
let notes = ref []
let note (pos : pos) format = Printf.ksprintf (fun why -> notes := Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col why :: !notes) format

(* ---- all cases in a definition ---- *)

type found = Made of string * pos | Matched of string * pos

let in_definition d =
  let all = ref [] in
  let add one = all := one :: !all in
  let rec pattern p =
    match p.p with
    | PCase (name, parts) -> add (Matched (name, p.ppos)); List.iter pattern parts
    | PTuple parts | POr parts -> List.iter pattern parts
    | PRecord fields -> List.iter (fun (_, p) -> pattern p) fields
    | PArray (a, rest, b) -> List.iter pattern (a @ Option.to_list rest @ b)
    | PAny | PName _ | PInt _ | PText _ | PRune _ | PBool _ | PRange _ -> ()
  in
  let params = List.iter (fun param -> pattern param.name) in
  let rec expr e =
    (match e.e with
    | Name name when is_upper_name name -> add (Made (name, e.pos))
    | Lambda (names, _) -> params names
    | Match (_, arms) -> List.iter (fun (arm : arm) -> pattern arm.pattern) arms
    | Let (binding, _) -> pattern binding.target
    | For (p, _, _, _) | Is (_, p) -> pattern p
    | _ -> ());
    List.iter expr (inner e)
  in
  let condition c = expr c.test in
  let rec statement = function Assert (e, _) -> expr e | Bind b -> pattern b.target; expr b.value | Rounds (p, list, lines, _) -> pattern p; expr list; List.iter statement lines in
  (match d with
  | Function { params = names; promises; body; _ } ->
      params names;
      List.iter condition promises.requires;
      List.iter (fun (c, e) -> condition c; expr e) promises.validates;
      List.iter (function Always c -> condition c | Cases lines -> List.iter (fun (p, c) -> pattern p; condition c) lines) promises.ensures;
      expr body
  | Constant { value; _ } -> expr value
  | RecordType { defaults; _ } -> List.iter (fun (_, e) -> expr e) defaults
  | RowTest { rows; _ } -> List.iter (fun row -> List.iter expr row.arguments; expr row.expected) rows
  | BlockTest { body; _ } | Property { body; _ } -> List.iter statement body
  | CaseType _ | File _ | Package _ | Type_named _ | Offer _ | Alias _ -> ());
  List.sort_uniq compare !all

(* ---- what stands there instead ---- *)

let split_case name = match String.rindex_opt name '.' with Some i when is_upper_name (String.sub name 0 i) -> None | _ -> Some (split_name name)

let cases_of world key = match Hashtbl.find_opt world.table key with Some { shape = Cases all; _ } -> List.map (fun (name, _) -> snd (split_name name)) all | _ -> []

(* The types with this case, as this file writes them. *)
let types_of world ~library m own =
  let among types front = Hashtbl.fold (fun name key found -> if List.mem own (cases_of world key) then (front ^ name, key) :: found else found) types [] in
  match Hashtbl.find_opt world.files m with
  | Some (lazy other) -> among other.program.types (m ^ ".")
  | None -> ( match if library || m <> "" then [] else among world.program.types "" with [] -> List.filter (fun (name, _) -> library || not (has world.program "type" name)) (among world.library.types "") | found -> found)

(* What to take out at a place, and what to put there. *)
let edit world ~library found =
  let kind, name, (pos : pos) = match found with Made (name, pos) -> (`Made, name, pos) | Matched (name, pos) -> (`Matched, name, pos) in
  match split_case name with
  | None -> count pos (if kind = `Made then "made, had its type" else "matched, had its type"); None
  | Some (m, own) -> (
      let front = if m = "" then "" else m ^ "." in
      match (kind, types_of world ~library m own) with
      | `Matched, [] when m = "" -> count pos "matched, as before"; None
      | _, [] -> note pos "no type has the case %s" name; None
      | `Matched, _ -> if m = "" then (count pos "matched, as before"; None) else (count pos "matched, file taken out"; Some (pos, name, own))
      | `Made, all when List.mem_assoc own always_short && (let typ = List.assoc own always_short in List.mem (typ, typ) all) -> count pos "made, Some None Ok Err"; None
      | `Made, all when List.exists (fun (typ, key) -> typ = front ^ own && cases_of world key = [ own ]) all -> count pos "made, the only case, of the same name"; None
      | `Made, ([ (typ, _) ] as all) -> count pos (if List.length (cases_of world (snd (List.hd all))) = 1 then "made, gets its type: the only case, with another name" else "made, gets its type"); Some (pos, name, typ ^ "." ^ own)
      | `Made, all -> note pos "%s is a case of %s" name (String.concat " and " (List.map fst all)); None)

(* ---- texts ---- *)

(* The byte where a column begins: they count characters. *)
let byte line col =
  let rec go i left = if left <= 1 || i >= String.length line then i else go (i + 1 + (let rec more k = if i + 1 + k < String.length line && Char.code line.[i + 1 + k] land 0xC0 = 0x80 then more (k + 1) else k in more 0)) (left - 1) in
  go 0 col

(* From the right, so that the columns in front stay. *)
let apply text edits =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  List.iter
    (fun ((pos : pos), old, new_) ->
      let line = lines.(pos.line - 1) in
      let i = byte line pos.col and n = String.length old in
      if i + n <= String.length line && String.sub line i n = old then lines.(pos.line - 1) <- String.sub line 0 i ^ new_ ^ String.sub line (i + n) (String.length line - i - n)
      else note pos "%s does not stand here" old)
    (List.sort (fun ((a : pos), _, _) ((b : pos), _, _) -> compare (b.line, b.col) (a.line, a.col)) edits);
  String.concat "\n" (Array.to_list lines)

(* Where this column is afterwards. *)
let moved edits line col =
  List.fold_left (fun now ((pos : pos), old, new_) -> if pos.line = line && pos.col < col then now + String.length new_ - String.length old else now) col edits

(* ---- programs ---- *)

let new_world () =
  let some n = Hashtbl.create n in
  { table = some 64; library = new_names (); program = new_names (); offers = new_names (); sources = some 64; done_constants = some 64; open_constants = ref []; others = some 8; closed = some 16; file = ""; files = some 4;
    alone = some 4; below = some 16; below_names = some 16; owners = some 8; own_below = some 8; has_owners = some 8; has_firsts = some 8; reaches = Below.none (); seen_fields = ref None; all_fields = ref None; helpers = false }

let edits_of world ~library definitions = List.filter_map (edit world ~library) (List.concat_map in_definition definitions)

let library_edits text =
  let world = new_world () in
  List.iter (fun (name, n) -> Hashtbl.replace world.table name (declared (List.init n (fun _ -> "a")) Basic)) basic;
  let definitions = Parser.program ~library:true "library" text in
  declare world world.library ~library:true definitions;
  edits_of world ~library:true definitions

(* Path and edits of each file, as Check.check goes through them. *)
let program_edits ~read path text =
  let checked, _ = Lazy.force !Check.library_now in
  let { Files.sources; mistakes; _ } = Files.load ~package:Manifest.somewhere ~read path text in
  List.iter (fun ((pos : pos), why) -> note pos "%s" why) mistakes;
  let shared = { (new_world ()) with table = Hashtbl.copy checked.table; library = checked.library; sources = Hashtbl.copy checked.sources; done_constants = Hashtbl.copy checked.done_constants } in
  let failed = Hashtbl.create 4 and numbers = Hashtbl.create 64 and reaches = Hashtbl.create 64 in
  List.map
    (fun (source : Check.source) ->
      let world = { shared with file = source.name; program = new_names (); files = Hashtbl.create 4; own_below = Hashtbl.create 8; has_owners = Hashtbl.create 8; reaches = Below.start numbers source.name } in
      List.iter (fun other -> Option.iter (Below.use world.reaches) (Hashtbl.find_opt reaches other)) source.uses;
      Hashtbl.replace reaches source.name world.reaches;
      let alone (name, file) = (name, file, Hashtbl.find_opt (Lazy.force (Hashtbl.find world.others file)).program.types name) in
      let definitions = Lazy.force source.definitions in
      (* As there: nothing is looked up through a file with a mistake in its names. *)
      let fail pos why = Hashtbl.replace failed source.name (); note pos "%s" why in
      if List.exists (Hashtbl.mem failed) source.uses then fail { file = source.path; line = 0; col = 0 } "uses a file with a mistake"
      else (match declare ~alone:(List.map alone source.alone) world world.program ~library:false definitions with () -> () | exception Mistake (pos, why) -> fail pos why);
      Hashtbl.replace world.others source.name (Lazy.from_val world);
      (source.path, edits_of world ~library:false definitions))
    sources

let save path text = if not !dry then Build.write_file path text

let program path =
  match program_edits ~read:Build.try_read path (Build.read_file path) with
  | all -> List.iter (fun (path, edits) -> if edits <> [] then save path (apply (Build.read_file path) edits)) all
  | exception Mistake (pos, why) -> note pos "%s" why

(* `4:14: …` or `shapes.tes:4:14: …` *)
let said_at = Str.regexp "^\\(\\([a-z_0-9]+\\.tes\\):\\)?\\([0-9]+\\):\\([0-9]+\\)\\(:.*\\)$"

let block path lines =
  let is_said line = String.starts_with ~prefix:"-- " line in
  let rec split code = function line :: rest when not (is_said line) -> split (line :: code) rest | rest -> (List.rev code, rest) in
  let is_about_it line =
    let has words = try ignore (Str.search_forward (Str.regexp_string words) line 0); true with Not_found -> false in
    is_said line && List.exists has [ "with its type in front"; "the type of this value is"; "is a case; write" ]
  in
  match lines with
  | [] -> []
  | _ when List.exists is_about_it lines -> lines
  | name :: rest -> (
      let code, said = split [] rest in
      let files = Pieces.split (String.concat "\n" code) in
      let read path = Option.to_result ~none:"no such file" (List.assoc_opt path files) in
      let before = !notes in
      place := path ^ name;
      match program_edits ~read Pieces.main (snd (List.hd files)) with
      | exception Mistake (pos, why) -> note pos "%s, %s: %s" path name why; lines
      | all ->
          if !notes != before then note { file = path; line = 0; col = 0 } "that was in %s" name;
          let edits name = Option.value ~default:[] (List.assoc_opt name all) in
          let texts = List.mapi (fun i (name, text) -> (if i = 0 then "" else "=== " ^ name ^ "\n") ^ apply text (edits name)) files in
          let one line =
            if not (is_said line) then line else
            let words = String.sub line 3 (String.length line - 3) in
            if not (Str.string_match said_at words 0) then line
            else
              let file = try Str.matched_group 2 words with Not_found -> Pieces.main in
              let row = int_of_string (Str.matched_group 3 words) and col = int_of_string (Str.matched_group 4 words) and rest = Str.matched_group 5 words in
              Printf.sprintf "-- %s%d:%d%s" (if file = Pieces.main then "" else file ^ ":") row (moved (edits file) row col) rest
          in
          (name :: String.split_on_char '\n' (String.concat "" texts)) @ List.map one said)

let list path =
  let lines = String.split_on_char '\n' (Build.read_file path) in
  let rec blocks now = function
    | line :: rest when String.starts_with ~prefix:"== " line -> List.rev now :: blocks [ line ] rest
    | line :: rest -> blocks (line :: now) rest
    | [] -> [ List.rev now ]
  in
  match blocks [] lines with
  | [] -> ()
  | front :: all -> save path (String.concat "\n" (front @ List.concat_map (block path) all))

(* The blocks between ```tessera and ```. *)
let markdown path =
  let rec go n out block = function
    | line :: rest -> (
        match block with
        | None -> go (n + 1) (line :: out) (if line = "```tessera" then Some [] else None) rest
        | Some lines when line = "```" ->
            let text = String.concat "\n" (List.rev lines) in
            let start = n - List.length lines in
            place := Printf.sprintf "%s %d" path start;
            let before = !notes in
            let edited =
              match program_edits ~read:(fun _ -> Error "no such file") Pieces.main text with
              | all -> apply text (Option.value ~default:[] (List.assoc_opt Pieces.main all))
              | exception Mistake (pos, why) -> note pos "%s" why; text
            in
            if !notes != before then notes := Printf.sprintf "%s: that was in the block at line %d" path start :: !notes;
            go (n + 1) (line :: edited :: out) None rest
        | Some lines -> go (n + 1) out (Some (line :: lines)) rest)
    | [] -> List.rev out
  in
  save path (String.concat "\n" (go 1 [] None (String.split_on_char '\n' (Build.read_file path))))

let () =
  let paths = List.filter (fun word -> if word = "--dry" then dry := true; word <> "--dry") (List.tl (Array.to_list Sys.argv)) in
  (match paths with
  | [ "--library"; path ] -> let text = Build.read_file path in save path (apply text (library_edits text))
  | paths -> List.iter (fun path -> if Filename.check_suffix path ".txt" then list path else if Filename.check_suffix path ".md" then markdown path else program path) paths);
  List.iter print_endline (if List.exists (fun path -> Filename.check_suffix path ".md") paths then List.rev !notes else List.sort_uniq compare !notes);
  List.iter (fun (what, n) -> Printf.printf "%6d  %s\n" n what) (List.sort compare (List.of_seq (Hashtbl.to_seq counts)))
