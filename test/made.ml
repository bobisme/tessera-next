(* What a program makes, exactly: how many objects, texts and arrays, where, how large, and what becomes of them. See notes/allocations.md.

     ./check made FILE [--json] [--rows N] [-- WORDS] < INPUT

   Clif puts calls into such a program that count (Clif, "for made.ml"), and the runtime is another one, built with the feature `count`
   (backend/runtime/src/count.rs). Up to there it is compiled as always, so it makes the same objects as the ordinary program. *)

open Tessera

(* ---- to a program that counts, and its numbers ---- *)

let kinds = [| "object"; "text"; "array"; "items" |] (* as in memory.rs *)

(* The fates of count.rs. *)
let kept = 0
let shared = 1
let through = 2
let passed = 3
let at_once = 4
let returned = 5
let here = 6

type site = {
  site : Clif.site;
  made : int array; (* in new memory, by kind *)
  bytes : int array;
  freed : int array;
  again : int; (* in the memory of another one *)
  borrowed : int; (* of those, where that other one could be saved *)
  borrowed_saved : int; (* and they themselves too *)
  fresh : int array; (* by fate: those in new memory *)
  reused : int array;
  inner : int array; (* those of both that were part of another object that was taken apart *)
  copies : int;
  moves : int;
  resized : int;
  dups : int;
  drops : int;
  last_drops : int;
  unexplained : int;
  runs : int; (* how often the program came by here *)
  appended : int; (* all items of an array behind those of another one, so often *)
}

type work = { name : string; dups : int; static_dups : int; drops : int; static_drops : int; last_drops : int; opens : int; alone : int }
type counts = { sites : site list; users : (string * int * int) list; (* function, site, how many *) works : work list; runtime : int * int; program : Typed.program;
  lines : (Clif.site * Syntax.pos * (int * int * int * int)) list (* for the function that was asked for, by its lines: as in count.rs *) }

(* Beside the usual one: ./check builds it. *)
let runtime_folder = "count/release"

let link code target =
  let backend = Lazy.force Build.backend in
  let own name = Filename.concat (Filename.concat (Filename.dirname backend) runtime_folder) name in
  let here word = let name = Filename.basename word in if List.mem name Build.for_the_linker then own name else word in
  List.iter (fun name -> if not (Sys.file_exists (own name)) then raise (Build.Failed (own name ^ " is missing; ./check made builds it"))) Build.for_the_linker;
  Build.write_file (target ^ ".clif") code;
  List.iter
    (fun (what, program, words) -> Build.must what program (List.map here words))
    (Build.commands ~backend target);
  Sys.remove (target ^ ".clif");
  Sys.remove (target ^ ".o")

(* The same program without the lengths and limits in its types. Index [n] is none then. *)
let without_lengths text =
  let cut pattern text = Str.global_replace (Str.regexp pattern) "\\1" text in
  cut "\\(I64\\)\\[[^]]*\\]" text |> cut "\\([A-Z][A-Za-z0-9]*\\) \\[[^]]*\\]"

(* `show`, a lambda, or `what is owed to f` belong to the function in whose name they stand. What is derived from a type belongs to nobody. *)
let is_library (program : Typed.program) name =
  let without prefix name = if String.starts_with ~prefix name then String.sub name (String.length prefix) (String.length name - String.length prefix) else name in
  let name = without "the body of " (without "what is owed to " name) in
  let cut = List.filter_map (String.index_opt name) [ '<'; ',' ] in
  let id = String.sub name 0 (List.fold_left min (String.length name) cut) in
  let id = if String.ends_with ~suffix:" as a value" id then String.sub id 0 (String.length id - 11) else id in
  String.starts_with ~prefix:"the " id || Typed.of_library program.functions id

exception Stopped of string

(* Built once, and then for any number of inputs. The second function takes it away. With `told` each run can be asked from which lines of one function it
   came to each site. *)
let counter ?told (program : Typed.program) =
  let counting = Clif.counting ?around:(Option.map (fun (told : Core.told) -> told.around) told) (is_library program) in
  Core.told := told;
  let code = Fun.protect ~finally:(fun () -> Core.told := None) (fun () -> Clif.program ~counting (Lower.run program)) in
  let folder = Leftovers.folder "made" in
  let target = Filename.concat folder "program" and numbers = Filename.concat folder "counts" in
  link code target;
  let functions = Array.of_list (List.rev counting.counted_list) in
  let run ?asked input words =
    Unix.putenv "TESSERA_COUNTS" (Printf.sprintf "%d %d %s" counting.site_count (Array.length functions) numbers);
    let owner = Option.bind asked (Hashtbl.find_opt counting.owners) in
    Unix.putenv "TESSERA_ASKED" (Printf.sprintf "%d %d" (if owner = None then 0 else Hashtbl.length counting.places) (Option.value owner ~default:0));
    let result = Build.execute ~input target words in
    let text = Build.try_read numbers in
    if Sys.file_exists numbers then Sys.remove numbers;
    let unknown = { Clif.func = "the runtime"; op = ""; mark = Core.nowhere; words = 0 } in
    let places = Array.of_list (unknown :: List.rev counting.sites) in
    let found = { sites = []; users = []; works = []; runtime = (0, 0); program; lines = [] } in
    let positions = Array.make (1 + Hashtbl.length counting.places) Core.nowhere.pos in
    Hashtbl.iter (fun pos i -> positions.(i) <- pos) counting.places;
    let line found text =
      match String.split_on_char ' ' text with
      | "site" :: i :: numbers ->
          let n = Array.of_list (List.map int_of_string numbers) in
          let part from count = Array.sub n from count in
          let site =
            {
              site = places.(int_of_string i);
              made = part 0 4; bytes = part 4 4; freed = part 8 4;
              again = n.(12); borrowed = n.(13); borrowed_saved = n.(14);
              fresh = part 15 7; reused = part 22 7; inner = part 29 7;
              copies = n.(36); moves = n.(37); resized = n.(38);
              dups = n.(39); drops = n.(40); last_drops = n.(41); unexplained = n.(42); runs = n.(43); appended = n.(44);
            }
          in
          { found with sites = site :: found.sites }
      | [ "at"; i; j; runs; copies; made; appended ] ->
          let n = int_of_string in
          { found with lines = (places.(n i), positions.(n j), (n runs, n copies, n made, n appended)) :: found.lines }
      | [ "for"; i; j; n ] -> { found with users = (functions.(int_of_string j), int_of_string i, int_of_string n) :: found.users }
      | "function" :: i :: numbers -> (
          match List.map int_of_string numbers with
          | [ dups; static_dups; drops; static_drops; last_drops; opens; alone ] ->
              { found with works = { name = functions.(int_of_string i); dups; static_dups; drops; static_drops; last_drops; opens; alone } :: found.works }
          | _ -> assert false)
      | [ "runtime"; _; dups; drops ] -> { found with runtime = (int_of_string dups, int_of_string drops) }
      | _ -> found
    in
    match text with
    | Ok text when String.ends_with ~suffix:"end 0\n" text -> (List.fold_left line found (String.split_on_char '\n' text), places, result)
    | _ -> raise (Stopped (Printf.sprintf "the program did not reach its end, so there are no counts (code %d):\n%s" result.code result.err))
  in
  (run, fun () -> Sys.remove target; Sys.rmdir folder)

let count ?(input = "") ?(words = []) program =
  let run, away = counter program in
  Fun.protect ~finally:away (fun () -> run input words)

(* ---- added up ---- *)

let sum = Array.fold_left ( + ) 0
let could n = n.(here) + n.(returned)

(* What the numbers owe each other, whatever the program does. None: they do. An object that has been nowhere else dies in the call that made it; no more
   objects die than were made, and all memory that is taken is given back or still in use. *)
let contradiction (found : counts) =
  let all f = List.fold_left (fun n s -> n + f s) 0 found.sites in
  let made = all (fun s -> s.made.(0)) and again = all (fun s -> s.again) in
  let died = all (fun s -> sum s.fresh + sum s.reused) and freed = all (fun s -> s.freed.(0)) in
  let alive = made + again - died in
  if all (fun s -> s.unexplained) > 0 then Some "an object that has been nowhere died in another call than the one that made it"
  (* Memory goes from a dead object to the next one, or back. *)
  else if made - freed <> alive then Some (Printf.sprintf "%d objects are still there, but the memory of %d" alive (made - freed))
  else if List.exists (fun s -> sum s.fresh > s.made.(0) || sum s.reused > s.again || s.borrowed > s.again) found.sites then Some "more objects died than were made"
  else None

(* Objects are named by what they are in the program; texts and arrays by what they are in memory. *)
let kind_of (program : Typed.program) (site : Clif.site) =
  match (site.op, site.mark.what) with
  | "function", _ -> "function with values"
  | "object", ("tuple" | "Option" | "Result" | "Dict" | "Set" as what) -> what
  | "object", name when name <> "" -> (
      match Hashtbl.find_opt program.types name with Some { Types.shape = Types.Record _; _ } -> "record" | _ -> "other case")
  | "object", _ -> "other object"
  | _ -> "pair by the runtime"

(* One row: a kind, or a place. For texts and arrays only `made`, `bytes` and `freed` say something. *)
type row = {
  kind : string;
  what : string;
  where : string;
  words : int;
  count : int; (* in new memory *)
  size : int;
  given_back : int;
  in_place : int;
  fates : int array;
  parts : int; (* of what could be saved: was part of another object *)
  saved : int; (* how many allocations fewer: those that could be saved, without the memory that others use again now *)
  dup : int;
  drop : int;
  copied : int;
  moved : int;
  resizes : int;
}

let empty = { kind = ""; what = ""; where = ""; words = 0; count = 0; size = 0; given_back = 0; in_place = 0; fates = Array.make 7 0; parts = 0; saved = 0; dup = 0; drop = 0; copied = 0; moved = 0; resizes = 0 }

let add a b =
  {
    a with
    words = max a.words b.words; count = a.count + b.count; size = a.size + b.size; given_back = a.given_back + b.given_back; in_place = a.in_place + b.in_place;
    fates = Array.map2 ( + ) a.fates b.fates; parts = a.parts + b.parts; saved = a.saved + b.saved; dup = a.dup + b.dup; drop = a.drop + b.drop;
    copied = a.copied + b.copied; moved = a.moved + b.moved; resizes = a.resizes + b.resizes;
  }

(* Shorter: types of one copy of a function say little here. *)
let short name =
  (* The numbers of lambdas change with every other one. *)
  let name = Str.global_replace (Str.regexp " #[0-9]+") "" name and is_made_here = String.contains name ',' && String.contains name '#' in
  match String.index_opt name '<' with
  | Some i when i > 0 ->
      let is_joined = try ignore (Str.search_forward (Str.regexp_string ", joined") name i); true with Not_found -> false in
      String.sub name 0 i ^ (if is_joined then ", joined" else if is_made_here then ", a lambda" else "")
  | _ -> name

let where_of (site : Clif.site) =
  let pos = site.mark.pos in
  if pos.line = 0 then short site.func else Printf.sprintf "%s:%d" (Filename.basename pos.file) pos.line

let rows (found : counts) =
  List.concat_map
    (fun s ->
      let kind = kind_of found.program s.site and where = where_of s.site in
      let whole = { empty with kind; what = (if s.site.mark.what = "" then s.site.op else s.site.mark.what); where; words = s.site.words } in
      let of_kind k = { whole with count = s.made.(k); size = s.bytes.(k); given_back = s.freed.(k) } in
      let objects =
        {
          (of_kind 0) with
          in_place = s.again;
          fates = Array.map2 ( + ) s.fresh s.reused;
          parts = could s.inner;
          saved = could s.fresh - (s.borrowed - s.borrowed_saved);
          dup = s.dups;
          drop = s.drops;
        }
      in
      let others =
        List.filter_map
          (fun k ->
            let row = { (of_kind k) with kind = kinds.(k) } in
            let row = if k = 3 then { row with copied = s.copies; moved = s.moves; resizes = s.resized } else row in
            if row.count + row.copied + row.moved + row.resizes = 0 then None else Some row)
          [ 1; 2; 3 ]
      in
      if objects.count + objects.in_place = 0 then others else objects :: others)
    found.sites

(* Rows with the same key, added up; the largest first. *)
let grouped key by rows =
  let groups = Hashtbl.create 64 in
  List.iter (fun row -> let k = key row in Hashtbl.replace groups k (match Hashtbl.find_opt groups k with Some old -> add old row | None -> row)) rows;
  List.sort (fun (k, a) (l, b) -> match compare (by b) (by a) with 0 -> compare k l | order -> order) (List.of_seq (Hashtbl.to_seq groups))

let total rows = List.fold_left add empty rows
let made_by_program row = row.count + row.in_place

(* How often something could be saved: an object with the parts that are taken apart along with it is one. *)
let chances row = could row.fates - row.parts

(* `Ok((value, state))` in one row: at a place where some objects could be saved only as parts, and exactly one other, that one has them. If the parts were made
   elsewhere, they keep their row, with 0 in the first column. *)
let with_parts rows =
  let places = List.sort_uniq compare (List.map (fun row -> row.where) rows) in
  List.concat_map
    (fun where ->
      let inner, outer = List.partition (fun row -> chances row = 0) (List.map snd (grouped (fun row -> row.what) (fun row -> could row.fates) (List.filter (fun row -> row.where = where) rows))) in
      match outer with
      | [ one ] when inner <> [] -> [ { (List.fold_left add one inner) with what = String.concat " + " (List.map (fun row -> row.what) (one :: inner)) } ]
      | _ -> outer @ inner)
    places

(* ---- for reading ---- *)

let number n =
  let digits = string_of_int (abs n) in
  let length = String.length digits in
  let grouped = String.concat "" (List.init length (fun i -> (if i > 0 && (length - i) mod 3 = 0 then "," else "") ^ String.make 1 digits.[i])) in
  if n < 0 then "-" ^ grouped else grouped

let width text = String.fold_left (fun n c -> if Char.code c land 0xC0 = 0x80 then n else n + 1) 0 text

let table header lines =
  let widths = List.mapi (fun i _ -> List.fold_left (fun w line -> max w (width (List.nth line i))) 0 (header :: lines)) header in
  let line cells =
    String.concat "  " (List.mapi (fun i cell -> let space = String.make (List.nth widths i - width cell) ' ' in if i = 0 then cell ^ space else space ^ cell) cells)
  in
  String.concat "\n" (List.map line (header :: lines)) ^ "\n"

let numbers row = List.map number [ chances row; row.count; row.size; row.in_place; row.given_back; row.fates.(here); row.fates.(returned); row.parts; row.saved; row.fates.(at_once); row.fates.(passed); row.fates.(through); row.fates.(shared); row.fates.(kept) ]
let titles = [ "could"; "new"; "bytes"; "in place"; "freed"; "here"; "returned"; "parts"; "saved"; "at once"; "passed"; "through"; "shared"; "kept" ]

let show ?(count = 20) (found, places) =
  let out = Buffer.create 4096 in
  let say format = Printf.bprintf out format in
  let rows = rows found in
  let by_kind = grouped (fun row -> row.kind) made_by_program rows in
  let named (name, row) = name :: numbers row in
  say "%s\n" (table ("what" :: titles) (List.map named by_kind @ [ "all" :: numbers (total rows) ]));
  let works f = List.fold_left (fun n work -> n + f work) 0 found.works in
  say "dup %s, and %s of what stands in the program; %s by the runtime\n" (number (works (fun w -> w.dups))) (number (works (fun w -> w.static_dups))) (number (fst found.runtime));
  say "drop %s, of them %s free; %s of what stands in the program; %s by the runtime\n" (number (works (fun w -> w.drops))) (number (works (fun w -> w.last_drops)))
    (number (works (fun w -> w.static_drops))) (number (snd found.runtime));
  say "taken apart %s, of them %s by the only holder\n" (number (works (fun w -> w.opens))) (number (works (fun w -> w.alone)));
  let all = total rows in
  say "arrays copied %s, moved to grow %s, grown by the system %s\n\n" (number all.copied) (number all.moved) (number all.resizes);
  let objects = List.filter (fun row -> could row.fates > 0) rows in
  let places_of rows = grouped (fun row -> row.where ^ " " ^ row.what) chances (with_parts rows) in
  say "%s\n" (table ("could be saved" :: titles) (List.map named (List.take count (places_of objects))));
  let given = List.filter (fun row -> row.fates.(at_once) > 0) rows in
  say "%s\n" (table ("passed, but taken apart at once" :: titles) (List.map named (List.take count (grouped (fun row -> row.where ^ " " ^ row.what) (fun row -> row.fates.(at_once)) given))));
  let lost = List.filter (fun row -> made_by_program row > could row.fates && not (Array.mem row.kind kinds)) rows in
  say "%s\n" (table ("could not" :: titles) (List.map named (List.take count (grouped (fun row -> row.where ^ " " ^ row.what) (fun row -> made_by_program row - could row.fates) lost))));
  let users =
    List.filter_map (fun (name, i, n) -> let site : Clif.site = places.(i) in if kind_of found.program site = "pair by the runtime" then Some { empty with where = Printf.sprintf "%s: %s" (short name) site.op; count = n } else None) found.users
  in
  say "%s" (table [ "texts and arrays, with their items, for"; "new" ] (List.map (fun (name, row) -> [ name; number row.count ]) (List.take count (grouped (fun row -> row.where) (fun row -> row.count) users))));
  Buffer.contents out

(* ---- for programs ---- *)

let json (found : counts) =
  let text s = Syntax.quoted s in
  let field (name, value) = text name ^ ": " ^ value in
  let record fields = "{" ^ String.concat ", " (List.map field fields) ^ "}" in
  let list items = "[\n  " ^ String.concat ",\n  " items ^ "\n]" in
  let n = string_of_int in
  let of_row row =
    record
      [
        ("place", text row.where); ("kind", text row.kind); ("type", text row.what); ("words", n row.words); ("new", n row.count); ("bytes", n row.size); ("inPlace", n row.in_place);
        ("freed", n row.given_back); ("here", n row.fates.(here)); ("returned", n row.fates.(returned)); ("parts", n row.parts); ("saved", n row.saved);
        ("passedAndTakenApartAtOnce", n row.fates.(at_once)); ("passed", n row.fates.(passed)); ("throughFunctionValue", n row.fates.(through)); ("shared", n row.fates.(shared)); ("kept", n row.fates.(kept)); ("dups", n row.dup);
        ("drops", n row.drop); ("copied", n row.copied); ("moved", n row.moved); ("resized", n row.resizes);
      ]
  in
  let of_work w =
    record
      [
        ("function", text w.name); ("dups", n w.dups); ("staticDups", n w.static_dups); ("drops", n w.drops); ("staticDrops", n w.static_drops); ("dropsThatFree", n w.last_drops);
        ("opened", n w.opens); ("openedAlone", n w.alone);
      ]
  in
  let places = List.map snd (grouped (fun row -> (row.where, row.kind, row.what)) made_by_program (rows found)) in
  record [ ("places", list (List.map of_row places)); ("functions", list (List.map of_work found.works)); ("runtimeDups", n (fst found.runtime)); ("runtimeDrops", n (snd found.runtime)) ] ^ "\n"
