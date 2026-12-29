(* Does tessera test ever leave out a test whose result has changed? ./check affected SEED COUNT

   Takes the programs of this repository and random ones, changes one place in each round, in the program or in the library, and works
   out the keys of all tests (unchanged.ml) and what the evaluator says to each. The evaluator knows nothing of the code that the keys
   are made of. Two tests with the same key must have the same result, in all rounds of all programs. So a round is checked
   against everything that came before it and not only against the program it was made from.

   At the end it says how many tests would run although their result is the same. That is the price. *)

open Tessera

type source = { main : string; files : (string * string) list (* path and text; the library is "library" *) }

(* The folder of this program in _build. It runs in test/. *)
let here = Filename.dirname Sys.executable_name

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

let new_import source =
  let one = pick own in
  let folder = Filename.dirname source.main in
  let extra = Filename.concat folder "extra_file.tes" in
  Option.map
    (fun changed -> { changed with files = (extra, "pub " ^ one ^ "\n") :: changed.files })
    (in_file source (fun text -> Some (Printf.sprintf "use self.extra_file (%s)\n%s" (name_of one) text)))

let in_library source change =
  Option.map (fun text -> { source with files = ("library", text) :: List.remove_assoc "library" source.files }) (change (List.assoc "library" source.files))

(* Name, how often, and the change. The first three change nothing, so that no test may run. *)
let changes =
  [
    ("a comment", 1, fun s -> in_file s comment);
    ("a parameter with another name", 1, fun s -> in_file s rename);
    ("something that nobody uses", 1, fun s -> in_file s unrelated);
    ("one piece", 5, fun s -> in_file s change_piece);
    ("a type, a word, a default, a condition", 5, fun s -> in_file s (change_piece ~where:special));
    ("a constant", 6, fun s -> in_file s (fun text -> match constant_lines text with [] -> None | lines -> change_piece ~where:[ pick lines ] text));
    ("another file", 3, fun s -> other_file s change_piece);
    ("the order of two parts", 3, fun s -> in_file s swap_parts);
    ("a line less", 2, fun s -> in_file s drop_line);
    ("one more requires", 1, fun s -> in_file s add_condition);
    ("the order of definitions", 1, fun s -> in_file s definitions_swapped);
    ("one's own function with a name of the library", 2, fun s -> in_file s (fun text -> Some (behind text (pick own))));
    ("a new import", 2, new_import);
    ("the library", 5, fun s -> in_library s change_piece);
    ("the order in the library", 1, fun s -> in_library s swap_parts);
  ]

(* ---- one round, in a process of its own ---- *)

type result = { key : string option; said : string }

let checked source =
  let read path = Option.to_result ~none:"no such file" (List.assoc_opt path source.files) in
  match Files.program ~read source.main (List.assoc source.main source.files) with
  | Ok program, _ -> Some program
  | Error _, _ | (exception Syntax.Mistake _) -> None

let keys program =
  let { Lower.tests; functions; _ } = Lower.all_tests program in
  Unchanged.keys ~setup:"" functions (List.map (fun (test : Lower.test) -> test.work) tests)

(* Without lines and names, which may be others although nothing has changed. *)
let plain reason =
  let behind mark = match Str.search_forward (Str.regexp_string mark) reason 0 with at -> Some (String.sub reason at (String.length reason - at)) | exception Not_found -> None in
  if String.starts_with ~prefix:"stopped: " reason then "stopped"
  else if String.starts_with ~prefix:"with " reason then Option.get (behind " = ")
  else if String.starts_with ~prefix:"got " reason then reason
  else Option.value ~default:reason (behind "this does not hold")

let results program keys = List.map2 (fun key (_, reasons) -> { key; said = String.concat "\n" (List.map plain reasons) }) keys (Eval.test_results program)

type answer = Refused | Keys of string option list (* the evaluator did not end *) | Results of result list

let folder = Filename.temp_dir "tessera-affected" ""

(* The files of a program, beside this one in _build. *)
let keep source number =
  let kept = Filename.concat here (Printf.sprintf "affected-%d" number) in
  List.iter (fun (path, text) -> Build.write_file (Printf.sprintf "%s-%s" kept (Filename.basename path)) text) source.files;
  Printf.printf "  the files are %s-*\n%!" kept

let start number source work =
  flush_all ();
  let file = Filename.concat folder (string_of_int number) in
  let write answer = Out_channel.with_open_bin file (fun out -> Marshal.to_channel out (answer : answer) []) in
  match Unix.fork () with
  | 0 ->
      (* Ends the process: a change can make a loop that never ends. *)
      ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = 5.0 });
      (match work () with
      | None -> write Refused
      | Some program -> (
          let keys =
            try keys program
            with e ->
              (* Of a changed library that is no wonder, but a program that the checker accepts has to come through. *)
              if List.assoc "library" source.files = Prelude_text.text then (
                Printf.printf "the compiler fails for %s: %s\n%!" source.main (Printexc.to_string e);
                keep source number);
              Unix._exit 1
          in
          write (Keys keys);
          match results program keys with
          | found -> write (Results found) (* A change in the library can break what it knows to be right, such as the index for Array.at. *)
          | exception _ -> ()));
      Unix._exit 0
  | pid -> (pid, file)

let answer (pid, file) =
  ignore (Unix.waitpid [] pid);
  match In_channel.with_open_bin file Marshal.from_channel with
  | (answer : answer) -> Sys.remove file; answer
  | exception (Sys_error _ | End_of_file | Failure _) -> (try Sys.remove file with Sys_error _ -> ()); Refused

(* ---- programs ---- *)

let tes folder = List.map (Filename.concat folder) (List.filter (String.ends_with ~suffix:".tes") (List.sort compare (Array.to_list (Sys.readdir folder))))

let load path text =
  match Files.program ~read:Build.try_read path text with
  | Ok { tests = _ :: _; _ }, texts -> Some { main = path; files = ("library", Prelude_text.text) :: texts }
  | _ | (exception Syntax.Mistake _) -> None

let of_repository () =
  let programs = List.concat_map (fun name -> [ "../programs/" ^ name ^ "/program.tes"; "../programs/" ^ name ^ "/src/main.tes" ]) (Array.to_list (Sys.readdir "../programs")) in
  let paths = tes "good" @ [ "failing.tes"; "files/main.tes"; "files/own.tes"; "files/failing.tes" ] @ List.filter Sys.file_exists programs in
  List.filter_map (fun path -> load path (Build.read_file path)) paths

(* With a test for each of its functions; the evaluator says what they give. *)
let random seed =
  let made = Build.execute (Filename.concat here "random_programs.exe") [ "text"; string_of_int seed ] in
  if made.code <> 0 then failwith ("no random program: " ^ made.err);
  let text = made.out in
  let path = Printf.sprintf "random-%d.tes" seed in
  match Files.program ~read:Build.try_read path text with
  | Ok program, _ ->
      let row i =
        let o = Eval.run_main program (string_of_int i) in
        Printf.sprintf "  \"%d\": \"%d\" ⇒ %s\n" i i (Syntax.quoted o.out)
      in
      load path (text ^ "\ntest one\n" ^ String.concat "" (List.init 32 row))
  | _ | (exception Syntax.Mistake _) -> None

(* ---- all rounds ---- *)

let at_once = 4

let () =
  let seed = int_of_string Sys.argv.(1) and count = int_of_string Sys.argv.(2) in
  Random.init seed;
  ignore (Lazy.force Check.library);
  let programs = of_repository () @ List.filter_map random (List.init (max 1 (count / 500)) (fun i -> seed + i)) in
  let programs = Array.of_list programs in
  let seen : (string, string * string) Hashtbl.t = Hashtbl.create 65536 in
  let wrong = ref 0 in
  let complain name source more =
    incr wrong;
    if !wrong <= 20 then (
      Printf.printf "WRONG: %s, %s: %s\n" source.main name more;
      keep source !wrong)
  in
  let compare name source found =
    List.iter
      (fun { key; said } ->
        Option.iter
          (fun key ->
            match Hashtbl.find_opt seen key with
            | Some (before, _) when before = said -> ()
            | Some (before, first) -> complain name source (Printf.sprintf "the same key as in %s, which said %S, and now %S" first before said)
            | None -> Hashtbl.replace seen key (said, source.main ^ ", " ^ name))
          key)
      found
  in
  (* The programs as they are. *)
  let before =
    Array.mapi
      (fun i source ->
        match answer (start i source (fun () -> checked source)) with
        | Results found -> compare "unchanged" source found; found
        | Keys _ | Refused -> failwith (source.main ^ " does not run"))
      programs
  in
  let all = List.concat_map (fun ((_, n, _) as change) -> List.init n (fun _ -> change)) changes in
  (* For each change: rounds, those with another result, tests, those that run, those that run and say the same as before. *)
  let table = Hashtbl.create 16 in
  List.iter (fun (name, _, _) -> Hashtbl.replace table name [| 0; 0; 0; 0; 0 |]) changes;
  let good = ref 0 and refused = ref 0 and endless = ref 0 and number = ref 1000 in
  let waiting = Queue.create () in
  let finish () =
    let i, name, source, job = Queue.take waiting in
    let row = Hashtbl.find table name in
    let add k n = row.(k) <- row.(k) + n in
    let passed key = match Option.bind key (Hashtbl.find_opt seen) with Some ("", _) -> true | _ -> false in
    match answer job with
    | Refused -> incr refused
    | Keys keys ->
        (* One of the tests does not end, so one of them has to run. *)
        incr good; incr endless; add 0 1; add 1 1;
        if List.for_all passed keys then complain name source "a test does not end any more, but all keys are known"
    | Results found ->
        incr good; add 0 1;
        let old = before.(i) in
        (* What is skipped if these tests ran before the change and passed. *)
        let known = Hashtbl.create 64 in
        List.iter (fun { key; said } -> if said = "" then Option.iter (fun key -> Hashtbl.replace known key ()) key) old;
        let runs = List.filter (fun { key; _ } -> match key with Some key -> not (Hashtbl.mem known key) | None -> true) found in
        add 2 (List.length found);
        add 3 (List.length runs);
        let same = List.length old = List.length found in
        if same && List.exists2 (fun a b -> a.said <> b.said) old found then add 1 1;
        List.iteri (fun k (b : result) -> if List.memq b runs && b.said = "" && ((not same) || (List.nth old k).said = "") then add 4 1) found;
        compare name source found
  in
  (* Made for this, so it gets more rounds than the others. *)
  let reached = Option.get (Array.find_index (fun source -> source.main = "good/reached.tes") programs) in
  let of_several = List.filter (fun i -> List.length programs.(i).files > 2) (List.init (Array.length programs) Fun.id) in
  while !good < count do
    let name, _, change = pick all in
    let i = if name = "another file" then pick of_several else if chance 5 then reached else Random.int (Array.length programs) in
    (match change programs.(i) with
    | Some source ->
        incr number;
        let work () =
          if List.assoc "library" source.files = Prelude_text.text then checked source
          else match Check.check_library (List.assoc "library" source.files) with
            | exception _ -> None
            | library -> Check.library_now := Lazy.from_val library; checked source
        in
        Queue.add (i, name, source, start !number source work) waiting
    | None | (exception (Not_found | Invalid_argument _)) -> ());
    if Queue.length waiting >= at_once then finish ()
  done;
  while not (Queue.is_empty waiting) do finish () done;
  Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
  Sys.rmdir folder;
  Printf.printf "%-48s %7s %9s %9s %8s %s\n" "change" "rounds" "another" "tests" "run" "run, but passed before and after";
  List.iter
    (fun (name, _, _) ->
      match Hashtbl.find table name with
      | [| rounds; other; tests; runs; idle |] -> Printf.printf "%-48s %7d %9d %9d %8d %d\n" name rounds other tests runs idle
      | _ -> assert false)
    changes;
  Printf.printf "affected: %d changes to %d programs, %d more refused by the checker, %d with a test that does not end; %d keys; %d wrong\n" !good (Array.length programs) !refused !endless
    (Hashtbl.length seen) !wrong;
  if !wrong > 0 then exit 1
