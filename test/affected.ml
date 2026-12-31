(* Does tessera test ever leave out a test whose result has changed? ./check affected SEED COUNT

   Takes the programs of this repository and random ones, changes one place in each round, in the program or in the library, and works
   out the keys of all tests (unchanged.ml) and what the evaluator says to each. The evaluator knows nothing of the code that the keys
   are made of. Two tests with the same key must have the same result, in all rounds of all programs. So a round is checked
   against everything that came before it and not only against the program it was made from.

   At the end it says how many tests would run although their result is the same. That is the price. *)

open Tessera
open Changes

(* The folder of this program in _build. It runs in test/. *)
let here = Filename.dirname Sys.executable_name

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
    ("functions below a type", 6, fun s -> in_file s below_type);
    ("the library", 5, fun s -> in_library s change_piece);
    ("the order in the library", 1, fun s -> in_library s swap_parts);
  ]

(* ---- one round, in a process of its own ---- *)

type result = { key : string option; said : string }

let checked source =
  let read path = Option.to_result ~none:"no such file" (List.assoc_opt path source.files) in
  match Files.program ~package:Manifest.somewhere ~files:(fun () -> List.map (fun (path, _) -> Filename.basename path) source.files) ~read source.main (List.assoc source.main source.files) with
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
  match Child.fork () with
  | 0 ->
      (* Ends the process: a change can make a loop that never ends. *)
      ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = 5.0 });
      (match work () with
      (* The checker has to say what is wrong. *)
      | exception e when List.assoc "library" source.files = Prelude_text.text ->
          Printf.printf "the checker fails for %s: %s\n%!" source.main (Printexc.to_string e);
          keep source number;
          Unix._exit 1
      | None | (exception _) -> write Refused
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
  (* A round changes files of one package, so those that use others are left out. *)
  | Ok { tests = _ :: _; packages = []; _ }, texts -> Some { main = path; files = ("library", Prelude_text.text) :: texts }
  | _ | (exception Syntax.Mistake _) -> None

let of_repository () =
  let programs = List.concat_map (fun name -> [ "../programs/" ^ name ^ "/program.tes"; "../programs/" ^ name ^ "/src/main.tes" ]) (Array.to_list (Sys.readdir "../programs")) in
  let paths = tes "good" @ [ "failing.tes"; "files/numbers/src/main.tes"; "files/own/src/own.tes"; "files/json/src/json.tes"; "kept/src/main.tes"; "files/failing/src/failing.tes" ] @ List.filter Sys.file_exists programs in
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
  let with_json = Option.get (Array.find_index (fun source -> source.main = "files/json/src/json.tes") programs) in
  let of_several = List.filter (fun i -> List.length programs.(i).files > 2) (List.init (Array.length programs) Fun.id) in
  while !good < count do
    let name, _, change = pick all in
    let i = if name = "another file" then pick of_several else if name = "toJson and fromJson" && not (chance 3) then with_json else if chance 5 then reached else Random.int (Array.length programs) in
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
