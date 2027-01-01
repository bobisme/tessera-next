(* ./check made: does what programs make still stand as it was written down?

   made/hand.txt has small programs whose counts were worked out by hand, which looks after the counting itself. made/costs.txt has what a few fixed
   programs make, by kind and function: whoever makes them allocate more has to write that down (./check made write), so it is a line in the diff.
   The counts are exact and the same in each run, so there is no tolerance. Without lines of the program, since these move with each edit. *)
open Tessera

let failed = ref false

let fail format =
  let say text = failed := true; print_endline ("FAILED " ^ text) in
  Printf.ksprintf say format

let load path = match Files.program ~read:Build.try_read path (Build.read_file path) with Ok program, _ -> Ok program | Error mistakes, _ -> Error mistakes

let count ?input ?words name program =
  let found, _, (result : Eval.outcome) = Made.count ?input ?words program in
  Option.iter (fail "%s: the numbers cannot be right: %s" name) (Made.contradiction found);
  if result.code <> 0 then fail "%s: code %d, %s" name result.code result.err;
  found

(* ---- by hand ---- *)

(* The numbers of a row that are not 0. *)
let words (row : Made.row) =
  let fate i = row.fates.(i) in
  let all =
    [
      ("new", row.count); ("of bytes", (if Array.mem row.kind Made.kinds || row.count = 0 then 0 else row.size / row.count)); ("in place", row.in_place); ("here", fate Made.here); ("returned", fate Made.returned); ("parts", row.parts); ("saved", row.saved);
      ("at once", fate Made.at_once); ("passed", fate Made.passed); ("through", fate Made.through); ("shared", fate Made.shared); ("kept", fate Made.kept); ("copied", row.copied); ("moved", row.moved);
      ("grown", row.resizes); ("dup", row.dup); ("drop", row.drop);
    ]
  in
  String.concat ", " (List.filter_map (fun (name, n) -> if n = 0 then None else Some (Printf.sprintf "%s %d" name n)) all)

let by_hand folder =
  let one block =
    let lines = String.split_on_char '\n' block in
    let name = List.hd lines in
    (* Most of them are about the counting itself, so their tuples have to be made. *)
    Flat.on := String.starts_with ~prefix:"in words: " name;
    Known.on := String.starts_with ~prefix:"in copies: " name;
    let wanted, program = List.partition (String.starts_with ~prefix:"-- ") (List.tl lines) in
    let path = Filename.concat folder "hand.tes" and program = String.concat "\n" program in
    let without = Made.without_lengths program in
    let one name program = match Files.program ~read:Build.try_read path program with
    | Error ((pos, why) :: _), _ | (exception Syntax.Mistake (pos, why)) -> fail "%s: line %d: %s" name pos.line why
    | Error [], _ -> assert false
    | Ok program, _ ->
        let rows = List.filter (fun (row : Made.row) -> String.starts_with ~prefix:"hand.tes:" row.where && row.kind <> "text") (Made.rows (count name program)) in
        let line (_, (row : Made.row)) =
          let at = List.nth (String.split_on_char ':' row.where) 1 in
          Printf.sprintf "-- line %s %s: %s" at (if Array.mem row.kind Made.kinds then row.kind else row.what) (words row)
        in
        let place (row : Made.row) = (int_of_string (List.nth (String.split_on_char ':' row.where) 1), (if Array.mem row.kind Made.kinds then row.kind else row.what)) in
        let got = List.map line (List.sort (fun (a, _) (b, _) -> compare a b) (Made.grouped place (fun _ -> 0) rows)) in
        if got <> wanted then fail "%s\n--- by hand\n%s\n--- counted\n%s" name (String.concat "\n" wanted) (String.concat "\n" got)
    in
    one name program;
    if without <> program then one (name ^ ", without lengths in the types") without
  in
  let blocks = List.tl (Str.split_delim (Str.regexp "^== ") (Build.read_file (Filename.concat folder "hand.txt"))) in
  Fun.protect ~finally:(fun () -> Flat.on := true; Known.on := true) (fun () -> List.iter one blocks);
  List.length blocks

(* ---- as written down ---- *)

(* The numbers are made up, but always the same. *)
let birds =
  String.concat "" (List.init 2000 (fun i -> Printf.sprintf "bird%d %s %d\n" (i * 7 mod 50) (if i mod 97 = 0 then "desert" else "lake") (1 + (i * 13 mod 500))))

let tickets =
  let one i =
    Printf.sprintf {|{"id": %d, "title": "Ticket %d", "priority": "%s", "state": "%s", "labels": ["auth"], "opened": "2026-0%d-11", "url": "https://example.org/"%s}|} i i
      [| "low"; "normal"; "high"; "urgent" |].(i mod 4)
      [| "open"; "in-progress"; "closed" |].(i mod 3)
      (1 + (i mod 9))
      (if i mod 2 = 0 then {|, "assignee": "ida"|} else "")
  in
  "[" ^ String.concat ", " (List.init 200 one) ^ "]"

(* 2 × 9 places in a row, and now and then a blank line, or a cell in quotes. *)
let sales =
  let one i = Printf.sprintf "%d,%s,x,%d.25,,y,z,1,2\n%s" i (if i mod 5 = 0 then "\"Łódź, old\"" else "Bergen") (i mod 90) (if i mod 50 = 0 then "\n" else "") in
  "id,city,a,amount,b,c,d,e,f\n" ^ String.concat "" (List.init 1000 one)

let line_of n name = Printf.sprintf "%8d  %s" n name

let of_program (name, path, input, words) =
  match load path with
  | Error mistakes -> List.iter (fun ((pos : Syntax.pos), why) -> fail "%s: line %d: %s" path pos.line why) mistakes; []
  | Ok program ->
      let found = count ~input ~words name program in
      let function_of = Hashtbl.create 64 in
      List.iter (fun (s : Made.site) -> Hashtbl.replace function_of s.site (Made.short s.site.func)) found.sites;
      let rows =
        List.concat_map (fun (s : Made.site) -> List.map (fun (row : Made.row) -> (Made.short s.site.func, row)) (Made.rows { found with sites = [ s ] })) found.sites
      in
      let rows = List.map (fun (func, (row : Made.row)) -> { row with where = func }) rows in
      let key (row : Made.row) = Printf.sprintf "%s in %s" (if Array.mem row.kind Made.kinds then row.kind else row.what) row.where in
      let made = List.filter_map (fun (key, (row : Made.row)) -> if row.count = 0 then None else Some (key, row.count)) (Made.grouped key (fun row -> row.count) rows) in
      let works f = List.fold_left (fun n work -> n + f work) 0 found.works in
      let all = Made.total rows in
      [
        ("new in all", all.count); ("bytes", all.size); ("dup", works (fun w -> w.dups + w.static_dups)); ("drop", works (fun w -> w.drops + w.static_drops)); ("taken apart", works (fun w -> w.opens));
        ("arrays copied", all.copied); ("arrays that moved to grow", all.moved);
      ]
      @ made

let fixed folder =
  (* Always the same name: the program holds it as a text, so its length counts. *)
  let tickets_file = "made_tickets.json" in
  Build.write_file tickets_file tickets;
  let unknown = "states, no function known" in
  let all =
    List.map
      (fun ((name, _, _, _) as one) ->
        Known.on := name <> unknown;
        (name, Fun.protect ~finally:(fun () -> Known.on := true) (fun () -> of_program one)))
      [
        ("states", Filename.concat folder "states.tes", "", []);
        (unknown, Filename.concat folder "states.tes", "", []);
        ("rows", Filename.concat folder "rows.tes", sales, []);
        ("windows", Filename.concat folder "windows.tes", "", []);
        ("held", Filename.concat folder "held.tes", "", []);
        ("few_items", Filename.concat folder "few_items.tes", "", []);
        ("birds", "../programs/birds/program.tes", birds, []);
        ("tickets", "../programs/tickets/program.tes", "", [ tickets_file; "--today"; "2026-12-27" ]);
      ]
  in
  Sys.remove tickets_file;
  all

let written path =
  let line (found, name) text =
    if String.starts_with ~prefix:"== " text then (found, String.sub text 3 (String.length text - 3))
    else match Scanf.sscanf_opt text " %d  %[^\n]" (fun n key -> ((name, key), n)) with Some one -> (one :: found, name) | None -> (found, name)
  in
  fst (List.fold_left line ([], "") (String.split_on_char '\n' (Build.read_file path)))

let compare_with path all =
  let written = written path in
  let fewer = ref 0 in
  let one (name, rows) =
    let was key = Option.value (List.assoc_opt (name, key) written) ~default:0 in
    let more = List.filter (fun (key, n) -> n > was key) rows in
    fewer := !fewer + List.length (List.filter (fun (key, n) -> n < was key) rows);
    List.iter (fun (key, n) -> fail "%s: %s: %d, and test/made/costs.txt says %d" name key n (was key)) (List.take 8 more);
    if more <> [] then
      Printf.printf "%s: more than written down in %d lines. Make less, or if it has to be, write it down: ./check made write. Where: ./check made FILE\n" name (List.length more)
  in
  List.iter one all;
  (* What is gone altogether has no row any more. *)
  let gone = List.filter (fun ((name, key), _) -> not (List.mem_assoc key (Option.value (List.assoc_opt name all) ~default:[]))) written in
  let fewer = !fewer + List.length gone in
  if fewer > 0 && not !failed then Printf.printf "made: less than written down in %d lines; write that down, so that it stays: ./check made write\n" fewer

let () =
  let folder = "made" in
  let hand = by_hand folder in
  let all = fixed folder in
  let path = Filename.concat folder "costs.txt" in
  if Array.mem "write" Sys.argv && not !failed then (
    let program (name, rows) = Printf.sprintf "== %s\n%s\n" name (String.concat "\n" (List.map (fun (key, n) -> line_of n key) rows)) in
    Build.write_file path (String.concat "\n" (List.map program all)))
  else compare_with path all;
  Printf.printf "made: %d programs by hand, %d as written down%s\n" hand (List.length all) (if !failed then ", FAILED" else "");
  exit (if !failed then 1 else 0)
