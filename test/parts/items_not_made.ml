(* Items of windows, chunks, pairs and stencils that are only read are not made (notes/joined-loops.md), and each stop comes as if they were: the same words, line and order, in the
   evaluator too, which makes them all. So it is with a product of matrices that is made by rows (notes/floats.md). One program for all of them, since each program costs 20 M. *)

open Tessera
open Harness

(* Behind the lines of each: what the program says for the input with its number. *)
let cases =
  [
    (* Joined loops of any kind. *)
    ("any would end before the item that stops: the array is made", "xs ← [1, 2, n]\n      all ← any(map(xs, x ↦ 6 // x), x ↦ x = 6)", 1, "division by zero");
    ("an item that filter leaves out has been worked out", "xs ← [1, 2, n]\n      all ← sum(filter(map(xs, x ↦ 6 // x), _ ↦ false))", 1, "division by zero");
    ("and one that nobody looks at", "xs ← [1, 2, n]\n      all ← count(map(xs, x ↦ 6 // x), _ ↦ true)", 1, "division by zero");
    ("and one that nobody uses", "xs ← [1, n]\n      all ← sum(map(map(xs, x ↦ 6 // x), _ ↦ 1))", 1, "division by zero");
    ( "zip of arrays that are not made and not equally long", "xs ← [1, 2, n]\n      all ← sum(map(zip(xs, map([1, 2], x ↦ x + 1)), ((a, b)) ↦ a × b))", 1,
      "zip requires length(xs) = length(ys), but length(xs) = 3, length(ys) = 2; for neighbors write pairs(xs)" );
    ("the place of a sum over a chain is that of the sum", "xs ← [9223372036854775807, 1 + n]\n      all ← map(xs, x ↦ x + 0)\n        → sum", 2, "the sum does not fit into 64 bits");
    ("arithmetic with two arrays: the left one is made first", "xs ← [1, n]\n      all ← map(xs, x ↦ 6 // x)\n        + map(xs, x ↦ 5 // (x - 1))", 1, "division by zero");
    ("cells of rows that stop", "xs ← [1, n]\n      all ← length(cells(map(xs, x ↦ [6 // x])))", 1, "division by zero");
    (* Items that are arrays. *)
    ( "a window: its items, its length and its places", "xs ← [1, 2, 3, n]\n      all ← map(windows(xs, 2), near ↦\n        near[length(near) - 1] +\n          near[near[0]])", 3,
      "index 2 is out of bounds, the length is 2" );
    ("its sum comes before what is done with it", "xs ← [1, 1, n]\n      all ← map(windows(xs, 2), near ↦\n        sum(near) +\n          6 // (near[1] - 1))", 3, "division by zero");
    ( "the same if the sum is the first mistake", "xs ← [9223372036854775807, 1, n]\n      all ← map(windows(xs, 2), near ↦\n        sum(near) +\n          6 // (near[1] - 1))", 2,
      "the sum does not fit into 64 bits" );
    ("windows asks behind its arguments, and in front of the first item", "xs ← [1, 2, n]\n      all ← map(\n        windows(xs, xs[2]), near ↦\n          6 // (sum(near) - 3))", 2, "windows requires 1 ≤ width, but width = 0");
    ("windows that nobody looks at", "xs ← [2, 1, n]\n      all ← map(map(xs, width ↦\n        windows(xs, width)), _ ↦ 1)", 2, "windows requires 1 ≤ width, but width = 0");
    ("neighbors, from the left", "xs ← [1, 1, 2, n, 0]\n      all ← map(pairs(xs), ((a, b)) ↦\n        6 // b\n          + 6 // (b - a))", 3, "division by zero");
    ( "neighbors beside an array of another length", "xs ← [1, 2, n]\n      all ← map(\n        zip(pairs(xs), xs), (((a, b), c)) ↦ a + b + c)", 2,
      "zip requires length(xs) = length(ys), but length(xs) = 2, length(ys) = 3; for neighbors write pairs(xs)" );
    ( "what gridStencil asks, in front of the first cell", "grid ← [[1, 2], [n]]\n      all ← flatten(\n        gridStencil(grid, [(0, 1)], Edge.Skip, (_, near) ↦\n          6 // sum(near)))", 2,
      "gridStencil requires all(grid, row ↦ length(row) = length(grid[0])), but grid = [[1, 2], [0]]" );
    ("and then cell by cell", "grid ← [[1, 2], [3, n]]\n      all ← flatten(gridStencil(grid, [(0, 1), (1, 0)], Edge.Constant(0), (x, near) ↦\n        6 // (sum(near) - 5)\n          + 6 // x))", 2, "division by zero");
    ("a place among neighbors that are left out", "xs ← [1, 2, n]\n      all ← stencil(xs, [1], Edge.Skip, (x, near) ↦\n        x + near[0])", 2, "index 0 is out of bounds, the length is 0");
    ("a slice that nobody looks at", "xs ← [2, 1, n]\n      all ← map(map(xs, until ↦ slice(xs, 1, until)), _ ↦ 1)", 0, "slice: 1 to 0 is not in an array of length 3");
    ("a slice that only a sum goes through", "xs ← [2, 1, n]\n      all ← [sum(slice(xs, 1, 4))]", 0, "slice: 1 to 4 is not in an array of length 3");
    (* Products by rows. *)
    ( "a product of two matrices: a part that is too large, in a row whose other cells are fine",
      "x ← F64.from(n) + 1.0e200\n      all ← [[1.0, 2.0], [3.0, x]] @\n        [[1.0, 2.0], [3.0, x]]", 1, "the result is too large for an F64" );
    ( "parts that fit, and their sum does not, though the last part would bring it back", "x ← F64.from(n) + 1.0e308\n      all ← [[1.0, 1.0, -1.0]] @ [[x], [x], [x]]", 1,
      "the result is too large for an F64" );
  ]

let all () =
  let lines = List.concat_map (fun (i, (_, code, _, _)) -> (Printf.sprintf "    \"%d\" →" i :: List.map (fun l -> if String.starts_with ~prefix:" " l then l else "      " ^ l) (String.split_on_char '\n' code)) @ [ "      f\"{all}\"" ]) (List.mapi (fun i c -> (i, c)) cases) in
  let program = String.concat "\n" ([ "main(input: String) → String ←"; "  n ← length(input) - length(input)"; "  match input" ] @ lines @ [ "    _ → \"none\"" ]) ^ "\n" in
  (* The line of the program where the code of case `i` begins. *)
  let begins i = 5 + List.fold_left (fun n (_, code, _, _) -> n + 2 + List.length (String.split_on_char '\n' code)) 0 (List.filteri (fun j _ -> j < i) cases) in
  let inputs = List.mapi (fun i _ -> string_of_int i) cases in
  (* `line` counts from there, the first one being 0, where nothing stops: then the words name none. *)
  let wanted = List.mapi (fun i (_, _, line, words) -> if line = 0 then "stopped: " ^ words else Printf.sprintf "stopped: line %d: %s" (begins i + line) words) cases in
  match mistakes "p.tes" program with
  | Error found -> check "items that are not made" ~got:(found ^ "\n" ^ program) ~wanted:"a good program"
  | Ok checked ->
      let compare how outcomes =
        List.iteri (fun i (o : Eval.outcome) -> let name, _, _, _ = List.nth cases i in check (Printf.sprintf "items that are not made: %s, %s" name how) ~got:(String.trim o.err) ~wanted:(List.nth wanted i)) outcomes
      in
      main_in_evaluator checked inputs (compare "evaluator");
      native "items that are not made" checked main inputs (compare "native")

(* ---- what the library says of itself ---- *)

let starts prefix line = String.starts_with ~prefix line

(* Each function of the library: its name, what stands above it, and its text. *)
let in_library () =
  let rec go above found = function
    | line :: rest when starts "#" line -> go (line :: above) found rest
    | line :: rest when line <> "" && not (starts " " line) ->
        let rec code all = function line :: rest when starts "  " line -> code (line :: all) rest | rest -> (String.concat "\n" (List.rev all), rest) in
        let line = if starts "pub " line then String.sub line 4 (String.length line - 4) else line in
        let text, rest = code [ line ] rest in
        go [] ((List.hd (String.split_on_char '(' line), above, text) :: found) rest
    | _ :: rest -> go [] found rest
    | [] -> List.rev found
  in
  go [] [] (String.split_on_char '\n' Prelude_text.text)

(* `# Never stops if 0 ≤ i < size.` above a function: joined.ml believes it. So those functions, and whoever calls one behind an `if`, stand here in a program with that `if` as a `requires`, and
   tessera test's own trying looks for an input that stops them. *)
let never_stops () =
  let all = in_library () in
  let need above =
    let one line = if starts "# Never stops if " line then Some (String.sub line 17 (String.length line - 18)) else if starts "# Never stops" line || starts "# Its items never stop" line then Some "" else None in
    List.find_map one above
  in
  let marked = List.filter_map (fun (name, above, _) -> Option.map (fun need -> (name, need)) (need above)) all in
  let names all = String.concat " " (List.sort compare all) in
  check "the compiler knows what never stops" ~got:(names (Never_stops.functions @ Never_stops.items)) ~wanted:(names (List.map fst marked));
  (* What the runtime does, in Tessera. *)
  let in_runtime = [ ("Array.at", "xs[i]"); ("Array.length", "length(xs)") ] in
  (* Nearly all of the library calls `at`. *)
  let with_need = List.filter (fun (name, need) -> need <> "" && name <> "Array.at") marked in
  let one_of_them = Str.regexp (String.concat "\\|" (List.map (fun (name, _) -> Str.quote (name ^ "(")) with_need)) in
  let calls_one code = match Str.search_forward one_of_them code 0 with _ -> true | exception Not_found -> false in
  let callers = List.filter_map (fun (name, _, code) -> if (not (List.mem_assoc name marked)) && calls_one code then Some name else None) all in
  check "who calls a function that stops in some places has to be tried here" ~got:(names callers) ~wanted:"Array.gridStencil Array.stencil";
  (* Those of Never_stops.functions may be called at any place: nobody asks there what they require. *)
  let asks = List.filter_map (fun (name, _, code) -> if List.mem name Never_stops.functions && Shown.contains code "\n  requires" then Some name else None) all in
  check "its items never stop, but it asks something first" ~got:(names asks) ~wanted:"";
  let helpers = [ "Edge.beyond"; "type Edge a ← Skip | Constant" ] in
  let copied = List.filter (fun (name, _, _) -> List.mem_assoc name marked || List.mem name (callers @ helpers)) all in
  let own name = String.uncapitalize_ascii (String.concat "" (String.split_on_char '.' name)) in
  let copy (name, _, code) =
    let code = List.fold_left (fun code (name, _, _) -> Str.global_replace (Str.regexp (Str.quote name ^ "(")) (own name ^ "(") code) code copied in
    let code = match List.assoc_opt name in_runtime with Some body -> Str.global_replace (Str.regexp_string "← ?") ("← " ^ body) code | None -> code in
    (* The one of the library may get more cases, so a program cannot name them all. *)
    let code = Str.global_replace (Str.regexp_string "Edge a") "OwnEdge a" code in
    match List.assoc_opt name marked with None | Some "" -> code | Some need -> Str.replace_first (Str.regexp " ←") (Printf.sprintf "\n  requires %s\n  ←" need) code
  in
  let through =
    [ "neighbors(xs: Array I64, offsets: Array I64, edge: OwnEdge I64) → Array (Array I64) ← arraystencil(xs, offsets, edge, (_, near) ↦ near)";
      "gridNeighbors(grid: Array (Array I64), offsets: Array (I64, I64), edge: OwnEdge I64) → Array (Array (Array I64))";
      "  requires all(grid, row ↦ length(row) = length(grid[0]))";
      "  ← arraygridStencil(grid, offsets, edge, (_, near) ↦ near)";
      (* All arithmetic with places is in there, and what is wrong can be wrong for an array without items only. So not by chance: all small numbers and the largest ones, where the library
         says that they are good. *)
      "test \"places\"";
      "  numbers ← [-1, 0, 1, 2, 3, 9223372036854775807, -9223372036854775807]";
      "  all ← flatMap([OwnEdge.Skip, OwnEdge.Constant(7), OwnEdge.Nearest, OwnEdge.Wrap], edge ↦ flatMap(numbers, i ↦ flatMap(numbers, offset ↦ filterMap(numbers, size ↦";
      Printf.sprintf "    if %s then Some(edgeplace(edge, i, offset, size) < size) else None))))" (Option.value ~default:"" (List.assoc_opt "Edge.place" marked));
      "  assert all(all, is_in ↦ is_in)" ]
  in
  let text = String.concat "\n" (List.map copy copied @ through) ^ "\n" in
  match mistakes "p.tes" text with
  | Error found -> check "functions that never stop, in a program" ~got:(found ^ "\n" ^ text) ~wanted:"a good program"
  | Ok program ->
      let all_places = Eval.run_tests program in
      check "never stops: Edge.place, with small numbers and with the largest ones" ~got:(if all_places.code = 0 then "" else all_places.out ^ all_places.err) ~wanted:"";
      Tried.wanted := 40;
      let one id =
        let found = Tried.try_one program ~texts:[] id in
        let stops = match found.stops with Some (_, lines) -> lines | None -> [] in
        let few = if found.tried < !Tried.wanted then [ Printf.sprintf "only %d inputs" found.tried ] else [] in
        check ("never stops: " ^ id) ~got:(String.concat "\n" (found.broken @ stops @ (if found.too_large then [ "a number gets too large" ] else []) @ few)) ~wanted:""
      in
      (* `places` has gone through what Edge.place can get, and the two of the runtime are what is written above. *)
      List.iter one (List.filter_map (fun (name, _) -> if name = "Edge.place" || List.mem_assoc name in_runtime then None else Some (own name)) marked @ [ "neighbors"; "gridNeighbors" ])

let () = part __FILE__ (fun () -> all (); never_stops ())
