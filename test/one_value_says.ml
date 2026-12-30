(* ./check values [--library] FILES: the tests of these programs, see one_value.ml. Without FILES: test/one_value.txt and all programs of the project. *)
open Tessera

let () =
  let library = Array.mem "--library" Sys.argv in
  (* --examples: only those, for planted.py. *)
  let only_examples = Array.mem "--examples" Sys.argv in
  let files = List.filter (fun word -> not (String.starts_with ~prefix:"--" word)) (List.tl (Array.to_list Sys.argv)) in
  let bad = ref 0 and compared = ref 0 in
  let say name (found : One_value.found) =
    let wrong = One_value.said found in
    bad := !bad + List.length wrong;
    compared := !compared + found.compared;
    Printf.printf "%s%s: %d expressions, %d compared, %d asked, %d wrong\n%!" (if wrong = [] then "" else "FAILED ") name found.expressions found.compared found.asked (List.length wrong);
    List.iteri (fun i one -> if i < 10 then print_endline ("  " ^ one)) wrong
  in
  let of_file path =
    let refused = ref [] in
    match One_value.load ~refused path (Build.read_file path) with
    | Error _ -> Printf.printf "%s: refused\n%!" path
    | Ok program ->
        let found = One_value.nothing () in
        let said = (One_value.of_tests ~library found program).out in
        (* The evaluator looks at lengths and limits as well, and stops: 0 ≤ i < length(xs) has no number that the test could ask for. No program here stops for another reason. *)
        let stops = List.filter (String.starts_with ~prefix:"  stopped: ") (String.split_on_char '\n' said) in
        if !refused = [] then found.wrong <- List.map (( ^ ) "it is not refused, and") stops @ found.wrong;
        say path found
  in
  if files = [] then
    List.iter (fun (name, found) -> say name found) (One_value.examples ());
  List.iter of_file (if files <> [] || only_examples then files else One_value.all_programs ());
  Printf.printf "values: %d compared, %d wrong\n" !compared !bad;
  if !bad > 0 || !compared = 0 then exit 1
