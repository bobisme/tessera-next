(* ./check made FILE [--json] [--rows N] [-- WORDS] < INPUT: see made.ml. The output of the program itself is thrown away; its errors are shown. *)
open Tessera

let () =
  let rec split mine = function "--" :: words -> (List.rev mine, words) | word :: rest -> split (word :: mine) rest | [] -> (List.rev mine, []) in
  let mine, words = split [] (List.tl (Array.to_list Sys.argv)) in
  let rec options file json count = function
    | "--json" :: rest -> options file true count rest
    | "--rows" :: n :: rest -> options file json (int_of_string n) rest
    | path :: rest -> options (Some path) json count rest
    | [] -> (file, json, count)
  in
  match options None false 20 mine with
  | None, _, _ -> prerr_endline "./check made FILE [--json] [--rows N] [-- WORDS] < INPUT"; exit 2
  | Some path, json, count -> (
      let input = if Unix.isatty Unix.stdin then "" else In_channel.input_all stdin in
      match Files.program ~read:Build.try_read path (Build.read_file path) with
      | Error _, _ -> prerr_endline (path ^ ": tessera check says what is wrong with it"); exit 1
      | Ok program, _ -> (
          match Made.count ~input ~words program with
          | exception (Made.Stopped why | Build.Failed why) -> prerr_endline why; exit 1
          | found, places, result ->
              prerr_string result.err;
              Option.iter (fun why -> prerr_endline ("THE NUMBERS CANNOT BE RIGHT: " ^ why); exit 1) (Made.contradiction found);
              if result.code <> 0 then Printf.eprintf "its code was %d\n" result.code;
              print_string (if json then Made.json found else Made.show ~count (found, places))))
