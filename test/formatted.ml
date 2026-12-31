(* tessera fmt over all .tes files here, each also laid out for other widths and with comments at random places, and over programs with random changes.

   formatted SEED COUNT FOLDER
   formatted into FOLDER WIDTH FILE...    writes what fmt makes of these files into this folder, to look at *)

open Tessera
open Looks

let main () =
  let seed, count, folder = match Array.to_list Sys.argv with _ :: seed :: count :: folder :: _ -> (int_of_string seed, int_of_string count, folder) | _ -> exit 2 in
  Random.init seed;
  let texts = List.map (fun path -> (path, Build.read_file path)) (if Sys.is_directory folder then Pieces.files folder else [ folder ]) in
  let good = Array.of_list (List.filter_map (fun (path, text) -> Option.map (fun after -> (path, after)) (try_one path text)) texts) in
  Printf.printf "%d files, %d of them with a mistake\n%!" (List.length texts) !refused;
  (* Most are refused, and the others have forms that nobody would write. *)
  let accepted = damaged ~count:(10 * count) (List.map snd (texts @ Pieces.refused ())) in
  let commented = in_gaps ~count:(20 * count) (List.map snd texts) in
  for _ = 1 to count do
    let path, wanted = good.(Random.int (Array.length good)) in
    other_lines path wanted
  done;
  Printf.printf "%d programs with random changes, %d with a comment in some gap, %d times formatted, %d wrong, %d not possible\n" accepted commented !tried !failed !cannot;
  if !failed + !cannot > 0 then exit 1

let () =
  match Array.to_list Sys.argv with
  | _ :: "into" :: folder :: most :: files ->
      let one path = Build.write_file (Filename.concat folder (Filename.basename path)) (Fmt.text ~most:(int_of_string most) ~library:(is_library path) path (Build.read_file path)) in
      List.iter one files
  | _ -> main ()
