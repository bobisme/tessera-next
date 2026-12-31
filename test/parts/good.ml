(* Every file in good/, in four processes. *)

open Harness

(* These become machine code after an edit too, all others only in ./check all, and so before each landing. Chosen by what they find of the planted mistakes that the evaluator
   cannot see, for what they cost (2026-12-31, bn-1699): these are 0.7 G, all files are 4.4. A new file needs no place here. If a mistake of the way to the machine code has cost
   somebody time because it was seen only at the landing, put the file here that finds it. *)
let natively =
  [
    "alternatives"; "bytes"; "constant_texts"; "fields_with_arrays"; "kinds"; "known_case"; "known_functions"; "large_arrays"; "letters"; "memory"; "operators"; "options"; "set_place"; "show_any"; "sorting";
    "wide"; "words_of_a_case";
  ]

let is_in names path = List.mem (Filename.remove_extension (Filename.basename path)) names
let slow_native path = not (is_in natively path)

(* These also with calls through values: that is what they are about. *)
let unknown = [ "known_case"; "stream_states" ]

(* harness.ml looks whether all files were in one. *)
let shares = [ 1; 2; 3; 4 ]

let one nth () = List.iter (fun path -> good_file path ~slow_native:(slow_native path) ~also_unknown:(is_in unknown path)) (List.nth (spread (List.length shares) (files "good" ".tes")) (nth - 1))

let () = List.iter (fun nth -> part __FILE__ ~nth (one nth)) shares

let () =
  part __FILE__ ~nth:5 ~side:"other files with tests" (fun () ->
      let there = List.map (fun path -> Filename.remove_extension (Filename.basename path)) (files "good" ".tes") in
      check "files that become machine code after an edit, but are not there" ~got:(String.concat " " (List.filter (fun name -> not (List.mem name there)) natively)) ~wanted:"")
