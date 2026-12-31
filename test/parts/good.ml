(* Every file in good/, in four processes. *)

open Harness

(* As many shares as there are parts below. harness.ml looks whether all files were in one. *)
let one nth () = List.iter good_file (List.nth (spread (count_of __FILE__) (files "good" ".tes")) (nth - 1))

let () = List.iter (fun nth -> part __FILE__ ~nth (one nth)) [ 1; 2; 3; 4 ]
