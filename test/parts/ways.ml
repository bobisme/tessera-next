(* ways.txt: what a failed test shows of how its value came about. *)

open Tessera
open Harness

let () = part __FILE__ ~side:"other files with tests" (fun () ->
  List.iter (fun one -> apart ~about:(List.hd (String.split_on_char '\n' one)) (fun check -> Values_explained.entry check one)) (Values_explained.entries (Build.read_file "ways.txt"));
  apart Values_explained.limits)
