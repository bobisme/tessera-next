(* differences.txt: tessera compare. *)

open Tessera
open Harness

let () = part __FILE__ (fun () ->
  List.iter (fun entry -> apart ~about:(List.hd (String.split_on_char '\n' entry)) (fun check -> Compared.changes check entry)) (Fully.some (Compared.entries (Build.read_file "differences.txt")));
  apart Compared.others)
