(* differences.txt: tessera compare. *)

open Tessera
open Harness

let () = part __FILE__ (fun () ->
  List.iter (fun entry -> apart ~about:(List.hd (String.split_on_char '\n' entry)) (fun check -> Compared.changes check entry)) (Fully.some (Compared.entries (Build.read_file "differences.txt")));
  List.iter (fun entry -> apart ~about:(List.hd (String.split_on_char '\n' entry)) (fun check -> Compared.first_steps check entry)) (Fully.some (Compared.entries (Build.read_file "first_steps.txt")));
  apart Compared.others)
