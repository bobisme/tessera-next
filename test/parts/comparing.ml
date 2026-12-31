(* differences.txt: tessera compare. *)

open Tessera
open Harness

let () = part __FILE__ (fun () ->
  List.iter (fun entry -> apart (fun check -> Compared.changes check entry)) (Compared.entries (Build.read_file "differences.txt"));
  apart Compared.others)
