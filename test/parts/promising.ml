(* tried.txt: what check --all says of promises that break. *)

open Tessera
open Harness

let () = part __FILE__ (fun () ->
  List.iter (fun entry -> apart (fun check -> Promised.changes check entry)) (Compared.entries (Build.read_file "tried.txt"));
  apart Promised.others)
