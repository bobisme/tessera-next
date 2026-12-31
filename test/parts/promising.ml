(* tried.txt: what check --all says of promises that break. *)

open Tessera
open Harness

let () = part __FILE__ (fun () ->
  List.iter (fun entry -> apart ~about:(List.hd (String.split_on_char '\n' entry)) (fun check -> Promised.changes check entry)) (Fully.some (Compared.entries (Build.read_file "tried.txt")));
  apart Promised.others)
