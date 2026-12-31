(* unchanged.txt and places.txt: what tessera test and tessera places keep and say. *)

open Tessera
open Harness

let () = part __FILE__ ~side:"small ones" (fun () ->
  List.iter (fun entry -> apart (fun check -> Keys.changes check [ entry ])) (read_list "unchanged.txt");
  Keys.unknown check;
  apart (fun check -> Take_notice.changes check (Build.read_file "places.txt"));
  apart Take_notice.others;
  List.iter apart [ Keys.kept; Keys.old_digests; Keys.hints; Keys.ended_together; Keys.left_behind; Keys.left_open ])
