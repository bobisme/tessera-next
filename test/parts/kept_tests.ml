(* unchanged.txt and places.txt: what tessera test and tessera places keep and say. *)

open Tessera
open Harness

let () = part __FILE__ ~side:"small ones" (fun () ->
  List.iter (fun ((name, _, _) as entry) -> apart ~about:name (fun check -> Keys.changes check [ entry ])) (read_list "unchanged.txt");
  Keys.unknown check;
  apart (fun check -> Take_notice.changes check (Build.read_file "places.txt"));
  apart Take_notice.others;
  List.iter
    (fun (about, work) -> apart ~about work)
    [ ("kept", Keys.kept); ("old digests", Keys.old_digests); ("hints", Keys.hints); ("ended together", Keys.ended_together); ("own folders", Keys.own_folders); ("left behind", Keys.left_behind); ("left open", Keys.left_open) ])
