(* repaired.txt: what a message says works when it is pasted into the program. *)

open Harness

let () = part __FILE__ (fun () ->
  let programs = read_list "repaired.txt" in
  apart (fun check ->
    List.iteri
      (fun i (name, text, wanted) -> check ("repaired: " ^ name) ~got:(Repaired.said ~without ~root:(Printf.sprintf "%s/repaired%d-" folder i) text wanted) ~wanted)
      programs))
