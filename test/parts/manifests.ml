(* packages.txt: tessera.toml, and where a package ends. *)

open Harness

let () = part __FILE__ (fun () ->
  List.iter (fun (name, text, wanted) -> check ("tessera.toml: " ^ name) ~got:(Packages.read text) ~wanted) (read_list "packages.txt");
  apart (fun check -> Packages.edges check (Filename.concat folder "edges")))
