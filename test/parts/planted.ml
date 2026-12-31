(* programs/planted, only in ./check all. *)

open Tessera
open Harness

(* A real run takes a copy of this repository, dune and half a minute: by hand, next to test/planted.py. Here are its own tests, and planted_trial.sh, where it runs in a small repository. *)
let path = "../programs/planted/src/main.tes"

(* In the same process as the usual runs, so that its machine code is made once. *)
let trial program _ = [ Build.execute "/bin/sh" [ "planted_trial.sh"; program; Filename.concat (Sys.getcwd ()) "planted_tools" ] ]

let () =
  part __FILE__ ~side:"programs" (fun () ->
      if everything then begin
        let checked = mistakes path (Build.read_file path) in
        good_file path ~checked ~others:[ "entries.tes"; "judge.tes"; "copies.tes" ];
        words "." path ~checked ~reads:[ "planted_trial.sh"; "planted_tools" ] [ ([ "--again"; "a word" ], "cannot read the folder test/planted: NotFound\n(code 1)") ] ~others:trial (Build.read_file "planted_trial.txt" ^ "(code 0)")
      end)
