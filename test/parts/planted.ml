(* programs/planted, only in ./check all. *)

open Tessera
open Harness

(* A real run takes a copy of this repository, dune and half a minute: by hand, next to test/planted.py. Here are its own tests, and planted_trial.sh, where it runs in a small repository. *)
let path = "../programs/planted/src/main.tes"

let trial () =
  match mistakes path (Build.read_file path) with
  | Error why -> check "planted" ~got:why ~wanted:"no mistake"
  | Ok program ->
      native_job "planted" program ~made:"planted" Lower.run_lowered ~inputs:[ Build.read_file "planted_trial.sh" ]
        (fun text base -> Build.link_text text base; [ Build.execute "/bin/sh" [ "planted_trial.sh"; base ] ])
        (fun outcomes -> check "planted in a small repository" ~got:(String.concat "" (List.map show outcomes)) ~wanted:(Build.read_file "planted_trial.txt" ^ "(code 0)"))

let () =
  part __FILE__ ~side:"programs" (fun () ->
      if everything then begin
        program ~tests_of:[ "entries.tes"; "judge.tes"; "copies.tes" ] path [] [ ([ "--again"; "a word" ], "cannot read the folder test/planted: NotFound\n(code 1)") ];
        trial ()
      end)
