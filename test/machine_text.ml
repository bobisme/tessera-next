(* The last step from a program to its machine code, as the suite takes it. The keys of results.ml hang on this file and on the modules of src/ that it
   uses, found by ocamldep. So it calls nothing else of test/, since modules.txt has only this file from there. *)

open Tessera

let of_lowered lowered = Clif.program (Planned.counted lowered)
