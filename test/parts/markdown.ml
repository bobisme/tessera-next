(* programs/markdown, the package that site and linkcheck use, only in ./check all: its own tests, which do not run with those of the two. *)

open Harness

let others = [ "blocks.tes"; "cursor.tes"; "document.tes"; "inline.tes"; "target.tes" ]
let () = part __FILE__ ~side:"programs" (fun () -> if everything then good_file ~slow:true ~others "../programs/markdown/src/lib.tes")
