(* programs/site, only in ./check all: its own tests, which write pages into memory. *)

open Harness

let others =
  [ "colors.tes"; "cursor.tes"; "document.tes"; "extras.tes"; "folder.tes"; "html.tes"; "inline.tes"; "markdown.tes"; "pages.tes"; "paths.tes" ]

(* `slow`: the evaluator would need 4 G instructions for them. *)
let () = part __FILE__ ~side:"programs" (fun () -> if everything then good_file ~slow:true ~others "../programs/site/src/main.tes")
