(* programs/site, only in ./check all: its own tests, which write pages into memory, and what needs links, which the disk in memory does not have. *)

open Harness

let others =
  [ "colors.tes"; "extras.tes"; "folder.tes"; "html.tes"; "pages.tes"; "paths.tes" ]

let path = "../programs/site/src/main.tes"

(* An empty folder where a page belongs counts as its own if the list names a file below it, but never behind a link. *)
let site () =
  let checked = mistakes path (Tessera.Build.read_file path) in
  (* `slow`: the evaluator would need 4 G instructions for them. *)
  good_file ~slow:true ~checked ~others path;
  with_files [ ("l/x.md", "# x\n"); ("out/site.json", {|{"files": {"l/x.html/a/b": ["7-7"]}}|}); ("else/x.html/a/c", "") ] @@ fun where ->
  let ( / ) = Filename.concat in
  Sys.remove (where / "else/x.html/a/c");
  Unix.symlink "../else" (where / "out/l");
  let program = where / "site" in
  let made = Tessera.Build.execute "../bin/main.exe" [ "build"; path; "-o"; program ] in
  if made.code <> 0 then failwith (made.out ^ made.err);
  (* It takes only pages in the folder where it starts. *)
  let ran = Tessera.Build.execute "/bin/sh" [ "-c"; "cd \"$0\" && ./site l --to out"; where ] in
  check "site: a folder behind a link is in the way" ~got:(Printf.sprintf "%s%s(code %d)" ran.out ran.err ran.code) ~wanted:"site: out/l/x.html is there already, and I did not make it\n(code 2)";
  check "site: what is behind a link stays" ~got:(string_of_bool (Sys.is_directory (where / "else/x.html/a"))) ~wanted:"true"

let () = part __FILE__ ~side:"programs" (fun () -> if everything then site ())
