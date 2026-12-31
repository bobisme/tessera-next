(* tessera.toml, and packages for the programs of several files that a test writes. *)

open Tessera

(* The folder for its files. *)
let into root =
  let folder = Filename.concat root Manifest.folder in
  Build.make_folder folder;
  Build.write_file (Filename.concat root Manifest.file) "[package]\nname = \"tested\"\n";
  folder

(* The table packages.txt: what stands in tessera.toml, and what the compiler reads there or says about it. *)
let read text =
  let said ({ name; version; edition } : Manifest.t) = String.concat " " [ name; version; edition ] in
  let one text =
    match Manifest.read Manifest.file text with
    | found -> said found
    | exception Syntax.Mistake (pos, message) -> Printf.sprintf "%d:%d: %s" pos.line pos.col message
  in
  let lines = String.split_on_char '\n' text in
  (* Lines can end as on Windows. *)
  match (one text, one (String.concat "\r\n" lines)) with a, b when a = b -> a | a, b -> a ^ "\nbut with \\r: " ^ b

(* Which tessera.toml belongs to a file, in a process of its own: it goes into folders. *)
let edges (check : string -> got:string -> wanted:string -> unit) folder =
  let inside = into (Filename.concat folder "my-blog") in
  let root = Filename.dirname inside in
  let say inside =
    match Manifest.around ~read:Build.try_read inside with
    | Package (path, _) -> path
    | None_here why -> Str.replace_first (Str.regexp_string "self is the package of this file, ") "" why
  in
  let toml = Filename.concat root Manifest.file in
  let from place inside ~wanted = Sys.chdir place; check (Printf.sprintf "the package of %S from %s" inside (Filename.basename place)) ~got:(say inside) ~wanted in
  from folder "my-blog/src/" ~wanted:"my-blog/tessera.toml";
  from folder (inside ^ "/") ~wanted:toml;
  from root "src/" ~wanted:"tessera.toml";
  from root "./src/" ~wanted:"./tessera.toml";
  from inside "" ~wanted:"../tessera.toml";
  from inside "./" ~wanted:"./../tessera.toml";
  from inside "../src/" ~wanted:"../tessera.toml";
  from root "" ~wanted:"and there is none: the files of a package stand in the folder src/ beside tessera.toml, so move them there";
  Sys.remove toml;
  from folder "my-blog/src/" ~wanted:"and there is none: write my-blog/tessera.toml with the two lines [package] and name = \"myBlog\"";
  from root "" ~wanted:"and there is none: put its files into a folder src/, and beside that tessera.toml with the two lines [package] and name = \"myBlog\"";
  Unix.mkdir toml 0o755;
  from folder "my-blog/src/" ~wanted:"but its my-blog/tessera.toml is no file with text";
  Unix.rmdir toml;
  Unix.mkfifo toml 0o644;
  from root "src/" ~wanted:"but its tessera.toml is no file with text";
  (* The name of the folder counts as it is written, and as it is. *)
  Build.write_file (Filename.concat folder "tessera.toml") "";
  Unix.symlink inside (Filename.concat folder "src");
  from folder "src/" ~wanted:"tessera.toml";
  Unix.symlink (Filename.concat folder "somewhere") (Filename.concat folder "my-blog/src/src");
  Unix.mkdir (Filename.concat folder "somewhere") 0o755;
  Sys.remove toml;
  Build.write_file (Filename.concat inside "tessera.toml") "";
  from folder "my-blog/src/src/" ~wanted:"my-blog/src/tessera.toml"

(* What the command says, and that a file alone needs nothing. *)
let command tessera folder =
  let write name text = Build.write_file (Filename.concat folder name) text; Filename.concat folder name in
  Build.make_folder folder;
  let one = write "one.tes" "use self.other\nuse self.more\nb ← other.a\n" in
  ignore (write "other.tes" "pub a ← 1\n");
  tessera [ "check"; one ]
    ~wanted:
      (Printf.sprintf
         "%s:1:1: self is the package of this file, and there is none: put its files into a folder src/, and beside that tessera.toml with the two lines [package] and name = \"alone\"\n\
         \  use self.other\n  ^\n(code 1)"
         one);
  tessera [ "check"; Filename.concat folder "other.tes" ] ~wanted:"(code 0)";
  let inside = into (Filename.concat folder "whole") in
  let main = Filename.concat inside "main.tes" and toml = Filename.concat folder "whole/tessera.toml" in
  Build.write_file main "a ← 1\n";
  Build.write_file toml "[package]\nnme = \"whole\"\n";
  (* Also if the program has only this file. But what cannot be read is only told to those that need it. *)
  tessera [ "check"; main ] ~wanted:(Printf.sprintf "%s:2:1: there is no key nme; the nearest is name\n  nme = \"whole\"\n  ^\n(code 1)" toml);
  Sys.remove toml;
  Unix.mkdir toml 0o755;
  tessera [ "check"; main ] ~wanted:"(code 0)"
