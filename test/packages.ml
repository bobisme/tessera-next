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
  let said ({ name; version; edition; dependencies } : Manifest.t) =
    String.concat " " ([ name; version; edition ] @ List.map (fun (one : Manifest.dependency) -> one.package ^ "=" ^ one.folder) dependencies)
  in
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
  let one = write "one.tes" "b ← self.other.a\nc ← self.more.a\n" in
  ignore (write "other.tes" "pub a ← 1\n");
  tessera [ "check"; one ]
    ~wanted:
      (Printf.sprintf
         "%s:1:5: self is the package of this file, and there is none: put its files into a folder src/, and beside that tessera.toml with the two lines [package] and name = \"alone\"\n\
         \  b ← self.other.a\n      ^\n(code 1)"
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

(* ---- programs with packages ---- *)

(* The lists packages_used.txt and packages_allowed.txt: behind --- stands the name of a file, or a link and what it points to. The program is app/src/main.tes. *)
let write_all root text =
  let rec folder path = if not (Sys.file_exists path) then (folder (Filename.dirname path); Unix.mkdir path 0o755) in
  let finish = function
    | None -> ()
    | Some (name, lines) -> (
        let place name = Filename.concat root name in
        match Str.split (Str.regexp_string " → ") name with
        | [ link; target ] -> folder (Filename.dirname (place link)); Unix.symlink target (place link)
        | _ -> folder (Filename.dirname (place name)); Build.write_file (place name) (String.concat "\n" (List.rev lines) ^ "\n"))
  in
  let step now line =
    if String.starts_with ~prefix:"--- " line then (finish now; Some (String.sub line 4 (String.length line - 4), []))
    else Option.map (fun (name, lines) -> (name, line :: lines)) now
  in
  finish (List.fold_left step None (String.split_on_char '\n' text))

let main_file = "app/src/main.tes"

(* What the compiler says, or else the program. `root` ends with a /. *)
let checked ?(whole = true) ?keep without root =
  let path = root ^ main_file in
  match Files.program ~wanted:(if whole then Whole else Mistakes) ?keep ~read:Build.try_read path (Build.read_file path) with
  | Ok program, _ -> Ok program
  | Error found, _ -> Error (String.concat "\n" (List.map (fun ((pos : Syntax.pos), message) -> without root (Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message)) found))
  | exception Syntax.Mistake (pos, message) -> Error (without root (Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message))

(* The names of a package that is the same as before are made when somebody asks for the first of them. Only main.tes changes here. For each kind of name: the same mistakes, or the same
   code, as if nothing had been kept. *)
let asked_of_package folder =
  let root = Filename.concat folder "asked" ^ "/" in
  write_all root
    "--- app/tessera.toml\n[package]\nname = \"app\"\n[dependencies]\nshapes = { path = \"../shapes\" }\n--- app/src/main.tes\nmain(input: String) → String ← input\n--- shapes/tessera.toml\n[package]\nname = \"shapes\"\n--- shapes/src/lib.tes\npub Box\npub Key\npub Cell\npub self.box.boxOf\npub empty: Box ← ⟨size: 0, ..⟩\npub twice(n: Cell) → I64 ← n × 2\n--- shapes/src/box.tes\npub type Box ← ⟨size: I64, name: String ← \"none\"⟩\n  requires size ≥ 0\n  pub weight(box: Box) → I64 ← box.size\n  secret(box: Box) → I64 ← 0 - box.size\n  (a: Box) + (b: Box) ← ⟨..a, size: abs(a.size + b.size)⟩\npub opaque type Key ← ⟨code: I64⟩\n  pub first(n: I64) → Key ← ⟨code: n⟩\n  f\"{key}\" ← f\"key {key.code}\"\npub type Cell ← I64[0..<9]\npub boxOf(n: I64) → Box ← ⟨size: abs(n), ..⟩\npub inside(n: I64) → I64 ← n\n";
  let main = root ^ main_file in
  let said ?keep ?(wanted = Reach.Whole) body =
    match Files.program ?keep ~wanted ~read:Build.try_read main (Printf.sprintf "main(input: String) → String ← f\"{%s}\"\n" body) with
    | Ok program, _ -> Ok (fst (Lower.run program))
    | Error found, _ -> Error (String.concat "\n" (List.map (fun ((pos : Syntax.pos), message) -> Printf.sprintf "%d:%d: %s" pos.line pos.col message) found))
    | exception Syntax.Mistake (_, message) -> Error message
  in
  let one (body, is_good) =
    let fresh = said body in
    let kept wanted = ignore (said ~keep:0 "length(input)"); said ~keep:0 ~wanted body in
    let text = function Ok _ -> "good" | Error why -> why in
    Harness.check ("a package, and main asks for " ^ body) ~got:(Printf.sprintf "%b: %s, the same: %b %b" (Result.is_ok fresh) (text (kept Whole)) (kept Whole = fresh) (kept Main = fresh)) ~wanted:(Printf.sprintf "%b: %s, the same: true true" is_good (text fresh))
  in
  List.iter one
    [
      ("shapes.boxOf(2)", true);
      ("shapes.boxOf(2) + shapes.empty", true);
      ("weight(shapes.boxOf(2))", true);
      ("shapes.Box⟨size: 1, ..⟩", true);
      ("shapes.Box.make(⟨size: length(input), name: input⟩)", true);
      ("shapes.Key.first(3)", true);
      ("map([1, 2], n ↦ shapes.boxOf(n).size)", true);
      ("shapes.twice(4)", true);
      ("shapes.twice(9)", false);
      ("shapes.inside(1)", false);
      ("shapes.Box.secret(shapes.empty)", false);
      ("shapes.Key⟨code: 3⟩", false);
      ("shapes.boxOf(2) + 1", false);
    ]

(* What a package offers has to be looked at again although neither src/lib.tes nor a file that it names has changed: here only the file behind that one. *)
let offered_from_afar folder =
  let root = Filename.concat folder "afar" ^ "/" in
  let deep alike = Printf.sprintf "pub type Shape ← ⟨size: I64⟩\npub type Alike ← %s\n" alike in
  write_all root
    (Printf.sprintf
       "--- app/tessera.toml\n[package]\nname = \"app\"\n[dependencies]\nshapes = { path = \"../shapes\" }\n--- app/src/main.tes\nmain(input: String) → String ← f\"{shapes.many([])}{input}\"\n--- shapes/tessera.toml\n[package]\nname = \"shapes\"\n--- shapes/src/lib.tes\npub self.types.many\n--- shapes/src/types.tes\npub many(all: Array Alike) → I64 ← length(all)\n--- shapes/src/deep.tes\n%s"
       (deep "I64"));
  let main = root ^ main_file in
  let said ?keep () = match Files.program ?keep ~read:Build.try_read main (Build.read_file main) with Ok _, _ -> "good" | Error found, _ -> String.concat "\n" (List.map snd found) in
  let before = said ~keep:0 () in
  Build.write_file (root ^ "shapes/src/deep.tes") (deep "Shape");
  let after = said ~keep:0 () in
  Harness.check "a package offers a type that it does not name, since a file behind another one has changed" ~got:(Printf.sprintf "%s, then %s" before after) ~wanted:("good, then " ^ said ());
  Harness.check "and that is a mistake" ~got:(string_of_bool (after <> "good")) ~wanted:"true"

(* What check, test and run have kept must not outlive a change in a package, in what it offers or in what it may do. *)
let kept_command tessera folder =
  let root = Filename.concat folder "keeps" ^ "/" in
  let write name text = Build.write_file (root ^ name) text in
  let uses_notes = "[package]\nname = \"app\"\n[dependencies]\nnotes = { path = \"../notes\" }\n" in
  write_all root
    (Printf.sprintf
       "--- app/tessera.toml\n%s--- app/src/main.tes\nmain() → Result Unit IOError\n  uses stdout\n  ← std.io.print(twice(1))\ntwice(n: I64) → String ← f\"{notes.text(n)}{notes.text(n)}\"\ntest \"twice\"\n  assert twice(1) = \"n1n1\"\n--- notes/tessera.toml\n[package]\nname = \"notes\"\n--- notes/src/lib.tes\npub self.text.text\n--- notes/src/text.tes\npub text(n: I64) → String ← f\"n{n}\"\ntest \"its own\"\n  assert false\n"
       uses_notes);
  let main = root ^ main_file in
  let check wanted = tessera [ "check"; main ] ~wanted:(wanted ^ if wanted = "" then "(code 0)" else "(code 1)") in
  check "";
  check "";
  tessera [ "test"; main ] ~wanted:"1 tests run, 0 failed\n(code 0)";
  tessera [ "test"; main ] ~wanted:"0 tests run, 0 failed; 1 unchanged since they passed\n(code 0)";
  write "notes/src/text.tes" "pub text(n: I64) → String ← f\"m{n}\"\n";
  tessera [ "test"; main ] ~wanted:"FAILED \"twice\"\n  line 6: this does not hold: \"m1m1\" = \"n1n1\"\n1 tests run, 1 failed\n(code 1)";
  tessera [ "run"; main ] ~wanted:"m1m1\n(code 0)";
  (* It does something now that nobody has allowed. The program says so itself, so its own signatures are right. *)
  write "app/src/main.tes" "main() → Result Unit IOError\n  uses stdout, fs.read\n  ← std.io.print(notes.text(1))\n";
  write "notes/src/text.tes" "pub text(n: I64) → String\n  uses fs.read\n  ← if std.fs.readText(\"none\") is Ok(_) then \"there\" else f\"m{n}\"\n";
  let refused line =
    Printf.sprintf
      "%snotes/src/text.tes:3:8: the package notes uses fs.read; this program gets there from %s:3. Only the owner of the project decides whether it may: ask before you write %s below [notes] in %sapp/tessera.permissions.toml\n    ← if std.fs.readText(\"none\") is Ok(_) then \"there\" else f\"m{n}\"\n         ^\n"
      root main line root
  in
  check (refused "uses = [\"fs.read\"]");
  write "app/tessera.permissions.toml" "[notes]\nuses = [\"fs.read\"]\n";
  check "";
  tessera [ "run"; main ] ~wanted:"m1\n(code 0)";
  write "app/tessera.permissions.toml" "[notes]\nuses = [\"fs.write\"]\n";
  let refused = refused "uses = [\"fs.write\", \"fs.read\"]" in
  check refused;
  tessera [ "run"; main ] ~wanted:(refused ^ "(code 1)");
  write "app/tessera.permissions.toml" "[notes]\nuses = [\"fs\"]\n";
  check "";
  (* What it offers, and whether it is there at all. *)
  write "notes/src/lib.tes" "pub other ← 1\n";
  let at = "\n    ← std.io.print(notes.text(1))\n                   ^\n" in
  check (Printf.sprintf "%s:3:18: the package notes offers no value text; all that it offers stands in its src/lib.tes%s" main at);
  write "notes/src/lib.tes" "pub self.text.text\n";
  check "";
  (* The owner of a package learns it too, not only those who use it. *)
  write "notes/src/lib.tes" "pub self.text.text\npub self.row.row\n";
  write "notes/src/row.tes" "pub type Row ← ⟨n: I64⟩\npub row: Row ← ⟨n: 1⟩\n";
  let lib = root ^ "notes/src/lib.tes" in
  tessera [ "check"; lib ]
    ~wanted:(Printf.sprintf "%s:2:1: this package offers row, but not the type Row in it, so others could not name that; write pub Row in lib.tes, too\n  pub self.row.row\n  ^\n(code 1)" lib);
  write "notes/src/lib.tes" "pub self.text.text\n";
  check "";
  write "app/tessera.toml" "[package]\nname = \"app\"\n";
  write "app/tessera.permissions.toml" "";
  check (Printf.sprintf "%s:3:18: there is no value notes; for a file of your own write self.notes.text%s" main at)
