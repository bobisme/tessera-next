(* programs/linkcheck, only in ./check all. *)

open Harness

(* programs/linkcheck. Folders and all else stand in its own tests, with their files in memory; here is what only a real run shows. As a native
   program it runs in ./check web. *)
let path = "../programs/linkcheck/src/main.tes"

let files =
  [
    ("links.md", "# One\nsee [the\nother](others.md#two) `src/no.ml:3` [x](https://a.b)\n[a](<none here.md>)\n");
    ("others.md", "## Two\n## Two\n[a](links.md#one) [b](others.md#two-1)\n");
    ("latin.md", "caf\xE9");
    ("notes/caf\xE9.md", "[a](nowhere.md)\n");
    ("notes/good.md", "# Good\n");
  ]

let cases =
  [
    ( [ "others.md"; "links.md" ],
      "links.md:3: #two is not clear: this heading stands 2 times in others.md\nlinks.md:3: src/no.ml is gone\nlinks.md:4: there is no file none here.md\n3 problems in 2 files\n(code 1)" );
    ([ "others.md" ], "no problems in 1 file\n(code 0)");
    ([ "notes" ], "notes/caf\xf4\x8f\xbb\xa9.md:1: there is no file notes/nowhere.md\n1 problem in 2 files\n(code 1)");
    ([ "--web"; "nothing.md" ], "linkcheck: there is no file or folder nothing.md\n(code 2)");
    ([ "nothing.md" ], "linkcheck: there is no file or folder nothing.md\n(code 2)");
    ([ "others.md"; "latin.md" ], "linkcheck: latin.md cannot be read: InvalidText\n(code 2)");
  ]

let () = part __FILE__ ~side:"programs" (fun () -> if everything then program ~uses_web:true ~folders:[ "notes" ] ~tests_of:[ "page.tes"; "web.tes" ] path files cases)
