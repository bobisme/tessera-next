(* programs/foldiff, only in ./check all. *)

open Harness

(* Its own tests have files in memory, which are texts there. Here are those that are none, and the words of the command. *)
let path = "../programs/foldiff/src/main.tes"

(* Longer than what is read at once: one pair that differs, one that is equal and one that has moved. The evaluator needs 0.1 G for each. *)
let long last = String.make 70_000 '\xfe' ^ last

let files =
  [
    ("old/photos/a.jpg", long "m");
    ("new/photos/2026/beach.jpg", long "m");
    ("old/changed.jpg", long "a");
    ("new/changed.jpg", long "b");
    ("old/same.jpg", long "c");
    ("new/same.jpg", long "c");
    ("new/longer", "\xff\xff");
    ("old/longer", "\xff");
    ("new/.hidden", "h");
    ("file/shut", "a");
    ("odd/caf\xe9", "a");
    ("odd/caf\xe8", "b");
    ("odder/caf\xe8", "a");
    ("odder/z", "z");
    ("folder/shut/a", "a");
  ]

let cases =
  [
    ( [ "old"; "new" ],
      "+ .hidden\n~ changed.jpg (70001 → 70001 bytes)\n~ longer (1 → 2 bytes)\n> photos/a.jpg → photos/2026/beach.jpg\n1 added, 0 removed, 2 changed, 1 moved, 1 the same\n(code 1)" );
    ([ "old"; "--ignore"; "photos"; "old/" ], "0 added, 0 removed, 0 changed, 0 moved, 3 the same\n(code 0)");
    ([ "odd"; "odder" ], "~ caf\xf4\x8f\xbb\xa8 (1 → 1 bytes)\n- caf\xf4\x8f\xbb\xa9\n+ z\n1 added, 1 removed, 1 changed, 0 moved, 0 the same\n(code 1)");
    ([ "old"; "newer" ], "foldiff: there is no folder newer\n(code 2)");
    ([ "old"; "file" ], "foldiff: cannot read file/shut: Denied\n(code 2)");
    ([ "folder"; "old" ], "foldiff: cannot read folder/shut/: Denied\n(code 2)");
    ([ "old" ], "foldiff: expected 2 folders, got 1\nusage: foldiff OLD NEW [--ignore NAME]...\n(code 2)");
  ]

let foldiff () =
  let checked = mistakes path (Tessera.Build.read_file path) in
  good_file ~slow:true path ~checked ~others:[ "folder.tes"; "difference.tes" ];
  with_files files @@ fun where ->
  (* The folders too are words that stand for a place in there. *)
  (* Links count nowhere, whatever they lead to. *)
  Unix.symlink "same.jpg" (Filename.concat where "new/link");
  Unix.symlink "nowhere" (Filename.concat where "new/dead");
  Unix.symlink ".." (Filename.concat where "old/up");
  Unix.chmod (Filename.concat where "file/shut") 0;
  let shut = Filename.concat where "folder/shut" in
  Unix.chmod shut 0;
  behind := (fun () -> Unix.chmod shut 0o700) :: !behind;
  let others own _ = [ Tessera.Build.execute "/bin/sh" [ "-c"; "\"$0\" \"$1\" \"$1\" > /dev/full"; own; Filename.concat where "old" ] ] in
  words where path ~checked ~words_files:(List.map (fun name -> (name, "")) [ "old"; "old/"; "new"; "newer"; "file"; "folder"; "odd"; "odder" ]) cases ~others "foldiff: cannot print: DiskFull\n(code 2)"

let () = part __FILE__ ~side:"programs" (fun () -> if everything then foldiff ())
