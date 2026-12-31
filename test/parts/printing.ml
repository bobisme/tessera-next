(* Words, files, printing and exit codes of one program: words.tes, loops.tes, never_fails.tes. *)

open Tessera
open Harness

let most = 8 * 1024 * 1024

(* A word that is the name of one of these files stands for the file. *)
let words_files =
  [ ("two", "one\ntwo\n"); ("one", "x"); ("empty", ""); ("bad", "a\xff"); ("wide", String.make 200_000 'a'); ("scores", "10\n20\n12\n"); ("wrong", "10\nabc\n"); ("locked", "a\nb"); ("largest", String.make (most - 1) 'a' ^ "\n"); ("over", String.make (most + 1) 'a') ]

let words_cases =
  [
    ([], "usage: a FILE\n(code 2)");
    ([ "wrong code" ], "stopped: line 20: std.cli.exit requires 1 ≤ code ≤ 125, but code = 200\n(code 101)");
    ([ "quiet" ], "(code 3)");
    ([ "two" ], "2 lines\n2 []\n(code 0)");
    ([ "two"; ""; "ä \"b\"" ], "2 lines\n2 [\"\", \"ä \\\"b\\\"\"]\n(code 0)");
    ([ "one" ], "1 lines\nTooFew\n(code 1)");
    ([ "empty" ], "0 lines\nTooFew\n(code 1)");
    ([ "read"; "largest" ], "empty: false\n(code 0)");
    ([ "over" ], "LimitExceeded: a line, or a file that is read or written whole, may have at most 8 MiB\n(code 1)");
    ([ "bad" ], "InvalidText\n(code 1)");
    ([ "bytes"; "bad" ], "[61, ff]\n(code 0)");
    ([ "all"; "two" ], "one\ntwo\n\n\xc3\xa9\n1\n2\nBadLine(3)\n(code 1)");
    ([ "all"; "bad" ], "InvalidText\n(code 1)");
    ([ "all"; "nothing there" ], "NotFound\n(code 1)");
    ([ "pieces"; "bad" ], "1 Some(2) 8dd06b5ab6b594257e41b7d8dd440a4062eddc67fdab5c13b4dc300176896f6e\n(code 0)");
    ([ "pieces"; "empty" ], "0 None e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\n(code 0)");
    ([ "pieces"; "wide" ], "4 Some(3389) 2287d207f24a941ff3b56c04c8a25ad56b63e3023207b3bb5b4ac0c9869d74be\n(code 0)");
    ([ "pieces"; "locked" ], "Denied\n(code 1)");
    ([ "pieces"; "nothing there" ], "NotFound\n(code 1)");
    ([ "pieces"; "." ], "Failed(\"Is a directory\")\n(code 1)");
    ([ "locked" ], "Denied\n(code 1)");
    ([ "nothing there" ], "NotFound\n(code 1)");
    ([ "" ], "NotFound\n(code 1)");
    ([ "." ], "Failed(\"Is a directory\")\n(code 1)");
    ([ "two"; "\xfe" ], "2 lines\n2 [\"\xf4\x8f\xbb\xbe\"]\n(code 0)");
  ]

let programs_with_words () =
  with_files words_files @@ fun where ->
  Unix.chmod (Filename.concat where "locked") 0;
  (* Words that nobody takes, a full disk, a closed pipe. *)
  let others base plain =
    let shell text = Build.execute "/bin/sh" [ "-c"; text; base; Filename.concat where "two" ] in
    [
      Build.execute plain [ "a \"b\"\n" ];
      shell "\"$0\" \"$1\" > /dev/full";
      shell "\"$0\" all \"$1\" > /dev/full";
      shell "\"$0\" quiet 2>&-; echo $?; \"$0\" 2> /dev/full; echo $?";
      (* It starts when nobody reads any more, however long that takes. *)
      shell "{ while (echo) 2> /dev/null; do sleep 0.01; done; \"$0\" \"$1\"; echo \"code $?\" >&2; } | true";
    ]
  in
  words where ~words_files "words.tes" words_cases ~others
    "this program takes no words, but got \"a \\\"b\\\"\\n\"\n(code 2)\nDiskFull\n(code 1)\nDiskFull\n(code 1)\n3\n2\n(code 0)\nClosed\ncode 1\n(code 0)";
  words where ~words_files "loops.tes"
    [
      ([], "(code 0)");
      ([ "plain"; "tea"; "b" ], "tea\n  e\n  a\nb\n2 in plain\n(code 0)");
      ([ "loud"; "a"; "stop"; "b" ], "a!\n  a\nstopped at 1\n(code 1)");
      ([ "Loud"; "a" ], "\"Loud\" is none of plain, loud\n(code 2)");
    ] "";
  words where ~words_files "print_kinds.tes"
    [ ([], "0\n0\n1\nErr(Bad(1)) true false Err(Bad(2)) true Err(Bad(9))\nbad 1\nida\nErr(Table(line 3: the header has 2 cells, this row 1))\n0\nBad(1)\n(code 1)") ] "";
  words where ~words_files "never_fails.tes" [ ([], "a\n(code 0)") ] ""

let odd_input () =
  match mistakes "odd_input.tes" "main(input: String) → String ← input\n" with
  | Error found -> check "odd_input.tes" ~got:found ~wanted:"a good program"
  | Ok program ->
      native "odd_input.tes" program main [ "a\n\xc3\xa9\xe9" ] (fun o ->
          check "an input that is no UTF-8" ~got:(all show o)
            ~wanted:"stopped: the input is not valid UTF-8: line 2, byte 3 is \\xe9. If it is Latin-1, put iconv -f LATIN1 -t UTF-8 in front\n(code 101)")

let () = part __FILE__ ~side:"programs with words" (fun () -> programs_with_words (); odd_input ())
