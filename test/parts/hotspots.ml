(* programs/hotspots, only in ./check all: it needs git. *)

open Tessera
open Harness

(* A small history for programs/hotspots, as git takes it: a commit for each day with its files, each with its text. The last one is large. *)
let one i (subject, files) =
  let file (name, text) = Printf.sprintf "M 644 inline %s\ndata %d\n%s\n" name (String.length text) text in
  Printf.sprintf "commit refs/heads/main\ncommitter A <a@b> %d +0000\ndata %d\n%s\n%s" (1764590400 + (i * 86400)) (String.length subject) subject (String.concat "" (List.map file files))

(* Two names that differ only in a byte that is no UTF-8. *)
let odd = String.concat "" (List.mapi one [ ("one", [ ("caf\xe9", "1\n"); ("caf\xe8", "1\n2\n") ]); ("two", [ ("caf\xe9", "2\n") ]) ])

let history =
  let many = List.init 51 (fun i -> (Printf.sprintf "many/%d" i, "x\n")) in
  let commits =
    [
      ("one", [ ("src/a.ml", "1\n2\n"); ("src/b.ml", "1\n") ]);
      ("a\ttab", [ ("src/a.ml", "1\n3\n"); ("src/b.ml", "1\n2\n"); ("café 1.md", "a") ]);
      ("a picture", [ ("cover.png", "\000\001") ]);
      ("only a", [ ("src/a.ml", "") ]);
      ("many", many);
    ]
  in
  String.concat "" (List.mapi one commits)

(* What it says of that agrees with another program, which has the rules once more. *)
let cases =
  [
    ( [ "history" ],
      "5 commits, 55 files, 2025-12-01 to 2025-12-05\n\nfiles that change most often\n  commits    added    deleted  file\n        3        3          3  src/a.ml\n        2        2          0  src/b.ml\n        1        1          0  café 1.md\n        1        1          0  many/0\n        1        1          0  many/1\n        1        1          0  many/10\n        1        1          0  many/11\n        1        1          0  many/12\n        1        1          0  many/13\n        1        1          0  many/14\n\nfiles that change together\n  commits    share  files\n        2      67%  src/a.ml, src/b.ml\n\ncommits that touch the most files\n  files    lines  commit\n     51       51  c0ab8a7 2025-12-05 many\n      3        4  da07ceb 2025-12-02 a tab\n      2        3  e0529b4 2025-12-01 one\n      1        2  0f2e6c6 2025-12-04 only a\n      1        0  06a0d4f 2025-12-03 a picture\nleft out of the pairs: 1 commit with more than 50 files\n(code 0)" );
    ( [ "history"; "--json"; "--lines"; "2" ],
      "{\"commits\":5,\"files\":55,\"first\":\"2025-12-01\",\"last\":\"2025-12-05\",\"often\":[{\"name\":\"src/a.ml\",\"commits\":3,\"added\":3,\"deleted\":3},{\"name\":\"src/b.ml\",\"commits\":2,\"added\":2,\"deleted\":0}],\"pairs\":[{\"files\":[\"src/a.ml\",\"src/b.ml\"],\"together\":2,\"either\":3}],\"largest\":[{\"hash\":\"c0ab8a7\",\"day\":\"2025-12-05\",\"subject\":\"many\",\"files\":51,\"lines\":51},{\"hash\":\"da07ceb\",\"day\":\"2025-12-02\",\"subject\":\"a tab\",\"files\":3,\"lines\":4}],\"leftOut\":1}\n(code 0)" );
    ( [ "--since"; "2025-12-02"; "history"; "--until"; "2025-12-04"; "--folder"; "src" ],
      "2 commits, 2 files, 2025-12-02 to 2025-12-04\n\nfiles that change most often\n  commits    added    deleted  file\n        2        1          3  src/a.ml\n        1        1          0  src/b.ml\n\ncommits that touch the most files\n  files    lines  commit\n      2        3  da07ceb 2025-12-02 a tab\n      1        2  0f2e6c6 2025-12-04 only a\n(code 0)" );
    ( [ "history"; "--folder"; "nothing" ],
      "no commits\n(code 0)" );
    ([ "empty" ], "no commits\n(code 0)");
    ( [ "odd"; "--lines"; "1" ],
      "2 commits, 2 files, 2025-12-01 to 2025-12-02\n\nfiles that change most often\n  commits    added    deleted  file\n        2        2          1  caf\xf4\x8f\xbb\xa9\n\ncommits that touch the most files\n  files    lines  commit\n      2        3  de15f98 2025-12-01 one\n(code 0)" );
    ( [ "made" ],
      "git: exit code 128: fatal: cannot change to 'made': Not a directory\n(code 1)" );
    ( [ "--since"; "yesterday" ],
      "--since: \"yesterday\" is no date such as 2024-02-28\nusage: hotspots [REPOSITORY] [--since 2026-12-01] [--until 2026-12-31] [--folder src] [--lines 10] [--json]\n(code 2)" );
  ]

let hotspots () =
  if everything then
    with_files [ ("made", history); ("made_odd", odd) ] @@ fun where ->
    let git = Build.execute "/bin/sh" [ "-c"; "git init -q \"$0/empty\" && git init -q -b main \"$0/history\" && git -C \"$0/history\" config log.showRoot false && git -C \"$0/history\" fast-import --quiet < \"$0/made\" && git init -q -b main \"$0/odd\" && git -C \"$0/odd\" fast-import --quiet < \"$0/made_odd\""; where ] in
    check "a history for hotspots" ~got:(show git) ~wanted:"(code 0)";
    let hotspots = "../programs/hotspots/src/main.tes" in
    let checked = mistakes hotspots (Build.read_file hotspots) in
    check "the tests of hotspots" ~got:(match checked with Ok program -> show (Eval.run_tests program) | Error found -> found) ~wanted:"18 tests run, 0 failed\n(code 0)";
    words where hotspots ~checked ~words_files:[ ("history", history); ("made", ""); ("empty", ""); ("odd", odd) ] cases ""

let () = part __FILE__ ~side:"other programs" hotspots
