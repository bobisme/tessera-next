(* programs/tstat, only in ./check all: what it does with tables is std.csv, and good/csv.tes tests that after each edit. *)

open Harness

(* The files of programs/tstat/task.md, and what else it asks for. *)
let path = "../programs/tstat/src/main.tes"

let others = [ "arguments.tes"; "measurements.tes"; "report.tes"; "summary.tes" ]

let files =
  [
    ("before.csv", "bench,ms\nsort,3\nparse,1.5\nsort,1\n\"a, \"\"b\"\"\",7\nparse,2.5\n");
    ("after.csv", "ms,bench\n4,sort\n0,new\n1,parse\n");
    ("fast.csv", "bench,ms\n\"two\nlines\",4\nsort,fast\n");
    ("header.csv", "bench,ms\n");
  ]

let cases =
  let columns = [ "--by"; "bench"; "--value"; "ms" ] in
  let usage = "\nusage: tstat summary FILE --by COLUMN --value COLUMN\n       tstat compare BEFORE AFTER --by COLUMN --value COLUMN\n(code 2)" in
  [
    ( "summary" :: "before.csv" :: columns,
      "group,count,mean,median,deviation,least,most\n\"a, \"\"b\"\"\",1,7.0,7.0,0.0,7.0,7.0\nparse,2,2.0,2.0,0.5,1.5,2.5\nsort,2,2.0,2.0,1.0,1.0,3.0\n(code 0)" );
    ( [ "compare"; "--value"; "ms"; "before.csv"; "--by"; "bench"; "after.csv" ],
      "group,before,after,change,status\n\"a, \"\"b\"\"\",7.0,,,only before\nnew,,0.0,,only after\nparse,2.0,1.0,-50.0,both\nsort,2.0,4.0,100.0,both\n(code 0)" );
    ("summary" :: "fast.csv" :: columns, "fast.csv: line 4, ms: \"fast\" is not a number\n(code 1)");
    ("compare" :: "before.csv" :: "header.csv" :: columns, "header.csv: there are no rows below the header\n(code 1)");
    ([ "summary"; "before.csv"; "--by"; "case"; "--value"; "ms" ], "before.csv: line 1: there is no column case, only bench, ms\n(code 1)");
    ("summary" :: "missing.csv" :: columns, "reading missing.csv: NotFound\n(code 1)");
    ([ "summary"; "before.csv"; "--by" ], "--by needs the name of a column" ^ usage);
    ([], "the command is missing" ^ usage);
  ]

let () = part __FILE__ ~side:"programs" (fun () -> if everything then program ~tests_of:others path files cases)
