(* programs/sales. Its tests cost half a G, and what it does shows in its cases, which run after each edit. *)

open Harness

(* The table of programs/sales/task.md, and tables with something broken. *)
let path = "../programs/sales/program.tes"

let files =
  let table rows = String.concat "\n" ("Order no,day,city,amount,currency,rep,returned,note" :: rows) ^ "\n" in
  let first = "1001,2026-03-02,Bergen,120.50,EUR,ida,," in
  [
    ( "orders.csv",
      table
        [
          first; "1002,2026-03-02,Oslo,80,EUR,tom,,\"late, twice\""; "1003,2026-03-03,Bergen,99.50,EUR,ida,,"; "1004,2026-04-01,Oslo,240.25,EUR,kim,,gift";
          "1005,2026-03-09,Voss,60,EUR,kim,2026-03-20,";
        ] );
    ("amount.csv", table [ first; "1002,2026-03-02,Oslo,8O,EUR,tom,," ]);
    ("day.csv", table [ "1001,2026-03-02,Bergen,120.50,EUR,ida,,\"two\r\nlines\""; ""; "1002,2026-02-30,Oslo,80,EUR,tom,," ]);
    ("halves.csv", table [ "1,2026-03-31,Oslo,2.67,EUR,tom,,"; "2,2026-03-01,Oslo,2.68,EUR,tom,," ]);
    ("old.csv", "\xEF\xBB\xBFday,city,amount,currency,rep,returned\r  \r2026-03-02,Oslo,80,NOK,tom,\r");
    ("currencies.csv", table [ first; "1002,2026-03-02,Oslo,80,EUR,tom,,"; "1003,2026-03-02,Oslo,80,NOK,tom,,"; "1004,2026-03-02,Oslo,80,SEK,tom,," ]);
    ("columns.csv", "day,city,amount,currency,rep\n2026-03-02,Oslo,80,EUR,tom\n");
  ]

let cases =
  [
    ( [ "orders.csv"; "2026-03" ],
      "Bergen   2 orders   220.00   average 110.00   73.3%\nOslo     1 orders    80.00   average  80.00   26.7%\nmost orders: ida (2)\n(code 0)" );
    ([ "halves.csv"; "2026-03" ], "Oslo   2 orders   5.35   average 2.68   100.0%\nmost orders: tom (2)\n(code 0)");
    ([ "old.csv"; "2026-03" ], "Oslo   1 orders   80.00   average 80.00   100.0%\nmost orders: tom (1)\n(code 0)");
    ([ "currencies.csv"; "2026-03" ], "currencies.csv: line 4: currency: NOK, but EUR in line 2; amounts in two currencies cannot be added up\n(code 1)");
    ([ "orders.csv"; "2026-02" ], "no orders in 2026-02\n(code 0)");
    ([ "amount.csv"; "2026-03" ], "amount.csv: line 3: amount: \"8O\" is no amount with at most two decimals\n(code 1)");
    ([ "day.csv"; "2026-03" ], "day.csv: line 5: day: there is no day 2026-02-30\n(code 1)");
    ([ "columns.csv"; "2026-03" ], "columns.csv: line 1: there is no column returned, only day, city, amount, currency, rep\n(code 1)");
    ([ "orders.csv"; "2026-13" ], "\"2026-13\" is not a month such as 2026-03\n(code 2)");
    ([], "usage: sales TABLE MONTH, such as: sales orders.csv 2026-03\n(code 2)");
  ]

let () = part __FILE__ ~side:"programs" (fun () -> program ~slow_tests:true path files cases)
