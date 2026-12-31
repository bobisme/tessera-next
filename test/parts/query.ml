(* programs/query, only in ./check all. *)

open Harness

(* programs/query, SQL over CSV files: only a few examples here, since the suite has to stay cheap. Its own tests (tessera test) and programs/query/judge.py,
   which asks SQLite the same, run by hand before a landing of this program. *)
let path = "../programs/query/src/main.tes"

let files = [ ("sales.csv", "city,price,sold\nOslo,12.5,3\nBergen,8,\n\"\xC3\x85, i\",9.5,10\n") ]

let cases =
  [
    ([ "select city c, price * 2 from sales where price > 8 order by sold desc"; "sales.csv" ], "c,price * 2\n\"\xC3\x85, i\",19.0\nOslo,25.0\n(code 0)");
    ( [ "--table"; "select lower(city) c, case when sold in (3, 4) then round(price) end p from sales"; "sales.csv" ],
      "c          p\n------  ----\noslo    13.0\nbergen      \n\xC3\xA5, i        \n(code 0)" );
    ( [ "select sold > 5 many, count(*), max(price) from sales group by many having count(*) > 0 order by 2, 1"; "sales.csv" ],
      "many,count(*),max(price)\n,1,8.0\nfalse,1,12.5\ntrue,1,9.5\n(code 0)" );
    ([ "select town from sales"; "sales.csv" ], "query: there is no column town, only city, price, sold\n  select town from sales\n         ^\n(code 1)");
    ([ "select a.city, b.sold from sales a left join sales b on a.sold = b.sold and b.price > 9"; "sales.csv" ], "city,sold\nOslo,3\nBergen,\n\"\xC3\x85, i\",10\n(code 0)");
    ([ "select a from b"; "b.csv" ], "query: b.csv: NotFound\n(code 1)");
  ]

let () =
  part __FILE__ ~side:"programs" (fun () ->
      if everything then with_files files @@ fun where -> words where path ~evaluator_only:true ~words_files:files cases "")
