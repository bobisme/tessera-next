(* Programs with tests that stand in no other list: packages in files/, and two large files. *)

open Harness

let () = part __FILE__ ~side:"other files with tests" (fun () ->
  good_file ~helpers:true "library.tes";
  good_file ~slow:true "long.tes";
  good_file "files/own/src/own.tes";
  good_file "files/inFull/src/main.tes";
  good_file "files/alone/src/main.tes";
  good_file "files/alone/src/lib.tes";
  good_file "files/json/src/json.tes";
  good_file "files/below/src/below.tes" ~others:[ "below_between.tes"; "below_money.tes" ])
