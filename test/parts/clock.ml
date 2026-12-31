(* programs/clock. *)

open Harness

(* What its request shows, and the wrong input that it names. *)
let path = "../programs/clock/program.tes"

let cases =
  [
    ([ "at"; "tue"; "02:15" ], "Oslo        tue 03:15\nKolkata     tue 07:45\nSt. John's  mon 22:45\nHonolulu    mon 16:15\nKiritimati  tue 16:15\n(code 0)");
    ([ "meet"; "tue"; "45" ], "tue 02:30 UTC, 3 of 5: Kolkata, Honolulu, Kiritimati\n(code 0)");
    ([ "meet"; "tus"; "45" ], "no day called \"tus\"\n(code 1)");
    ([ "at"; "tue"; "25:10" ], "25:10 is no time\n(code 1)");
    ([ "meet"; "tue"; "601" ], "a meeting takes 1 to 600 minutes\n(code 1)");
  ]

let () = part __FILE__ ~side:"programs" (fun () -> with_files [] @@ fun where -> words where path cases "")
