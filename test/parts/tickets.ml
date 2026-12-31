(* programs/tickets. *)

open Harness

(* The example of programs/tickets/task.md, with a new priority, with another state, and no JSON. *)
let path = "../programs/tickets/program.tes"

let files =
  let two priority state =
    Printf.sprintf
      "[\n  {\"id\": 7, \"title\": \"Login fails\", \"priority\": \"high\", \"state\": \"%s\",\n   \"labels\": [\"auth\", \"customer\"], \"opened\": \"2026-12-01\", \
       \"assignee\": \"ida\", \"url\": \"https://...\"},\n  {\"id\": 9, \"title\": \"Typo\", \"priority\": \"%s\", \"state\": \"open\",\n   \"labels\": [], \
       \"opened\": \"2026-12-20\", \"url\": {\"new\": [null, {}]}}\n]\n"
      state priority
  in
  [ ("tickets", two "low" "in-progress"); ("critical", two "critical" "open"); ("waiting", two "low" "waiting"); ("page", "<html>") ]

let cases =
  let usage = "\nusage: tickets FILE --today YYYY-MM-DD [--least PRIORITY] [--label LABEL] [--json]\n(code 2)" in
  let today = [ "--today"; "2026-12-27" ] in
  [
    ("tickets" :: today, "!#7 high, in-progress, 26 days, ida: Login fails\n(code 0)");
    ([ "tickets"; "--least"; "low" ] @ today, "!#7 high, in-progress, 26 days, ida: Login fails\n#9 low, open, 7 days, nobody: Typo\n(code 0)");
    ( [ "tickets"; "--json"; "--least"; "low" ] @ today,
      "[{\"id\":7,\"priority\":\"high\",\"state\":\"in-progress\",\"days\":26},{\"id\":9,\"priority\":\"low\",\"state\":\"open\",\"days\":7}]\n(code 0)" );
    ("critical" :: today, "critical: [1].priority: \"critical\" is none of low, normal, high, urgent\n(code 1)");
    ("waiting" :: today, "waiting: [0].state: \"waiting\" is none of open, in-progress, on-hold, closed\n(code 1)");
    ("page" :: today, "page: expected a list, found '<'\n(code 1)");
    ([ "tickets"; "--today"; "2026-02-30" ], "--today: there is no day 2026-02-30" ^ usage);
    ([ "tickets" ], "--today is missing" ^ usage);
  ]

let () = part __FILE__ ~side:"programs" (fun () -> program path files cases)
