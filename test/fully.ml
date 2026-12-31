(* After an edit some long tests take only the first or every second of their cases. All of them run in ./check all, so before each landing, and where mistakes are planted. *)

let now = List.exists (fun name -> Sys.getenv_opt name <> None) [ "TESSERA_TEST_ALL"; "TESSERA_PLANTED" ]
let some all = if now then all else List.filteri (fun i _ -> i mod 2 = 0) all
