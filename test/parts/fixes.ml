(* tessera check --fix and --json: fixed.txt, and what no program shows. *)

open Harness

let () = part __FILE__ (fun () ->
  let programs = read_list "fixed.txt" in
  apart (fun check ->
    List.iter (fun (name, text, wanted) -> check ("fixed: " ^ name) ~got:(Fixing.said text) ~wanted) programs;
    check "fixed: somebody saves a file meanwhile" ~got:(Fixing.meanwhile (Filename.temp_dir ~temp_dir:folder "fixes" ""))
      ~wanted:"b.tes has changed meanwhile, so nothing is written\nc.tes has changed meanwhile, so nothing is written\nold\nold\na.tes: written\nb.tes: written\nnew\nnew\n";
    check "json: any character" ~got:(Tessera.Fix.json_text "a\001\"\\\n\255é\127") ~wanted:"\"a\\u0001\\\"\\\\\\n\xef\xbf\xbdé\\u007f\"";
    check "json: long lists are cut, and say so" ~got:(Fixing.cut ())
      ~wanted:"50 messages, 69 places, more: 6 and 5; 3 older\n56 messages, 80 places, more: 0 and 0; 3 older"))
