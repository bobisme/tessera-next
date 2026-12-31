(* std.process: process.tes starts other programs. *)

open Tessera
open Harness

let other_programs () =
  List.iter (fun (name, value) -> Unix.putenv name value) [ ("TEA", "green"); ("COFFEE", "black"); ("TESSERA_JSON", "1"); ("TZ", "UTC") ];
  let wanted = Build.read_file "process.txt" in
  words "." "process.tes" ~words_files:[] (([], wanted) :: (if everything then [ ([ "dear" ], Build.read_file "process_dear.txt") ] else []))
    ~others:(fun base _ -> [ Build.execute "/bin/sh" [ "-c"; "trap '' CHLD; exec \"$0\""; base ] ]) (* else nobody would hear how a program ended *)
    wanted

let () = part __FILE__ ~side:"other programs" other_programs
