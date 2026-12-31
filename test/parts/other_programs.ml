(* std.process: process.tes and commands.tes start other programs, and terminal.tes does so at a terminal. *)

open Tessera
open Harness

let set = List.iter (fun (name, value) -> Unix.putenv name value)

let other_programs () =
  set [ ("TEA", "green"); ("COFFEE", "black"); ("TESSERA_JSON", "1"); ("TZ", "UTC") ];
  let wanted = Build.read_file "process.txt" in
  words "." "process.tes" ~words_files:[] (([], wanted) :: (if everything then [ ([ "dear" ], Build.read_file "process_dear.txt") ] else []))
    ~others:(fun base _ -> [ Build.execute "/bin/sh" [ "-c"; "trap '' CHLD; exec \"$0\""; base ] ]) (* else nobody would hear how a program ended *)
    wanted

(* They look for a program in one/bin, so each runs in a folder of its own. *)
let commands () =
  let wanted = Build.read_file "commands.txt" and path = "PATH=one/bin:" ^ Sys.getenv "PATH" in
  match mistakes "commands.tes" (Build.read_file "commands.tes") with
  | Error why -> check "commands.tes" ~got:why ~wanted:"no mistake"
  | Ok program ->
      let folder () = let where = Filename.concat (Own_folder.make "commands") "here" in Unix.mkdir where 0o700; where in
      native_job "commands.tes" program ~made:"commands" Lower.run_lowered ~inputs:[]
        (fun text base ->
          Build.link_text text base;
          List.map (fun check -> Build.execute ~check "/usr/bin/env" [ "-C"; folder (); path; base ]) [ false; true ])
        (List.iter (fun o -> check "commands.tes" ~got:(show o) ~wanted));
      job (fun _ ->
          Unix.chdir (folder ());
          set [ ("PATH", "one/bin:" ^ Sys.getenv "PATH") ];
          { outcomes = [ Eval.run_main ~arguments:[] program "" ]; keys = []; ran = true; before = Results.no_cost })
        (fun o -> check "commands.tes, evaluator" ~got:(String.concat "" (List.map show o)) ~wanted)

external at_terminal : string array -> string array -> string -> unit = "tessera_terminal"

(* A line of terminal.txt: == what happens | what somebody does there | and then. ^C is that key. See terminal.c. *)
let terminal () =
  let key i text = Str.global_replace (Str.regexp_string ("^" ^ String.make 1 (Char.chr (64 + i)))) (String.make 1 (Char.chr i)) text in
  let one entry =
    let at = String.index entry '\n' in
    let parts = List.map String.trim (String.split_on_char '|' (String.sub entry 0 at)) in
    (List.hd parts, List.map (fun step -> List.fold_right key [ 3; 10; 13; 26 ] step) (List.tl parts), String.sub entry (at + 1) (String.length entry - at - 1))
  in
  let cases = List.map one (Str.split (Str.regexp "^== ") (Build.read_file "terminal.txt")) in
  match mistakes "terminal.tes" (Build.read_file "terminal.tes") with
  | Error why -> check "terminal.tes" ~got:why ~wanted:"no mistake"
  | Ok program ->
      native_job "terminal.tes" program ~made:"terminal" Lower.run_lowered ~inputs:[ Build.read_file "terminal.txt" ]
        (fun text base ->
          Build.link_text text base;
          List.map
            (fun (what, steps, _) ->
              let said = base ^ ".said" in
              (* 120,000 times this folder, where no program is: so looking for one takes some hundredths of a second. *)
              let slowly = if String.ends_with ~suffix:", slowly" what then [| "/usr/bin/env"; "PATH=" ^ String.make 120_000 ':' ^ Sys.getenv "PATH" |] else [||] in
              at_terminal (Array.append slowly [| base; what; Own_folder.make "terminal" |]) (Array.of_list steps) said;
              { Eval.out = Build.read_file said; err = ""; code = 0 })
            cases)
        (fun outcomes ->
          if List.compare_lengths cases outcomes <> 0 then check "terminal.tes" ~got:(String.concat "" (List.map show outcomes)) ~wanted:"an answer for each"
          else List.iter2 (fun (what, _, wanted) (o : Eval.outcome) -> check ("terminal.tes: " ^ what) ~got:o.out ~wanted) cases outcomes)

let () = part __FILE__ ~side:"other programs" (fun () -> other_programs (); commands (); terminal ())
