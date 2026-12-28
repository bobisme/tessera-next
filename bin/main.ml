(* tessera COMMAND FILE *)

open Tessera

let usage =
  "tessera check FILE            is it a good program?\n\
   tessera run FILE [-- WORDS]   build it and start it, with this input and output\n\
   tessera build FILE -o NAME    make a command of it\n\
   tessera test FILE             run its tests and properties, also those of the files that it uses\n\
   tessera core FILE             show it in the small language between the program and the machine code\n\
   tessera clif FILE             show what Cranelift gets\n"

(* The line, and a mark below the place. *)
let report texts (pos : Syntax.pos) message =
  Printf.eprintf "%s:%d:%d: %s\n" pos.file pos.line pos.col message;
  let line text = List.nth_opt (String.split_on_char '\n' text) (pos.line - 1) in
  match Option.bind (List.assoc_opt pos.file texts) line with
  | Some line -> Printf.eprintf "  %s\n  %s^\n" line (String.make (pos.col - 1) ' ')
  | None -> ()

let load path =
  let text = try Build.read_file path with Sys_error why -> prerr_endline why; exit 2 in
  match Files.program ~read:Build.try_read path text with
  | Ok program, _ -> program
  | Error mistakes, texts ->
      List.iter (fun (pos, message) -> report texts pos message) mistakes;
      exit 1
  | exception Syntax.Mistake (pos, message) ->
      report [] pos message;
      exit 1

let need_main (program : Typed.program) path =
  let is = Types.(fun wanted ty -> look ty = wanted) in
  match Hashtbl.find_opt program.functions "main" with
  | None -> prerr_endline (path ^ ": there is no main"); exit 1
  | Some f -> (
      match (List.map snd f.params, Types.look f.result) with
      | [ text ], result when is Types.string text && is Types.string result -> ()
      | [], Con ("Result", [ good; _ ]) when is Types.unit good -> ()
      | [], result when is Types.unit result -> ()
      | _ ->
          prerr_endline (path ^ ": so far main is one of main(input: String) → String, main() → Unit and main() → Result Unit e");
          exit 1)

(* Builds into a folder of its own, starts it in place of this program. *)
let start ?(words = []) functions =
  let folder = Filename.temp_dir "tessera" "" in
  let target = Filename.concat folder "program" in
  Build.link functions target;
  let pid = Unix.create_process target (Array.of_list (target :: words)) Unix.stdin Unix.stdout Unix.stderr in
  let _, status = Unix.waitpid [] pid in
  Sys.remove target;
  Sys.rmdir folder;
  exit (match status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 134)

let () =
  try
    match List.tl (Array.to_list Sys.argv) with
    | [ "check"; path ] -> ignore (load path)
    | "run" :: path :: (([] | "--" :: _) as rest) ->
        let program = load path in
        need_main program path;
        start ~words:(match rest with [] -> [] | _ :: words -> words) (Lower.run program)
    | [ "build"; path; "-o"; target ] ->
        let program = load path in
        need_main program path;
        Build.link (Lower.run program) target
    | [ "test"; path ] -> start (Lower.tests (load path))
    | [ "core"; path ] -> List.iter (fun f -> print_endline (Core.print f)) (fst (Lower.run (load path)))
    | [ "clif"; path ] -> print_string (Clif.program (Lower.run (load path)))
    | _ ->
        prerr_string usage;
        exit 2
  with Build.Failed why ->
    prerr_endline why;
    exit 1
