(* ./check callers [FOLDER...]: see callers_say.ml. Each package in a process of its own, a large one in several. *)

open Tessera

let () =
  let folders = List.tl (Array.to_list Sys.argv) in
  let own = Own_folder.make "callers" in
  let start folder =
    let out = Filename.temp_file ~temp_dir:own "one" "" in
    match Child.fork () with
    | 0 ->
        Unix.putenv "XDG_CACHE_HOME" (out ^ "-cache");
        let functions, places, wrong = Callers_say.package folder in
        Sys.chdir folder;
        let again = Callers_say.when_kept None in
        (* The first time the lists are made, then they are read. *)
        let first = again () in
        let found = (functions, places, wrong @ first @ again ()) in
        Out_channel.with_open_bin out (fun channel -> Marshal.to_channel channel (found : int * int * string list) []);
        exit 0
    | pid -> (folder, out, pid)
  in
  let is_good = ref true in
  let finish (folder, out, pid) =
    match Unix.waitpid [] pid with
    | _, WEXITED 0 ->
        let functions, places, wrong = In_channel.with_open_bin out (fun channel : (int * int * string list) -> Marshal.from_channel channel) in
        Sys.remove out;
        Printf.printf "%s: %d pub functions and types, %d places that name or make them, %d wrong\n" folder functions places (List.length wrong);
        List.iter (Printf.printf "  %s\n") wrong;
        if wrong <> [] then is_good := false
    | _ -> is_good := false; Printf.printf "%s: FAILED\n" folder
  in
  List.iter finish (List.map start folders);
  if not !is_good then exit 1
