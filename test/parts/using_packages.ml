(* packages_used.txt and packages_allowed.txt: programs that use packages of others, and what these may do. *)

open Tessera
open Harness

let () = part __FILE__ (fun () ->
  let programs = read_list "packages_used.txt" @ read_list "packages_allowed.txt" in
  let said ?keep root =
    match Packages.checked ?keep without root with
    | Error found -> found
    | Ok program ->
        (* The tests of a package are for its owner. *)
        if program.tests <> [] then "it has tests"
        else if keep = None && Tessera.Hashtbl.mem program.functions "main" then String.trim (show (Eval.run_main program "")) |> without "\n(code 0)" |> without "(code 0)" else "good"
  in
  apart (fun check ->
    let one i (name, text, wanted) =
      let root = Printf.sprintf "%s/used%d/" folder i in
      Packages.write_all root text;
      check name ~got:(said root) ~wanted
    in
    List.iteri one programs);
  (* All in one folder, one after the other, with what is kept of those before: the same paths with other packages. *)
  apart (fun check ->
    Keys.with_cache @@ fun _ ->
    let root = folder ^ "/again/" in
    let one (name, text, _) =
      Packages.write_all root text;
      let wanted = said ~keep:max_int root in
      List.iter (fun time -> check (Printf.sprintf "%s, with what is kept, %s" name time) ~got:(said ~keep:0 root) ~wanted) [ "once"; "twice" ];
      remove root
    in
    List.iter one programs))
