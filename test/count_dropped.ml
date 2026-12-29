(* The hints of Dropped for these programs: ./check dropped FILES. For notes/hints.md. *)
open Tessera

let () =
  let good = ref 0 and bad = ref 0 and seen = Hashtbl.create 100 in
  let one path =
    let on_dropped (one : Dropped.t) =
      if not (Hashtbl.mem seen one) then (
        Hashtbl.replace seen one ();
        Printf.printf "%s:%d:%d %s drops %s, line %d uses %s\n" one.at.file one.at.line one.at.col one.callee one.ty one.used.line one.old)
    in
    match Files.program ~on_dropped ~read:Build.try_read path (Build.read_file path) with
    | Ok _, _ -> incr good
    | Error _, _ | (exception Syntax.Mistake _) -> incr bad
  in
  List.iter one (List.tl (Array.to_list Sys.argv));
  Printf.printf "programs: %d, do not compile: %d, hints: %d\n" !good !bad (Hashtbl.length seen)
