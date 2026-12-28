(* From the file that the compiler was given to all files of its program: `use self.report` is report.tes in the same folder. *)

open Syntax

type loaded = {
  sources : Check.source list; (* each behind those that it uses *)
  texts : (string * string) list; (* path and contents of each file, for messages *)
  mistakes : (pos * string) list;
}

let ending = ".tes"

(* `read` gives the contents of a file, or why there are none. *)
let load ~read path text =
  let folder = String.sub path 0 (String.length path - String.length (Filename.basename path)) in
  let sources = ref [] and texts = ref [] and mistakes = ref [] in
  let mistake pos message = mistakes := (pos, message) :: !mistakes in
  let seen = Hashtbl.create 16 in
  (* `chain`: the files on the way here, the last one first. *)
  let rec visit chain name path text =
    texts := (path, text) :: !texts;
    match Parser.program path text with
    | exception Mistake (pos, message) -> mistake pos message
    | definitions ->
        List.iter (function Use { path = [ "self"; other ]; pos; _ } -> follow chain pos other | _ -> ()) definitions;
        sources := { Check.name; definitions } :: !sources
  and follow chain pos other =
    let other_path = folder ^ other ^ ending in
    if List.mem other chain then
      mistake pos (Printf.sprintf "files that use each other in a circle are not built yet: %s" (String.concat " → " (List.rev (other :: chain))))
    else if not (Hashtbl.mem seen other) then
      match read other_path with
      | Ok text ->
          Hashtbl.replace seen other ();
          visit (other :: chain) other other_path text
      | Error why -> mistake pos (Printf.sprintf "cannot read the file of self.%s: %s" other why)
  in
  let base = Filename.basename path in
  visit [ (if Filename.check_suffix base ending then Filename.chop_suffix base ending else base) ] "" path text;
  { sources = List.rev !sources; texts = !texts; mistakes = List.rev !mistakes }

(* The checked program or all mistakes, and the texts of the files. *)
let program ?helpers ~read path text =
  let { sources; texts; mistakes } = load ~read path text in
  ((if mistakes = [] then Check.program ?helpers ~file:path sources else Error mistakes), texts)
