(* From the file that the compiler was given to all files of its program: `use self.report` is report.tes in the same folder, the src/ of a package. *)

open Syntax

type loaded = {
  sources : Check.source list; (* each behind those that it uses *)
  texts : (string * string) list; (* path and contents of each file, for messages *)
  mistakes : (pos * string) list;
}

let ending = ".tes"

(* `read` gives the contents of a file, or why there are none.

   `keep`: what is found out about files is kept, and used if it is there already. But only if the program has at least so many bytes: for a
   small one, checking the library takes longer than all the rest.

   `package`: what is around a folder. Tests with files that are nowhere on the disk say it themselves. *)
let load ?(keep = max_int) ?package ~read path text =
  let bytes = ref 0 in
  let is_large () = !bytes >= keep in
  (* What each file offers, together with those that it uses. *)
  let offers = Hashtbl.create 16 in
  let folder = String.sub path 0 (String.length path - String.length (Filename.basename path)) in
  let sources = ref [] and texts = ref [] and mistakes = ref [] in
  let mistake pos message = mistakes := (pos, message) :: !mistakes in
  let package = match package with Some found -> found | None -> Manifest.around ~read folder in
  (match package with
  | Package (path, text) -> (
      match Manifest.read path text with
      | _ -> ()
      | exception Mistake (pos, message) ->
          texts := [ (path, text) ];
          mistake pos message)
  | None_here _ -> ());
  let is_told = ref false in
  let seen = Hashtbl.create 16 in
  (* `chain`: the files on the way here, the last one first. *)
  let rec visit chain name path text =
    texts := (path, text) :: !texts;
    bytes := !bytes + String.length text;
    match with_header path text with
    | exception Mistake (pos, message) -> mistake pos message
    | header, uses, definitions ->
        List.iter (fun (other, pos) -> follow chain pos other) uses;
        let uses = List.map fst uses in
        let others = lazy (List.concat_map (fun other -> [ other; Lazy.force (Hashtbl.find offers other) ]) uses) in
        Hashtbl.replace offers name (lazy (Kept.digest ((Lazy.force header).Kept.offers :: Lazy.force others)));
        (* Asked for when all files are there. *)
        let key = lazy (if is_large () then Some (Kept.digest ([ Lazy.force !Kept.compiler; name; path; text ] @ Lazy.force others)) else None) in
        let outline = lazy (Kept.outline (Lazy.force header)) in
        sources := { Check.name; path; text = Digest.string text; uses; definitions; outline; signatures = lazy (Lazy.force header).Kept.signatures; key } :: !sources
  and with_header path text =
    let large = is_large () in
    let key = lazy (Kept.digest [ Lazy.force !Kept.compiler; path; text ]) in
    match if large then Kept.read_header (Lazy.force key) else None with
    | Some header -> (Lazy.from_val header, header.uses, lazy (Parser.program path text))
    | None ->
        let parts = Parser.parts path text in
        let header () =
          let header = Kept.header parts in
          if large then Kept.save_header (Lazy.force key) header;
          header
        in
        (Lazy.from_fun header, Kept.uses parts, Lazy.from_val (List.map fst parts))
  and follow chain pos other =
    let other_path = folder ^ other ^ ending in
    match package with
    | None_here why ->
        (* Once is enough, whatever else the file wants to use. *)
        if not !is_told then mistake pos why;
        is_told := true
    | Package _ ->
    if other = List.hd chain then mistake pos (Printf.sprintf "this file is self.%s itself: its own names have nothing in front" other)
    else if List.mem other chain then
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
let program ?helpers ?keep ?package ?whole ?on_call ?on_dropped ?on_unused ~read path text =
  let { sources; texts; mistakes } = load ?keep ?package ~read path text in
  ((if mistakes = [] then Check.program ?helpers ?whole ?on_call ?on_dropped ?on_unused ~file:path sources else Error mistakes), texts)
