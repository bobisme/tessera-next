(* May the packages of a program do what they do? tessera.permissions.toml of the program says it, and only that one: a package cannot allow anything, not even to one that it uses.

   An effect belongs to the package in whose code the name of the operation stands, such as std.io.print, whoever calls the function and wherever it was stored: who hands a function to a
   package has written that name, and answers for it. The same holds for a Stream, which does its work later and somewhere else.

   Only what somebody can get to counts: from all functions of the program itself, whether main calls them or not. Who mentions a function gets to it, called or not, as in effects.ml.
   Tests do not count, since they have a disk of their own. Constants, defaults, operators and the look of a type have no effects.

   Nothing of this is kept: it is worked out anew from the summaries of all files, so no answer can be out of date. *)

open Types

type rights = { file : string (* where they would stand *); all : (string, Manifest.permission) Hashtbl.t }

(* `library`: the effects that a function of the library says. Gives the mistakes, one for each package and effect, and for each program without a name. *)
let check ~rights ~library summaries =
  let functions = Hashtbl.create 1024 in
  List.iter (fun (summary : Effects.summary) -> List.iter (fun (one : Effects.one) -> Hashtbl.replace functions one.id one) summary.functions) summaries;
  (* Each function with the one that led to it, those of the program itself first. *)
  let from = Hashtbl.create 1024 and queue = Queue.create () in
  let reach ~by id = if Hashtbl.mem functions id && not (Hashtbl.mem from id) then (Hashtbl.replace from id by; Queue.add id queue) in
  List.iter (reach ~by:None) (List.sort compare (Hashtbl.fold (fun id _ all -> if package_of id = "" then id :: all else all) functions []));
  let found = Hashtbl.create 8 in
  let note package what pos id = if not (Hashtbl.mem found (package, what)) then Hashtbl.replace found (package, what) (pos, id) in
  let starts package id (start, pos) =
    match (start : Effects.start) with
    | Program program when (match Hashtbl.find_opt rights.all package with Some one -> List.mem program one.programs | None -> false) -> ()
    | Program program -> note package (`Program program) pos id
    | Unknown_program -> note package (`Unknown pos) pos id
    | Changed -> note package (`Changed pos) pos id
  in
  (* Nobody follows who reads a constant. *)
  List.iter (fun (summary : Effects.summary) -> List.iter (fun (id, all) -> let package = package_of id in if package <> "" then List.iter (starts package id) all) summary.commands) summaries;
  while not (Queue.is_empty queue) do
    let id = Queue.pop queue in
    let one : Effects.one = Hashtbl.find functions id in
    let package = package_of id in
    let allowed = Hashtbl.find_opt rights.all package in
    let does (other, pos) =
      reach ~by:(Some (id, pos)) other;
      if package <> "" && not (Hashtbl.mem functions other) then
        let is_allowed what = what = "process" || match allowed with Some one -> List.mem what one.Manifest.allowed | None -> false in
        List.iter (fun what -> if not (is_allowed what) then note package (`Effect what) pos id) (library other)
    in
    List.iter does (Option.value one.body ~default:[]);
    if package <> "" then List.iter (starts package id) one.starts
  done;
  (* The place in the program itself from which one gets there. *)
  let rec start id = match Hashtbl.find_opt from id with Some (Some (by, (pos : Syntax.pos))) -> if package_of by = "" then Some pos else start by | _ -> None in
  (* The whole line, with what stands there already and what else is missing: a second line for the same key would be refused. *)
  let whole package key of_what already =
    let missing = Hashtbl.fold (fun (other, what) _ all -> if other = package then Option.to_list (of_what what) @ all else all) found [] in
    let already = match Hashtbl.find_opt rights.all package with Some one -> already one | None -> [] in
    Printf.sprintf "%s = [%s]" key (String.concat ", " (List.map (fun one -> Place.quoted one) (already @ List.sort compare missing)))
  in
  let uses package = whole package "uses" (function `Effect what -> Some what | _ -> None) (fun (one : Manifest.permission) -> one.allowed) in
  let starts package = whole package "process" (function `Program what -> Some what | _ -> None) (fun (one : Manifest.permission) -> one.programs) in
  let say ((package, what), ((pos : Syntax.pos), id)) =
    let wants, entry =
      match what with
      | `Effect what -> (Printf.sprintf "uses %s" what, uses package)
      | `Program program -> (Printf.sprintf "starts the program %s, which can do anything" program, starts package)
      | `Unknown _ -> ("starts a program whose name is no text in the call, so nobody can allow it", "")
      | `Changed _ -> ("changes a command that this function has not made, so nobody can allow it: run it as it is, or make one here with std.process.command(\"git\", …)", "")
    in
    let way = match start id with Some at -> Printf.sprintf "; this program gets there from %s:%d" at.file at.line | None -> "" in
    let ending =
      if entry = "" then ""
      else Printf.sprintf ". Only the owner of the project decides whether it may: ask before you write %s below [%s] in %s" entry package rights.file
    in
    (pos, Printf.sprintf "the package %s %s%s%s" package wants way ending)
  in
  List.sort compare (List.map say (List.of_seq (Hashtbl.to_seq found)))
