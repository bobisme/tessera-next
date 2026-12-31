(* What each public function of lib/ that takes and gives an array, a Dict or a Set does with its items, for tessera explain memory. A new one needs an answer
   here, or the usual suite fails: so none can be added that explain passes over without a word. `judged` compares the answers with what explain says.

   Whoever writes "part" says that no loop over all items is in it: nobody checks that. *)
open Tessera

let table =
  [
    (* Writes all items again, or parts of them: explain has a row for that, always. *)
    ( "all",
      "Array.allPairs Array.cells Array.distinct Array.distinctBy Array.enumerate Array.filter Array.flatMap Array.flatten Array.gridStencil Array.pairs Array.partition Array.reverse \
       Array.sort Array.sortBy Array.sortWith Array.splitResults Array.stencil Array.transpose Array.zip csv.read Dict.entries Dict.keys Dict.merge Dict.values process.commandLines process.lines process.run process.runCommand process.show Set.difference Set.intersection task.mapConcurrent \
       Set.items Set.union" );
    (* The same, but only if half of the entries are holes. Explain says always. *)
    ("all", "Dict.remove Set.remove");
    (* Makes other values of the items, or a table of them: new memory, always. *)
    ( "new",
      "Array.chunkBy Array.chunks Array.filterMap Array.frequencies Array.groupBy Array.map Array.mapFold Array.reshape Array.scan Array.splitWhen Array.table Array.toGrid Array.tryMap \
       Array.windows Array.zipWith csv.rows Dict.from Dict.mapValues Dict.zip process.command Set.from" );
    (* Shows or changes a part. What it copies if somebody else holds the array is among the copies. *)
    ( "part",
      "Array.drop Array.dropLast Array.dropWhile Array.set Array.slice Array.swap Array.take Array.takeLast Array.takeWhile Array.update Dict.insert Set.insert" );
    (* Gives something back as it was. *)
    ("reads", "");
  ]

let answers = List.concat_map (fun (answer, names) -> List.filter_map (fun name -> if name = "" then None else Some (name, answer)) (String.split_on_char ' ' names)) table

let holds types ty =
  let rec go seen ty =
    match Types.look ty with
    | Types.Con (("Array" | "Dict" | "Set"), _) -> true
    | Con (name, parts) when Hashtbl.mem types name && not (List.mem name seen) ->
        let inside = match Types.shape types name parts with Types.Record fields -> List.map snd fields | Cases cases -> List.concat_map snd cases | Basic -> [] in
        List.exists (go (name :: seen)) (parts @ inside)
    | Con (_, parts) | Tuple parts -> List.exists (go seen) parts
    | _ -> false
  in
  go [] ty

(* From the text of lib/prelude.tes, since a checked function does not know any more whether it has a pub. *)
let asked types (functions : (string, Typed.func) Hashtbl.t) =
  let name line =
    if not (String.starts_with ~prefix:"pub " line) then None
    else Option.map (fun until -> String.sub line 4 (until - 4)) (String.index_opt line '(')
  in
  let is_asked id = match Hashtbl.find_opt functions id with Some f -> List.exists (fun (_, ty) -> holds types ty) f.params && holds types f.result | None -> false in
  List.sort_uniq compare (List.filter is_asked (List.filter_map name (String.split_on_char '\n' Prelude_text.text)))

(* What is wrong with the table itself. *)
let missing (program : Typed.program) =
  let asked = asked program.types program.functions and answered = List.sort compare (List.map fst answers) in
  List.map (fun id -> id ^ " has no answer in test/library_answers.ml") (List.filter (fun id -> not (List.mem id answered)) asked)
  @ List.map (fun id -> id ^ " has an answer in test/library_answers.ml, and is no such function") (List.filter (fun id -> not (List.mem id asked)) answered)
  @ if List.length (List.sort_uniq compare answered) < List.length answered then [ "test/library_answers.ml has two answers for one function" ] else []

(* Where explain says something else. Not of those that the runtime has. *)
let judged (program : Typed.program) =
  let one (id, answer) =
    if Typed.the_body (Hashtbl.find program.functions id) = None then None
    else
      let rows = (Explain.memory program id).rows in
      let has what = List.exists (fun (row : Explain.row) -> row.what = what && row.known = Always) rows in
      let good =
        match answer with
        | "all" -> has Again
        | "new" -> has New && not (has Again)
        | "part" -> not (has Again)
        | _ -> not (has Again || has New)
      in
      if good then None else Some (Printf.sprintf "%s: the answer in test/library_answers.ml is %s, and explain says %s" id answer (if has Again then "all" else if has New then "new" else "neither all nor new"))
  in
  List.filter_map one answers
