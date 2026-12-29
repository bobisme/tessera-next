(* What `tessera check` prints of the calls that Proven cannot prove: those in code that is not as in the last commit, one line for each condition with
   all its places, and the others as a number. *)

type hint = {
  call : Proven.call;
  block : string; (* the definition around it *)
  line : int; (* which of its lines *)
  mutable is_new : bool;
}

(* In which definition does each hint stand? One that was only moved has the same text. *)
let placed texts calls =
  let known = Hashtbl.create 8 in
  let lines_of path =
    match Hashtbl.find_opt known path with
    | Some lines -> lines
    | None ->
        let one block = List.mapi (fun i _ -> (String.trim block, i)) (String.split_on_char '\n' block) in
        let lines = Array.of_list (List.concat_map one (Places.blocks (Option.value ~default:"" (List.assoc_opt path texts)))) in
        Hashtbl.replace known path lines;
        lines
  in
  let one (call : Proven.call) =
    let lines = lines_of call.at.file in
    let block, line = if call.at.line <= Array.length lines then lines.(call.at.line - 1) else ("", call.at.line) in
    { call; block; line; is_new = true }
  in
  List.map one calls

let unproven run =
  let calls = ref [] in
  let found = run (fun (call : Proven.call) -> if not call.is_proven then calls := call :: !calls) in
  (found, List.rev !calls)

(* The same words at the same place of the same definition. *)
let key hint = (hint.block, hint.line, hint.call.at.col, hint.call.words)

(* Says of each whether the last commit had it as well. The program from there is checked for it, unless nothing has changed: a call can also lose its
   proof by a change in another function. Without git, without a commit, or if that program has mistakes, nobody knows, and all count as new. *)
let compare_with_commit ~keep ~file ~texts hints =
  let folder = Filename.dirname file and name = Filename.basename in
  let from_commit names = Places.texts_at ~since:"HEAD" folder names in
  let old = from_commit (List.map (fun (path, _) -> name path) texts) in
  match List.assoc_opt (name file) old with
  | None -> ()
  | Some _ when List.for_all (fun (path, text) -> List.assoc_opt (name path) old = Some text) texts -> List.iter (fun hint -> hint.is_new <- false) hints
  | Some main -> (
      (* It may have used a file that the program of today does not use. *)
      let read path =
        let found = if List.mem_assoc (name path) old then old else from_commit [ name path ] in
        Option.to_result ~none:"not in the last commit" (List.assoc_opt (name path) found)
      in
      match unproven (fun on_call -> Files.program ~keep ~whole:false ~on_call ~read file main) with
      | (Ok _, old_texts), calls ->
          let known = Hashtbl.create 16 in
          List.iter (fun hint -> Hashtbl.replace known (key hint) ()) (placed old_texts calls);
          List.iter (fun hint -> hint.is_new <- not (Hashtbl.mem known (key hint))) hints
      | (Error _, _), _ | (exception Syntax.Mistake _) -> ())

let most_conditions = 10
let most_places = 6

let show ~all ~file hints =
  let news, older = List.partition (fun hint -> hint.is_new) hints in
  let command = Printf.sprintf "tessera check %s --all" file in
  let several n = if n = 1 then "" else "s" in
  let count = Printf.sprintf "%d older hint%s: %s\n" (List.length older) (several (List.length older)) command in
  if hints = [] then ""
  else if news = [] then "a good program; " ^ count
  else
    let words = List.rev (List.fold_left (fun found hint -> if List.mem hint.call.words found then found else hint.call.words :: found) [] news) in
    let line words =
      let places = List.filter_map (fun hint -> if hint.call.words = words then Some hint.call.at else None) news in
      (* The name of the file stands only where it is another one than before. *)
      let one (before, shown) (at : Syntax.pos) = (at.file, Printf.sprintf "%s%d:%d" (if at.file = before then "" else at.file ^ ":") at.line at.col :: shown) in
      let shown = List.rev (snd (List.fold_left one ("", []) (if all then places else List.take most_places places))) in
      let left = List.length places - List.length shown in
      Printf.sprintf "  %s: %s%s\n" words (String.concat ", " shown) (if left = 0 then "" else Printf.sprintf " and %d more" left)
    in
    let shown = if all then words else List.take most_conditions words in
    let left = List.length words - List.length shown in
    "a good program. But check cannot tell whether these calls keep what the function requires; if not, the program stops there:\n"
    ^ String.concat "" (List.map line shown)
    ^ (if left = 0 then "" else Printf.sprintf "  and %d more condition%s: %s\n" left (several left) command)
    ^ "Add an if, or an ensures to the function that the value comes from.\n"
    ^ if older = [] then "" else count

let answer ~all ~keep ~file ~texts calls =
  let hints = placed texts calls in
  (* git and the old program cost time, so only if there is something to say. If git says something that makes no sense, all count as new. *)
  if hints <> [] && not all then (try compare_with_commit ~keep ~file ~texts hints with _ -> List.iter (fun hint -> hint.is_new <- true) hints);
  show ~all ~file hints
