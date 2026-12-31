(* What `tessera check` prints of the calls that Proven cannot prove, of the new states that are dropped (Dropped), and of the effects that a signature has
   for nothing (Effects): those in code that is not as in the last commit, and the others as a number. Of the calls one line for each condition with all its places. *)

type found = Unproven of Proven.call | Drops of Dropped.t | Unused of Effects.unused | Untried of Csv.untried

type hint = {
  found : found;
  at : Syntax.pos;
  block : string; (* the definition around it *)
  line : int; (* which of its lines *)
  mutable is_new : bool;
}

(* In which definition does each hint stand? One that was only moved has the same text. *)
let placed texts all =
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
  let one found =
    let at = match found with Unproven call -> call.at | Drops one -> one.at | Unused one -> one.at | Untried one -> one.at in
    let lines = lines_of at.file in
    let block, line = if at.line <= Array.length lines then lines.(at.line - 1) else ("", at.line) in
    { found; at; block; line; is_new = true }
  in
  List.map one all

(* What `run` gives, and all hints. *)
let found run =
  let all = ref [] in
  let add one = all := one :: !all in
  let program = run ~on_call:(fun (call : Proven.call) -> if not call.is_proven then add (Unproven call)) ~on_dropped:(fun one -> add (Drops one)) ~on_unused:(fun one -> add (Unused one)) ~on_untried:(fun one -> add (Untried one)) in
  (program, List.rev !all)

(* That nothing says it is something else than that nobody knows. *)
let said (call : Proven.call) = if call.is_too_much then call.words ^ ", which is too much to work out" else call.words

(* The same words at the same place of the same definition. *)
let key hint = (hint.block, hint.line, hint.at.col, match hint.found with Unproven call -> call.words | Drops one -> "drops " ^ one.old | Unused one -> "uses " ^ one.what | Untried one -> "tries " ^ one.key)

(* Files of packages that the commit does not have: nobody knows whether a hint is really older. *)
let unknown = ref []

(* Says of each whether the last commit had it as well. The program from there is checked for it, unless nothing has changed: a call can also lose its
   proof by a change in another function. Without git, without a commit, or if that program has mistakes, nobody knows, and all count as new. *)
let compare_with_commit ~keep ~file ~texts hints =
  let folder = Filename.dirname file and name = Filename.basename in
  let from_commit names = Places.texts_at ~since:"HEAD" folder names in
  let before = Before.at ~since:"HEAD" file in
  let own, _ = List.partition (fun (path, _) -> Filename.dirname path = folder) texts in
  let old = from_commit (List.map (fun (path, _) -> name path) own) in
  match List.assoc_opt (name file) old with
  | None -> ()
  | Some _ when List.for_all (fun (path, text) -> List.assoc_opt (name path) old = Some text) own && not (Before.is_other before file texts) ->
      unknown := Before.unknown before file texts;
      List.iter (fun hint -> hint.is_new <- false) hints
  | Some main -> (
      let files = lazy (Places.files_at ~since:"HEAD" folder) in
      let all = lazy (from_commit (List.filter (fun one -> Filename.check_suffix one Files.ending && not (List.mem_assoc one old)) (Lazy.force files))) in
      (* It may have used a file that the program of today does not use. *)
      let read path =
        let found = if List.mem_assoc (name path) old then old else Lazy.force all in
        Option.to_result ~none:"not in the last commit" (List.assoc_opt (name path) found)
      in
      let load disk = found (fun ~on_call ~on_dropped ~on_unused ~on_untried -> Files.program ~keep ~disk ~package:(Before.package before file) ~files:(fun () -> Lazy.force files) ~wanted:Mistakes ~on_call ~on_dropped ~on_unused ~on_untried ~read file main) in
      match Before.load before ~is_bad:(fun ((found, _), _) -> Result.is_error found) load with
      | (Ok _, old_texts), all ->
          unknown := Before.unknown before file old_texts;
          let known = Hashtbl.create 16 in
          List.iter (fun hint -> Hashtbl.replace known (key hint) ()) (placed old_texts all);
          List.iter (fun hint -> hint.is_new <- not (Hashtbl.mem known (key hint))) hints
      | (Error _, _), _ | (exception Syntax.Mistake _) -> ())

let most_conditions = 10
let most_places = 6

let several n = if n = 1 then "" else "s"

(* The new state is dropped here, and there the old one is used. *)
let dropped ~all ~command (drops : Dropped.t list) =
  let line (one : Dropped.t) =
    let callee = if one.callee = "" then "a function" else one.callee in
    Printf.sprintf "  %s:%d:%d: %s gets %s and gives back a new %s, dropped with _; line %d still uses the old %s\n    %s%s\n" one.at.file one.at.line one.at.col callee one.old
      one.ty one.used.line one.old one.name_it
      (if one.mean_it = "" then "" else "; if you mean the old one: " ^ one.mean_it)
  in
  let shown = if all then drops else List.take most_conditions drops in
  let left = List.length drops - List.length shown in
  "a new state is dropped, and the old one is used after it:\n"
  ^ String.concat "" (List.map line shown)
  ^ if left = 0 then "" else Printf.sprintf "  and %d more: %s\n" left command

let twice = "An if with the same x ↦ … does not count: written twice, they are two functions. Give it a name, and use that in both places.\n"

let has_lambda words = List.exists (fun word -> word = "↦") (String.split_on_char ' ' words)

let unproven ~all ~command (calls : Proven.call list) =
  let words = List.rev (List.fold_left (fun found (call : Proven.call) -> if List.mem (said call) found then found else said call :: found) [] calls) in
  let line words =
    let places = List.filter_map (fun (call : Proven.call) -> if said call = words then Some call.at else None) calls in
    (* The name of the file stands only where it is another one than before. *)
    let one (before, shown) (at : Syntax.pos) = (at.file, Printf.sprintf "%s%d:%d" (if at.file = before then "" else at.file ^ ":") at.line at.col :: shown) in
    let shown = List.rev (snd (List.fold_left one ("", []) (if all then places else List.take most_places places))) in
    let left = List.length places - List.length shown in
    Printf.sprintf "  %s: %s%s\n" words (String.concat ", " shown) (if left = 0 then "" else Printf.sprintf " and %d more" left)
  in
  let shown = if all then words else List.take most_conditions words in
  let left = List.length words - List.length shown in
  "check cannot tell whether these calls keep what the function requires; if not, the program stops there:\n"
  ^ String.concat "" (List.map line shown)
  ^ (if left = 0 then "" else Printf.sprintf "  and %d more condition%s: %s\n" left (several left) command)
  ^ "Add an if, or an ensures to the function that the value comes from.\n"
  ^ if List.exists (fun words -> has_lambda words) shown then twice else ""

let unused ~all ~command (found : Effects.unused list) =
  let shown = if all then found else List.take most_conditions found in
  let left = List.length found - List.length shown in
  "these signatures allow more than the function does:\n"
  ^ String.concat "" (List.map (fun (one : Effects.unused) -> Printf.sprintf "  %s:%d:%d: %s does not use %s\n" one.at.file one.at.line one.at.col one.who one.what) shown)
  ^ (if left = 0 then "" else Printf.sprintf "  and %d more: %s\n" left command)
  ^ "Take it out, unless callers should be ready for it: they have to say it too.\n"

let untried ~all ~command (found : Csv.untried list) =
  let shown = if all then found else List.take most_conditions found in
  let left = List.length found - List.length shown in
  let line (one : Csv.untried) =
    let name = Types.show (Types.Con (one.key, [])) in
    (* There it knows what is in an opaque type, and the names need nothing in front. *)
    let home = Scope.own_file (fst (Types.split_file one.key)) in
    let home = if home = "" || home ^ ".tes" = Filename.basename one.at.file then "" else Printf.sprintf ", for %s.tes" home in
    Printf.sprintf "  %s:%d:%d: %s%s\n    property \"%s.parse reads what the look writes\"\n      for x: %s\n        assert %s.parse(f\"{x}\") = Ok(x)\n" one.at.file one.at.line one.at.col name home name name name
  in
  "no property asks parse whether it reads what the look of these types writes into a table:\n"
  ^ String.concat "" (List.map line shown)
  ^ if left = 0 then "" else Printf.sprintf "  and %d more: %s\n" left command

let show ~all ~file hints =
  let news, older = List.partition (fun hint -> hint.is_new) hints in
  let command = Printf.sprintf "tessera check %s --all" file in
  let count = Printf.sprintf "%d older hint%s%s: %s\n" (List.length older) (several (List.length older))
    (match !unknown with [] -> "" | all -> Printf.sprintf " (if this is as it was, which git does not know: %s)" (String.concat ", " all)) command in
  let drops = List.filter_map (fun hint -> match hint.found with Drops one -> Some one | Unproven _ | Unused _ | Untried _ -> None) news in
  let calls = List.filter_map (fun hint -> match hint.found with Unproven call -> Some call | Drops _ | Unused _ | Untried _ -> None) news in
  let effects = List.filter_map (fun hint -> match hint.found with Unused one -> Some one | Drops _ | Unproven _ | Untried _ -> None) news in
  let trials = List.filter_map (fun hint -> match hint.found with Untried one -> Some one | Drops _ | Unproven _ | Unused _ -> None) news in
  let parts = (if drops = [] then [] else [ dropped ~all ~command drops ]) @ (if calls = [] then [] else [ unproven ~all ~command calls ]) @ (if effects = [] then [] else [ unused ~all ~command effects ]) @ if trials = [] then [] else [ untried ~all ~command trials ] in
  if hints = [] then ""
  else if news = [] then "a good program; " ^ count
  else "a good program. But " ^ String.concat "And " parts ^ if older = [] then "" else count

let words = function
  | Unproven call -> said call
  | Drops one -> Printf.sprintf "%s gets %s and gives back a new %s, dropped with _; line %d still uses the old %s" (if one.callee = "" then "a function" else one.callee) one.old one.ty one.used.line one.old
  | Unused one -> Printf.sprintf "%s does not use %s" one.who one.what
  | Untried one -> let name = Types.show (Types.Con (one.key, [])) in Printf.sprintf "no property tries whether %s.parse(f\"{x}\") = Ok(x)" name

(* For check --json: the new ones with their places, and how many older ones there are. *)
let listed ~all ~keep ~file ~texts found =
  let hints = placed texts found in
  if hints <> [] && not all then (try compare_with_commit ~keep ~file ~texts hints with _ -> List.iter (fun hint -> hint.is_new <- true) hints);
  let news, older = List.partition (fun hint -> hint.is_new) hints in
  (List.map (fun hint -> (hint.at, words hint.found)) news, List.length older)

let answer ~all ~keep ~file ~texts found =
  let hints = placed texts found in
  (* git and the old program cost time, so only if there is something to say. If git says something that makes no sense, all count as new. *)
  if hints <> [] && not all then (try compare_with_commit ~keep ~file ~texts hints with _ -> List.iter (fun hint -> hint.is_new <- true) hints);
  show ~all ~file hints
