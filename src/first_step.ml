(* tessera compare: at which step do the old and the new function come apart for this input?

   Both run once more, with the value of each expression noted as in way.ml. From the two results it goes down into both at the same time, as long as the same kind of expression stands on
   both sides: always to the first part, in the order of the run, that has another value. Where the code is not the same any more, bindings with the same name belong together. It ends
   where all parts are equal and the values are not. Where two different kinds of expression stand, it looks for the first call of the same function that gives something else, and
   ends there if there is none. *)

open Types
open Typed
open Way

type place = { node : node; at : Place.pos }

(* The kind of an expression, without its parts. *)
let kind (e : expr) =
  match e.e with
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit -> "literal"
  | Join all -> Printf.sprintf "join %d" (List.length all)
  | Show _ -> "show"
  | Local _ -> "name"
  | Global (id, _) -> "global " ^ id
  | Constant id -> "constant " ^ id
  | Case (tag, _) -> Printf.sprintf "case %d" tag
  | Product all -> Printf.sprintf "product %d" (List.length all)
  | Part (_, i) -> Printf.sprintf "part %d" i
  | Array items -> "array " ^ String.concat "" (List.map (function One _ -> "1" | Spread _ -> "s") items)
  | Index _ -> "index"
  | Call ({ e = Global (id, _); _ }, given) -> Printf.sprintf "call %s %d" id (List.length given)
  | Call (_, given) -> Printf.sprintf "call %d" (List.length given)
  | Lambda _ -> "lambda"
  | Itself _ -> "itself"
  | If _ -> "if"
  | Match _ -> "match"
  | Is _ -> "is"
  | Let _ -> "let"
  | Arithmetic (sign, _, _) -> "arithmetic " ^ string_of_int (Hashtbl.hash sign)
  | Compare (sign, _, _) -> "compare " ^ string_of_int (Hashtbl.hash sign)
  | Negative _ -> "negative"
  | ToFloat _ -> "float"
  | Try _ -> "try"
  | Return _ -> "return"
  | Keeps _ -> "keeps"

(* line.3 is line. *)
let title name = List.hd (String.split_on_char '.' name)

let is_function ty = match look ty with Fun _ -> true | _ -> false

(* What stands behind the bindings, and these, each with its names. *)
let rec bindings (node : node) =
  match node.e.e with
  | Keeps { value; _ } -> ( match last_with value node with Some one -> bindings one | None -> ([], node))
  | Let (pattern, value, rest) -> (
      let own = match last_with value node with Some one -> [ (List.sort compare (List.map (fun (name, _) -> title name) (bound pattern)), one) ] | None -> [] in
      match (last_with rest node, own) with
      | Some one, _ -> let more, last = bindings one in (own @ more, last)
      (* A ? or a stop in the value ended it. *)
      | None, [ (_, one) ] -> (own, one)
      | None, _ -> (own, node))
  | _ -> ([], node)

let arm_of (node : node) = match node.e.e with
  | Match (_, arms) ->
      List.find_map (fun one -> Option.map (fun i -> (i, (List.nth arms i).at, one)) (List.find_index (fun (arm : arm) -> arm.body == one.e) arms)) node.below
  | If (_, yes, no) -> List.find_map (fun one -> if one.e == yes then Some (0, one.e.pos, one) else if one.e == no then Some (1, one.e.pos, one) else None) node.below
  | _ -> None

(* Of an if, a guard or a match over several lines the line that was taken in the end, and of bindings what stands behind them. *)
let rec settled ?at (node : node) =
  let here = { node; at = Option.value ~default:node.e.pos at } in
  match (node.e.e, arm_of node) with
  | If _, _ when is_on_one_line node.e -> here
  | (Match _ | If _), Some (_, at, body) -> if at.line = body.e.pos.line then settled ~at body else settled body
  | (Let _ | Keeps _), _ -> ( match bindings node with _, last when last != node -> settled last | _ -> here)
  | _ -> here

(* A constant is worked out where it is first asked for, in the middle of a function that has none of its code. *)
let rec constant_of (node : node) = match node.parent with
  | Some { e = { e = Constant id; _ }; _ } -> Some id
  | Some above when node.frame = None && node.home = None -> constant_of above
  | _ -> None

let first_apart (old : Compare.side) (now : Compare.side) a b =
  let differ a b =
    if is_function a.ty || is_function b.ty then `Same
    else
      match (value_of a, value_of b) with
      | None, None -> `Both_ended
      | None, _ | _, None -> `Differ
      | Some was, Some is -> (
          let was_type = Compare.closed a.ty and is_type = Compare.closed b.ty in
          if was_type <> is_type then `Differ
          else
            match Compare.convert old now was_type was with
            | Some was -> if Compare.looks_same now is_type was is then `Same else `Differ
            | None -> `Differ
            (* A function in it. *)
            | exception (Invalid_argument _ | Failure _) -> `Same)
  in
  let here a b = (settled a, settled b) in
  (* Each binding with the one that has the same names over there: the second line with the second one. *)
  let paired old_ones new_ones =
    let left = ref old_ones in
    let rec without one = function [] -> [] | other :: rest -> if other == one then rest else other :: without one rest in
    List.filter_map
      (fun (names, b) ->
        if names = [] then None
        else Option.map (fun ((_, a) as one) -> left := without one !left; (a, b)) (List.find_opt (fun (own, _) -> own = names) !left))
      new_ones
  in
  (* The calls of own functions in it, without those that these make. *)
  let rec calls (node : node) = List.concat_map (fun one -> match one.frame with Some (id, _) -> [ ([ id ], one) ] | None -> calls one) (List.rev node.below) in
  let same_input a b =
    match (a.frame, b.frame) with
    | Some (id, given), Some (_, others) -> (
        let f = Hashtbl.find old.program.functions id in
        try List.for_all2 (fun (ty, a) b -> Compare.convert old now ty a = Some b) (List.combine (Compare.of_params f) given) others with Invalid_argument _ | Failure _ -> false)
    | _ -> false
  in
  let rec walk a b =
    let own_a, last_a = bindings a and own_b, last_b = bindings b in
    match List.find_opt (fun (a, b) -> differ a b = `Differ) (paired own_a own_b) with
    | Some (a, b) -> walk a b
    | None -> parts last_a last_b
  and parts a b =
    if kind a.e <> kind b.e then
      match List.find_opt (fun (a, b) -> differ a b = `Differ) (paired (calls a) (calls b)) with
      | Some (a, b) when same_input a b -> walk a b
      | Some ({ parent = Some a; _ }, { parent = Some b; _ }) -> here a b
      | _ -> here a b
    else
      let arm_a = arm_of a and arm_b = arm_of b in
      let is_body arm one = match arm with Some (_, _, body) -> body == one | None -> false in
      let below arm (node : node) = List.filter (fun one -> not (is_body arm one)) (List.rev node.below) in
      let rec first = function
        | a :: rest_a, b :: rest_b -> ( match differ a b with `Differ -> Some (a, b) | `Both_ended when rest_a = [] && rest_b = [] -> Some (a, b) | _ -> first (rest_a, rest_b))
        | _ -> None
      in
      match first (below arm_a a, below arm_b b) with
      | Some (one, other) when (match a.e.e with Constant _ -> true | _ -> false) -> walk one other
      (* n > 5 says more than 5. *)
      | Some (one, other) when List.mem (kind one.e) [ "literal"; "name" ] || List.mem (kind other.e) [ "literal"; "name" ] -> here a b
      | Some (a, b) -> walk a b
      | None -> (
          match (arm_a, arm_b) with
          | Some (i, _, a), Some (j, _, b) when i = j && List.length a.below + List.length b.below > 0 -> walk a b
          | Some (_, at_a, a), Some (_, at_b, b) -> (settled ~at:at_a a, settled ~at:at_b b)
          | _ -> here a b)
  in
  walk a b

(* What the run gave has to be what `compare` said, or nothing is shown. *)
let of_input ~old_texts ~texts (old : Compare.side) (now : Compare.side) id (d : Compare.difference) =
  let f_old = Hashtbl.find old.program.functions id and f_now = Hashtbl.find now.program.functions id in
  let types = Compare.types_of f_old in
  let run (side : Compare.side) input =
    let outcome, roots = noted ~nodes:400_000 side.program (fun () -> try Compare.Gave (Eval.func side.program id types input) with Eval.Stop why -> Compare.Stopped why) in
    (outcome, List.find_opt (fun node -> match node.frame with Some (own, _) -> own = id | None -> false) roots)
  in
  let is_same (side : Compare.side) f a b =
    match (a, b) with Compare.Gave a, Compare.Gave b -> Compare.looks_same side (Compare.of_result f) a b | Compare.Stopped a, Compare.Stopped b -> a = b | _ -> false
  in
  let converted = List.map2 (Compare.convert old now) (Compare.of_params f_old) d.input in
  if List.mem None converted then None
  else
    match (run old d.input, run now (List.map Option.get converted)) with
    | (was, Some a), (is, Some b) when is_same old f_old was d.was && is_same now f_now is d.is ->
        let one, other = first_apart old now a b in
        let source (at : Place.pos) texts = match List.assoc_opt at.file texts with Some text -> String.trim (Option.value ~default:"" (List.nth_opt (String.split_on_char '\n' text) (at.line - 1))) | None -> "" in
        (* Two long texts from a little before the first character that is not the same. *)
        let both a b =
          let a = Letters.runes a and b = Letters.runes b in
          let n = min (Array.length a) (Array.length b) in
          let rec same i = if i < n && a.(i) = b.(i) then same (i + 1) else i in
          let apart = same 0 in
          let from = if apart < 50 || (apart = n && Array.length a = Array.length b) then 0 else apart - 20 in
          let piece all =
            let length = Array.length all in
            let until = min length (from + 60) in
            (if from > 0 then "…" else "") ^ String.concat "" (List.map Place.utf8 (Array.to_list (Array.sub all (min from until) (until - min from until)))) ^ if until < length then "…" else ""
          in
          (piece a, piece b)
        in
        let was_line, is_line = both (source one.at old_texts) (source other.at texts) in
        let is_quiet (side : Compare.side) node =
          let hides, above_hides = hiding side.program (Compare.from_of side id) in
          let frame = frame_of node in
          hides frame || above_hides frame
        in
        let says (side : Compare.side) texts outcome { node; at } =
          match value_of node with
          | Some _ when is_quiet side node -> ("", "")
          | Some value ->
              let code =
                match (constant_of node, (frame_of node).frame) with
                | Some id, _ -> by_line (Places.all_of (Hashtbl.find side.program.constants id))
                | None, Some (own, _) -> code_of side.program own
                | None, None -> Hashtbl.create 1
              in
              let is_all = is_whole code node.e in
              let is_condition = match node.parent with Some { e = { e = If (test, _, _); _ }; _ } -> test == node.e | _ -> false in
              ( (if is_condition then "   # the condition = "
                 else if is_on_one_line node.e then if is_all then "   # = " else "   # a part of it = "
                 else if is_all && Smaller.find (source at texts) "←" <> None then "   # = "
                 else "   # what begins here = "),
                String.concat "" (String.split_on_char '\n' (Compare.shown ~from:(Compare.from_of side id) side (Compare.closed node.ty) value)) )
          | None -> ((match outcome with Compare.Stopped _ -> "   # stops" | _ -> "   # ends the function"), "")
        in
        let was_mark, was_value = says old old_texts was one and is_mark, is_value = says now texts is other in
        let was_value, is_value = both was_value is_value in
        let shown word (at : Place.pos) line mark value = Printf.sprintf "%s %s:%d  %s%s%s" word (Filename.basename at.file) at.line line mark value in
        (* A function on one line, whose result was just said. *)
        let is_all (side : Compare.side) root { node; at } =
          let f = Hashtbl.find side.program.functions id in
          at.line = f.at.line && frame_of node == root
          && List.for_all (fun (e : expr) -> e.pos.line = f.at.line) (List.concat_map Places.all_of (Compare.code_in side.program id))
        in
        if is_all old a one && is_all now b other then None
        else
          let frame = frame_of other.node in
          let inside =
            match frame.frame with
            | _ when constant_of other.node <> None -> ""
            | Some (own, input) when frame != b && (not (is_quiet now frame)) && (Hashtbl.find now.program.functions own).types = [] -> ", in " ^ Compare.shorten 100 (Compare.call_text now own input)
            | Some (own, _) when frame != b -> ", in " ^ Scope.title own
            | _ -> ""
          in
          Some ((one.at, other.at), [ Printf.sprintf "first step that differs%s:" inside; shown "was" one.at was_line was_mark was_value; shown "is " other.at is_line is_mark is_value ])
    | _ -> None

(* For each function that is shown, but each step only once, and all of them in two seconds. `apart`: as in way.ml. *)
let lines ?(apart = if_enough 1) ?(clock = Unix.gettimeofday) () =
  (* From the first one on: before that many functions were compared, which can take longer than this alone. *)
  let said = Hashtbl.create 8 and until = lazy (clock () +. 2.0) in
  fun ~old_texts ~texts old now id d ->
    if Lazy.force until < clock () then []
    else
      match Option.join (apart (fun () -> of_input ~old_texts ~texts old now id d)) with
      | Some (place, lines) when not (Hashtbl.mem said place) -> Hashtbl.add said place (); lines
      | _ -> []
      | exception _ -> []
