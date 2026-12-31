(* Steps with types, one in each line, in the form of programs/compiler/task.md. src/steps.tes does the same with the types in Tessera. *)

open Tessera
open Types
module T = Typed

exception Too_large

let at = { Syntax.file = ""; line = 1; col = 1 }

let world () =
  let table () = Hashtbl.create 8 in
  {
    Scope.table = table (); library = Declarations.new_names (); program = Declarations.new_names (); offers = Declarations.new_names (); sources = table (); done_constants = table (); open_constants = ref []; others = table ();
    closed = table (); file = ""; files = table (); alone = table (); below = table (); below_names = table (); owners = table (); own_below = table (); has_owners = table (); has_firsts = table (); reaches = Below.none (); seen_fields = ref None; all_fields = ref None; helpers = false;
  }

let rec shown_value (value : T.expr) =
  let what =
    match value.e with
    | T.Local name -> name
    | T.Case (tag, [ one ]) -> Printf.sprintf "case %d [%s]" tag (shown_value one)
    | T.Try one -> Printf.sprintf "try [%s]" (shown_value one)
    | T.Match (one, arms) ->
        let arm (a : T.arm) =
          match a.pattern.p with
          | T.PCase (tag, [ { p = T.PName name; pty } ]) -> Printf.sprintf "%d %s: %s → [%s]" tag name (show pty) (shown_value a.body)
          | _ -> failwith "another pattern"
        in
        Printf.sprintf "match [%s] %s" (shown_value one) (String.concat "; " (List.map arm arms))
    | _ -> failwith "another expression"
  in
  what ^ ": " ^ show ~exact:true value.ty

let shown_shape table name arguments =
  let shape =
    match shape table name arguments with
    | Basic -> "basic"
    | Record fields ->
        String.concat "; " ("record" :: List.map (fun (field, ty) -> field_text field ^ (if List.mem field (defaults table name) then "=" else "") ^ ": " ^ show ty) fields)
    | Cases cases ->
        let one tag (case, parts) = Syntax.quoted (word_of table name tag case) ^ " " ^ String.concat " " (List.map (show_part ~exact:false) parts) in
        String.concat "; " ("cases" :: List.mapi one cases)
  in
  (if has_order table name then "ordered " else "") ^ (if is_opaque table name then "opaque " else "") ^ shape

let shown_names text =
  let file, own = split_file text in
  String.concat "; "
    [ plain text; with_file text; file; own; case_text text; field_text text; Printf.sprintf "%b %b %b" (is_kinds text) (is_default text) (is_default (default_name own "x")); below_id own text ]

(* The parts between two spaces. *)
let parts text = List.filter (( <> ) "") (String.split_on_char ' ' text)

(* If a step met a form that is new in OCaml (src/not_in_tessera.ml): what was said before it. The rest says nothing about Tessera. *)
let new_from : string option ref = ref None

(* Right behind `of_text`. *)
let same (wanted : Eval.outcome) (got : Eval.outcome) = match !new_from with None -> got = wanted | Some before -> String.starts_with ~prefix:before got.out

(* `limit`: a file whose types get larger than that is not for a comparison. *)
let of_text ?(limit = max_int) text =
  let world = world () in
  let given = ref [] and returns = ref None and last = ref "" in
  let env () =
    { Scope.world; in_library = false; locals = Scope.Names.empty; written = Scope.Names.empty; tparams = []; given = !given; outside = Scope.Names.empty; around = ""; owner = ""; returns = None; rounds = false; later = ref []; expr = (fun _ _ _ -> assert false) }
  in
  let types = ref [||] and names = Scope.local_count in
  names := 0;
  let said = ref [] in
  (* Tessera still says date.Date. *)
  let say text = said := Str.global_replace (Str.regexp "\\bstd\\.") "" text :: !said in
  Not_in_tessera.seen := None;
  new_from := None;
  let one text = !types.(int_of_string text) in
  let all text = List.map one (parts text) in
  let two text = match all text with a :: b :: _ -> (a, b) | _ -> failwith "two types" in
  let add ty = types := Array.append !types [| ty |] in
  let guard ty =
    let n = ref 0 in
    let rec go ty =
      incr n;
      if !n > limit then raise Too_large;
      match look ty with Con (_, parts) | Tuple parts -> List.iter go parts | Fun (params, result) -> List.iter go params; go result | Var _ | Unknown _ -> ()
    in
    go ty
  in
  let change name change = last := name; Hashtbl.replace world.table name (change (Hashtbl.find world.table name)) in
  let value ty = { T.e = T.Local "x"; ty; pos = at } in
  (* What a mistake leaves behind is taken back. *)
  let answer work =
    let before = !names in
    match Types.attempt (fun () -> Fit.in_function !returns work) with
    | Ok text -> say text
    | Error (_, message) -> names := before; say message
  in
  (* Of the last attempt that was taken back: its steps, types, names and `returns`. *)
  let undone = ref ([], [||], 0, None) in
  let step line =
    match String.split_on_char '\t' line with
    | [ "type"; name; params; marks ] ->
        let has mark = List.mem mark (parts marks) in
        if has "library" then Hashtbl.replace world.library.types name name;
        Hashtbl.replace world.table name { (declared (parts params) Basic) with ordered = has "ordered"; opaque = has "opaque" };
        last := name
    | "field" :: name :: ty :: marks ->
        change !last (fun d ->
            let old = match d.shape with Record fields -> fields | _ -> [] in
            { d with shape = Record (old @ [ (name, one ty) ]); defaults = (if marks = [] then d.defaults else d.defaults @ [ name ]) })
    | "case" :: name :: inside :: word ->
        change !last (fun d ->
            let old = match d.shape with Cases cases -> cases | _ -> [] in
            { d with shape = Cases (old @ [ (name, all inside) ]); words = d.words @ List.map (fun word -> (List.length old, word)) word })
    | [ "own"; sign; asked ] ->
        let one text = match String.split_on_char ':' text with [ group; i ] -> (group, int_of_string i) | _ -> failwith "GROUP:NUMBER" in
        change !last (fun d -> { d with own = d.own @ [ (sign, List.map one (parts asked)) ] })
    | [ "given"; group; name ] -> given := !given @ [ (group, name) ]
    | [ "returns"; ty ] -> returns := (match all ty with ty :: _ -> Some ty | [] -> None)
    | [ "con"; name; inside ] -> add (Con (name, if is_kinds name then [] else all inside)) (* Tessera has the kinds in the type, OCaml in the table *)
    | [ "tuple"; inside ] -> add (Tuple (all inside))
    | [ "fun"; params; result ] -> add (Fun (all params, one result))
    | [ "var"; name ] -> add (Var name)
    | [ "fresh" ] -> add (fresh ())
    | [ "put"; ty; vars; inside ] -> add (substitute (List.combine (parts vars) (all inside)) (one ty))
    | [ "unify"; both ] -> let a, b = two both in say (if unify a b then "good" else "no")
    | [ "again" ] ->
        let steps, reached, n, returned = !undone in
        again steps; types := reached; names := n; returns := returned
    | [ "peek"; ty ] ->
        let steps, _, _, _ = !undone in
        again steps; let text = show (one ty) in not_again steps; say text
    | [ "show"; many ] ->
        say (String.concat "\n" (List.map (fun ty -> Printf.sprintf "%s; %s; %s; %b" (show ty) (show_part ~exact:false ty) (show ~exact:true ty) (Fit.has_kinds (env ()) ty)) (all many)))
    | [ "holds"; both ] -> let a, b = two both in say (match look a with Unknown u -> string_of_bool (contains u b) | _ -> "known")
    | [ "shape"; name; arguments ] -> say (shown_shape world.table name (all arguments))
    | [ "names"; text ] -> say (shown_names text)
    | [ "group"; group; ty ] -> say (string_of_bool (belongs world.table !given group (one ty)))
    | [ "order"; ty ] -> say (Option.value (Fit.could_have_order (env ()) "Ord" (one ty)) ~default:"none")
    | [ "demand"; group; ty ] -> answer (fun () -> let env = env () in Fit.demand env at group (one ty) "sort"; Scope.finish env; "good")
    | [ "expect"; both ] -> answer (fun () -> let a, b = two both in Fit.expect at a b; "good")
    | [ "inside"; ty ] -> answer (fun () -> Fit.need_inside (value (one ty)); "good")
    | [ "error"; both ] -> answer (fun () -> let want, ty = two both in shown_value (Fit.into_kinds (env ()) at want (value ty)))
    | [ "result"; three; how ] ->
        answer (fun () ->
            match all three with
            | [ good; bad; ty ] ->
                let hand_on = if how = "handOn" then Some (fun failed -> { failed with T.e = T.Try failed; ty = good }) else None in
                let found, changed = Fit.result_into_kinds ?hand_on (env ()) at good bad (value ty) in
                Printf.sprintf "%b %s" changed (shown_value found)
            | _ -> failwith "three types")
    | _ -> say ("no such step: " ^ line)
  in
  (* Up to the end of the attempt around it, or of the file: the lines behind it, and whether to keep what was done. *)
  let rec go = function
    | [] -> ([], true)
    | "keep" :: rest -> (rest, true)
    | "back" :: rest -> (rest, false)
    | "attempt" :: rest -> (
        let types_before = !types and returns_before = !returns and names_before = !names and steps = ref [] and behind = ref [] in
        match Types.attempt ~keep:Fun.id ~steps (fun () -> let rest, keep = go rest in behind := rest; keep) with
        | Ok true -> go !behind
        | Ok false ->
            undone := (!steps, !types, !names, !returns);
            returns := returns_before;
            types := types_before;
            names := names_before;
            go !behind
        | Error _ -> failwith "a mistake outside of `answer`")
    | line :: rest ->
        let before = !said in
        step line;
        if !new_from = None && !Not_in_tessera.seen <> None then new_from := Some (String.concat "" (List.rev_map (fun text -> text ^ "\n") before));
        if limit < max_int then Array.iter guard !types;
        go rest
  in
  ignore (go (List.filter (( <> ) "") (String.split_on_char '\n' text)));
  { Eval.out = String.concat "\n" (List.rev !said) ^ "\n"; err = ""; code = 0 }
