(* Which types a table with commas can hold, a record for each row, and the bodies of csv.columnsOf, csv.readRow, csv.wrongCells and csv.cellsOf for each of them. Whatever
   is the same for all types stands in lib/prelude.tes, and how such bodies are made in derived.ml. *)

open Types
open Typed
open Derived

(* ---- which types ---- *)

(* What the program says about a type: `parse` below it, and whether it has a look of its own. *)
type own = { parse : (ty list * ty * string option (* Scope.asks *) * bool (* it can be called here *)) option; look : bool }

(* What a cell holds. A type with one of its own, parse or a look, goes by these. *)
type cell = Text | Whole | Number | Truth | Word of string list | Parsed | Maybe of cell

let words_of table key cases = List.mapi (fun tag (own, _) -> word_of table key tag own) cases

exception Refused of string

let refuse format = Printf.ksprintf (fun why -> raise (Refused why)) format

let has_line_end text = List.exists (fun part -> String.ends_with ~suffix:"\r" part) (match List.rev (String.split_on_char '\n' text) with _ :: ended -> ended | [] -> [])

(* Without the blanks at both ends, as trim does it in Tessera: a header is read that way. *)
let trimmed text =
  let is_blank rune = (rune >= 9 && rune <= 13) || List.mem rune [ 32; 0x85; 0xa0; 0x1680; 0x2028; 0x2029; 0x202f; 0x205f; 0x3000 ] || (rune >= 0x2000 && rune <= 0x200a) in
  let rec places i found =
    if i >= String.length text then List.rev found
    else
      let rune = String.get_utf_8_uchar text i in
      let width = Uchar.utf_decode_length rune in
      places (i + width) (if is_blank (Uchar.to_int (Uchar.utf_decode_uchar rune)) then found else (i, i + width) :: found)
  in
  match places 0 [] with [] -> "" | (start, _) :: _ as all -> let _, last = List.nth all (List.length all - 1) in String.sub text start (last - start)

let rec has_parameter ty = match look ty with Var _ -> true | Con (_, parts) | Tuple parts -> List.exists has_parameter parts | Fun (parts, result) -> List.exists has_parameter (result :: parts) | Unknown _ -> false

(* `texts`: Date. `library`: is this a type of the library? *)
let rec cell table ~texts ~library ~own ty =
  let shown = show ty in
  match look ty with
  | Con ("String", _) -> Text
  | Con ("I64", _) -> Whole
  | Con ("F64", _) -> Number
  | Con ("Bool", _) -> Truth
  | Con ("Option", [ inner ]) -> (
      match cell table ~texts ~library ~own inner with
      | Maybe _ -> refuse "in a cell nobody could tell None from Some(None)"
      | found -> Maybe found)
  | Con (name, _) when texts name -> Parsed
  | Con ("Rune", _) -> refuse "a cell is no Rune; take a String"
  | Unknown _ -> refuse "its type is not known here; write it in front, as in rows: Array Sale ← …"
  | Var name -> refuse "%s can be any type here, and each needs columns of its own; call it where the type is known" name
  | Con (key, parts) when not (is_kinds key || library key || shape table key parts = Basic) -> (
      let named = plain key in
      let parse_line = Printf.sprintf "parse(text: String) → Result %s String ← …" named and look_line = Printf.sprintf "f\"{own}\" ← …" in
      let found : own = own ty in
      let is_plain = List.for_all (fun (_, parts) -> parts = []) in
      if parts <> [] then refuse "a cell of a type with parameters, such as %s, is not built yet" shown;
      match (found.parse, found.look, shape table key parts) with
      (* The words make a parse, so there can be no other. *)
      | _ when is_opaque table key && words table key <> [] ->
          refuse "%s is opaque, and only its own file goes by its words. For a cell take them out, as \"…\", and write both below the type: %s, and what it reads, %s" named parse_line look_line
      | None, _, _ | _, false, _ when is_opaque table key -> refuse "%s is opaque, so a cell needs both below the type: %s, and what it reads, %s" named parse_line look_line
      (* As in JSON, a word counts whatever the look is. *)
      | _, _, Cases cases when is_plain cases && List.exists (fun (_, word) -> has_line_end word) (words table key) ->
          refuse "a word of %s has \\r\\n in it, and a table gives \\n back for that" named
      | _, _, Cases cases when words table key <> [] && is_plain cases -> Word (words_of table key cases)
      | None, false, Cases (_ :: _ as cases) when is_plain cases -> Word (words_of table key cases)
      | None, false, _ -> refuse "a cell holds a text, a number, a Bool, a Date or a case without a value. For anything else write both below type %s: %s, and what it reads, %s" named parse_line look_line
      | None, true, _ -> refuse "%s has a look of its own, but no parse that reads it again: write %s below the type" named parse_line
      | Some (_, _, _, false), _, _ -> refuse "%s.parse needs pub, since the type is one of another file" named
      | Some (params, result, asks, true), has_look, _ -> (
          (match (List.map look params, look result) with
          | [ Con ("String", _) ], Con ("Result", [ good; _ ]) when show ~exact:true good = show ~exact:true ty -> ()
          | _ -> refuse "%s.parse has to take a text and give one or an error: %s" named parse_line);
          (match look result with Con (_, [ _; bad ]) when has_parameter bad -> refuse "the error of %s.parse can be of any type, and nobody says which one here; write it: %s" named parse_line | _ -> ());
          Option.iter (refuse "%s.parse is called for each cell, where nobody sees what it %s; it has to do without" named) asks;
          match has_look with
          | false -> refuse "%s has a parse, but no look of its own that it could read: write %s below the type" named look_line
          | true -> Parsed))
  | _ -> refuse "%s is no cell; a cell holds a text, a number, a Bool, a Date, a case without a value, an Option of these, or a type with parse and a look of its own" shown

(* Would "" in the only column be either None or something? A line with nothing in it is no row. *)
let is_twofold = function Maybe (Text | Parsed) -> true | _ -> false

(* `writes`: toCsv. Why this type is no row of a table, or None if it is. *)
let refused table ~texts ~library ~own ~writes given ty =
  match look ty with
  | Var name when List.mem ("toCsv", name) given -> None
  | ty -> (
      try
        match ty with
        | Unknown _ | Var _ -> ignore (cell table ~texts ~library ~own ty); None
        | Con (key, parts) when not (is_kinds key || library key || shape table key parts = Basic) -> (
            if is_opaque table key then refuse "%s is opaque, and a row is a record whose fields everybody sees" (show ty);
            match shape table key parts with
            | Record [] -> refuse "%s has no fields, so there is no column" (show ty)
            | Record fields ->
                let one (field, ty) =
                  try cell table ~texts ~library ~own ty with Refused why -> refuse "field %s: %s" (field_text field) why
                in
                let cells = List.map one fields in
                List.iter (fun (field, _) -> if has_line_end field then refuse "the name of the field %s has \\r\\n in it, and a table gives \\n back for that" (field_text field)) fields;
                let first = fst (List.hd fields) in
                if String.starts_with ~prefix:"\xef\xbb\xbf" first then refuse "the name of the first field %s begins with the sign U+FEFF, which many programs write in front of a table, so nobody would take it for a part of the name" (field_text first);
                let names = Hashtbl.create 16 in
                let rec twice = function
                  | (field, _) :: rest ->
                      let name = trimmed field in
                      if Hashtbl.mem names name then refuse "two fields would be the column %s, since blanks around a name in the header do not count" name else (Hashtbl.replace names name (); twice rest)
                  | [] -> ()
                in
                twice fields;
                if writes && List.length cells = 1 && is_twofold (List.hd cells) then
                  refuse "in a table with one column nobody could tell None from an empty text; give it a second field";
                None
            | _ -> refuse "a row of a table is a record, and its fields are the columns")
        | _ -> refuse "a row of a table is a record, and its fields are the columns"
      with Refused why -> Some why)

(* ---- the bodies ---- *)

let cell_of program ty =
  let texts name = is_text program.functions name in
  let own ty =
    let look = own_function program ty Common.own_look <> None in
    let parse = Option.map (fun (f : func) -> (f.params |> List.map snd, f.result, None, true)) (below program "parse" ty) in
    { parse; look }
  in
  (* The checker has refused all others. *)
  cell program.types ~texts ~library:(fun _ -> false) ~own ty

let fields_of program ty = match look ty with Con (key, parts) -> ( match shape program.types key parts with Record fields -> (key, parts, fields) | _ -> failwith "no row") | _ -> failwith "no row"

let columns_body program ty =
  let key, _, fields = fields_of program ty in
  let has_default (field, _) = List.mem field (defaults program.types key) in
  let pair = Tuple [ string; bool ] in
  list pair (List.map (fun ((field, _) as one) -> make pair (Product [ text (trimmed field); truth (has_default one) ])) fields)

(* The cell as it stands in the table, with its quotes: whether it has some can matter. *)
let rec read program ty raw =
  let outcome = result ty string in
  let ok value = make outcome (Case (0, [ value ])) and err why = make outcome (Case (1, [ why ])) in
  let own = match look ty with Con (key, _) -> key | _ -> "" in
  match cell_of program ty with
  | Text -> ok (call "csv.unquoted" [] [ raw ] string)
  | Whole -> call "csv.readI64" [] [ raw ] outcome
  | Number -> call "csv.readF64" [] [ raw ] outcome
  | Truth -> call "csv.readBool" [] [ raw ] outcome
  | Word words ->
      let index = result i64 string in
      let arm tag _ = (number tag, ok (make ty (Case (tag, [])))) in
      choose
        (call "csv.readWord" [] [ raw; constant program (own ^ " words of a cell") (list string (List.map text words)) ] index)
        [
          (case 0 [ name "index" i64 ] index, choose (local "index" i64) (List.mapi arm words @ [ (any i64, call ".stop" [ outcome ] [ text "csv.readWord gave a number too large" ] outcome) ]) outcome);
          (case 1 [ name "why" string ] index, err (local "why" string));
        ]
        outcome
  | Parsed ->
      let id = own ^ ".parse" in
      let f = match below program "parse" ty with Some f -> f | None -> Hashtbl.find program.functions id in
      let bad = match look f.result with Con (_, [ _; bad ]) -> bad | _ -> failwith "parse gives a Result" in
      let said = result ty bad in
      let given = if is_text program.functions own then call "csv.bare" [] [ raw ] string else call "csv.forParse" [] [ raw ] string in
      choose (call f.id [] [ given ] said)
        [ (case 0 [ name "value" ty ] said, ok (local "value" ty)); (case 1 [ name "why" bad ] said, err (make string (Show (local "why" bad)))) ]
        outcome
  | Maybe inside ->
      let inner = match look ty with Con (_, [ inner ]) -> inner | _ -> failwith "no Option" in
      let none = ok (make ty (Case (0, []))) in
      let found = result inner string in
      let some_or other =
        choose (read program inner raw)
          [ (case 0 [ name "inner" inner ] found, ok (make ty (Case (1, [ local "inner" inner ])))); (case 1 [ name "why" string ] found, other) ]
          outcome
      in
      let wrong = err (local "why" string) in
      let is id = call id [] [ raw ] bool in
      let unless test body = make outcome (If (test, none, body)) in
      (match inside with
      | Text -> unless (is "csv.isNothing") (some_or wrong)
      (* "" in quotes can be one of these, and so can " ". If it is none, it is as empty as nothing: some programs write quotes around every cell. *)
      | Word _ | Parsed -> unless (is "csv.isBare") (some_or (make outcome (If (is "csv.isEmpty", none, wrong))))
      | _ -> unless (is "csv.isEmpty") (some_or wrong))

let value i = Printf.sprintf "value.%d" i

(* The cell of a field, or its default if there is no such column. *)
let read_field program key arguments field part raw =
  let found = result part string and read = read program part raw in
  if not (List.mem field (defaults program.types key)) then read
  else
    let id = default_name key field in
    let default = if Hashtbl.mem program.functions id then call id arguments [] part else make part (Constant id) in
    make found (If (call "csv.isMissing" [] [ raw ] bool, make found (Case (0, [ default ])), read))

(* All that is wrong with single cells. Asked only for a row that is no good. If nothing is wrong here, the fields do not fit each other: `read_body` says how. *)
let wrong_body program ty cells =
  let key, arguments, fields = fields_of program ty in
  let texts = array string and out = local "out" (array string) in
  let wrong field why = call "Array.push" [ string ] [ out; call "csv.at" [] [ text field; why ] string ] texts in
  let limits = Hashtbl.create 16 in
  List.iter (fun (rule : Rules.rule) -> if rule.names = [] then Hashtbl.replace limits rule.part rule) (Rules.of_type ~own:value program.types ty 0);
  let one (i, (field, part)) rest =
    let found = result part string in
    let fits = match Hashtbl.find_opt limits i with None -> out | Some rule -> snd (Rules.unless_it_fits program ~own:value ~place:(fun _ -> field) ~refuse:wrong rule out) in
    bind "raw"
      (call "csv.rawAt" [] [ cells; int i ] string)
      (bind "out"
         (choose (read_field program key arguments field part (local "raw" string)) [ (case 0 [ name (value i) part ] found, fits); (case 1 [ name "why" string ] found, wrong field (local "why" string)) ] texts)
         rest)
  in
  bind "out" (list string []) (List.fold_right one (List.mapi (fun i one -> (i, one)) fields) out)

(* With more fields than this, a row is read in groups. *)
let most_alone = 32

(* As many fields, or groups of them, as one function reads. *)
let most_together = 16

(* Whoever reads one field behind the other drops at each wrong cell all that was read before, so the code grows with the square of the fields: 5 s for 500, and
   1,000 did not fit into 4 GB. So with many fields a function reads some of them into a tuple, another one some of these tuples, and so on. *)
let read_body program own ty cells =
  let key, arguments, fields = fields_of program ty in
  let refuse_in outcome place why = make outcome (Case (1, [ (if place = "" then why else call "csv.at" [] [ text place; why ] string) ])) in
  let outcome = result ty string in
  let whole ?from ~refuse body = Rules.if_it_fits ?from program ty 0 ~own:value ~place:(fun i -> fst (List.nth fields i)) ~refuse body in
  let product = make outcome (Case (0, [ make ty (Product (List.mapi (fun i (_, part) -> local (value i) part) fields)) ])) in
  let one outcome (i, field, part) rest =
    let found = result part string in
    bind "raw"
      (call "csv.rawAt" [] [ cells; int i ] string)
      (choose (read_field program key arguments field part (local "raw" string)) [ (case 0 [ name (value i) part ] found, rest); (case 1 [ name "why" string ] found, refuse_in outcome field (local "why" string)) ] outcome)
  in
  let numbered = List.mapi (fun i (field, part) -> (i, field, part)) fields in
  if List.length fields <= most_alone then List.fold_right (one outcome) numbered (whole ~refuse:(refuse_in outcome) product)
  else
    let rec in_groups all = if List.length all <= most_together then [ all ] else List.filteri (fun i _ -> i < most_together) all :: in_groups (List.filteri (fun i _ -> i >= most_together) all) in
    let groups = ref 0 in
    (* A function that reads all of this into one tuple, and the pattern that gives each value its name again. *)
    let group read_all parts =
      let id = Printf.sprintf "%s part %d" own !groups in
      incr groups;
      let ty = Tuple (List.map (fun (_, pattern) -> pattern.pty) parts) in
      let outcome = result ty string in
      define program id [ ("cells", array string) ] outcome (read_all outcome (make outcome (Case (0, [ make ty (Product (List.map fst parts)) ]))));
      (id, { p = PProduct (List.map snd parts); pty = ty })
    in
    let of_fields some = group (fun outcome all -> List.fold_right (one outcome) some all) (List.map (fun (i, _, part) -> (local (value i) part, name (value i) part)) some) in
    let read_group outcome (id, pattern) own rest =
      let found = result pattern.pty string in
      choose (call id [] [ cells ] found) [ (case 0 [ name own pattern.pty ] found, rest); (case 1 [ name "why" string ] found, refuse_in outcome "" (local "why" string)) ] outcome
    in
    let rec together = function
      | [ one ] -> one
      | several ->
          let of_groups some =
            let named = List.mapi (fun i one -> (Printf.sprintf "group.%d" i, one)) some in
            group (fun outcome all -> List.fold_right (fun (own, one) rest -> read_group outcome one own rest) named all) (List.map (fun (own, (_, pattern)) -> (local own pattern.pty, pattern)) named)
          in
          together (List.map of_groups (in_groups several))
    in
    let ((_, pattern) as all) = together (List.map of_fields (in_groups numbered)) in
    let it = local "all" pattern.pty in
    let rec places it (pattern : pattern) = match pattern.p with PProduct parts -> List.concat (List.mapi (fun i (part : pattern) -> places (make part.pty (Part (it, i))) part) parts) | _ -> [ it ] in
    let places = Array.of_list (places it pattern) in
    read_group outcome all "all" (whole ~from:(Array.get places) ~refuse:(refuse_in outcome) (choose it [ (pattern, product) ] outcome))

let rec write program ty (it : expr) =
  match cell_of program ty with
  | Text -> call "csv.quoted" [] [ it ] string
  | Whole | Number | Truth -> make string (Show it)
  | Parsed -> call "csv.quoted" [] [ make string (Show it) ] string
  | Word words -> choose it (List.mapi (fun tag word -> (case tag [] ty, call "csv.quoted" [] [ text word ] string)) words) string
  | Maybe inside ->
      let inner = match look ty with Con (_, [ inner ]) -> inner | _ -> failwith "no Option" in
      let some = write program inner (local "inner" inner) in
      let some = match inside with Text | Word _ | Parsed -> call "csv.something" [] [ some ] string | _ -> some in
      choose it [ (case 0 [] ty, text ""); (case 1 [ name "inner" inner ] ty, some) ] string

let write_body program ty it =
  let _, _, fields = fields_of program ty in
  let cells = List.mapi (fun i (_, part) -> write program part (make part (Part (it, i)))) fields in
  list string (match cells with [ one ] -> [ call "csv.something" [] [ one ] string ] | cells -> cells)

let () =
  let types = [ "a" ] in
  Hashtbl.replace makers "csv.columnsOf" (fun program ty own _ -> define program own ~types [ ("none", option ty) ] (array (Tuple [ string; bool ])) (columns_body program ty));
  Hashtbl.replace makers "csv.readRow" (fun program ty own _ -> define program own ~types [ ("cells", array string) ] (result ty string) (read_body program own ty (local "cells" (array string))));
  Hashtbl.replace makers "csv.wrongCells" (fun program ty own _ ->
      define program own ~types [ ("cells", array string); ("none", option ty) ] (array string) (wrong_body program ty (local "cells" (array string))));
  Hashtbl.replace makers "csv.cellsOf" (fun program ty own _ -> define program own ~types [ ("row", ty) ] (array string) (write_body program ty (local "row" ty)))

(* The types whose parse and look a table with such rows calls. *)
let cells program ty =
  match look ty with
  | Con (key, parts) -> ( match shape program.types key parts with Record fields -> List.map (fun (_, ty) -> match look ty with Con ("Option", [ inner ]) -> inner | ty -> ty) fields | _ -> [])
  | _ -> []

(* ---- does parse read what the look writes? Nobody can prove it, so check proposes a property. Only where a table is
   written: a program that only reads some can throw away what it likes, such as blanks around a name. ---- *)

type trials = { cells : (string * Place.pos) list; tried : string list }
type untried = { at : Place.pos; key : string }

(* Looks into no function of another file, so what comes out hangs on this file and its types alone. *)
let trials table (functions : func list) constants tests =
  let cells = ref [] and tried = ref [] in
  let cells_of note row =
    let rec one ty = match look ty with Con ("Option", [ inner ]) -> one inner | Con (key, []) -> note key | _ -> () in
    match look row with Con (key, parts) -> ( match shape table key parts with Record fields -> List.iter (fun (_, ty) -> one ty) fields | _ -> ()) | _ -> ()
  in
  let rec tables (e : expr) =
    (match e.e with
    | Global (".toCsv", [ row ]) ->
        cells_of (fun key -> if not (List.mem_assoc key !cells) then cells := (key, e.pos) :: !cells) row
    | _ -> ());
    List.iter tables (children e)
  in
  let own = Hashtbl.create 64 in
  List.iter (fun (f : func) -> Option.iter (Hashtbl.replace own f.id) (the_body f)) functions;
  List.iter (fun (id, value) -> Hashtbl.replace own id value) constants;
  (* A property tries a type if it both writes and reads it, by itself or through functions of this file. *)
  let property = function
    | Property { body; _ } ->
        let read = ref [] and written = ref [] and seen = Hashtbl.create 8 in
        let note all key = all := key :: !all in
        let rec go (e : expr) =
          (match e.e with
          | Show value -> ( match look value.ty with Con (key, []) -> note written key | _ -> ())
          | Global (".toCsv", types) -> List.iter (cells_of (note written)) types
          | Global (("csv.fromCsv" | "csv.fromCsvStrict" | "csv.fromCsvRows" | "csv.fromCsvEach"), types) -> List.iter (cells_of (note read)) types
          | Global (id, _) when String.ends_with ~suffix:".parse" id -> note read (String.sub id 0 (String.length id - 6))
          | (Global (id, _) | Constant id) when not (Hashtbl.mem seen id) ->
              Hashtbl.replace seen id ();
              Option.iter go (Hashtbl.find_opt own id)
          | _ -> ());
          List.iter go (children e)
        in
        List.iter (function Assert (e, _) | Bind (_, e) -> go e) body;
        tried := List.filter (fun key -> List.mem key !written) !read @ !tried
    | Row _ | Block _ -> ()
  in
  List.iter (fun f -> Option.iter tables (the_body f)) functions;
  List.iter (fun (_, value) -> tables value) constants;
  List.iter property tests;
  { cells = List.rev !cells; tried = List.sort_uniq compare !tried }

(* Can a property draw and compare its values? Then all that is in it is known in its own file, and none of it is a function. *)
let can_be_drawn table key =
  let home = fst (split_file key) and seen = Hashtbl.create 8 in
  let rec go ty =
    match look ty with
    | Fun _ -> false
    | Tuple parts -> List.for_all go parts
    | Con (name, parts) when Hashtbl.mem seen name -> List.for_all go parts
    (* Each name once, not each type: type Nest a ← Flat(a) | Deep(Nest (a, a)) has types without an end. *)
    | Con (name, parts) -> (
        Hashtbl.replace seen name ();
        (not (is_opaque table name && fst (split_file name) <> home))
        && List.for_all go parts
        && match shape table name parts with Basic -> true | Record fields -> List.for_all (fun (_, ty) -> go ty) fields | Cases cases -> List.for_all (fun (_, parts) -> List.for_all go parts) cases)
    | _ -> true
  in
  go (Con (key, []))

(* Each type once, where the first file uses it. `has_parse`: of the program, not of the library, and none that comes from the words of its cases. *)
let untried ~has_parse all =
  let seen = Hashtbl.create 8 in
  List.iter (fun one -> List.iter (fun key -> Hashtbl.replace seen key ()) one.tried) all;
  let one (key, at) =
    if Hashtbl.mem seen key || not (has_parse key) then None
    else (
      Hashtbl.replace seen key ();
      Some { at; key })
  in
  List.concat_map (fun file -> List.filter_map one file.cells) all
