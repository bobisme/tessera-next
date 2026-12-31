(* How the values of a type look as JSON: which types have one, and the bodies of Json.write and Json.read for each of them. Whatever
   is the same for all types stands in lib/prelude.tes. *)

open Types
open Typed
open Derived

(* ---- which types ---- *)

(* A type with a single case around one value is written as that value. *)
let wrapped table ty =
  match look ty with
  | Con (name, parts) when name <> "Option" -> ( match shape table name parts with Cases [ (_, [ inner ]) ] -> Some inner | _ -> None)
  | _ -> None

let rec can_be_null ?(depth = 0) ~own table ty =
  match look ty with
  | ty when own "toJson" ty <> None || own "fromJson" ty <> None -> false
  | Con (("Option" | "Unit"), _) -> true
  | ty -> depth < 100 && ( match wrapped table ty with Some inner -> can_be_null ~depth:(depth + 1) ~own table inner | None -> false)

(* `group`: toJson to write it, fromJson to read it. Why this type has no JSON, or None if it has. `given`: what the signature says about its own a, b, … `texts`: Date. `library`: is
   this a type of the library? `own`: has the program such a function for this type, and what does that ask of its parts? *)
let refused table ~texts ~library ~own given group ty =
  (* Each type once, as in Types.belonging: if one has no JSON, the answer is known. *)
  let seen = Hashtbl.create 16 and within = limit table in
  let rec go top =
    match look top with
    | (Con _ | Tuple _) as ty when Hashtbl.mem seen ty -> None
    | Con _ as top when not (within top) -> Some (more_and_more table group ty)
    | ty -> Hashtbl.replace seen ty (); inside ty
  and inside ty =
    let all = List.find_map go in
    match ty with
    | Unknown _ -> None
    | Var name -> if List.mem ("toJson", name) given then None else Some (Printf.sprintf "for that, write 'where toJson(%s) → String' in the signature" name)
    | Fun _ -> Some "a function has no JSON"
    | ty when own group ty <> None ->
        let part (needed, part) =
          if needed = "toJson" then go part
          else if belongs table given needed part then None
          else Some (Printf.sprintf "the toJson of %s needs %s %s" (show ty) needed (show_part ~exact:false part))
        in
        List.find_map part (Option.get (own group ty))
    (* Derived, it would not fit the other one. *)
    | Con (_, parts) as ty when own "toJson" ty <> None ->
        Some
          (Printf.sprintf "%s has a toJson of its own, so reading it needs a fromJson below the type too%s" (show ty)
             (if parts = [] then Printf.sprintf ": fromJson(text: String) → Result %s String" (show ty) else ", and that is not built yet for types with parameters"))
    | ty when own "fromJson" ty <> None ->
        Some (Printf.sprintf "%s has a fromJson of its own, so writing it needs a toJson below the type too: toJson(value: %s) → String" (show ty) (show ty))
    | Tuple parts -> all parts
    | Con (("I64" | "F64" | "Bool" | "Rune" | "String" | "Unit"), _) -> None
    | Con ("Option", [ inner ]) when can_be_null ~own table inner ->
        Some (Printf.sprintf "in the JSON of %s nobody could tell None from what is in Some, since both can be null" (show ty))
    | Con ("Dict", [ key; value ]) -> (
        match look key with
        | Con ("String", _) | Unknown _ -> all [ value ]
        | key -> Some (Printf.sprintf "the names in an object of JSON are texts, so a Dict with keys of type %s has no JSON" (show key)))
    | Con (("Array" | "Set" | "Option" | "Result"), parts) -> all parts
    | Con (name, _) when is_kinds name -> Some "several kinds of errors have no JSON"
    | Con (name, _) when texts name -> None
    | Con (name, parts) when is_opaque table name ->
        Some
          (Printf.sprintf "%s is opaque, so its JSON needs a function %s of its own below the type%s" (show ty) group
             (if parts <> [] then "" else if group = "toJson" then Printf.sprintf ": toJson(value: %s) → String" (show ty) else Printf.sprintf ": fromJson(text: String) → Result %s String" (show ty)))
    | Con (name, _) when library name -> Some (Printf.sprintf "%s has no JSON" (in_std (plain name)))
    | Con (name, parts) -> (
        match shape table name parts with
        | Record fields -> all (List.map snd fields)
        | Cases cases -> all (List.concat_map snd cases)
        | Basic -> all parts)
  in
  go ty

(* ---- names of the library, for the code below ---- *)

let texts = array string
let problem = Con ("JsonProblem", [])
let found = option (array problem)
let next_found = found
let step ty = Con ("JsonStep", [ ty ])
let member = Con ("JsonMember", [])
let good ty value next more = make (step ty) (Case (1, [ value; next; more ]))
let nothing_found = make found (Case (0, []))

(* The arm for JsonGood(value, next, more) *)
let is_good ty value next more = case 1 [ value; name next i64; name more found ] (step ty)
let hand_on ~place inner outer from found = call "Json.handOn" [ inner; outer ] [ text place; from; found ] (step outer)

(* .id, as Json.place writes it *)
let place name =
  let plain = name <> "" && String.for_all Spelling.is_name name in
  "." ^ if plain then name else Place.quoted name

(* A text as it stands in JSON. *)
let quoted t =
  let out = Buffer.create (String.length t + 2) in
  Buffer.add_char out '"';
  String.iter
    (function
      | '"' -> Buffer.add_string out "\\\""
      | '\\' -> Buffer.add_string out "\\\\"
      | '\n' -> Buffer.add_string out "\\n"
      | '\r' -> Buffer.add_string out "\\r"
      | '\t' -> Buffer.add_string out "\\t"
      | c when c < ' ' -> Buffer.add_string out (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char out c)
    t;
  Buffer.add_char out '"';
  Buffer.contents out

(* The words of the cases, and what each holds. *)
let words program name cases = List.mapi (fun tag (own, parts) -> (word_of program.types name tag own, parts)) cases

(* What a case holds, as one value. *)
let together = function [ one ] -> one | parts -> Tuple parts

(* ---- writing ---- *)

let push out piece = call "Array.push" [ string ] [ out; piece ] texts
let write ty value out = call "Json.write" [ ty ] [ value; out ] texts

let write_body program ty value out =
  (* Values with commas between, each behind some letters. *)
  let rec one_by_one out = function (letters, ty, value) :: rest -> one_by_one (write ty value (push out (text letters))) rest | [] -> out in
  let list value parts out =
    let part i ty = ((if i = 0 then "[" else ","), ty, make ty (Part (value, i))) in
    push (one_by_one out (List.mapi part parts)) (text "]")
  in
  match ty with
  (* Its text goes in as it is. Definitions.valid_json has made sure that it is JSON. *)
  | Con (_, parts) when below program "toJson" ty <> None -> push out (call (Option.get (below program "toJson" ty)).id parts [ value ] string)
  | Con (("I64" | "F64" | "Bool"), _) -> push out (make string (Show value))
  | Con ("String", _) -> call "Json.writeText" [] [ value; out ] texts
  | Con ("Rune", _) -> call "Json.writeText" [] [ make string (Show value); out ] texts
  | Con ("Unit", _) -> push out (text "null")
  | Tuple parts -> list value parts out
  | Con ("Array", [ item ]) -> call "Json.writeArray" [ item ] [ value; int 0; out ] texts
  | Con ("Set", [ item ]) -> call "Json.writeArray" [ item ] [ call "Set.items" [ item ] [ value ] (array item); int 0; out ] texts
  | Con ("Dict", [ key; item ]) ->
      call "Json.writeEntries" [ item ] [ call "Dict.entries" [ key; item ] [ value ] (array (Tuple [ key; item ])); int 0; out ] texts
  | Con ("Option", [ inner ]) ->
      (* The type whose own toJson writes it, also through types with a single case. *)
      let rec own seen ty =
        if below program "toJson" ty <> None then Some ty else if List.mem ty seen then None else Option.bind (wrapped program.types ty) (own (ty :: seen))
      in
      let some =
        match own [] inner with
        | Some ty -> call "Json.writeSome" [ inner ] [ local "inner" inner; text (show ty); out ] texts
        | None -> write inner (local "inner" inner) out
      in
      choose value [ (case 0 [] ty, push out (text "null")); (case 1 [ name "inner" inner ] ty, some) ] texts
  | Con (own, []) when is_text program.functions own -> call "Json.writeText" [] [ make string (Show value); out ] texts
  | Con (own, parts) -> (
      match shape program.types own parts with
      | Record [] -> push out (text "{}")
      | Record fields ->
          let one i (field, ty) = ((if i = 0 then "{" else ",") ^ quoted field ^ ":", ty, make ty (Part (value, i))) in
          push (one_by_one out (List.mapi one fields)) (text "}")
      | Cases [ (_, [ inner ]) ] -> choose value [ (case 0 [ name "inner" inner ] ty, write inner (local "inner" inner) out) ] texts
      | Cases cases ->
          let arm tag (word, parts) =
            let names = List.mapi (fun i ty -> name (Printf.sprintf "part.%d" i) ty) parts in
            let values = List.mapi (fun i ty -> local (Printf.sprintf "part.%d" i) ty) parts in
            let all = push out (text ("{" ^ quoted word ^ ":")) in
            let body =
              match (parts, values) with
              | [], _ -> push out (text (quoted word))
              | [ ty ], [ value ] -> push (write ty value all) (text "}")
              | _ ->
                  let one i ty = ((if i = 0 then "[" else ","), ty, List.nth values i) in
                  push (one_by_one all (List.mapi one parts)) (text "]}")
            in
            (case tag names ty, body)
          in
          choose value (List.mapi arm (words program own cases)) texts
      | Basic -> failwith ("no JSON for " ^ own))
  | Fun _ | Var _ | Unknown _ -> failwith "no JSON for this type"

(* ---- reading ---- *)

(* The arguments of Json.read, with these names in all bodies. *)
let input = local "text" string
let at = local "i" i64
let depth = local "depth" i64
let strict = local "strict" bool
let deeper = make i64 (Arithmetic (Add, depth, int 1))
let parameters = [ ("text", string); ("i", i64); ("depth", i64); ("strict", bool) ]
let read ty at depth = call "Json.read" [ ty ] [ input; at; depth; strict ] (step ty)

(* The number of a place or of a name is below 0 if there is none. *)
let if_there number yes no = make yes.ty (If (make bool (Compare (Common.Lt, number, int 0)), no, yes))
let behind at sign = call "Json.behind" [] [ input; at; int (Char.code sign) ] i64

(* The text is no JSON here: another sign was expected. *)
let broken ty at what found =
  let here = call "Json.blank" [] [ input; at ] i64 in
  call "Json.failed" [ ty ] [ call "Json.broken" [] [ input; here; text what ] (array problem); found ] (step ty)

let opened ty sign body =
  choose
    (call "Json.opened" [ ty ] [ input; at; depth; int (Char.code sign) ] (step ty))
    [ (case 0 [] (step ty), body); (name "wrong" (step ty), local "wrong" (step ty)) ]
    (step ty)

(* Only a value that keeps the lengths and limits in its type is made: nobody has proven anything about a text. `place`: that of each part, and `own` its local. *)
let if_it_fits program ty tag ~own ~place found body =
  let one (rule : Rules.rule) rest =
    let limit = Option.get rule.holds.limit and test = Rules.asked ~own rule in
    let shown e = make string (Show e) in
    let which = Rules.range_in_words limit in
    let expected = Printf.sprintf "expected %s%s, found %s" limit.wants which (if limit.is_length then "the length " else "") in
    let it = Rules.measure program.types rule.value in
    let names = List.concat_map (fun (name, value) -> [ text (Printf.sprintf ", and %s is " name); shown value ]) rule.names in
    let why = make string (Join (text expected :: shown it :: names)) in
    make rest.ty (If (test, rest, call "Json.refuse" [ ty ] [ text (place rule.part); why; found ] rest.ty))
  in
  let body =
    match look ty with
    | Con (key, arguments) when is_ruled program.types key ->
        let parts = List.mapi (fun i (_, ty) -> local (own i) ty) (Rules.parts_of program.types key arguments tag) and why = local "why" string in
        let result = result ty Rules.broken in
        let refused = make string (Join [ text (Printf.sprintf "the rule of %s is broken: " (plain key)); why ]) in
        choose
          (call (maker_id key) arguments parts result)
          [ (case 0 [ any ty ] result, body); (case 1 [ { p = PProduct [ name "why" string ]; pty = Rules.broken } ] result, call "Json.refuse" [ ty ] [ text ""; refused; found ] body.ty) ]
          body.ty
    | _ -> body
  in
  List.fold_right one (Rules.of_type ~own program.types ty tag) body

let read_tuple ty parts =
  let count = List.length parts in
  let rec go i from found = function
    | [] ->
        let value = make ty (Product (List.mapi (fun i ty -> local (Printf.sprintf "part.%d" i) ty) parts)) in
        let here = call "Json.blank" [] [ input; from ] i64 in
        bind "here" here
          (choose
             (call "Json.byte" [] [ input; local "here" i64 ] i64)
             [
               (number (Char.code ']'), good ty value (make i64 (Arithmetic (Add, local "here" i64, int 1))) found);
               (any i64, broken ty from (Printf.sprintf "] behind %d items" count) found);
             ]
             (step ty))
    | part :: rest ->
        let own kind = Printf.sprintf "%s.%d" kind i in
        let place = Printf.sprintf "[%d]" i in
        let next = local (own "next") i64 and more = local (own "more") next_found in
        let all = if i = 0 then more else call "Json.within" [] [ found; text place; more ] more.ty in
        let all = if i = 0 then call "Json.within" [] [ found; text place; more ] more.ty else all in
        let inside =
          choose
            (read part (local (own "start") i64) deeper)
            [
              (is_good part (name (own "part") part) (own "next") (own "more"), go (i + 1) next all rest);
              (name (own "wrong") (step part), hand_on ~place part ty (local (own "wrong") (step part)) found);
            ]
            (step ty)
        in
        let start = if i = 0 then call "Json.blank" [] [ input; make i64 (Arithmetic (Add, at, int 1)) ] i64 else behind from ',' in
        bind (own "start") start
          (if i = 0 then inside else if_there (local (own "start") i64) inside (broken ty from (Printf.sprintf ", and %d items in all" count) found))
  in
  opened ty '[' (go 0 at nothing_found parts)

(* What a missing field stands for. A default is a constant, or a function if its type has parameters. *)
let fallback program own arguments field ty =
  let id = default_name own field in
  if List.mem field (defaults program.types own) then
    Some (if Hashtbl.mem program.functions id then call id arguments [] ty else make ty (Constant id))
  else match ty with Con ("Option", _) -> Some (make ty (Case (0, []))) | _ -> None

(* With more fields than this, what was read for them is handed on in groups. *)
let most_alone = 32

(* As many groups as each has fields. *)
let in_groups fields =
  let count = List.length fields in
  let each = int_of_float (ceil (sqrt (float count))) in
  let groups = (count + each - 1) / each in
  List.init groups (fun g -> List.filteri (fun i _ -> i * groups / count = g) fields)

(* A loop, a function of its own: it has one more parameter for each field, with what was read for it. Each field has a call of the loop with all of
   them, and drops all if it is wrong. So with many fields the code would grow with the square of their number: 5 s for 200. There the loop has a
   parameter for each group of fields, and each group two functions: one reads a field of it, the other takes the values out at the end. *)
let read_record program own ty type_name arguments fields =
  let loop = own ^ " fields" in
  let names = constant program (own ^ " names") (list string (List.map (fun (field, _) -> text field) fields)) in
  let slot i = Printf.sprintf "field.%d" i and value i = Printf.sprintf "value.%d" i in
  let found_so_far = local "found" found in
  let numbered = List.mapi (fun i (field, part) -> (i, field, part)) fields in
  let slots = List.map (fun (i, _, part) -> local (slot i) (step part)) numbered in
  let index = local "index" i64 in
  let go_on at ~hint found state = call loop [] ([ input; at; depth; strict; truth false; hint; found ] @ state) (step ty) in
  (* Reads the field with this index of `fields`, whose slots are `slots`. `next` gets the number of the field, the slots with the new one, and the notes. *)
  let read_field ty fields slots next =
    let arm (i, field, part) old =
      let place = place field and wrong = local "step" (step part) in
      let read_it =
        bind "step"
          (read part (local "start" i64) depth)
          (choose wrong
             [
               ( is_good part (any part) "next" "more",
                 next i (List.map (fun other -> if other == old then wrong else other) slots) (call "Json.within" [] [ found_so_far; text place; local "more" found ] found) );
               (any (step part), hand_on ~place part ty wrong found_so_far);
             ]
             (step ty))
      in
      let twice = call "Json.twice" [ ty ] [ text place; found_so_far ] (step ty) in
      (number i, choose old [ (case 0 [] (step part), read_it); (any (step part), twice) ] (step ty))
    in
    choose index (List.map2 arm fields slots @ [ (any i64, call ".stop" [ step ty ] [ text "Json.member gave a number too large" ] (step ty)) ]) (step ty)
  in
  let product ty fields = make ty (Product (List.map (fun (i, _, part) -> local (value i) part) fields)) in
  let whole = if_it_fits program ty 0 ~own:value ~place:(fun i -> place (fst (List.nth fields i))) found_so_far (good ty (product ty numbered) (local "next" i64) found_so_far) in
  (* Each of these fields from its slot, or what stands for it, then `whole`. *)
  let rec all ty whole = function
    | [] -> whole
    | (i, field, part) :: rest -> (
        let there = case 1 [ name (value i) part; any i64; any found ] (step part) in
        let slot = local (slot i) (step part) in
        match fallback program type_name arguments field part with
        | None ->
            let missing = call "Json.missing" [ ty ] [ text (place field); found_so_far ] (step ty) in
            choose slot [ (there, all ty whole rest); (any (step part), missing) ] (step ty)
        | Some other -> bind (value i) (choose slot [ (there, local (value i) part); (any (step part), other) ] part) (all ty whole rest))
  in
  let empty fields = List.map (fun (_, _, part) -> make (step part) (Case (0, []))) fields in
  (* The parameters of the loop, what they are at the start, what reads the field with this index, and what stands at the end. *)
  let state, empty, known, finished =
    if List.length fields <= most_alone then
      let next i slots found = go_on (local "next" i64) ~hint:(int (i + 1)) found slots in
      (List.map (fun (i, _, part) -> (slot i, step part)) numbered, empty numbered, read_field ty numbered slots next, all ty whole numbered)
    else
      let group g fields =
        let read = Tuple (List.map (fun (_, _, part) -> step part) fields) and values = Tuple (List.map (fun (_, _, part) -> part) fields) in
        let own = Printf.sprintf "group.%d" g in
        let apart body = choose (local own read) [ ({ p = PProduct (List.map (fun (i, _, part) -> name (slot i) (step part)) fields); pty = read }, body) ] body.ty in
        let slots = List.map (fun (i, _, part) -> local (slot i) (step part)) fields in
        let reads = Printf.sprintf "%s %d" loop g and takes = Printf.sprintf "%s %d at the end" loop g in
        let next _ slots found = good read (make read (Product slots)) (local "next" i64) found in
        define program reads (parameters @ [ ("index", i64); ("start", i64); ("found", found); (own, read) ]) (step read) (apart (read_field read fields slots next));
        define program takes [ ("next", i64); ("found", found); (own, read) ] (step values) (apart (all values (good values (product values fields) (local "next" i64) found_so_far) fields));
        (fields, own, read, values, reads, takes)
      in
      let groups = List.mapi group (in_groups numbered) in
      let handed_on = List.map (fun (_, own, read, _, _, _) -> local own read) groups in
      (* The parts of the answer, or its mistakes, which have their places and all notes already. *)
      let or_wrong inside answer good_one body =
        let wrong = local "wrong" (step inside) in
        choose answer [ (good_one, body); (name "wrong" (step inside), hand_on ~place:"" inside ty wrong nothing_found) ] (step ty)
      in
      let rec known = function
        | [] -> assert false
        | ((fields, _, read, _, reads, _), old) :: rest ->
            let answer = call reads [] [ input; at; depth; strict; index; local "start" i64; found_so_far; old ] (step read) in
            let changed = List.map (fun other -> if other == old then local "changed" read else other) handed_on in
            let hint = make i64 (Arithmetic (Add, index, int 1)) in
            let here = or_wrong read answer (is_good read (name "changed" read) "next" "more") (go_on (local "next" i64) ~hint (local "more" found) changed) in
            if rest = [] then here
            else
              let last = List.fold_left (fun _ (i, _, _) -> i) 0 fields in
              make (step ty) (If (make bool (Compare (Common.Le, index, int last)), here, known rest))
      in
      let rec finished = function
        | [] -> whole
        | ((fields, _, _, values, _, takes), group) :: rest ->
            let parts = { p = PProduct (List.map (fun (i, _, part) -> name (value i) part) fields); pty = values } in
            or_wrong values (call takes [] [ local "next" i64; found_so_far; group ] (step values)) (case 1 [ parts; any i64; any found ] (step values)) (finished rest)
      in
      let with_values = List.combine groups handed_on in
      ( List.map (fun (_, own, read, _, _, _) -> (own, read)) groups,
        List.map (fun (fields, _, read, _, _, _) -> make read (Product (empty fields))) groups,
        known with_values, finished with_values )
  in
  let state_now = List.map (fun (own, ty) -> local own ty) state in
  let skipped =
    choose
      (call "Json.skip" [] [ input; local "start" i64; depth ] (step unit))
      [
        ( is_good unit (any unit) "next" "more",
          go_on (local "next" i64) ~hint:(local "hint" i64) (call "Json.unknown" [] [ strict; local "name" string; found_so_far ] found) state_now );
        ( name "wrong" (step unit),
          call "Json.handOn" [ unit; ty ] [ call "Json.place" [] [ local "name" string ] string; local "wrong" (step unit); found_so_far ] (step ty) );
      ]
      (step ty)
  in
  let body =
    choose
      (call "Json.member" [] [ input; at; local "first" bool; names; local "hint" i64 ] member)
      [
        (case 0 [ name "index" i64; name "start" i64 ] member, known);
        (case 1 [ name "name" string; name "start" i64 ] member, skipped);
        (case 2 [ name "next" i64 ] member, finished);
        (case 3 [ name "problems" (array problem) ] member, call "Json.failed" [ ty ] [ local "problems" (array problem); found_so_far ] (step ty));
      ]
      (step ty)
  in
  define program loop (parameters @ [ ("first", bool); ("hint", i64); ("found", found) ] @ state) (step ty) body;
  let start = make i64 (Arithmetic (Add, at, int 1)) in
  opened ty '{' (call loop [] ([ input; start; deeper; strict; truth true; int 0; nothing_found ] @ empty) (step ty))

let read_cases program own ty cases =
  let all = constant program (own ^ " words") (list string (List.map (fun (word, _) -> text word) cases)) in
  let full = constant program (own ^ " full") (list bool (List.map (fun (_, parts) -> truth (parts <> [])) cases)) in
  let start = local "start" i64 in
  let arm tag (word, parts) =
    if parts = [] then (number tag, good ty (make ty (Case (tag, []))) start nothing_found)
    else
      let inner = together parts in
      let value = local "value" inner in
      let values = match parts with [ _ ] -> [ value ] | _ -> List.mapi (fun i ty -> make ty (Part (value, i))) parts in
      let next = local "next" i64 in
      let made =
        let found = call "Json.within" [] [ nothing_found; text (place word); local "more" found ] found in
        let made values = good ty (make ty (Case (tag, values))) (local "end" i64) found in
        if not (Rules.has_rule program.types ty tag) then made values
        else
          let own = Printf.sprintf "held.%d" in
          let place i = place word ^ if List.length parts = 1 then "" else Printf.sprintf "[%d]" i in
          let body = if_it_fits program ty tag ~own ~place found (made (List.mapi (fun i ty -> local (own i) ty) parts)) in
          fst (List.fold_right (fun value (body, i) -> (bind (own i) value body, i - 1)) values (body, List.length parts - 1))
      in
      let close =
        (* Behind the } nothing may be skipped: blanks there belong to whoever comes next, and do no harm. *)
        bind "end" (behind next '}')
          (if_there (local "end" i64)
             made
             (broken ty next "} behind the only case" nothing_found))
      in
      let read_it =
        choose (read inner start deeper)
          [
            (is_good inner (name "value" inner) "next" "more", close);
            (name "wrong" (step inner), hand_on ~place:(place word) inner ty (local "wrong" (step inner)) nothing_found);
          ]
          (step ty)
      in
      (number tag, read_it)
  in
  let unlikely = (any i64, call ".stop" [ step ty ] [ text "Json.case gave a number too large" ] (step ty)) in
  choose
    (call "Json.case" [] [ input; at; depth; all; full ] member)
    [
      (case 0 [ name "index" i64; name "start" i64 ] member, choose (local "index" i64) (List.mapi arm cases @ [ unlikely ]) (step ty));
      (case 3 [ name "problems" (array problem) ] member, call "Json.failed" [ ty ] [ local "problems" (array problem); nothing_found ] (step ty));
      (any member, call ".stop" [ step ty ] [ text "Json.case gave no case" ] (step ty));
    ]
    (step ty)

(* A text that the function `parse` of the type understands. *)
let read_parsed program ty own =
  let parse = (Hashtbl.find program.functions (own ^ ".parse")).id in
  let bad = match look (Hashtbl.find program.functions parse).result with Con (_, [ _; bad ]) -> bad | _ -> failwith "parse gives a Result" in
  let outcome = result ty bad in
  choose
    (call "Json.readText" [] [ input; at ] (step string))
    [
      ( is_good string (name "word" string) "next" "more",
        choose
          (call parse [] [ local "word" string ] outcome)
          [
            (case 0 [ name "value" ty ] outcome, good ty (local "value" ty) (local "next" i64) nothing_found);
            (case 1 [ name "why" bad ] outcome, call "Json.refuse" [ ty ] [ text ""; make string (Show (local "why" bad)); nothing_found ] (step ty));
          ]
          (step ty) );
      (name "wrong" (step string), hand_on ~place:"" string ty (local "wrong" (step string)) nothing_found);
    ]
    (step ty)

(* What the function fromJson below the type says to the text of this value. *)
let read_below ty (f : func) =
  let bad = match look f.result with Con (_, [ _; bad ]) -> bad | _ -> failwith "fromJson gives a Result" in
  let outcome = result ty bad and why = local "why" bad in
  let refuse =
    (* With the places that it names. *)
    if look bad = Con ("JsonError", []) then call "Json.failed" [ ty ] [ make (array problem) (Part (why, 0)); nothing_found ] (step ty)
    else call "Json.refuse" [ ty ] [ text ""; make string (Show why); nothing_found ] (step ty)
  in
  choose
    (call "Json.skip" [] [ input; at; depth ] (step unit))
    [
      ( is_good unit (any unit) "next" "more",
        choose
          (call f.id [] [ call "String.byteSlice" [] [ input; at; local "next" i64 ] string ] outcome)
          [ (case 0 [ name "value" ty ] outcome, good ty (local "value" ty) (local "next" i64) nothing_found); (case 1 [ name "why" bad ] outcome, refuse) ]
          (step ty) );
      (name "wrong" (step unit), hand_on ~place:"" unit ty (local "wrong" (step unit)) nothing_found);
    ]
    (step ty)

let read_body program own ty =
  let simple id = call id [] [ input; at ] (step ty) in
  let general id item = call id [ item ] [ input; at; depth; strict ] (step ty) in
  match ty with
  | _ when below program "fromJson" ty <> None -> read_below ty (Option.get (below program "fromJson" ty))
  | Con (("I64" | "F64" | "Bool" | "String" | "Rune" | "Unit") as basic, _) -> simple (if basic = "String" then "Json.readText" else "Json.read" ^ basic)
  | Tuple parts -> read_tuple ty parts
  | Con ("Array", [ item ]) -> general "Json.readArray" item
  | Con ("Set", [ item ]) -> general "Json.readSet" item
  | Con ("Option", [ item ]) -> general "Json.readOption" item
  | Con ("Dict", [ _; item ]) -> general "Json.readDict" item
  | Con (name, []) when is_text program.functions name -> read_parsed program ty name
  | Con (type_name, parts) -> (
      match shape program.types type_name parts with
      | Record fields -> read_record program own ty type_name parts fields
      | Cases [ (_, [ inner ]) ] ->
          choose (read inner at deeper)
            [
              ( is_good inner (name "value" inner) "next" "more",
                if_it_fits program ty 0 ~own:(fun _ -> "value") ~place:(fun _ -> "") (local "more" found)
                  (good ty (make ty (Case (0, [ local "value" inner ]))) (local "next" i64) (local "more" found)) );
              (name "wrong" (step inner), hand_on ~place:"" inner ty (local "wrong" (step inner)) nothing_found);
            ]
            (step ty)
      | Cases cases -> read_cases program own ty (words program type_name cases)
      | Basic -> failwith ("no JSON for " ^ type_name))
  | Fun _ | Var _ | Unknown _ -> failwith "no JSON for this type"

let () =
  Hashtbl.replace makers "Json.write" (fun program ty own _ ->
      define program own ~types:[ "a" ] [ ("value", ty); ("out", texts) ] texts (write_body program ty (local "value" ty) (local "out" texts)));
  Hashtbl.replace makers "Json.read" (fun program ty own _ -> define program own ~types:[ "a" ] parameters (step ty) (read_body program own ty))
