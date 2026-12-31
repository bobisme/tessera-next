(* A checked program as text, in the form of programs/compiler/task.md. src/shown.tes prints the same with the checker in Tessera.

   Only what the types say, names that nobody uses, effects, and calls that are certain to break a promise. The lengths and limits in types are not asked, since they are not built there yet. *)

open Tessera
open Types
open Syntax
module T = Typed

type node = { head : string; local : string; tail : string; children : node list }

let node ?(local = "") ?(tail = "") head children = { head; local; tail; children }
let exact ty = show ~exact:true ty
let part ty = " " ^ show_part ~exact:false ty
let placed (at : pos) = Printf.sprintf "%d:%d" at.line at.col

let rec of_pattern (p : T.pattern) =
  let head, local, parts =
    match p.p with
    | PAny -> ("any", "", [])
    | PName own -> ("name ", own, [])
    | PCase (tag, parts) -> (Printf.sprintf "case %d" tag, "", parts)
    | PProduct parts -> ("parts", "", parts)
    | PInt n -> ("int " ^ Int64.to_string n, "", [])
    | PText text -> ("text " ^ quoted text, "", [])
    | PRange (a, b) -> (Printf.sprintf "between %Ld %Ld" a b, "", [])
    | PArray (a, rest, b) -> (Printf.sprintf "items %d %b" (List.length a) (rest <> None), "", a @ Option.to_list rest @ b)
    | POr parts -> ("either", "", parts)
  in
  node head ~local ~tail:(" : " ^ exact p.pty) (List.map of_pattern parts)

let rec of_expr (e : T.expr) =
  let all head parts = (head, List.map of_expr parts) in
  let head, children =
    match e.e with
    | Int n -> all ("int " ^ Int64.to_string n) []
    | Float x -> all ("float " ^ float_text x) []
    | Text text -> all ("text " ^ quoted text) []
    | Rune r -> all ("rune " ^ quoted ~mark:'\'' (utf8 r)) []
    | Bool b -> all (Printf.sprintf "bool %b" b) []
    | Unit -> all "unit" []
    | Join parts -> all "join" parts
    | Show value -> all "show" [ value ]
    | Local _ -> all "local " []
    | Global (id, types) -> all ("global " ^ id ^ String.concat "" (List.map part types)) []
    | Constant name -> all ("constant " ^ name) []
    | Case (tag, parts) -> all (Printf.sprintf "case %d" tag) parts
    | Product parts -> all "product" parts
    | Part (value, i) -> all (Printf.sprintf "part %d" i) [ value ]
    | Array items -> ("list", List.map (function T.One value -> of_expr value | Spread value -> node "spread" [ of_expr value ]) items)
    | Index (value, i) -> all "index" [ value; i ]
    | Call (f, arguments) -> all "call" (f :: arguments)
    | Lambda (params, body) -> ("lambda", List.map (fun (p, _) -> of_pattern p) params @ [ of_expr body ])
    | Itself (_, value) -> all "itself" [ value ]
    | If (a, b, c) -> all "if" [ a; b; c ]
    | Match (value, arms) ->
        let arm (a : T.arm) = node "arm" ((of_pattern a.pattern :: List.map of_expr (Option.to_list a.guard)) @ [ of_expr a.body ]) in
        ("match", of_expr value :: List.map arm arms)
    | Is (value, wanted) -> ("is", [ of_expr value; of_pattern wanted ])
    | Let (p, value, body) -> ("let", [ of_pattern p; of_expr value; of_expr body ])
    | Arithmetic (op, a, b) -> all ("arithmetic " ^ operator op) [ a; b ]
    | Compare (op, a, b) -> all (match op with Eq -> "equal" | Ne -> "notEqual" | Lt -> "less" | Le -> "lessEqual" | Gt -> "greater" | Ge -> "greaterEqual") [ a; b ]
    | Negative value -> all "negative" [ value ]
    | ToFloat value -> all "toFloat" [ value ]
    | Try value -> all "try" [ value ]
    | Return value -> all "return" [ value ]
    | Keeps { value; _ } -> all "keeps" [ value ]
  in
  node (placed e.pos ^ " " ^ head) ~local:(match e.e with Local own -> own | _ -> "") ~tail:(" : " ^ exact e.ty) children

(* The advice of a condition stands only in the library. *)
let of_promises (f : T.func) =
  let condition head before (c : T.condition) =
    node (head ^ " " ^ quoted c.words) (before @ (of_expr c.test :: List.map (fun (name, value) -> node ("shows " ^ quoted name) [ of_expr value ]) c.shown @ List.map (fun e -> node "advice" [ of_expr e ]) (Option.to_list c.advice)))
  in
  let ensures (one : T.promise) =
    let head = match one.line with Some n -> Printf.sprintf "ensures %d" n | None -> "ensures" in
    condition head [ node "fits" (List.map of_pattern one.fits); node "unless" (List.map of_pattern one.unless) ] one.holds
  in
  List.map (condition "requires" []) f.requires @ List.map (fun (test, bad) -> node "validates" [ of_expr test; of_expr bad ]) f.validates @ List.map ensures f.ensures

let of_statement = function T.Assert (e, at) -> node (placed at ^ " assert") [ of_expr e ] | T.Bind (p, e) -> node "bind" [ of_pattern p; of_expr e ]

let lines nodes =
  let numbers = Hashtbl.create 16 in
  let rec go indent one =
    let name =
      if one.local = "" then ""
      else (
        if not (Hashtbl.mem numbers one.local) then Hashtbl.replace numbers one.local (Hashtbl.length numbers + 1);
        Printf.sprintf "%s#%d" (List.hd (String.split_on_char '.' one.local)) (Hashtbl.find numbers one.local))
    in
    (indent ^ one.head ^ name ^ one.tail) :: List.concat_map (go (indent ^ "  ")) one.children
  in
  List.concat_map (go "  ") nodes

(* ---- what a file declares ---- *)

let of_type table name =
  let d = Hashtbl.find table name in
  let held =
    match d.shape with
    | Record fields -> List.map (fun (field, ty) -> Printf.sprintf "  field %s : %s%s" field (exact ty) (if List.mem field d.defaults then " default" else "")) fields
    | Cases cases ->
        let one tag (case, parts) = "  case " ^ case ^ String.concat "" (List.map part parts) ^ match List.assoc_opt tag d.words with Some word -> " as " ^ quoted word | None -> "" in
        List.mapi one cases
    | Basic -> [ "  basic" ]
  in
  let own (sign, asked) = "  own " ^ sign ^ String.concat "" (List.map (fun (group, i) -> Printf.sprintf " %s:%d" group i) asked) in
  ((String.concat " " (("type " ^ name) :: d.params) ^ (if d.ordered then " ordered" else "") ^ if d.opaque then " opaque" else "") :: held) @ List.sort compare (List.map own d.own)

let of_signature (name, (s : Scope.signature)) =
  let where = String.concat "" (List.map (fun (group, var) -> Printf.sprintf " %s %s" group var) s.where) in
  Printf.sprintf "signature %s %s : %s%s" name s.id (exact (Fun (s.ptypes, s.result))) (if where = "" then "" else " where" ^ where)

let sorted table = List.sort compare (List.of_seq (table |> Hashtbl.to_seq))

let of_names table (names : Scope.names) =
  List.concat_map (of_type table) (List.sort compare (List.map snd (sorted names.types))) @ List.map of_signature (sorted names.functions)

(* ---- one definition after the other ---- *)

(* Of the program that is being looked at: the tests that were met, and whether there was a mistake. A name that nobody uses is none here. *)
let tests_met = ref [] and has_mistake = ref false

(* As in Check. Gives the tests, and the names that nobody uses; or the mistake. *)
let define (world : Scope.world) functions definition =
  let failed found =
    has_mistake := true;
    world.open_constants := [];
    ignore (Unused.take ());
    Error found
  in
  match Definitions.define world world.program functions ~library:false definition with
  | tests ->
      let unused = Unused.take () in
      tests_met := List.rev_append tests !tests_met;
      Ok (tests, unused)
  | exception Mistake (at, message) -> failed (at, message)
  | exception Scope.Too_many_hints at -> trying := false; undo := []; failed (at, Scope.too_many_hints)

let title = function
  | Function { name; _ } -> "function " ^ name
  | Constant { name; _ } -> "constant " ^ name
  | RecordType { name; _ } | CaseType { name; _ } | Alias { name; _ } -> "type " ^ name
  | File { file; _ } -> "names in " ^ file
  | Type_named { name; _ } -> "named " ^ name
  | Offer { name; _ } -> "offer " ^ name
  | Package { name; _ } -> "package " ^ name
  | RowTest { name; _ } -> "rows " ^ name
  | BlockTest { name; _ } -> "test " ^ quoted name
  | Property { name; _ } -> "property " ^ quoted name

let place = function
  | Function { pos; _ } | Constant { pos; _ } | RecordType { pos; _ } | CaseType { pos; _ } | Alias { pos; _ } | File { pos; _ } | Package { pos; _ } | Type_named { pos; _ } | Offer { pos; _ } | RowTest { pos; _ } | BlockTest { pos; _ } | Property { pos; _ } -> pos

(* `file`: the one that is being looked at. A constant of another file can have a mistake in that one. *)
let mistake (file : string) ((at : pos), message) = Printf.sprintf "%s%s: %s" (if at.file = file then "" else Filename.basename at.file ^ ":") (placed at) message

let of_function id (f : T.func) = ("  function " ^ id ^ " : " ^ exact f.result) :: lines (List.map (fun (p, _) -> of_pattern p) f.params @ of_promises f @ List.map of_expr (Option.to_list (T.the_body f)))

let of_defaults (world : Scope.world) (names : Scope.names) name defaults =
  List.concat_map (fun (field, _) -> ("  default " ^ field) :: lines [ of_expr (Hashtbl.find world.done_constants (default_name (Hashtbl.find names.types name) field)) ]) defaults

(* State.parse for a type whose cases have words. A function `parse` that somebody wrote below a type without words is a definition of its own. *)
let of_words (world : Scope.world) (names : Scope.names) functions name =
  let key = Hashtbl.find names.types name in
  match (words world.table key, Hashtbl.find_opt functions (key ^ ".parse")) with _ :: _, Some f -> of_function f.T.id f | _ -> []

let of_definition file (world : Scope.world) functions definition =
  let constant name = Hashtbl.find world.done_constants name in
  match define world functions definition with
  | Ok (tests, unused) -> (
      List.map (fun found -> "  " ^ mistake file found) unused @
      match (definition, tests) with
      | Function { name; _ }, _ ->
          let id = Definitions.function_id world ~library:false name in
          of_function id (Hashtbl.find functions id)
      | Constant { name; _ }, _ -> lines [ of_expr (constant (Scope.own_id world name)) ]
      | RecordType { name; defaults; _ }, _ ->
          of_defaults world world.program name defaults
      | CaseType { name; _ }, _ -> of_words world world.program functions name
      | _, tests ->
          let one = function
            | T.Row { actual; expected; _ } -> lines [ of_expr actual; of_expr expected ]
            | T.Block { body; _ } -> lines (List.map of_statement body)
            | T.Property { draws; body; _ } -> lines (List.map (fun (_, own, ty) -> node "draw " ~local:own ~tail:(" : " ^ exact ty) []) draws @ List.map of_statement body)
          in
          List.concat_map one tests)
  | Error found -> [ "  " ^ mistake file found ]

(* What only all files together show, as in Check; None if there is a mistake already. The functions of the library are known to be right. *)
let together (library : (string, T.func) Hashtbl.t) functions (worlds : (Scope.world * definition list) list) =
  if !has_mistake then None
  else
    let own = Hashtbl.create 64 in
    Hashtbl.iter (fun id f -> if not (Hashtbl.mem library id) then Hashtbl.replace own id f) functions;
    let of_library = (fst (Lazy.force Check.library)).done_constants in
    let is_own name = not (Hashtbl.mem of_library name || is_kinds name) in
    let constants = match worlds with [] -> [] | (world, _) :: _ -> List.filter (fun (name, _) -> is_own name) (List.of_seq (Hashtbl.to_seq world.done_constants)) in
    let uses = List.concat_map (fun (world, definitions) -> Definitions.uses_of world ~library:false definitions) worlds in
    let table = match worlds with (world, _) :: _ -> world.table | [] -> Hashtbl.create 1 in
    let effects, _ = Effects.check_effects library [ Effects.summary ~library ~table ~has_rules:(Rules.any_rules table) own uses constants !tests_met ] in
    let all_constants = match worlds with [] -> Hashtbl.create 1 | (world, _) :: _ -> world.done_constants in
    let written = List.filter_map (fun (id, _) -> if Hashtbl.mem own id then Some id else None) uses in
    let broken = Promises.check ~find:(Hashtbl.find functions) ~looked:ignore all_constants written (List.map snd constants) !tests_met in
    Some (List.sort compare (effects @ broken))

(* Calls inside of the library that are certain to break a promise. There must be none, see the suite. *)
let broken_in_library () =
  let world, functions = Lazy.force Check.library in
  Promises.check ~find:(Hashtbl.find functions) ~looked:ignore world.done_constants (List.of_seq (Hashtbl.to_seq_keys functions)) [] []

(* The library as a file. It has no tests and no constants, and no mistakes of one definition alone: else there is no compiler. *)
let library_text () =
  let world, functions = Lazy.force Check.library in
  let one definition =
    let body =
      match definition with
      | Function { name; _ } -> let id = Definitions.function_id world ~library:true name in of_function id (Hashtbl.find functions id)
      | RecordType { name; defaults; _ } -> of_defaults world world.library name defaults
      | CaseType { name; _ } -> of_words world world.library functions name
      | _ -> []
    in
    Printf.sprintf "== %s %s" (placed (place definition)) (title definition) :: body
  in
  String.concat "\n" (of_names world.table world.library @ List.concat_map one (Parser.program ~library:true "library" Prelude_text.text) @ [ "== together" ] @ List.map (fun found -> "  " ^ mistake "library" found) (List.sort compare (broken_in_library ()))) ^ "\n"

(* One file of a program, as a program that ended: what it printed. A mistake in the names of the file, or in its form, is all that is said. *)
type said = { file : string; text : string; whole : string option; each : string option list (* for each definition: a new form in it *) }

(* Of a program that is only in memory. *)
let no_such_file path = path ^ ": No such file or directory"

(* All files of a program, each behind those that it uses: first the names of all of them, then each definition with what `one` makes of it and the new form that was met
   there. Error: the mistakes that end it before that. *)
let each_of ?package ~read path text ~names one =
  Not_in_tessera.seen := None;
  tests_met := [];
  has_mistake := false;
  let whole = ref None in
  (* What all that comes behind it can depend on. *)
  let all_of_it () = if !whole = None then whole := !Not_in_tessera.seen in
  (* By place, so one of another program could be meant. *)
  Hashtbl.reset Parser.ok_ifs;
  let { Files.sources; mistakes; _ } = Files.load ?package ~read path text in
  all_of_it ();
  if mistakes <> [] then (!whole, Error mistakes)
  else
    let checked, functions = Lazy.force Check.library in
    let table () = Hashtbl.create 8 in
    let shared =
      {
        checked with
        table = Hashtbl.copy checked.table; sources = Hashtbl.copy checked.sources; done_constants = Hashtbl.copy checked.done_constants; open_constants = ref []; others = table (); closed = table ();
        below = table (); below_names = table (); owners = table (); own_below = table (); has_owners = table (); has_firsts = table ();
      }
    in
    let numbers = table () and reaches = table () in
    let declared (source : Check.source) =
      let world = { shared with file = source.name; program = Declarations.new_names (); files = table (); own_below = table (); has_owners = table (); has_firsts = table (); reaches = Below.start numbers source.name } in
      List.iter (fun other -> Option.iter (Below.use world.reaches) (Hashtbl.find_opt reaches other)) source.uses;
      Hashtbl.replace reaches source.name world.reaches;
      let alone (name, file) = (name, file, Hashtbl.find_opt (Lazy.force (Hashtbl.find world.others file)).program.types name) in
      let found =
        if List.exists (fun other -> not (Hashtbl.mem world.others other)) source.uses then Error None
        else
          match Declarations.declare ~alone:(List.map alone source.alone) world world.program ~library:false (Lazy.force source.definitions) with
          | () -> Hashtbl.replace world.others source.name (Lazy.from_val world); Ok world
          | exception Mistake (at, message) -> has_mistake := true; Error (Some (at, message))
      in
      all_of_it ();
      (source, found)
    in
    let own = Hashtbl.copy functions in
    let checked (world : Scope.world) (source : Check.source) definition =
      Not_in_tessera.seen := None;
      let constants = Hashtbl.length world.done_constants in
      Scope.hints := 0;
      let found = one source.path world own definition in
      let form = !Not_in_tessera.seen in
      (* Others use a constant, and do not check it again. *)
      (match definition with Constant _ | RecordType _ -> all_of_it () | _ -> if Hashtbl.length world.done_constants > constants then all_of_it ());
      Not_in_tessera.seen := None;
      (found, form)
    in
    let file ((source : Check.source), found) =
      (* As in Check: a constant is worked out for the first definition that uses it, and its names count where it stands. *)
      Hashtbl.reset Unused.notes;
      (source, match found with Error why -> Error why | Ok world -> let names = names world in Ok (names, List.map (checked world source) (Lazy.force source.definitions)))
    in
    let declared = List.map declared sources in
    let found = List.map file declared in
    let worlds = List.filter_map (fun ((source : Check.source), world) -> match world with Ok world -> Some (world, Lazy.force source.definitions) | Error _ -> None) declared in
    (!whole, Ok (found, together functions own worlds))

(* All files of a program, the one that was given as the last one. *)
let of_program ?package ~read path text =
  let one file world own definition = Printf.sprintf "== %s %s" (placed (place definition)) (title definition) :: of_definition file world own definition in
  let said whole file lines each = { file = Filename.basename file; text = String.concat "\n" lines ^ "\n"; whole; each } in
  match each_of ?package ~read path text ~names:(fun world -> of_names world.table world.program) one with
  | whole, Error mistakes -> [ said whole path (List.map (mistake path) mistakes) [] ]
  | whole, Ok (files, together) ->
      let of_together path =
        "== together" :: (match together with None -> [ "  not asked, since there is a mistake" ] | Some all -> List.filter_map (fun ((at : pos), found) -> if at.file = path then Some ("  " ^ mistake path (at, found)) else None) all)
      in
      (* All definitions count for it, so a new form in any of them does. *)
      let form = List.find_map (function _, Ok (_, bodies) -> List.find_map snd bodies | _ -> None) files in
      let file ((source : Check.source), found) =
        match found with
        | Ok (names, bodies) -> said whole source.path (names @ List.concat_map fst bodies @ of_together source.path) (List.map snd bodies @ [ form ])
        | Error None -> said whole source.path [ "nothing is said about it, since a file that it uses has a mistake in its names" ] []
        | Error (Some found) -> said whole source.path [ mistake source.path found ] []
      in
      List.map file files

(* A new form in the library. The library that Check has was checked when somebody asked for it first, or when the compiler was built. *)
let library_form () =
  Not_in_tessera.seen := None;
  let counts = (!Types.count, !Scope.local_count) in
  ignore (Check.check_library Prelude_text.text);
  Types.count := fst counts;
  Scope.local_count := snd counts;
  !Not_in_tessera.seen

(* The same work without the text, to count instructions. *)
let work path text =
  let one _ world own definition = ignore (define world own definition) in
  ignore (each_of ~read:Build.try_read path text ~names:ignore one)
