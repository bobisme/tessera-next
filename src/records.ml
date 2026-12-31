(* Records: a new one, with or without defaults, a copy with other fields, reading a field. Their definitions stand in declarations.ml, their patterns in
   patterns.ml. *)

open Types
open Syntax
open Scope
open Fit
module T = Typed

(* The other fields, for the message that a default cannot use them. Made once for all defaults of a type: with 400 of them that was most of the work. *)
let as_names =
  let last = ref ([], Names.empty) in
  fun fields ->
    if fst !last != fields then last := (fields, List.fold_right (fun (name, ty) all -> Names.add name ("", ty) all) fields Names.empty);
    snd !last

(* The default of a field, checked in the file of the type. It sees the names of the other fields, but may not use them: with a
   constant of the same name, nobody would know which one is meant. *)
let default_value env type_name field =
  let fields = match (Hashtbl.find env.world.table type_name).shape with Types.Record fields -> fields | _ -> [] in
  Calls.constant_value ~locals:(fun () -> as_names fields) env (default_name type_name field)

(* It is worked out once, like a constant. If its type has parameters, it is a function of them without arguments. *)
let default env pos type_name parts field ty =
  let value = default_value env type_name field in
  let name = default_name type_name field in
  if Type_names.variables value.T.ty = [] then { T.e = T.Constant name; ty; pos }
  else { T.e = T.Call ({ T.e = T.Global (name, parts); ty = Fun ([], ty); pos }, []); ty; pos }

(* For the definition of a type: all its defaults, also those that nobody uses. *)
let define_defaults env functions type_name =
  let d = Hashtbl.find env.world.table type_name in
  List.iter
    (fun field ->
      let value : T.expr = default_value env type_name field in
      let id = default_name type_name field in
      Unused.check [] [ value ];
      if Type_names.variables value.ty <> [] then
        Hashtbl.replace functions id { T.id; types = d.params; params = []; result = value.ty; uses = []; requires = []; validates = []; ensures = []; body = Some (Here value); at = value.pos })
    d.defaults

(* Most likely the type stands in another file, and only its name is missing here. *)
let elsewhere env mine =
  match unseen_types env mine with
  | [] -> ""
  | all -> "; write " ^ String.concat " or " (List.map (type_word env.world) all) ^ " in front of it"

(* Most likely the same word: one letter more, less or another, or two that have changed places. This is asked very often, so it makes nothing. *)
let is_close a b =
  let la = String.length a and lb = String.length b in
  let starts text i = i >= String.length text || Char.code text.[i] land 0xC0 <> 0x80 in
  let letters text from until = let n = ref 0 in for i = from to until - 1 do if starts text i then incr n done; !n in
  let least = min la lb in
  let rec same i = if i < least && a.[i] = b.[i] then same (i + 1) else i in
  let rec whole i = if starts a i && starts b i then i else whole (i - 1) in
  let front = whole (same 0) in
  let rec behind n = if n < least - front && a.[la - 1 - n] = b.[lb - 1 - n] then behind (n + 1) else n in
  let rec whole n = if starts a (la - n) && starts b (lb - n) then n else whole (n - 1) in
  let back = whole (behind 0) in
  let ma = la - back - front and mb = lb - back - front in
  (* A letter has at most four bytes. *)
  ma <= 8 && mb <= 8
  && (match (letters a front (la - back), letters b front (lb - back)) with
     | n, m when n <= 1 && m <= 1 -> true
     | 2, 2 ->
         let second text = let rec go i = if starts text i then i else go (i + 1) in go (front + 1) in
         let i = second a and j = second b in
         String.sub a front (i - front) = String.sub b j (lb - back - j) && String.sub b front (j - front) = String.sub a i (la - back - i)
     | _ -> false)
  && letters a 0 la >= 3 && letters b 0 lb >= 3

(* How far a record with the fields `mine` is from one with `theirs`: the misspelled fields, those that it lacks and those that are too many.
   None if they have too little in common, or if it is further away than `most`. *)
let differs ~most mine theirs =
  let without others = List.filter (fun field -> not (List.exists (String.equal field) others)) in
  let lacking = without mine theirs and extra = without theirs mine in
  let l = List.length lacking and e = List.length extra in
  let common = List.length theirs - l in
  if abs (l - e) > common || min l e > common + 3 || min l e + (2 * abs (l - e)) > most || (l <> e && max l e > common) then None
  else
    (* With so little in common each of them has to be misspelled. *)
    let all = max l e > common in
    let rec pair pairs lacking others = function
      | [] -> Some (List.rev pairs, lacking, List.rev others)
      | field :: extra -> (
          match List.find_opt (is_close field) lacking with
          | Some other -> pair ((field, other) :: pairs) (List.filter (( <> ) other) lacking) others extra
          | None -> if all then None else pair pairs lacking (field :: others) extra)
    in
    match pair [] lacking [] extra with
    | None -> None
    | Some (pairs, lacking, extra) ->
        let rest = List.length lacking + List.length extra in
        if rest > 0 && List.length pairs + rest > common then None else Some ((List.length pairs + (2 * rest), -common), (pairs, lacking, extra))

(* The type that comes closest, or the two or three: what to say about it, and its name if only words are misspelled. A type that has none of the n fields of the
   record that the fewest types have is at least n away, so few types are looked at. *)
let closest env mine =
  let table = seen_fields env in
  let looked = Hashtbl.create 64 and least = ref (max_int, 0) and found = ref [] in
  let look_at key =
    if not (Hashtbl.mem looked key) then (
      Hashtbl.replace looked key ();
      let declared : declared = Hashtbl.find env.world.table key in
      match declared.shape with
      | Record theirs -> (
          match differs ~most:(fst !least) mine (List.map fst theirs) with
          | Some (far, what) when far <= !least && seen_shape env key (List.map (fun _ -> fresh ()) declared.params) <> Basic ->
              if far < !least then found := [];
              least := far;
              found := (key, what) :: !found
          | _ -> ())
      | _ -> ())
  in
  let count = List.length mine in
  (* At least (count - 3) / 2 fields are the same, see `differs`. *)
  let rec go n = function
    | types :: rest when n <= count - max 0 ((count - 2) / 2) + 1 ->
        List.iter look_at types;
        if fst !least >= n then go (n + 1) rest
    | _ -> ()
  in
  go 1 (rarest_first table mine);
  (* Each of its fields is misspelled. *)
  (match mine with
  | field :: _ when count <= 3 && fst !least > count ->
      let alike = List.sort_uniq compare (List.concat_map (fun part -> Option.value ~default:[] (Hashtbl.find_opt (Lazy.force table.alike) part)) (shorter field)) in
      List.iter (fun other -> if is_close field other then List.iter look_at (Hashtbl.find table.having other)) alike
  | _ -> ());
  if List.length !found > 3 then []
  else
    let words (pairs, lacking, extra) =
      List.map (fun (field, other) -> Printf.sprintf "write %s in place of %s" (field_text other) (field_text field)) pairs
      @ List.map (fun field -> Printf.sprintf "%s is missing" (field_text field)) lacking
      @ List.map (fun field -> Printf.sprintf "it has no %s" (field_text field)) extra
    in
    let one (key, ((_, lacking, extra) as what)) =
      let name = type_name env key in
      (name ^ " comes closest: " ^ String.concat ", " (words what), if lacking = [] && extra = [] then Some name else None)
    in
    List.sort compare (List.map one !found)

let and_last = function [] -> "" | [ one ] -> one | all -> let last = List.nth all (List.length all - 1) in String.concat ", " (List.filteri (fun i _ -> i < List.length all - 1) all) ^ " and " ^ last

(* The records in these expressions that have no type either: the fields of each once, and what else to write for some of them. *)
let missing env mine values =
  let known = ref [ List.sort compare mine ] and types = ref [] and others = ref [] in
  let rec go (e : Syntax.expr) =
    match e.e with
    | Record (New, fields) -> (
        let own = List.map fst fields in
        let sorted = List.sort compare own in
        let also words = let text = Printf.sprintf ". For %s in it%s" (blank own) words in if not (List.mem text !others) then others := !others @ [ text ] in
        if List.mem sorted !known then List.iter go (List.map snd fields)
        else if just_these env (seen_fields env) sorted = [] then
          match (elsewhere env sorted, closest env own) with
          | "", near when List.exists (fun (_, slip) -> slip <> None) near -> also (", " ^ String.concat "; " (List.map fst near))
          | "", _ ->
              known := sorted :: !known;
              types := !types @ [ own ];
              List.iter go (List.map snd fields)
          | words, _ -> also (String.sub words 1 (String.length words - 1)))
    (* Its type says what the records in it are. *)
    | Let ({ annotation = Some _; _ }, body) -> go body
    | _ -> List.iter go (inner e)
  in
  List.iter go values;
  (!types, String.concat "" !others)

(* For a record of no known type: the type that comes closest, and how to write a new one, also for the records in it. A slip of the pen needs no new type. *)
let near env mine values =
  let near = closest env mine in
  let words = if near = [] then "" else " " ^ String.concat "; " (List.map fst near) in
  let slips = List.filter_map snd near in
  if slips <> [] then Printf.sprintf "%s. Write %s in front of the record, too" words (String.concat " or " slips)
  else
    let more, others = missing env mine values in
    let one i fields = Printf.sprintf "type Name%s ← %s" (if i = 0 then "" else string_of_int (i + 1)) (blank fields) in
    let types = and_last (List.mapi one (mine :: more)) in
    words ^ (if near = [] then "" else ".")
    ^ (if more = [] then Printf.sprintf " For a new one write %s above, and Name in front of the record here" types
       else Printf.sprintf " For new ones write %s above, and Name in front of the record here" types)
    ^ others

(* The types that a record with these fields can have: only for a message, since a type that has nothing to do with this record must not change what it means. *)
let candidates env start mine =
  let keys = just_these env (seen_fields env) mine in
  let with_defaults () =
    let fits key =
      let d : declared = Hashtbl.find env.world.table key in
      match d.shape with
      | Record theirs -> List.for_all (fun (field, _) -> List.mem field mine || List.mem field d.defaults) theirs && List.for_all (fun field -> List.mem_assoc field theirs) mine
      | _ -> false
    in
    match rarest_first (seen_fields env) mine with types :: _ -> List.filter fits types | [] -> []
  in
  let seen key = seen_shape env key (List.map (fun _ -> fresh ()) (Hashtbl.find env.world.table key).params) <> Basic in
  List.sort_uniq compare (List.map (type_name env) (List.filter seen (if start = Defaults then with_defaults () else keys)))

(* ⟨x: …, y⟩ for ⟨x: 1, y⟩ *)
let outline start fields =
  let one (field, (value : Syntax.expr)) = if value.e = Name field then field_text field else field_text field ^ ": …" in
  let all = List.map one fields in
  let all = if List.length all > 6 then List.filteri (fun i _ -> i < 6) all @ [ "…" ] else all in
  "⟨" ^ String.concat ", " (all @ if start = Defaults then [ ".." ] else []) ^ "⟩"

(* Nothing here says the type of this record. *)
let nameless env pos start fields =
  let names = List.map fst fields and unknown = "nothing here says the type of this record" in
  match candidates env start (List.sort compare names) with
  | [] when start = Defaults -> error pos "%s; write its name in front, as in Settings⟨..⟩" unknown
  | [] -> (
      match unseen_types env (List.sort compare names) with
      | [] -> error pos "no record type has just these fields.%s" (near env names (List.map snd fields))
      | all -> error pos "no record type of this file has just these fields; write %s" (String.concat " or " (List.map (fun key -> type_word env.world key ^ outline start fields) all)))
  | all -> error pos "%s; write %s" unknown (String.concat " or " (List.map (fun name -> name ^ outline start fields) all))

let path_text path = String.concat "." (List.map field_text path)

(* now.state.n behind ..run: the type of what stands there. `old`: the words for the record around the first field, `before`: the fields on the way here. *)
let rec type_at env pos old before ty path =
  match (path, look ty) with
  | [], _ -> ty
  | "program" :: _, Con (name, _) when name = command && not env.in_library -> error pos "no command can get another program; make a new one with std.process.command(program, args)"
  | field :: rest, Con (name, parts) when (match changed_shape env name parts with Types.Record _ -> true | _ -> false) -> (
      let wanted = match changed_shape env name parts with Types.Record wanted -> wanted | _ -> [] in
      match List.assoc_opt field wanted with
      | Some ty -> type_at env pos old (before @ [ field ]) ty rest
      | None -> error pos "%s has no field %s" (type_word env.world name) field)
  | field :: _, found ->
      let here = path_text before in
      let has_it ty = match look ty with Con (name, parts) -> (match seen_shape env name parts with Types.Record all -> List.mem_assoc field all | _ -> false) | _ -> false in
      (* If the old record is x itself, the item needs another name. *)
      let item = if List.hd (String.split_on_char '.' old) = "x" then "y" else "x" in
      let change f = Printf.sprintf "%s: %s(%s.%s, %s ↦ ⟨..%s, %s: …⟩)" here f old here item item (path_text path) in
      let hidden ty = match look ty with Con (key, _) when is_foreign env.world key -> Some key | _ -> None in
      let through words = error pos "%s is of the type %s, and a path goes only through records; %s" here (show ty) words in
      (match found with
      | Con (("Option" | "Result"), first :: _) when has_it first -> through ("write " ^ change "map")
      | Con ("Array", [ one ]) when has_it one -> through (Printf.sprintf "for each item write %s, and for one item update(%s.%s, i, %s ↦ …)" (change "map") old here item)
      | Con ("Dict", [ _; value ]) when has_it value -> through ("for each value write " ^ change "mapValues")
      | Con (key, _) when is_foreign env.world key -> error pos "%s" (opaque_words env.world key)
      | Con (("Option" | "Result" | "Array"), item :: _) | Con ("Dict", [ _; item ]) when hidden item <> None ->
          error pos "%s is of the type %s, and %s" here (show ty) (opaque_words env.world (Option.get (hidden item)))
      | Con (key, parts) when key <> "Option" && key <> "Result" && (match seen_shape env key parts with Types.Cases _ -> true | _ -> false) -> through (Printf.sprintf "take %s.%s apart with match, and write the new one behind %s:" old here here)
      | _ -> error pos "%s is of the type %s, which is no record" here (show ty))

let record env want e start fields =
  let paths = List.map (fun (name, (value : Syntax.expr)) -> match value.e with Inside (within, value) -> (name :: within, value.pos, value) | _ -> ([ name ], value.pos, value)) fields in
  let rec twice = function
    | (path, _, _) :: rest ->
        let rec starts part whole = match (part, whole) with [], _ -> true | a :: part, b :: whole -> a = b && starts part whole | _ -> false in
        List.iter
          (fun (other, _, _) ->
            if other = path then error e.pos "the field %s stands twice" (match path with [ name ] -> name | _ -> path_text path);
            let whole, part = if List.compare_lengths path other < 0 then (path, other) else (other, path) in
            if starts whole part then error e.pos "%s gets a new value here, and %s is a part of it; write only one of them" (path_text whole) (path_text part))
          rest;
        twice rest
    | [] -> ()
  in
  twice paths;
  let base = match start with Old base -> Some (base.pos, expr env want base) | New | Defaults -> None in
  let ty =
    match (base, look want) with
    | Some (_, base), _ -> base.ty
    | None, Con _ -> want
    | None, _ -> nameless env e.pos start fields
  in
  expect e.pos want ty;
  (match base with Some (_, base) -> need_inside base | None -> ());
  match look ty with
  | Con (name, parts) -> (
      if name = command && base = None && not env.in_library then error e.pos "make a command with std.process.command(program, args), and change it with ⟨..command, input: text⟩";
      match changed_shape env name parts with
      | Types.Record wanted ->
          let old = match start with Old base -> ( match Operators.in_words base with "…" -> "old" | words -> words) | New | Defaults -> "" in
          let types = List.map (fun (path, pos, _) -> type_at env pos old [] ty path) paths in
          (* Worked out in the order in which they are written, then put into the order of the type. *)
          let values = List.map2 (fun ty (path, _, value) -> (path, made (List.hd path), expr env ty value)) types paths in
          let copied = made "old" in
          let defaults = defaults env.world.table name in
          (* The record of this type with what `changes` has for it; `was`: the one that is copied. *)
          let rec product name parts ty wanted was changes =
            let part i (field, ty) =
              match List.filter (fun (path, _, _) -> List.hd path = field) changes with
              | ([ _ ], own, (value : T.expr)) :: _ -> { value with T.e = T.Local own }
              | [] -> (
                  match was with
                  | Some was -> { was with T.e = T.Part (was, i); ty }
                  | None when start = Defaults && List.mem field defaults -> default env e.pos name parts field ty
                  | None ->
                      let hint = if start = Defaults then "; it has no default" else if List.mem field defaults then "; to take its default, write .. at the end" else "" in
                      error e.pos "the field %s of %s is missing%s" field (type_word env.world name) hint)
              | below -> (
                  match look ty with
                  | Con (inner, parts) ->
                      let was = { (Option.get was) with T.e = T.Part (Option.get was, i); ty } and own = made field in
                      let wanted = match changed_shape env inner parts with Types.Record wanted -> wanted | _ -> assert false in
                      bind own was (product inner parts ty wanted (Some { was with T.e = T.Local own }) (List.map (fun (path, own, value) -> (List.tl path, own, value)) below))
                  | _ -> assert false)
            in
            let all = List.mapi part wanted in
            (* Below its own type the rule is checked where a value is made. Everywhere else it has to be proven: Proven.made_here. *)
            if env.owner = name && is_ruled env.world.table name then
              let types = List.map (fun (value : T.expr) -> value.ty) all in
              { T.e = T.Call ({ T.e = T.Global (rule_id name, parts); ty = Fun (types, ty); pos = e.pos }, all); ty; pos = e.pos }
            else { T.e = T.Product all; ty; pos = e.pos }
          and bind own (value : T.expr) body = { body with T.e = T.Let ({ T.p = T.PName own; pty = value.ty }, value, body) } in
          let was = Option.map (fun (pos, (base : T.expr)) -> { base with T.e = T.Local copied; pos }) base in
          let product = product name parts ty wanted was values in
          if start = Defaults && defaults = [] then error e.pos "no field of %s has a default; leave out the two dots at the end" (type_word env.world name);
          let inner = List.fold_right (fun (_, own, value) body -> bind own value body) values product in
          (match base with Some (_, base) -> bind copied base inner | None -> inner)
      | _ -> error e.pos "%s" (no_record env ty))
  | _ -> error e.pos "expected %s, got a record" (show ty)

(* Point⟨x: 1, y: 2⟩ *)
let named env want (e : Syntax.expr) name start fields =
  let is_case = split_case name <> None || (type_key env e.pos name = None && short_case env e.pos name <> None) in
  if is_case then error e.pos "%s is a case and no record type; write %s(%s)" name name (outline start fields);
  let ty = Type_names.in_front env.world ~library:env.in_library e.pos name in
  (match look ty with Con (key, _) -> need_seen ~by:name env e.pos key | _ -> ());
  expect e.pos want ty;
  record env ty e start fields

(* Of an array of arrays the items of the innermost one, and how deep they are. *)
let rec innermost ?(depth = 0) ty = match look ty with Con ("Array", [ item ]) -> innermost ~depth:(depth + 1) item | ty -> (ty, depth)

(* There is no field `name` here. Perhaps that of each item is meant, or a function. *)
let no_field env (e : expr) (value : expr) ty name =
  let item, depth = innermost ty in
  let fields = match item with Con (key, parts) -> (match seen_shape env key parts with Types.Record fields -> List.map fst fields | _ -> []) | _ -> [] in
  if depth > 0 && List.mem name fields then (
    let words = match Operators.in_words value with "" -> "…" | words -> words in
    (* In orders[].items one [] stands there already, and what follows goes on behind it. *)
    let rec there (e : expr) = match e.e with Each (_, read) -> 1 + there read | Field (e, _) | Part (e, _) | Index (e, _) -> there e | _ -> 0 in
    error e.pos "%s is an array; for the %s of each item write %s%s.%s" words name words (String.concat "" (List.init (max 0 (depth - there value)) (fun _ -> "[]"))) name);
  (* For any other value the usual message names the call. *)
  let rec of_item (e : expr) = match e.e with It -> true | Field (e, _) | Part (e, _) | Index (e, _) -> of_item e | _ -> false in
  if of_item value && (of_library env name ty <> None || own_function env name <> None) then
    let call = if value.e = It then name else Printf.sprintf "x ↦ %s(x%s)" name (Operators.in_words value) in
    error e.pos "%s is a function and no field; for each item write map(…, %s)" name call

(* value.name, where `value` is no module. *)
let field env want (e : expr) value name =
  let source = value in
  let value = expr env (fresh ()) value in
  match look value.ty with
  | Con (type_name, parts) -> (
      match if is_readable type_name then shape env.world.table type_name parts else seen_shape env type_name parts with
      | Record fields -> (
          match List.find_index (fun (field, _) -> field = name) fields with
          | Some i -> is e want (snd (List.nth fields i)) (T.Part (value, i))
          | None ->
              no_field env e source value.ty name;
              error e.pos "%s has no field %s, only %s" (type_word env.world type_name) name (String.concat ", " (List.map fst fields)))
      | _ ->
          (match Option.map look (inside value.ty) with
          | Some (Con (record, parts) as good) when (match seen_shape env record parts with Record _ -> true | _ -> false) -> mismatch value.pos good value.ty
          | _ -> ());
          no_field env e source value.ty name;
          if is_foreign env.world type_name then error e.pos "%s, so .%s is not known here; a function is called as %s(value)" (opaque_words env.world type_name) name name;
          let message = Printf.sprintf "%s has no fields; a function is called as %s(value)" (show value.ty) name in
          if of_library env name value.ty <> None || own_function env name <> None then error e.pos "%s" message;
          ask_words e.pos ~first:(first_word value.ty) name message ~instead:(Printf.sprintf "%s has no fields, and there is no function %s for it" (show value.ty) name))
  | Unknown _ -> error e.pos "the type of the value in front of .%s is not known here; give it one" name
  | _ -> error e.pos "%s has no field %s" (show value.ty) name
