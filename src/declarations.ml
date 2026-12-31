(* The names of a file, before any body is checked: `use`, types with their fields and cases, signatures, constants. What is behind
   the ← of a function or a constant is not looked at here. *)

open Types
open Syntax
open Scope
open Type_names
open Definitions

let new_names () =
  {
    functions = Hashtbl.create 64;
    constants = Hashtbl.create 16;
    types = Hashtbl.create 16;
    aliases = Hashtbl.create 8;
    hidden = Hashtbl.create 64;
  }

(* `others`: the files that this one can use, checked before it. Types first, then signatures, then bodies, so that the order of definitions does not matter. *)
let declare ?(others = Hashtbl.create 1) ?(alone = []) world names ~library definitions =
  let hide what pub name = if not pub then Hashtbl.replace names.hidden (what ^ " " ^ name) () in
  let seen = Hashtbl.create 16 in
  let once what name pos =
    if Hashtbl.mem seen (what, name) then error pos "%s is defined twice" name;
    Hashtbl.add seen (what, name) ()
  in
  let new_type name pos =
    once "type" name pos;
    let is_built_in = List.mem_assoc name basic || (not library) && Hashtbl.mem world.library.types name && not (is_hidden world ~library "type" name) in
    if is_built_in then error pos "%s is a built-in type, and its name means the same in every file; take another name, such as Own%s" name name
  in
  (* Among the functions of the library are Json.read and others, though it has no such type. *)
  let taken name = Hashtbl.mem world.library.types name || Hashtbl.fold (fun id _ found -> found || fst (split_name id) = name) world.library.functions false in
  let add_type name params length pub pos =
    new_type name pos;
    hide "type" pub name;
    let key = if world.file = "" && (not library) && taken name then name ^ "'" else own_id world name in
    if not (library || pub) then Hashtbl.replace world.closed key ();
    Hashtbl.replace names.types name key;
    Hashtbl.replace world.table key { (declared params Basic) with length = Option.map (fun (n, _) -> (n, -1)) length }
  in
  let key name = Hashtbl.find names.types name in
  (* A name that comes with `use` is a name of this program too, so nothing else can be called the same. *)
  let use m wanted pos =
    let import what kind name full pos =
      once kind name pos;
      Hashtbl.replace world.imports (what ^ " " ^ name) full
    in
    let one (name, pos) =
      let full = m ^ "." ^ name in
      let what = if is_upper_name name then "type" else "function" in
      let there = if is_upper_name name then Hashtbl.mem world.library.types full else Hashtbl.mem world.library.functions full in
      let typ = Hashtbl.fold (fun typ key found -> if case_in world.table key name <> None then Some typ else found) world.library.types None in
      if (not there) && typ <> None then error pos "%s is a case; write %s.%s, which needs no use" name (Option.get typ) name;
      if (not there) || is_hidden world ~library what full then error pos "there is no %s, or it is not built yet" full;
      import what (if is_upper_name name then "type" else "value") name full pos
    in
    match wanted with
    | Some all -> List.iter one all
    | None ->
        once "value" m pos;
        Hashtbl.replace world.used m ()
  in
  (* The same for a file of one's own. With pub, this file offers the name too. *)
  let use_file m wanted pub pos =
    let other = match Hashtbl.find_opt others m with Some other -> other | None -> error pos "there is no file %s.tes" m in
    let copy table own name = Option.iter (Hashtbl.replace own name) (Hashtbl.find_opt table name) in
    let import what name pos =
      once what name pos;
      hide what pub name
    in
    let one (name, pos) =
      if is_upper_name name then (
        let with_it typ key found = if case_in world.table key name <> None then (typ, key) :: found else found in
        (match if has other.program "type" name then [] else List.sort compare (Hashtbl.fold with_it other.program.types []) with
        | [] -> ()
        | (typ, key) :: _ ->
            if is_foreign world key then error pos "%s" (opaque_words key);
            need_pub other pos "type" typ;
            error pos "%s is a case: write 'use self.%s (%s)' and then %s.%s" name m typ typ name);
        need_pub other pos "type" name;
        import "type" name pos;
        copy other.program.aliases names.aliases name;
        copy other.program.types names.types name)
      else (
        need_pub other pos "value" name;
        import "value" name pos;
        copy other.program.functions names.functions name;
        copy other.program.constants names.constants name)
    in
    match wanted with
    | Some all -> List.iter one all
    | None ->
        once "value" m pos;
        Hashtbl.replace world.files m other
  in
  let use_file m wanted pub pos =
    use_file m wanted pub pos;
    (* Whatever is imported: its types can come along in a result, without a name here. *)
    Below.use world.reaches (Hashtbl.find others m).reaches
  in
  let is_offered wanted = function
    | Function { name; pub; _ } | Constant { name; pub; _ } | RecordType { name; pub; _ } | CaseType { name; pub; _ } | Alias { name; pub; _ } -> pub && name = wanted
    | Use { names = Some all; pub; _ } -> pub && List.mem_assoc wanted all
    | _ -> false
  in
  let stands_alone (name, file) =
    let other = Hashtbl.find others file in
    Hashtbl.replace world.alone name ();
    hide "type" false name;
    Option.iter (Hashtbl.replace names.aliases name) (Hashtbl.find_opt other.program.aliases name);
    Option.iter (Hashtbl.replace names.types name) (Hashtbl.find_opt other.program.types name);
    Below.use world.reaches other.reaches
  in
  List.iter stands_alone alone;
  List.iter
    (function
      | RecordType { name; params; length; pub; pos; _ } -> add_type name params length pub pos
      | CaseType { name; params; pub; pos; _ } -> add_type name params None pub pos
      | Alias { name; params; length; target; pub; pos } ->
          new_type name pos;
          hide "type" pub name;
          Hashtbl.replace names.aliases name { aparams = params; counted = Option.map fst length; target; home = world }
      | File { file; _ } ->
          let other = Hashtbl.find others file in
          Hashtbl.replace world.files ("self." ^ file) other;
          Below.use world.reaches other.reaches
      | Offer { file = Some file; name; pos } ->
          once "offer" name pos;
          if List.exists (is_offered name) definitions then error pos "%s is defined twice: with pub in this file, too" name;
          need_pub (Hashtbl.find others file) pos (if is_upper_name name then "type" else "value") name
      | Offer { file = None; name; pos } ->
          once "offer" name pos;
          let is_own = function RecordType one -> one.name = name | CaseType one -> one.name = name | Alias one -> one.name = name | _ -> false in
          if List.exists is_own definitions then error pos "%s is defined in this file, so pub stands in front of its definition" name;
          let is_used = function Use { path = "self" :: _; names = Some all; _ } -> List.mem_assoc name all | _ -> false in
          if not (Hashtbl.mem world.alone name || List.exists is_used definitions) then error pos "no other file of this package has a type %s with pub" name
      | Use { path = "self" :: _ :: _ :: _; pos; _ } -> error pos "files in other folders are not built yet"
      | Use { path = [ "self"; m ]; names = (Some _ as wanted); pub; pos } -> use_file m wanted pub pos
      | Use { pub = true; pos; _ } -> error pos "pub use offers names of a file of your own, as in 'pub use self.report (total)'"
      | Use { path = [ "self"; m ]; names = None; pos; _ } -> use_file m None false pos
      | Use { path = [ "self" ]; pos; _ } -> error pos "say which file, as in 'use self.report'"
      | Use { path = [ "std"; m ]; names; pos; _ } when List.mem m modules -> use m names pos
      | Use { path = [ "std" ]; pos; _ } -> error pos "say which module, as in 'use std.fs'"
      | Use { path = "std" :: rest; pos; _ } -> no_module pos (String.concat "." rest)
      | Use { path; pos; _ } -> error pos "'use %s' is not built yet, only modules of std and files of your own, such as self.report" (String.concat "." path)
      | _ -> ())
    definitions;
  if not library then List.iter (function Alias { name; params; target; pos; _ } -> check_alias world name params target pos | _ -> ()) definitions;
  let resolve typ =
    let ty, limits = Type_names.direct world ~library typ in
    if limits.inside <> [] then Type_names.nowhere ~where:"inside of the type of a field or a part of a case" { limits with own = None };
    (ty, limits.own)
  in
  let sizes all = if List.for_all (List.for_all Option.is_none) all then [] else all in
  (* The JSON of a type is the same everywhere, so its toJson and fromJson fit every value of it, and count in all files, also without pub. *)
  let own_json key name (s : signature) uses (promises : promises) pos =
    let own = plain key in
    let parts =
      match (name, List.map look s.ptypes, look s.result) with
      | "toJson", [ Con (other, parts) ], Con ("String", _) when other = key -> parts
      | "fromJson", [ Con ("String", _) ], Con ("Result", [ ty; _ ]) when (match look ty with Con (other, _) -> other = key | _ -> false) -> (match look ty with Con (_, parts) -> parts | _ -> [])
      | "toJson", _, _ -> error pos "toJson below %s gives the JSON of one, as in toJson(value: %s) → String; for anything else, take another name" own own
      | _ -> error pos "fromJson below %s takes a text and gives one or an error, as in fromJson(text: String) → Result %s String; for anything else, take another name" own own
    in
    if parts <> [] && name = "fromJson" then error pos "fromJson for a type with parameters, such as %s, is not built yet; take another name" own;
    if List.length (distinct (List.concat_map (fun part -> match look part with Var var -> [ var ] | _ -> []) parts)) < List.length parts then
      error pos "toJson is for every %s, so its type is %s here; for only some of them, take another name" own
        (String.concat " " (own :: List.mapi (fun i _ -> String.make 1 (Char.chr (97 + i))) parts));
    List.iter (fun (_, pos) -> error pos "%s is called wherever JSON is made or read, so it has no effects; take another name" name) uses;
    List.iter (fun (c : condition) -> error c.test.pos "%s is called wherever JSON is made or read, where nobody sees what it requires; take another name" name) (promises.requires @ Option.to_list promises.shrinks)
  in
  let twice_below name =
    let owner, own = split_name name in
    if own = own_look then Printf.sprintf "%s has a look in a text already" owner else Printf.sprintf "%s stands below %s already; an operator means one thing for a type" (sign_text own) owner
  in
  (* What has no name of its own is for every value of the type. *)
  let unnamed key name (s : signature) pos =
    let own = plain key in
    let is_own ty = match look ty with Con (other, _) -> other = key | _ -> false in
    let parts ty = match look ty with Con (_, parts) -> List.filter_map (fun part -> match look part with Var var -> Some var | _ -> None) parts | _ -> [] in
    let itself = match List.filter is_own (s.ptypes @ [ s.result ]) with ty :: _ -> ty | [] -> error pos "here stands a value of type %s, and not of another type" own in
    let vars = parts itself in
    let several = match look itself with Con (_, all) -> List.length all | _ -> 0 in
    if List.length (distinct vars) < several then error pos "this is for every %s, not only for %s" own (show itself);
    let same ty = show ~exact:true ty = show ~exact:true itself in
    List.iter (fun ty -> if is_own ty && not (same ty) then error pos "both sides have the same type, not %s and %s" (show itself) (show ty)) s.ptypes;
    List.iter (fun (group, _) -> if is_json group || group = "Sum" then error pos "an operator can ask Eq, Ord, Key and Num of its parameters, not %s" group) s.where;
    (match s.ptypes with
    | [ a; b ] when not (is_own a && is_own b) -> (
        (* Length × Time can stand below one of the two only. *)
        let other, name' = if is_own a then (b, from_right name) else (a, String.sub name (String.length "…") (String.length name - String.length "…")) in
        match look other with
        | Con (home, _) -> (
            match Hashtbl.find_opt world.below (below_id home name') with
            | Some (f, _) when List.for_all2 (fun a b -> match (look a, look b) with Con (a, _), Con (b, _) -> a = b | _ -> false) f.ptypes s.ptypes ->
                error pos "%s %s %s stands below %s already" (show a) (sign_text name) (show b) (show other)
            | _ -> ())
        | _ -> ())
    | _ -> ());
    let d = Hashtbl.find world.table key in
    if name = "<" && d.ordered then error pos "the cases of %s have an order already, since they stand with < between them; write | there to have another one" own;
    if List.mem name [ "+"; "-"; "×"; "<"; "0"; "1" ] && List.for_all is_own s.ptypes && (name = "<" || same s.result) then
      let asked = List.filter_map (fun (group, var) -> Option.map (fun i -> (group, i)) (List.find_index (( = ) var) vars)) s.where in
      Hashtbl.replace world.table key { d with own = (name, asked) :: d.own }
  in
  (* In the first column: where does it belong? *)
  let misplaced name (s : signature) pos =
    let ty = match (name, List.map look s.ptypes, look s.result) with "toJson", ty :: _, _ -> Some ty | "fromJson", _, Con ("Result", [ ty; _ ]) -> Some (look ty) | _ -> None in
    match ty with
    | Some (Con (key, _)) when Hashtbl.mem world.table key && not (List.mem_assoc key basic || is_kinds key || Hashtbl.mem world.library.types key) ->
        let home = fst (split_file key) and own = plain key in
        let line = if name = "toJson" then Printf.sprintf "toJson(value: %s) → String ← …" (show (Option.get ty)) else Printf.sprintf "fromJson(text: String) → Result %s String ← …" own in
        if home = world.file then error pos "%s stands below its type, further in: on the lines behind 'type %s ← …' write '  %s'" name own line
        else error pos "%s for %s stands below the type, in %s.tes. Here, take another name, or a type of your own around it, as in type Own ← Own(%s)" name own home own
    | Some (Var _) | None -> error pos "%s is the function for the JSON of one type and stands below that; take another name" name
    | Some ty -> error pos "%s stands below a type of this file, and %s is none; take another name, or a type of your own around it, as in type Own ← Own(%s)" name (show ty) (show ty)
  in
  let is_open pub pos name ty = if pub && not library then need_open world pos name ty in
  let known params pos ty =
    List.iter (fun var -> if not (List.mem var params) then error pos "the type %s is not known here" var) (variables ty);
    ty
  in
  List.iter
    (function
      | RecordType { name; params; fields = written; rules; defaults; opaque; pub; pos; _ } ->
          let one (field, typ) = once ("field of " ^ name) field pos; let ty, sized = resolve typ in ((field, known params pos ty), sized) in
          let fields, limits = List.split (List.map one written) in
          List.iter (fun (_, ty) -> is_open (pub && not opaque) pos name ty) fields;
          let { length; _ } = Hashtbl.find world.table (key name) in
          Hashtbl.replace world.table (key name) { (declared params (Types.Record fields)) with defaults = List.map fst defaults; opaque; length; sizes = sizes [ limits ]; ruled = rules <> [] };
          let default (field, (value : expr)) =
            Hashtbl.replace world.sources (default_name (key name) field) (Some (List.assoc field written), value, value.pos, world)
          in
          List.iter default defaults
      | Alias { name; length; target; pub; pos; _ } ->
          if not library then (
            let names_in sized = match sized.size with Exactly a -> a.names | Between (low, high) -> low.names @ Option.fold ~none:[] ~some:(fun a -> a.names) high | Any -> [] in
            let names = List.concat_map names_in (all_sized (snd (Type_names.direct world ~library target))) in
            let is_own (n, _, _) = Option.map fst length = Some n in
            match (List.find_opt (fun one -> not (is_own one)) names, length) with
            | Some (n, _, at), None -> error at "there is no %s here; in the name of a type stand only numbers, as in type Day ← I64[1..=7], or a length that it is given, as in type Index [n] ← I64[0..<n]" n
            | Some (n, _, at), Some (own, _) -> error at "there is no %s here, only %s, which stands behind the name of the type" n own
            | None, Some (own, at) when names = [] -> error at "%s stands nowhere behind the ←, so %s has no use for a length" own name
            | None, _ -> ());
          if pub then must_be_open pos name (closed_behind world [] target)
      | CaseType { name; params; cases; ordered; opaque; pub; _ } ->
          let pub = pub && not opaque in
          let one (c : variants) =
            once ("case of " ^ name) c.case c.cpos;
            let parts, limits = List.split (List.map (fun typ -> let ty, sized = resolve typ in (known params c.cpos ty, sized)) c.parts) in
            List.iter (is_open pub c.cpos c.case) parts;
            ((c.case, parts), limits)
          in
          let all, limits = List.split (List.map one cases) in
          let shape = Types.Cases all in
          let words = List.concat (List.mapi (fun tag (c : variants) -> match c.word with Some word -> [ (tag, word) ] | None -> []) cases) in
          (* A case without a word goes by its name, also where the others have one. *)
          if words <> [] then
            ignore
              (List.fold_left
                 (fun seen (c : variants) ->
                   let shown = Option.value c.word ~default:(case_text c.case) in
                   (match List.assoc_opt shown seen with
                   | Some other -> error c.cpos "%s and %s would both be shown as %s; each case needs a word of its own" other c.case (quoted shown)
                   | None -> ());
                   (shown, c.case) :: seen)
                 [] cases);
          Hashtbl.replace world.table (key name) { (declared params shape) with ordered; words; opaque; sizes = sizes limits }
      | Function { name; params; result; where; uses; promises; pub; pos; _ } ->
          if is_unnamed (snd (split_name name)) && Hashtbl.mem seen ("value", name) then error pos "%s" (twice_below name);
          once "value" name pos;
          let s = signature world ~library name params result where in
          (match split_name name with
          | _ when library -> ()
          | "", own -> if is_json own then misplaced own s pos
          | owner, own ->
              let key = key owner in
              if is_json own then own_json key own s uses promises pos;
              if is_unnamed own then unnamed key own s pos;
              (* Lambdas, generic functions and files that do not see this one would call the other one, and nobody would notice. *)
              let takes_all (f : signature) = match List.map look f.ptypes with Var _ :: _ -> true | _ -> false in
              if (not (is_json own)) && is_about key s && not (is_hidden world ~library "function" ("." ^ own)) then
                (match Hashtbl.find_opt world.library.functions ("." ^ own) with
                | Some f when takes_all f -> error pos "%s of the library takes every type, so %s(…) could mean either; take another name" own own
                | _ -> ());
              if own = "parse" && words world.table key <> [] then error pos "%s is there already, because the cases of %s have words; take another name" name owner;
              Hashtbl.replace world.below s.id (s, pub || counts_everywhere own);
              Hashtbl.replace world.below_names own (key :: types_below world own));
          is_open pub pos name (Fun (s.ptypes, s.result));
          if library then hide "function" pub s.id else hide "value" pub name;
          Hashtbl.replace names.functions (if library then s.id else name) s
      | Constant { name; annotation; value; pub; pos } ->
          if is_json name && not library then error pos "%s is the function for the JSON of a type; give this value another name" name;
          once "value" name pos;
          hide "value" pub name;
          Hashtbl.replace names.constants name (own_id world name);
          Hashtbl.replace world.sources (own_id world name) (annotation, value, pos, world)
      | _ -> ())
    definitions;
  (* All types are known now. *)
  List.iter
    (function
      | RecordType { name; length; _ } -> Rules.settle world.table (key name) length
      | CaseType { name; _ } -> Rules.settle world.table (key name) None
      | _ -> ())
    definitions;
  (* Score.make, if there is something that a value can break. *)
  let add_maker = function
    | RecordType { name; pub; _ } ->
        let key = key name in
        let d = Hashtbl.find world.table key and id = maker_id (key) in
        let is_there = Hashtbl.mem world.below id in
        if d.ruled && is_there then (
          let is_it = function Function f -> f.name = name ^ ".make" | _ -> false in
          let at = match List.find_opt is_it definitions with Some (Function { pos; _ }) -> pos | _ -> assert false in
          error at "make is there already, since %s has a rule: %s.make(⟨…⟩) gives one or an Err; take another name" name name);
        if (d.ruled || d.sizes <> []) && not is_there then (
          let fields = match d.shape with Types.Record fields -> List.map snd fields | _ -> [] in
          Hashtbl.replace world.table key { d with makes = true };
          let result = result (Con (key, List.map (fun name -> Var name) d.params)) Rules.broken in
          Hashtbl.replace world.below id ({ id; tparams = d.params; ptypes = fields; result; where = []; sizes = None }, pub))
    | _ -> ()
  in
  List.iter add_maker definitions;
  List.iter (function RecordType { name; length = Some _; pos; _ } -> Rules.has_end world.table (key name) pos | _ -> ()) definitions;
  if not library then Valueless.check world.table (List.filter_map (function RecordType { name; pos; _ } | CaseType { name; pos; _ } -> Some (key name, pos) | _ -> None) definitions);
  (* What a case holds is compared too, so it needs an order. *)
  List.iter
    (function
      | CaseType { name; params; cases; ordered = true; _ } ->
          let given = List.map (fun param -> ("Ord", param)) params in
          let one (c : variants) (_, parts) =
            match List.find_opt (fun ty -> not (belongs world.table given "Ord" ty)) parts with
            | Some ty -> error c.cpos "%s has no order, so %s cannot hold it in a type with < between its cases" (show ty) c.case
            | None -> ()
          in
          (match (Hashtbl.find world.table (key name)).shape with Types.Cases all -> List.iter2 one cases all | _ -> ())
      | _ -> ())
    definitions
