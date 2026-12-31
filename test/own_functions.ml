(* Functions of one's own with the names of the library. One that takes what the library's takes is refused where it stands. So whichever of the others are
   put behind a good program, it does the same as before: the first types never overlap, and no call can change what it means. parts/own_names.ml asks that of the
   tests of files, random_programs.ml of the machine code of random programs. *)

open Tessera

(* The short names that programs can use: map for Array.map, compare for .compare. *)
let library_names () =
  let world, _ = Lazy.force !Check.library_now in
  let one id _ found =
    match String.index_opt id '.' with
    | Some i when (i = 0 || Lexer.is_upper id.[0]) && not (Hashtbl.mem world.library.hidden ("function " ^ id)) -> String.sub id (i + 1) (String.length id - i - 1) :: found
    | _ -> found
  in
  (* toJson and fromJson stand only below a type: refused/own_json.txt. *)
  List.filter (fun name -> not (Scope.is_json name)) (List.sort_uniq compare (Hashtbl.fold one world.library.functions []))

let either = Str.regexp_string " could mean either; take another name, such as own"

(* Which of these definitions are refused for their name. Nothing else may be wrong with them. *)
let refused before definitions =
  let text = before ^ String.concat "" (List.map (fun (_, definition) -> definition ^ "\n") definitions) ^ "main(input: String) → String ← input\n" in
  let one (_, message) =
    let is_about = match Str.search_forward either message 0 with _ -> true | exception Not_found -> false in
    let is_it (name, _) = is_about && String.starts_with ~prefix:(name ^ " takes ") message in
    match List.find_opt is_it definitions with Some (name, _) -> name | None -> failwith message
  in
  match Check.program ~file:"names.tes" [ Check.single "names.tes" (Parser.program "names.tes" text) ] with Ok _ -> [] | Error found -> List.map one found

(* Types for the first argument, and a value of each that nobody else gives. *)
let types = "\ntype OwnType ← ⟨own: OwnCase⟩\ntype OwnCase ← OwnOne | OwnTwo\n"
let kinds =
  [ ("OwnType", "⟨own: OwnCase.OwnTwo⟩"); ("I64", "-7919"); ("F64", "-7919.5"); ("String", "\"own\""); ("Bool", "false"); ("Rune", "'ö'"); ("Unit", "()"); ("Array OwnType", "[]"); ("Array I64", "[-7919]");
    ("Array a", "[]"); ("Option I64", "Some(-7919)"); ("Result I64 String", "Err(\"own\")"); ("Dict String I64", "Dict.from([(\"own\", 1)])"); ("Set I64", "Set.from([-7919])"); ("(I64, I64)", "(-7919, 1)");
    ("(I64 → I64)", "_ ↦ -7919"); ("a", "impossible(\"nobody calls this\")") ]

(* This program with a function behind it for each name that it does not define itself, each for another one of the types, without those that are refused. *)
let behind text shift =
  let lines = String.split_on_char '\n' text in
  let is_free name = not (List.exists (fun line -> List.exists (fun after -> String.starts_with ~prefix:(name ^ after) line) [ "("; " ←"; ":" ]) lines) in
  let definition i name =
    let ty, value = List.nth kinds ((i + shift) mod List.length kinds) in
    (name, Printf.sprintf "%s(_: %s) → %s ← %s" name ty ty value)
  in
  let definitions = List.mapi definition (List.filter is_free (library_names ())) in
  let refused = refused types definitions in
  text ^ types ^ String.concat "" (List.filter_map (fun (name, definition) -> if List.mem name refused then None else Some (definition ^ "\n")) definitions)
