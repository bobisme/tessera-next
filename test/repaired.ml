(* Does what a message says work? repaired.txt: programs with one mistake, what the compiler says, and ways to follow it. After each of them the program has to be
   a good one.

     > 1: x? ⇒ getOr(x, other) ¦ other = 0

   In line 1 of main.tes the first x? becomes getOr(x, 0). The words behind ⇒ have to stand in the message, just so, before `other` in them becomes 0. If the
   message says it in another way, these words stand behind a ¦: `> 1: x? ⇒ x ¦ leave out the ?`. Several edits of one way: with AND between them. A line of another
   file: `> p/src/lib.tes:1: …`. *)

exception No_way of string

let split sign text = Str.split_delim (Str.regexp_string sign) text

let find ?(from = 0) words text = match Str.search_forward (Str.regexp_string words) text from with i -> Some i | exception Not_found -> None

let replace ~all old fresh text =
  let rec go from text =
    match find ~from old text with
    | None -> text
    | Some i ->
        let changed = String.sub text 0 i ^ fresh ^ Str.string_after text (i + String.length old) in
        if all then go (i + String.length fresh) changed else changed
  in
  go 0 text

(* Files as Packages.write_all wants them: with --- in front of each. One without that is the program alone. *)
let as_files text = if String.starts_with ~prefix:"--- " text then text else "--- " ^ Packages.main_file ^ "\n" ^ text

(* tessera.toml for those that have none. The program uses all others. *)
let with_packages text =
  let files = List.filter_map (fun line -> if String.starts_with ~prefix:"--- " line then Some (Str.string_after line 4) else None) (String.split_on_char '\n' text) in
  let folders = List.sort_uniq compare (List.map (fun file -> List.hd (split "/" file)) files) in
  let toml name =
    if List.mem (name ^ "/tessera.toml") files then ""
    else
      let others = if name = "app" then List.filter (( <> ) "app") folders else [] in
      Printf.sprintf "--- %s/tessera.toml\n[package]\nname = \"%s\"\n%s" name name
        (if others = [] then "" else "[dependencies]\n" ^ String.concat "" (List.map (fun one -> Printf.sprintf "%s = { path = \"../%s\" }\n" one one) others))
  in
  String.concat "" (List.map toml folders) ^ text

let edited said text edit =
  match split ": " edit with
  | place :: (_ :: _ as rest) -> (
      let file, line = match String.rindex_opt place ':' with Some i -> (String.sub place 0 i, Str.string_after place (i + 1)) | None -> (Packages.main_file, place) in
      match List.map String.trim (split "¦" (String.concat ": " rest)) with
      | [] -> raise (No_way edit)
      | change :: hints -> (
          match split " ⇒ " change with
          | [ old; words ] ->
              let filled, quoted = List.partition (fun hint -> List.length (split " = " hint) = 2) hints in
              List.iter (fun words -> if find words said = None then raise (No_way ("nobody says " ^ words))) (if quoted = [] then [ words ] else quoted);
              let fill words hint = match split " = " hint with [ name; value ] -> replace ~all:true name value words | _ -> words in
              let fresh = List.fold_left fill words filled in
              let now = ref "" and number = ref 0 and is_done = ref false in
              let one text =
                if String.starts_with ~prefix:"--- " text then (now := Str.string_after text 4; number := 0; text)
                else (
                  incr number;
                  if !now = file && string_of_int !number = line && find old text <> None then (is_done := true; replace ~all:false old fresh text) else text)
              in
              let changed = String.concat "\n" (List.map one (String.split_on_char '\n' text)) in
              if not !is_done then raise (No_way (Printf.sprintf "no %s there" old));
              changed
          | _ -> raise (No_way edit)))
  | _ -> raise (No_way edit)

(* What the compiler says, and behind each way what is wrong with it. `root`: a new folder for each program. *)
let said ~without ~root text wanted =
  let count = ref 0 in
  let check text =
    incr count;
    let root = Printf.sprintf "%s%d/" root !count in
    Packages.write_all root (with_packages text);
    match Packages.checked without root with Ok _ -> None | Error found -> Some found
  in
  let text = as_files text in
  let first = Option.value (check text) ~default:"good" in
  let one way =
    let wrong =
      match List.fold_left (edited first) text (split " AND " (Str.string_after way 2)) with
      | exception No_way why -> " BUT nobody can do that: " ^ why
      | changed -> ( match check changed with None -> "" | Some why -> " BUT " ^ why)
    in
    way ^ wrong
  in
  String.concat "\n" (first :: List.map one (List.filter (String.starts_with ~prefix:"> ") (String.split_on_char '\n' wanted)))
