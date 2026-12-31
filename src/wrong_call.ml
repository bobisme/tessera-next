(* A call of the command that is none: one line about what is wrong and how to write it. The help is long, and only for those who ask for it. *)

type command = { form : string; (* with FILE where the file stands *) options : string list; files : int (* at most *) }

let commands =
  [
    ("check", { form = "FILE"; options = [ "--all"; "--fix"; "--json" ]; files = 1 });
    ("run", { form = "FILE -- WORDS"; options = []; files = 1 });
    ("build", { form = "FILE -o NAME"; options = [ "-o" ]; files = 1 });
    ("test", { form = "FILE"; options = [ "--all" ]; files = 1 });
    ("fmt", { form = "FILE..."; options = [ "--check" ]; files = max_int });
    ("places", { form = "FILE [COMMIT]"; options = []; files = 2 });
    ("compare", { form = "FILE [COMMIT]"; options = []; files = 2 });
    ("show", { form = "NAME... [FILE]"; options = [ "--all"; "--json" ]; files = max_int });
    ("explain", { form = "memory FILE FUNCTION, tessera explain memory FILE -- WORDS, tessera explain values FILE FUNCTION -- ARGUMENTS, or tessera explain values FILE TEST"; options = [ "--all"; "--json"; "-o" ]; files = max_int });
    ("core", { form = "FILE"; options = []; files = 1 });
    ("clif", { form = "FILE"; options = []; files = 1 });
  ]

let is_help = function [ "help" ] -> true | [ word ] | [ _; word ] -> List.mem word [ "--help"; "-h" ] | _ -> false

(* As it can be pasted into a shell. *)
let pasted word =
  let is_plain = function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' | '.' | '/' | ',' | ':' | '=' | '+' | '@' | '\x80' .. '\xff' -> true | _ -> false in
  (* zsh takes =x for the path of a program. *)
  if word <> "" && word.[0] <> '=' && String.for_all is_plain word then word else Filename.quote word

let is_option word = String.length word > 1 && word.[0] = '-'

let rec without_first word = function one :: rest when one = word -> rest | one :: rest -> one :: without_first word rest | [] -> []

(* Could a program have this name here? *)
let is_target name = name <> "" && name.[0] <> '-' && not (Sys.file_exists name && Sys.is_directory name)

(* An option stands where the file belongs, or one that the command has not: otherwise it would be taken for the name of a file. A file may begin with - too. *)
let has_odd_option = function
  | name :: (_ :: _ as rest) when List.mem_assoc name commands ->
      let rec ours = function [] | "--" :: _ -> [] | word :: rest -> word :: ours rest in
      let is_option word = is_option word && not (Filename.check_suffix word Files.ending) in
      let words = ours rest in
      words <> [] && (List.for_all is_option words || List.exists (fun word -> is_option word && not (List.mem word (List.assoc name commands).options)) words)
  | _ -> false

let listed words = String.concat ", " words

let says words =
  let write command words = Printf.sprintf "write tessera %s" (String.concat " " (command :: List.map pasted words)) in
  match words with
  | [] -> "tessera needs a command: " ^ listed (List.map fst commands) ^ "; tessera help says what they do"
  | name :: rest -> (
      match List.assoc_opt name commands with
      | None when Filename.check_suffix name Files.ending && not (is_option name) -> write "run" (name :: (if rest = [] || List.hd rest = "--" then rest else "--" :: rest))
      | None -> Printf.sprintf "there is no command %s, only %s; tessera help says what they do" (pasted name) (listed (List.map fst commands))
      | Some command -> (
          let form = Printf.sprintf "tessera %s %s" name command.form in
          let options, others = List.partition is_option rest in
          let unknown = List.filter (fun one -> one <> "--" && not (List.mem one command.options)) options in
          match (name, rest) with
          | _, [] -> Printf.sprintf "%s needs %s: %s" name (if name = "show" then "a name" else "a file") form
          | "run", path :: words when not (is_option path) -> write "run" (path :: "--" :: without_first "--" words)
          | _ when unknown <> [] ->
              Printf.sprintf "%s has no option %s%s: %s" name (listed (List.map pasted unknown)) (if command.options = [] then "" else ", only " ^ listed command.options) form
          | "build", _ -> (
              match others with
              | [ path ] when Filename.check_suffix path Files.ending && is_target (Filename.remove_extension (Filename.basename path)) -> write "build" [ path; "-o"; Filename.remove_extension (Filename.basename path) ]
              | [ one; other ] when List.mem "-o" rest ->
                  let path, target = if Filename.check_suffix one Files.ending then (one, other) else (other, one) in
                  if is_target target then write "build" [ path; "-o"; target ] else "write " ^ form
              | _ -> "write " ^ form)
          | "explain", kind :: _ when kind <> "memory" && kind <> "values" -> Printf.sprintf "explain can say something only about memory and values: %s" form
          | _ when others = [] -> Printf.sprintf "%s needs %s: %s" name (if name = "show" then "a name" else "a file") form
          | _ when List.length others > command.files ->
              Printf.sprintf "%s takes %s, and here are %s: %s" name (if command.files = 1 then "one file" else "a file and a commit") (listed (List.map pasted others)) form
          | _ when List.length options > 1 && name = "check" -> Printf.sprintf "check does not take %s together: write %s with one of them" (listed options) form
          | _ -> "write " ^ form))
