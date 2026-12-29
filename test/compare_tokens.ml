(* The lexer in Tessera against the one in OCaml: for all .tes files, and for damaged pieces of them.

   compare_tokens SEED COUNT FOLDER   the files stand somewhere in this folder
   compare_tokens FILE                only prints the tokens that OCaml finds in it *)

open Tessera

let rec files folder =
  let inside name =
    let path = Filename.concat folder name in
    if name.[0] = '.' || List.mem name [ "_build"; "target"; "node_modules" ] then []
    else if Sys.is_directory path then files path
    else if Filename.check_suffix name ".tes" then [ path ]
    else []
  in
  List.concat_map inside (List.sort compare (Array.to_list (Sys.readdir folder)))

(* Where a mistake is likely. *)
let pieces =
  [ "\""; "'"; "f\""; "{"; "}"; "{{"; "}}"; "\\"; "\\n"; "\t"; "\r"; "\n"; " "; "&"; "@"; "±"; "²"; "∑"; "+-"; "|->"; "..="; "..<"; "."; "/"; "1e"; "1e400"; "1.5e-3";
    "4.9e-324"; "1_0"; "_"; "9223372036854775807"; "9223372036854775808"; "9223372036854775809"; "99999999999999999999999"; "0.1"; "1."; ".5"; "007"; "1E+5"; "≤"; "∉";
    "é"; "日"; "😀"; "#"; "~"; "$"; "\000"; "\127"; "f\"a {f\"{b}\"} c\""; "'a'"; "'\\''"; "'\\0'"; "'\n'"; "f\"{"; "\"}"; "if"; "A"; "z" ]

let pick options = options.(Random.int (Array.length options))

(* Only valid UTF-8, since Tessera reads nothing else: cut and changed at whole characters. *)
let damaged texts =
  let text = pick texts in
  let rec start i = if i < String.length text && Char.code text.[i] land 0xC0 = 0x80 then start (i + 1) else i in
  let from = start (Random.int (String.length text + 1)) in
  let until = start (min (String.length text) (from + pick [| 5; 50; 400; 4000 |])) in
  let change text =
    let rec whole text i = if i < String.length text && Char.code text.[i] land 0xC0 = 0x80 then whole text (i + 1) else i in
    let i = whole text (Random.int (String.length text + 1)) in
    let behind = if Random.int 3 = 0 then whole text (min (String.length text) (i + 1 + Random.int 3)) else i in
    String.sub text 0 i ^ (if behind > i && Random.bool () then "" else pick (Array.of_list pieces)) ^ String.sub text behind (String.length text - behind)
  in
  List.fold_left (fun text _ -> change text) (String.sub text from (until - from)) (List.init (pick [| 1; 1; 2; 4 |]) Fun.id)

(* At most four processes at a time. *)
let workers = 4

let compare_all seed count folder =
  Random.init seed;
  let whole = List.map (fun path -> (path, Build.read_file path)) (files folder) in
  let texts = Array.of_list (List.filter (fun text -> text <> "") (List.map snd whole)) in
  let cases = Array.of_list (whole @ List.init count (fun i -> (Printf.sprintf "damaged %d" i, damaged texts))) in
  let own = Filename.temp_dir "tessera-tokens" "" in
  let command = Filename.concat own "tokens" in
  (* Not the copy in _build: dune renews that one only for the tests. *)
  let source = Filename.concat folder "programs/compiler/src/main.tes" in
  (match Files.program ~read:Build.try_read source (Build.read_file source) with
  | Ok program, _ -> Build.link (Lower.run program) command
  | Error ((at, message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" at.file at.line at.col message)
  | Error [], _ -> assert false);
  flush_all ();
  let worker n =
    match Unix.fork () with
    | 0 ->
        let file = Filename.concat own (string_of_int n) in
        let differ = ref 0 in
        Array.iteri
          (fun i (name, text) ->
            if i mod workers = n then (
              Build.write_file file text;
              let wanted = Tokens.of_text text and got = Build.execute command [ file ] in
              if got <> wanted then (
                incr differ;
                if !differ <= 3 then (
                  let show (o : Eval.outcome) = Printf.sprintf "%s%s(code %d)" o.out o.err o.code in
                  let a = String.split_on_char '\n' (show wanted) and b = String.split_on_char '\n' (show got) in
                  let rec first = function x :: a, y :: b -> if x = y then first (a, b) else (x, y) | x :: _, [] -> (x, "nothing") | [], y :: _ -> ("nothing", y) | [], [] -> ("", "") in
                  let x, y = first (a, b) in
                  Printf.printf "%s: OCaml %S, Tessera %S\n  in %S\n%!" name x y (if String.length text > 500 then "a long text" else text)))))
          cases;
        Sys.remove file;
        Unix._exit (if !differ > 0 then 1 else 0)
    | pid -> pid
  in
  let pids = List.init workers worker in
  let ended = List.map (fun pid -> snd (Unix.waitpid [] pid)) pids in
  let good = List.for_all (fun how -> how = Unix.WEXITED 0) ended in
  Sys.remove command;
  Unix.rmdir own;
  let mistakes = Array.fold_left (fun n (_, text) -> if (Tokens.of_text text).code = 0 then n else n + 1) 0 cases in
  Printf.printf "tokens: %d files and %d damaged pieces, %d of them with a mistake: %s\n" (List.length whole) count mistakes (if good then "all the same" else "NOT the same");
  if not good then exit 1

let () =
  match Array.to_list Sys.argv with
  | [ _; seed; count; folder ] -> compare_all (int_of_string seed) (int_of_string count) folder
  | [ _; file ] ->
      let found = Tokens.of_text (Build.read_file file) in
      print_string found.out;
      prerr_string found.err;
      exit found.code
  | _ -> prerr_endline "compare_tokens SEED COUNT FOLDER, or compare_tokens FILE"; exit 2
