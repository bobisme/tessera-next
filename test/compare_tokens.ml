(* The lexer and the parser in Tessera against those in OCaml: for all .tes files, and for damaged pieces of them.

   compare_tokens tokens|tree|library SEED COUNT FOLDER   the files stand somewhere in this folder
   compare_tokens tokens|tree|library FILE                only prints what OCaml finds in it *)

open Tessera

open Pieces

(* At most four processes at a time. *)
let workers = 4

let compare_all what seed count folder =
  let pieces = if what = "tokens" then signs else phrases @ phrases @ signs in
  let ocaml text = match what with "tokens" -> Tokens.of_text text | _ -> Trees.of_text ~library:(what = "library") text in
  Random.init seed;
  let whole = List.map (fun path -> (path, Build.read_file path)) (files folder) in
  let small = refused () in
  let texts = Array.of_list (List.filter (fun text -> text <> "") (List.map snd (whole @ small))) in
  let cases = Array.of_list (whole @ small @ List.init count (fun i -> (Printf.sprintf "damaged %d" i, (if what = "tokens" || i mod 4 = 0 then damaged else damaged_definition) pieces texts))) in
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
    match Child.fork () with
    | 0 ->
        let file = Filename.concat own (string_of_int n) in
        let differ = ref 0 in
        Array.iteri
          (fun i (name, text) ->
            if i mod workers = n then (
              Build.write_file file text;
              let wanted = ocaml text and got = Build.execute command [ what; file ] in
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
  let mistakes = Array.fold_left (fun n (_, text) -> if (ocaml text).code = 0 then n else n + 1) 0 cases in
  Printf.printf "%s: %d files, %d refused programs and %d damaged pieces, %d of them with a mistake: %s\n" what (List.length whole) (List.length small) count mistakes (if good then "all the same" else "NOT the same");
  (* What nobody has compared: a message that never came. *)
  if Sys.getenv_opt "TESSERA_MESSAGES" <> None then (
    let seen = Hashtbl.create 100 in
    let count text = Hashtbl.replace seen text (1 + Option.value (Hashtbl.find_opt seen text) ~default:0) in
    let without_place line = match String.index_opt line ' ' with Some i when String.contains (String.sub line 0 i) ':' -> String.sub line (i + 1) (String.length line - i - 1) | _ -> line in
    Array.iter
      (fun (_, text) ->
        let o = ocaml text in
        if o.code = 0 then List.iter (fun line -> match String.split_on_char ' ' (without_place (String.trim line)) with "pub" :: word :: _ | word :: _ -> count ("node " ^ word) | [] -> ()) (String.split_on_char '\n' o.out)
        else count (List.hd (String.split_on_char '\n' (Str.global_replace (Str.regexp "found .*") "found" (without_place o.err)))))
      cases;
    List.iter (fun (text, n) -> Printf.printf "%7d %s\n" n text) (List.sort compare (List.of_seq (Hashtbl.to_seq seen))));
  if not good then exit 1

let () =
  match Array.to_list Sys.argv with
  | [ _; what; seed; count; folder ] -> compare_all what (int_of_string seed) (int_of_string count) folder
  | [ _; what; file ] ->
      let text = Build.read_file file in
      let found = if what = "tokens" then Tokens.of_text text else Trees.of_text ~library:(what = "library") text in
      print_string found.out;
      prerr_string found.err;
      exit found.code
  | _ -> prerr_endline "compare_tokens tokens|tree|library SEED COUNT FOLDER, or the same with FILE"; exit 2
