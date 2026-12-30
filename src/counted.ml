(* A program that counts what it makes, for `tessera explain memory FILE -- WORDS` and for the tests (test/made.ml, test/explained.ml).

   Clif puts calls into it that count ("for counted.ml"), and it is linked with another runtime, the one with the feature `count`
   (backend/runtime/src/count.rs). Up to there it is compiled as always, so it makes the same objects as the ordinary program, in which nothing of this is. *)

(* ---- to a program that counts, and its numbers ---- *)

let kinds = [| "object"; "text"; "array"; "items" |] (* as in memory.rs *)

type site = {
  site : Clif.site;
  made : int array; (* in new memory, by kind *)
  bytes : int array;
  freed : int array;
  again : int; (* in the memory of another one *)
  borrowed : int; (* of those, where that other one could be saved *)
  borrowed_saved : int; (* and they themselves too *)
  fresh : int array; (* by fate: those in new memory *)
  reused : int array;
  inner : int array; (* those of both that were part of another object that was taken apart *)
  copies : int;
  moves : int;
  resized : int;
  dups : int;
  drops : int;
  last_drops : int;
  unexplained : int;
  runs : int; (* how often the program came by here *)
  appended : int; (* all items of an array behind those of another one, so often *)
}

(* What happened at a site while the program was in this line. `nowhere`: in none. *)
type line = { at : Clif.site; line : Syntax.pos; runs : int; copies : int; copied_bytes : int; made : int; bytes : int; appended : int }

(* Whose lines: those of this function, also while others work for it, or those of the whole program, also while the library works for them. *)
type asked = Of of string | Every

type work = { name : string; dups : int; static_dups : int; drops : int; static_drops : int; last_drops : int; opens : int; alone : int }
type counts = { sites : site list; users : (string * int * int) list; (* function, site, how many *) works : work list; runtime : int * int; program : Typed.program;
  lines : line list; (* with `asked` *)
}

(* Beside the usual one: ./check builds it. *)
let runtime_folder = "count/release"

let link code target =
  let backend = Lazy.force Build.backend in
  let own name = Filename.concat (Filename.concat (Filename.dirname backend) runtime_folder) name in
  let here word = let name = Filename.basename word in if List.mem name Build.for_the_linker then own name else word in
  List.iter (fun name -> if not (Sys.file_exists (own name)) then raise (Build.Failed (own name ^ " is missing; backend/build makes it"))) Build.for_the_linker;
  (* One from before the last change would count something else, or not start. *)
  let of_ folder = Build.try_read (Filename.concat folder "of") in
  let of_another = match (of_ (Filename.concat (Filename.dirname backend) runtime_folder), of_ backend) with Ok counting, Ok normal -> counting <> normal | _ -> true in
  if of_another then raise (Build.Failed (own "tessera-runtime.o" ^ " does not belong to the runtime beside it; backend/build makes both"));
  Build.write_file (target ^ ".clif") code;
  List.iter
    (fun (what, program, words) -> Build.must what program (List.map here words))
    (Build.commands ~backend target);
  Sys.remove (target ^ ".clif");
  Sys.remove (target ^ ".o")

(* `show`, a lambda, or `what is owed to f` belong to the function in whose name they stand. What is derived from a type belongs to nobody. *)
let is_library (program : Typed.program) name =
  let without prefix name = if String.starts_with ~prefix name then String.sub name (String.length prefix) (String.length name - String.length prefix) else name in
  let name = without "the body of " (without "what is owed to " name) in
  let cut = List.filter_map (String.index_opt name) [ '<'; ',' ] in
  let id = String.sub name 0 (List.fold_left min (String.length name) cut) in
  let id = if String.ends_with ~suffix:" as a value" id then String.sub id 0 (String.length id - 11) else id in
  String.starts_with ~prefix:"the " id || Typed.of_library program.functions id

exception Stopped of string

(* Such a program in a folder of its own. `told`: from Explain.told_of, if somebody will ask for lines. `by_line`: all places of a line are the same one. *)
type built = { target : string; numbers : string; counting : Clif.counting; program : Typed.program }

let build ?told ?(by_line = false) (program : Typed.program) =
  let counting = Clif.counting ?around:(Option.map (fun (told : Core.told) -> told.around) told) ~by_line (is_library program) in
  Core.told := told;
  let code = Fun.protect ~finally:(fun () -> Core.told := None) (fun () -> Clif.program ~counting (Lower.run program)) in
  let folder = Leftovers.folder "made" in
  let target = Filename.concat folder "program" and numbers = Filename.concat folder "counts" in
  link code target;
  { target; numbers; counting; program }

let remove built = List.iter (fun file -> if Sys.file_exists file then Sys.remove file) [ built.target; built.numbers ]; Sys.rmdir (Filename.dirname built.target)

(* For the program that is started next. *)
let prepare ?asked built =
  let owner = match asked with None -> 0 | Some Every -> -1 | Some (Of name) -> Option.value (Hashtbl.find_opt built.counting.owners name) ~default:0 in
  Unix.putenv "TESSERA_COUNTS" (Printf.sprintf "%d %d %s" built.counting.site_count (Hashtbl.length built.counting.counted) built.numbers);
  Unix.putenv "TESSERA_ASKED" (string_of_int owner);
  if Sys.file_exists built.numbers then Sys.remove built.numbers

(* The places by their numbers, and what the program said when it ended. None: it was not able to. *)
let places built = Array.of_list ({ Clif.func = "the runtime"; op = ""; mark = Core.nowhere; words = 0 } :: List.rev built.counting.sites)

let numbers built =
  let places = places built and functions = Array.of_list (List.rev built.counting.counted_list) in
  let positions = Array.make (1 + Hashtbl.length built.counting.places) Core.nowhere.pos in
  Hashtbl.iter (fun pos i -> positions.(i) <- pos) built.counting.places;
  let line found text =
    match String.split_on_char ' ' text with
    | "site" :: i :: numbers ->
        let n = Array.of_list (List.map int_of_string numbers) in
        let part from count = Array.sub n from count in
        let site =
          {
            site = places.(int_of_string i);
            made = part 0 4; bytes = part 4 4; freed = part 8 4;
            again = n.(12); borrowed = n.(13); borrowed_saved = n.(14);
            fresh = part 15 7; reused = part 22 7; inner = part 29 7;
            copies = n.(36); moves = n.(37); resized = n.(38);
            dups = n.(39); drops = n.(40); last_drops = n.(41); unexplained = n.(42); runs = n.(43); appended = n.(44);
          }
        in
        { found with sites = site :: found.sites }
    | [ "at"; i; j; runs; copies; copied_bytes; made; bytes; appended ] ->
        let n = int_of_string in
        let one = { at = places.(n i); line = positions.(n j); runs = n runs; copies = n copies; copied_bytes = n copied_bytes; made = n made; bytes = n bytes; appended = n appended } in
        { found with lines = one :: found.lines }
    | [ "for"; i; j; n ] -> { found with users = (functions.(int_of_string j), int_of_string i, int_of_string n) :: found.users }
    | "function" :: i :: numbers -> (
        match List.map int_of_string numbers with
        | [ dups; static_dups; drops; static_drops; last_drops; opens; alone ] ->
            { found with works = { name = functions.(int_of_string i); dups; static_dups; drops; static_drops; last_drops; opens; alone } :: found.works }
        | _ -> assert false)
    | [ "runtime"; _; dups; drops ] -> { found with runtime = (int_of_string dups, int_of_string drops) }
    | _ -> found
  in
  match Build.try_read built.numbers with
  | Ok text when String.ends_with ~suffix:"end 0\n" text ->
      Some (List.fold_left line { sites = []; users = []; works = []; runtime = (0, 0); program = built.program; lines = [] } (String.split_on_char '\n' text))
  | _ -> None

(* ---- in a test: with this input, and what it printed ---- *)

(* Built once, and then for any number of inputs. The second function takes it away. *)
let counter ?told ?by_line program =
  let built = build ?told ?by_line program in
  let run ?asked input words =
    prepare ?asked built;
    let result = Build.execute ~input built.target words in
    match numbers built with
    | Some found -> (found, places built, result)
    | None -> raise (Stopped (Printf.sprintf "the program was not able to say what it counted (code %d):\n%s" result.code result.err))
  in
  (run, fun () -> remove built)

let count ?(input = "") ?(words = []) program =
  let run, away = counter program in
  Fun.protect ~finally:away (fun () -> run input words)

(* ---- for a user ---- *)

(* How it ended: what the shell would say. *)
type ended = Code of int | By_signal of int (* as OCaml numbers them *)

(* The program has stdin, stdout, stderr and the words for itself, and as much time as it wants. Whoever ends this process with INT or TERM means the program: that one then writes
   down what it has counted, and ends as it would without us. *)
let watched ~told program words =
  let built = build ~told ~by_line:true program in
  Fun.protect ~finally:(fun () -> remove built) @@ fun () ->
  prepare ~asked:Every built;
  let child = ref None and heard = ref None in
  let pass signal = match !child with Some pid -> ( try Unix.kill pid signal with Unix.Unix_error _ -> ()) | None -> heard := Some signal in
  let signals = [ Sys.sigint; Sys.sigterm ] in
  let before =
    List.map
      (fun signal ->
        let old = Sys.signal signal (Sys.Signal_handle pass) in
        (* If it was ignored, that is so for the program too. *)
        if old = Sys.Signal_ignore then Sys.set_signal signal old;
        (signal, old))
      signals
  in
  let pid = Child.start built.target (Array.of_list (built.target :: words)) (Unix.environment ()) Unix.stdin Unix.stdout Unix.stderr in
  child := Some pid;
  Option.iter pass !heard;
  let rec wait () = match Unix.waitpid [] pid with _, status -> status | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait () in
  let status = wait () in
  child := None;
  List.iter (fun (signal, old) -> Sys.set_signal signal old) before;
  (numbers built, match status with Unix.WEXITED code -> Code code | Unix.WSIGNALED signal | Unix.WSTOPPED signal -> By_signal signal)
