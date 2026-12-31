(* What the tests cost: instructions, since the same work takes 3.3 s of CPU on a quiet machine and 5.2 s on a busy one. *)

external start : bool -> int = "tessera_count_start"
external read : int -> float = "tessera_count_read"

(* Of this process alone, or of all that it starts too. None: nobody may count here. *)
let count ~children =
  let file = start children in
  fun () -> if file < 0 then None else match read file with n when n < 0.0 -> None | n -> Some n

let all = count ~children:true
let own = ref (count ~children:false)

(* ---- part by part, for TESSERA_TEST_PARTS=1, and file by file, for TESSERA_TEST_PARTS=files ---- *)

let parts : (string * float ref) list ref = ref []
let now = ref "before the tests"
let before = ref 0.0

let add n =
  match List.assoc_opt !now !parts with
  | Some sum -> sum := !sum +. n
  | None -> parts := (!now, ref n) :: !parts

(* From here on, everything belongs to this part. *)
let part name =
  let n = Option.value ~default:0.0 (!own ()) in
  add (n -. !before);
  before := n;
  now := name

(* Behind all others: what an answer cost that was not asked for again (`Results.cost`). It belongs to no process of this run, but it counts for what the tests cost. *)
let kept = ", kept"

(* What a process that was started for a part says at its end. *)
let add_to name n =
  let here = !now in
  now := name;
  add n;
  now := here

(* `work` in a process that was forked: what each part of it costs. *)
let parts_of work =
  own := count ~children:false;
  before := 0.0;
  parts := [];
  work ();
  part "";
  List.map (fun (name, n) -> (name, !n)) !parts

let show () =
  if Sys.getenv_opt "TESSERA_TEST_PARTS" <> None then (
    part "";
    let total = Option.value ~default:0.0 (all ()) in
    let known = List.fold_left (fun sum (name, n) -> if String.ends_with ~suffix:kept name then sum else sum +. !n) 0.0 !parts in
    let line name n = Printf.printf "%8.0f M  %s\n" (n /. 1e6) name in
    List.iter (fun (name, n) -> line name !n) (List.sort (fun (_, a) (_, b) -> Float.compare !b !a) !parts);
    line "programs that the command starts" (total -. known);
    line "all" total)

(* ---- what each part may cost: costs/ ---- *)

(* A file for each part, costs/NAME.txt for parts/NAME.ml, with millions of instructions after an edit, so without the native programs that have to
   run again. A part that needs clearly more fails the tests, with its name. So whoever adds something slow sees it at once, and not the one who comes
   to the limit later. To accept it, run ./check costs: then it is a line in the diff, for whoever reviews that. It writes only the numbers that have changed, so two
   who work at the same time do not meet there. *)

(* All parts, from harness.ml. What belongs to none of them is the work of the suite itself. *)
let names = ref []
let itself = "suite"
let path_of name = name ^ ".txt"
let left_behind files = List.filter (fun file -> not (List.exists (fun name -> path_of name = file) (itself :: !names))) files

(* Behind the name of a part: what its native programs cost beyond making their text for Cranelift. That costs only those whose text has changed. *)
let run = ", run"

let add_kept name n = if n > 0.0 then add_to (name ^ kept) n

(* So much more is no reason to fail: small tests need no new line. All together may have three times that. *)
let slack = 300.0

(* After an edit, and for ./check all. Bob, 2026-12-29. Only Bob raises them. *)
let most_after_edit = 28_000.0
let most_of_all = 60_000.0

let sum parts = List.fold_left (fun sum (_, n) -> sum +. n) 0.0 parts

(* What has grown too much, if something has. A part that had less to do this time is no room for the others. *)
let above ~written parts =
  let was name = Option.value ~default:0.0 (List.assoc_opt name written) in
  let grown = List.map (fun (name, n) -> (n -. was name, name, n)) parts in
  match List.sort (fun a b -> compare b a) grown with
  | (more, name, n) :: _ when more > slack -> Some (Printf.sprintf "%s: %.0f M instructions, not %.0f" name n (was name))
  | (_, name, _) :: _ ->
      let more = List.fold_left (fun sum (more, _, _) -> sum +. Float.max 0.0 more) 0.0 grown in
      if more > 3.0 *. slack then Some (Printf.sprintf "all together: %.0f M instructions more, most of them in %s" more name) else None
  | [] -> None

let is_set name = Sys.getenv_opt name <> None

(* In a run that plants a mistake only failed tests count: a busy machine must not matter there, and what is slow is not found (bn-ywp). *)
let is_planted = is_set "TESSERA_PLANTED"

(* A part has up to three lines, here and in its file: its own work, what the evaluator does, and what it takes to make native programs. What is kept from an earlier
   run would make the last two cheap, so its cost is kept with it. *)
let by_part lines =
  let named name =
    match String.split_on_char ',' name with
    | first :: rest when List.mem first !names -> String.concat "," (first :: rest)
    | _ -> itself
  in
  let add sums (name, n) = let name = named name in (name, n +. Option.value ~default:0.0 (List.assoc_opt name sums)) :: List.remove_assoc name sums in
  List.sort compare (List.fold_left add [] lines)

let without_kept = List.map (fun (name, n) -> (String.sub name 0 (String.length name - String.length kept), n))

let part_of name = List.hd (String.split_on_char ',' name)

(* None: a line without a number, as a merge of two branches leaves behind. *)
let read_costs text =
  let one line =
    match String.index_opt line ' ' with
    | Some at -> Option.map (fun n -> (String.sub line (at + 1) (String.length line - at - 1), float_of_int n)) (int_of_string_opt (String.sub line 0 at))
    | None -> None
  in
  let found = List.map one (List.filter (( <> ) "") (String.split_on_char '\n' text)) in
  if found <> [] && List.for_all Option.is_some found then Some (List.filter_map Fun.id found) else None

(* What moves less than that is the weather. A part whose lines all cost less than 10 has no file. *)
let has_changed ~was n = Float.abs (n -. was) > Float.max 10.0 (0.03 *. was)

let as_written () =
  match all () with
  | Some total when not (is_planted || Sys.getenv_opt "TESSERA_TEST_PARTS" = Some "files") ->
      let total = total /. 1e6 in
      let parts = List.map (fun (name, n) -> (name, !n /. 1e6)) !parts in
      let kept, parts = List.partition (fun (name, _) -> String.ends_with ~suffix:kept name) parts in
      let after_edit, native = List.partition (fun (name, _) -> not (String.ends_with ~suffix:run name)) (("programs that the command starts", total -. sum parts) :: without_kept kept @ parts) in
      let everything = is_set "TESSERA_TEST_ALL" in
      let within n most =
        if n > most then Printf.printf "TOO SLOW: the suite takes %.1f G instructions, at most %.0f. Make something cheaper: only Bob raises that\n" (n /. 1e3) (most /. 1e3);
        n <= most
      in
      if everything then (
        (* For ./finish: what a landing adds, and to which part. *)
        let add sums (name, n) = let name = part_of name in (name, n +. Option.value ~default:0.0 (List.assoc_opt name sums)) :: List.remove_assoc name sums in
        let parts = List.sort (fun (_, a) (_, b) -> Float.compare b a) (List.fold_left add [] (after_edit @ native)) in
        Out_channel.with_open_bin "cost_of_all.txt" (fun out -> List.iter (fun (name, n) -> Printf.fprintf out "%.0f %s\n" n name) parts);
        within (sum after_edit +. sum native) most_of_all)
      else (
        let after_edit = by_part after_edit in
        let read name =
          match In_channel.with_open_bin (Filename.concat "costs" (path_of name)) In_channel.input_all with
          | text -> (name, read_costs text)
          | exception Sys_error _ -> (name, Some [])
        in
        let written = List.map read (List.sort_uniq compare (List.map (fun (name, _) -> part_of name) after_edit)) in
        let known = List.concat_map (fun (_, lines) -> Option.value ~default:[] lines) written in
        if is_set "TESSERA_COSTS" then (
          if not (Sys.file_exists "costs.new") then Sys.mkdir "costs.new" 0o755;
          let write (part, was) =
            let lines = List.filter (fun (name, _) -> part_of name = part) after_edit in
            let moved (name, n) = has_changed ~was:(Option.value ~default:0.0 (List.assoc_opt name known)) n in
            if was = None || List.exists moved lines then
              Out_channel.with_open_bin (Filename.concat "costs.new" (path_of part)) (fun out -> List.iter (fun (name, n) -> Printf.fprintf out "%.0f %s\n" n name) lines)
          in
          List.iter write written);
        let is_fine =
          is_set "TESSERA_COSTS"
          ||
          match List.find_opt (fun (_, n) -> n = None) written with
          | Some (name, _) -> Printf.printf "test/costs/%s has a line without a number. If a merge left that behind, write it anew: ./check costs\n" (path_of name); false
          | None ->
              let above = above ~written:known after_edit in
              Option.iter (Printf.printf "TOO SLOW: more than test/costs/ says. %s. Make it cheaper, or write down what it costs now: ./check costs\n") above;
              above = None
        in
        within (sum after_edit) most_after_edit && is_fine)
  | _ -> true

(* ---- machine code that was made anew ---- *)

(* The object writer (backend/object/src/kept.rs) writes there how many functions it had to make and keeps now. Behind a change of the compiler these are thousands, and the
   suite takes up to 80 G instead of 58 G; the next run finds them (bn-1699). ./finish runs the tests once more if only their cost was too high and this line stands there. *)
let made_file = "TESSERA_KEPT_CODE_MADE"

(* Only what is in the folder that the next run uses too: some tests have one of their own, and make all of it each time. *)
let made_anew ~folder text =
  let of_line line =
    match String.index_opt line ' ' with
    | Some at when String.sub line (at + 1) (String.length line - at - 1) = folder -> Option.value ~default:0 (int_of_string_opt (String.sub line 0 at))
    | _ -> 0
  in
  List.fold_left (fun sum line -> sum + of_line line) 0 (String.split_on_char '\n' text)

let made_line n = if n = 0 then "" else Printf.sprintf "suite: %d function%s got new machine code, kept for the next run\n" n (if n = 1 then "" else "s")

(* ---- the limit ---- *)

(* So many instructions take a second of CPU on Bob's PC while it is quiet: 10 G in a quick run of the suite, 13 G if it runs everything
   (2026-12-28). The smaller number, so that no limit is wider than it was. *)
let in_a_second = 10.0e9

(* All tests together have a limit, so that they stay quick: change something, run everything. It is one of seconds on a quiet machine,
   worked out from the instructions, so that a busy one does not fail it. Where nobody may count, it is the time that the processor
   works in our own code; not that on the clock or in the system, which depend even more on the rest of the machine. If this fails, make tests
   cheaper or the compiler quicker: TESSERA_TEST_PARTS=1 shows what the suite spends. Only Bob raises a limit. `why`: this one and no
   other. *)
let within_limit ?why name seconds =
  let used =
    match all () with
    | Some n ->
        Printf.printf "%s: %.1f G instructions, " name (n /. 1e9);
        n /. in_a_second
    | None ->
        let t = Unix.times () in
        Printf.printf "%s: " name;
        t.tms_utime +. t.tms_cutime
  in
  Printf.printf "%.1f of at most %.0f s of CPU%s\n" used seconds (match why with Some why -> " (" ^ why ^ ")" | None -> "");
  is_planted || used <= seconds
