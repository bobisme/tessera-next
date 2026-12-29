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
    let known = List.fold_left (fun sum (_, n) -> sum +. !n) 0.0 !parts in
    let line name n = Printf.printf "%8.0f M  %s\n" (n /. 1e6) name in
    List.iter (fun (name, n) -> line name !n) (List.sort (fun (_, a) (_, b) -> Float.compare !b !a) !parts);
    line "programs that the command starts" (total -. known);
    line "all" total)

(* ---- what each part may cost: costs.txt ---- *)

(* One line for each part, in millions of instructions, as ./check costs wrote them: after an edit, so without the native programs that have to run
   again. A part that needs clearly more fails the tests, with its name. So whoever adds something slow sees it at once, and not the one who comes
   to the limit later. To accept it, run ./check costs: then it is a line in the diff, for whoever reviews that. *)

(* Behind the name of a part: what its native programs cost beyond making their text for Cranelift. That costs only those whose text has changed. *)
let run = ", run"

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

(* Error: a line that says nothing, as a merge of two branches leaves behind. *)
let read_costs text =
  let line text = try Ok (Scanf.sscanf text " %f %[^\n]" (fun n name -> (name, n))) with Scanf.Scan_failure _ | Failure _ | End_of_file -> Error text in
  let lines = List.map line (List.filter (( <> ) "") (String.split_on_char '\n' text)) in
  match List.find_map (function Error text -> Some text | Ok _ -> None) lines with
  | Some text -> Error text
  | None -> Ok (List.filter_map Result.to_option lines)

let as_written () =
  match all () with
  | Some total when not (is_planted || Sys.getenv_opt "TESSERA_TEST_PARTS" = Some "files") ->
      let total = total /. 1e6 in
      let parts = List.map (fun (name, n) -> (name, !n /. 1e6)) !parts in
      let after_edit, native = List.partition (fun (name, _) -> not (String.ends_with ~suffix:run name)) (("programs that the command starts", total -. sum parts) :: parts) in
      let everything = is_set "TESSERA_TEST_ALL" in
      let within n most =
        if n > most then Printf.printf "TOO SLOW: the suite takes %.1f G instructions, at most %.0f. Make something cheaper: only Bob raises that\n" (n /. 1e3) (most /. 1e3);
        n <= most
      in
      if everything then within (sum after_edit +. sum native) most_of_all
      else (
        if is_set "TESSERA_COSTS" then
          Out_channel.with_open_bin "costs.new" (fun out ->
              List.iter (fun (name, n) -> if n >= 5.0 then Printf.fprintf out "%6.0f  %s\n" n name) (List.sort (fun (_, a) (_, b) -> Float.compare b a) after_edit));
        let is_fine =
          is_set "TESSERA_COSTS"
          ||
          match read_costs (In_channel.with_open_bin "costs.txt" In_channel.input_all) with
          | Error text -> Printf.printf "test/costs.txt has a line without a number: %s. If a merge left it behind, write the file anew: ./check costs\n" text; false
          | Ok written ->
              let above = above ~written after_edit in
              Option.iter (Printf.printf "TOO SLOW: more than test/costs.txt says. %s. Make it cheaper, or write down what it costs now: ./check costs\n") above;
              above = None
        in
        within (sum after_edit) most_after_edit && is_fine)
  | _ -> true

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
