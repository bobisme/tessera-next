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
  used <= seconds
