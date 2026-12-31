(* std.task.bracket: bracket.tes, random programs against the model in bracket_model.ml, and a signal at some moments. More of them: ./check brackets. *)

open Tessera
open Harness

let show (o : Eval.outcome) =
  let signals = [ (Sys.sigint, "SIGINT"); (Sys.sigterm, "SIGTERM"); (Sys.sighup, "SIGHUP") ] in
  match List.find_opt (fun (signal, _) -> o.code = 1000 + abs signal) signals with
  | Some (_, name) -> Printf.sprintf "%s%s(ended by %s)" o.out o.err name
  | None -> show o

let said text = { Eval.out = text; err = ""; code = 0 }

(* The programs that a canceled one has started have to be gone, also those that these have started. *)
let numbers_of file = if Sys.file_exists file then String.split_on_char '\n' (String.trim (Build.read_file file)) else []

let rec are_gone tries numbers =
  let there = List.filter (fun n -> Sys.file_exists ("/proc/" ^ n)) numbers in
  if there = [] then "gone" else if tries = 0 then "still there: " ^ String.concat " " there else (Unix.sleepf 0.01; are_gone (tries - 1) there)

(* With the stack nearly full, each release is still called once, whatever the body does there. Each depth is a run of its own. The stack of the checking mode is small. *)
let edges = [ "a value"; "a stop"; "a signal"; "a bracket" ]

let at_edge base ~every =
  let run kind n = Build.execute ~check:true base [ "edge, " ^ kind; "/dev/null"; string_of_int n ] in
  let rec last fits not_ = if not_ - fits <= 1 then fits else let n = (fits + not_) / 2 in if (run "a value" n).code = 0 then last n not_ else last fits n in
  let last = last 50_000 200_000 in
  let count line (o : Eval.outcome) = List.length (List.filter (String.starts_with ~prefix:("release " ^ line)) (String.split_on_char '\n' o.out)) in
  let wrong = ref [] in
  List.iter
    (fun kind ->
      let rec go n =
        if n < last + 12 then (
          let o = run kind n in
          let ends = o.code = 101 || (o.code = 0 && kind <> "a stop") || (kind = "a signal" && o.code = 1000 + abs Sys.sigint) in
          if not (ends && count "a" o = 1 && count "b" o = 1 && (count "c" o = 1 || (count "c" o = 0 && not (Shown.contains o.out "body c"))) && not (Shown.contains o.err "mistake in the compiler")) then wrong := Printf.sprintf "%s, %d calls before the last: %s" kind (last - n) (show o) :: !wrong;
          (* Where it just no longer fits, few calls decide; whether a bracket still finds room there, a single one. *)
          go (if n < last - 5 then min (n + every) (last - 5) else n + if kind = "a bracket" && n < last + 3 then 1 else 3))
      in
      go (last - 110))
    edges;
  (* A release that is too deep: that is its own mistake, and the next one runs whole. *)
  let stops n = let o = run "a release" n in (List.length (List.filter (String.starts_with ~prefix:"stopped: ") (String.split_on_char '\n' o.err)), o) in
  let rec last_release fits not_ = if not_ - fits <= 1 then fits else let n = (fits + not_) / 2 in if fst (stops n) = 1 then last_release n not_ else last_release fits n in
  let last_release = last_release 50_000 200_000 in
  List.iter
    (fun more ->
      let number, o = stops (last_release + more) in
      if not (number = 2 && o.code = 101 && count "a" o = 1) then wrong := Printf.sprintf "a release, %d calls too many: %s" more (show o) :: !wrong)
    [ 1; 3; 5; 7; 12; 40 ];
  if last < 50_100 then "the stack is full after " ^ string_of_int last else String.concat "\n" !wrong

(* Ctrl-C while the program waits for a pipe that is full and does not block. *)
let full_pipe base =
  let from, into = Unix.pipe ~cloexec:true () in
  Unix.set_nonblock into;
  let file = base ^ ".pipe" in
  let pid = Unix.create_process base [| base; "chatter"; file |] Unix.stdin into Unix.stderr in
  let rec wait tries ready = tries > 0 && (ready () || (Unix.sleepf 0.001; wait (tries - 1) ready)) in
  let is_full = wait 3000 (fun () -> match Unix.select [] [ into ] [] 0.0 with _, [], _ -> true | _ -> false) in
  Unix.sleepf 0.01;
  Unix.kill pid Sys.sigint;
  (* Nobody reads from the pipe before the release has written its file. *)
  let is_released = wait 1500 (fun () -> Sys.file_exists file) in
  if not is_released then Unix.kill pid Sys.sigkill;
  let _, status = Unix.waitpid [] pid in
  Unix.close from;
  Unix.close into;
  if not is_full then "the pipe is not full" else if not is_released then "it goes on" else if status = Unix.WSIGNALED Sys.sigint then "released" else "not ended by SIGINT"

let fixed () =
  let entries = Str.split (Str.regexp "^== ") (Build.read_file "bracket.txt") in
  let one entry =
    let at = String.index entry '\n' in
    (String.sub entry 0 at, String.sub entry (at + 1) (String.length entry - at - 1))
  in
  let entries = List.map one entries in
  match mistakes "bracket.tes" (Build.read_file "bracket.tes") with
  | Error why -> check "bracket.tes" ~got:why ~wanted:"no mistake"
  | Ok program ->
      native_job "bracket.tes" program ~made:"brackets" Lower.run_lowered ~inputs:[ "1" ]
        (fun text base ->
          Build.link_text text base;
          let into = base ^ ".said" in
          let file = into ^ ".numbers" in
          let run check (word, _) =
            if Sys.file_exists file then Sys.remove file;
            let o =
              if word <> "wait" then Build.execute ~check base [ word; file ]
              else (
                (* The signal comes right before the program waits, too early to interrupt that. 7: poll. *)
                (* The second time as from somebody who has blocked SIGALRM, with which such a signal comes again. *)
                if check then ignore (Unix.sigprocmask SIG_BLOCK [ Sys.sigalrm ]);
                let code, _ = Bracket_model.moment base word into (-7) 2 in
                ignore (Unix.sigprocmask SIG_UNBLOCK [ Sys.sigalrm ]);
                { (said (Build.read_file into)) with code = (if code = 130 then 1000 + abs Sys.sigint else code) })
            in
            match numbers_of file with
            | [] -> o
            | numbers when word = "sleep" -> { o with out = Printf.sprintf "%s%d programs, %s\n" o.out (List.length numbers) (are_gone 300 numbers) }
            | words -> { o with out = o.out ^ "left behind: " ^ String.concat " " words ^ "\n" }
          in
          (* A stack of 1 GB takes a second to fill, and that of the checking mode has 4 MB. *)
          List.concat_map (fun (word, wanted) -> let checked = run true (word, wanted) in [ (if Shown.contains wanted "too deeply" then checked else run false (word, wanted)); checked ]) entries
          @ [ said (at_edge base ~every:9); said (full_pipe base) ])
        (fun outcomes ->
          let got = List.map show outcomes in
          let edge, pipe = match List.filteri (fun i _ -> i >= 2 * List.length entries) outcomes with [ a; b ] -> (a.Eval.out, b.Eval.out) | _ -> ("no answer", "no answer") in
          check "bracket.tes: a stack that is nearly full" ~got:edge ~wanted:"";
          check "bracket.tes: a full pipe that does not block" ~got:pipe ~wanted:"released";
          List.iteri
            (fun i (word, wanted) ->
              let nth k = Option.value (List.nth_opt got k) ~default:(String.concat "" got) ^ "\n" in
              check ("bracket.tes: " ^ word) ~got:(nth (2 * i)) ~wanted;
              check ("bracket.tes, checked: " ^ word) ~got:(nth ((2 * i) + 1)) ~wanted)
            entries);
      (* It hears no signals. A stack that is full costs it much. *)
      let here = List.filter (fun (_, wanted) -> not (Shown.contains wanted "(ended by" || Shown.contains wanted "too deeply")) entries in
      main_in_evaluator_with program (List.map (fun (word, _) -> [ word ]) here) (fun outcomes ->
          List.iter2 (fun (word, wanted) o -> check ("bracket.tes, evaluator: " ^ word) ~got:(show o ^ "\n") ~wanted) here outcomes)

let by_chance () =
  let open Bracket_model in
  Random.init 7;
  let count = 12 in
  let cases = List.init count (fun i -> draw ~outside:(i mod 3 = 0) ()) in
  let text = program cases in
  let wanted = List.map (fun acts -> show (fst (model acts))) cases in
  let look how numbers outcomes =
    if List.compare_lengths numbers outcomes <> 0 then check ("random brackets, " ^ how) ~got:(String.concat "\n" (List.map Harness.show outcomes)) ~wanted:"an answer for each"
    else List.iter2 (fun i o -> check (Printf.sprintf "random brackets, %s: %s" how (case i (List.nth cases i))) ~got:(of_outcome o) ~wanted:(List.nth wanted i)) numbers outcomes
  in
  let all = List.init count Fun.id in
  match mistakes "random_brackets.tes" text with
  | Error why -> check "random brackets" ~got:why ~wanted:"no mistake"
  | Ok program ->
      let quiet = List.filter (fun i -> not (sends (List.nth cases i))) all in
      main_in_evaluator_with program (List.map (fun i -> [ string_of_int i ]) quiet) (look "evaluator" quiet);
      (* The signal comes behind so many instructions, at places that are spread over the whole run. Each takes 65 ms, for the single steps up to there. *)
      let moments = if everything then 12 else 6 in
      let quiet = List.filteri (fun k _ -> k < 3) quiet in
      native_job "random brackets" program ~made:"brackets" Lower.run_lowered ~inputs:[ string_of_int moments ]
        (fun text base ->
          Build.link_text text base;
          let into = base ^ ".said" in
          List.concat_map (fun check -> List.map (fun i -> Build.execute ~check base [ string_of_int i ]) all) [ false; true ]
          @ List.concat_map
              (fun i ->
                let _, steps = at_moment base i ~into max_int in
                List.init moments (fun k -> said (fst (at_moment base i ~into (((2 * k) + 1) * steps / (2 * moments))))))
              quiet)
        (fun outcomes ->
          let whole n = n < 2 * count in
          look "native and then checked" (all @ all) (List.filteri (fun n _ -> whole n) outcomes);
          let at_moments = List.filteri (fun n _ -> not (whole n)) outcomes in
          check "moments" ~got:(string_of_int (List.length at_moments)) ~wanted:(string_of_int (moments * List.length quiet));
          List.iteri
            (fun n (o : Eval.outcome) ->
              let i = List.nth quiet (min (n / moments) (List.length quiet - 1)) in
              let possible = possible (List.nth cases i) in
              let got = if List.mem o.out possible then "one of them" else o.out ^ o.err ^ ", but wanted one of\n" ^ String.concat "\n" possible ^ "\n" ^ case i (List.nth cases i) in
              check (Printf.sprintf "a signal at moment %d" n) ~got ~wanted:"one of them")
            at_moments)

let () = part __FILE__ (fun () -> Bracket_model.hear_all (); fixed (); by_chance ())
