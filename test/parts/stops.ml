(* Every list in stops/: programs that stop, and where they say so. *)

open Tessera
open Harness

(* These lists are one program, each `main` a function of it: 68 programs cost 1,200 M. Their functions get the number of their case, and the lines count from where it begins. Not those with a
   type, or with a function that is handed on by its name, and those that do not stop or are refused. The other lists are about what the compiler makes of one small program, so each of these stays alone. *)
let functions_of code =
  List.filter_map (fun line -> if Str.string_match (Str.regexp "\\([a-zA-Z]+\\)(") line 0 then Some (Str.matched_group 1 line) else None) (String.split_on_char '\n' code)

let has what text = match Str.search_forward (Str.regexp what) text 0 with _ -> true | exception Not_found -> false

let in_one (file, (_, program, wanted)) =
  List.mem file [ "all.txt"; "asserts.txt"; "decimals.txt"; "exp_and_sin.txt"; "library.txt" ]
  && String.starts_with ~prefix:"stopped: " wanted
  && (not (has "^type " program))
  (* f"…" is a text. *)
  && not (List.exists (fun name -> has ("\\b" ^ name ^ "\\b[^(\"]") program) (functions_of program))

let of_all_lists () = List.partition in_one (List.concat_map (fun file -> List.map (fun case -> (Filename.basename file, case)) (read_list file)) (files "stops" ".txt"))

let together cases =
  let numbered i code =
    List.fold_left
      (fun code name -> Str.global_replace (Str.regexp ("\\b" ^ name ^ "(")) (Printf.sprintf "%s%d(" name i) code)
      code
      (functions_of code)
  in
  let lines text = List.length (String.split_on_char '\n' text) in
  let _, pieces =
    List.fold_left
      (fun (before, pieces) (i, (name, code, wanted)) ->
        let code = numbered i (String.trim code) in
        let wanted =
          if Str.string_match (Str.regexp "stopped: line \\([0-9]+\\): ") wanted 0 then
            let line = int_of_string (Str.matched_group 1 wanted) and behind = Str.match_end () in
            Printf.sprintf "stopped: line %d: %s" (before + line) (Str.string_after wanted behind)
          else wanted
        in
        (before + lines code, (name, code, wanted) :: pieces))
      (0, [])
      (List.mapi (fun i case -> (i, case)) cases)
  in
  let pieces = List.rev pieces in
  let arms = List.mapi (fun i _ -> Printf.sprintf "    \"%d\" → main%d(nothing)" i i) pieces in
  (* Nobody knows while compiling that it is empty. *)
  let chooses = [ "main(input: String) → String ←"; "  nothing ← slice(input, length(input), length(input))"; "  match input" ] @ arms @ [ "    _ → \"none\"" ] in
  let program = String.concat "\n" (List.map (fun (_, code, _) -> code) pieces @ chooses) ^ "\n" in
  match mistakes "p.tes" program with
  | Error found -> check "stops in one program" ~got:(found ^ "\n" ^ program) ~wanted:"a good program"
  | Ok checked ->
      let inputs = List.mapi (fun i _ -> string_of_int i) pieces in
      let compare how outcomes = List.iter2 (fun (name, _, wanted) (o : Eval.outcome) -> check ("stops: " ^ name ^ how) ~got:(if o.code = 101 && o.out = "" then String.trim o.err else show o) ~wanted) pieces outcomes in
      main_in_evaluator checked inputs (compare ", evaluator");
      native "stops in one program" checked main inputs (compare ", native")

let stops () =
  let simple, others = of_all_lists () in
  together (List.map snd simple);
  List.iter
    (fun (name, program, wanted) ->
      match mistakes "p.tes" program with
      | Error found -> check ("stops: " ^ name) ~got:found ~wanted
      | Ok program ->
          let said (o : Eval.outcome) =
            match o.code with 101 when o.out = "" -> String.trim o.err | 0 when o.err = "" -> o.out | _ -> show o
          in
          (* With a second line `joined: …` a program names another one of two mistakes than the evaluator, but not if its loops are not joined. *)
          let evaluated, joined = match Str.bounded_split_delim (Str.regexp_string "\njoined: ") wanted 2 with [ a; b ] -> (a, Some b) | _ -> (wanted, None) in
          let compare how wanted o = check ("stops: " ^ name ^ how) ~got:(all said o) ~wanted in
          main_in_evaluator program [ "" ] (compare ", evaluator" evaluated);
          native name program main [ "" ] (compare ", native" (Option.value joined ~default:evaluated));
          if joined <> None then (
            let apart program = Lower.joins := false; Fun.protect ~finally:(fun () -> Lower.joins := true) (fun () -> Lower.run_lowered program) in
            native (name ^ ", not joined") program ("not joined", apart) [ "" ] (compare ", not joined" evaluated)))
    (List.map snd others)

let () = part __FILE__ stops
