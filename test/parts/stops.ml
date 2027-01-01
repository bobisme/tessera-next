(* Every list in stops/: programs that stop, and where they say so. *)

open Tessera
open Harness

(* Those of the library in one program, each `main` a function of it: 30 programs cost 550 M. Their functions get the number of their case, and the lines count from where it begins. *)
let of_library () =
  let numbered i code =
    let name line = if Str.string_match (Str.regexp "\\([a-zA-Z]+\\)(") line 0 then Some (Str.matched_group 1 line) else None in
    List.fold_left
      (fun code name -> Str.global_replace (Str.regexp ("\\b" ^ name ^ "(")) (Printf.sprintf "%s%d(" name i) code)
      code
      (List.filter_map name (String.split_on_char '\n' code))
  in
  let cases = read_list "stops/library.txt" in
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
  | Error found -> check "stops of the library" ~got:(found ^ "\n" ^ program) ~wanted:"a good program"
  | Ok checked ->
      let inputs = List.mapi (fun i _ -> string_of_int i) pieces in
      let compare how outcomes = List.iter2 (fun (name, _, wanted) (o : Eval.outcome) -> check ("stops: " ^ name ^ how) ~got:(if o.code = 101 && o.out = "" then String.trim o.err else show o) ~wanted) pieces outcomes in
      main_in_evaluator checked inputs (compare ", evaluator");
      native "the library" checked main inputs (compare ", native")

let stops () =
  of_library ();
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
    (List.concat_map (fun file -> if Filename.basename file = "library.txt" then [] else read_list file) (files "stops" ".txt"))

let () = part __FILE__ stops
