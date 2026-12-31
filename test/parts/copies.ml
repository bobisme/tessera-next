(* Which programs copy an array, and what the library says of that: holders.tes, library_answers.ml. *)

open Tessera
open Harness

(* Too much for the evaluator. If an append copied the list each time, the limit of time would end it. *)
let large () =
  let text =
    "grouped(n: I64, d: Dict String (Array String)) → Dict String (Array String) ←\n\
    \   if n = 0 then d else grouped(n - 1, insert(d, \"a\", [..getOr(get(d, \"a\"), []), \"x\"]))\n\
     main(input: String) → String ← f\"{length(getOr(grouped(100000, Dict.from([]))[\"a\"], []))}\"\n"
  in
  match mistakes "large.tes" text with
  | Error found -> check "an append to a list that a Dict still holds" ~got:found ~wanted:"a good program"
  | Ok program ->
      native "large.tes" program main [ "" ] (fun o ->
          check "an append to a list that a Dict still holds does not copy it" ~got:(all show o) ~wanted:"100000(code 0)")

let holders () =
  let path = "holders.tes" in
  let text = Build.read_file path in
  match mistakes path text with
  | Error found -> check path ~got:found ~wanted:"a good program"
  | Ok program ->
      let form line = match String.split_on_char '"' line with [ "    "; form; _ ] -> Some form | _ -> None in
      let forms = List.filter_map form (String.split_on_char '\n' text) in
      let wanted form = if String.ends_with ~suffix:"Copies" form then "copies" else "in place" in
      let few form = form ^ " 20" in
      let answers = List.map (fun form -> Eval.run_main program (few form)) forms in
      let work text base =
        Build.link_text text base;
        let count form =
          let o = Build.execute ~input:(form ^ " 200") "/usr/bin/env" [ "TESSERA_CHECK=copies"; base ] in
          match String.split_on_char ' ' o.err with
          | [ n; "arrays"; "copied\n" ] when o.code = 0 -> if int_of_string n < 20 then "in place" else if int_of_string n >= 200 then "copies" else n ^ " copies"
          | _ -> show o
        in
        List.concat_map
          (fun form ->
            let input = few form in
            [ Build.execute ~input base []; Build.execute ~check:true ~input base []; { Eval.out = count form; err = ""; code = 0 } ])
          forms
      in
      native_job path program ~made:"main" Lower.run_lowered ~inputs:(this_file () :: List.map few forms) work
        (fun outcomes ->
          let all_wanted = List.concat (List.map2 (fun form answer -> [ show answer; show answer; wanted form ^ "(code 0)" ]) forms answers) in
          let names = List.concat_map (fun form -> [ form; form ^ ", checked"; form ^ ", counted" ]) forms in
          if List.length outcomes <> List.length names then check path ~got:(all show outcomes) ~wanted:"an answer for each form"
          else List.iteri (fun i o -> check (path ^ " " ^ List.nth names i) ~got:(show o) ~wanted:(List.nth all_wanted i)) outcomes)

(* A state that is handed along keeps no second holder of its arrays, so a step does not copy them (bn-2ya). The runtime counts the copies: exact on
   any machine, unlike instructions, which are an estimate for a program as short as this if several are counted at the same time. *)
let library_answers () =
  match mistakes "p.tes" "main(input: String) → String ← input\n" with
  | Error found -> check "library_answers" ~got:found ~wanted:"a good program"
  | Ok program -> check "each public function of the library for arrays, Dicts and Sets says what it writes again" ~got:(String.concat "\n" (Library_answers.missing program)) ~wanted:""

let () = part __FILE__ ~side:"small ones" (fun () -> library_answers (); large (); holders ())
