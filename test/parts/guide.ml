(* guide/WRITING.md and guide.txt. *)

open Tessera
open Harness

(* The guide shows the whole language, and what is not built of it stands in its table. This holds both to the truth. A good program is: each block, or the rest of it without
   what is not built; each form of the text about lengths and limits; each result in the text and in the lists of the library. Each form on the left of the table is
   refused, and each one on the right stands in a program that works. shown.ml reads the guide, guide.txt has the programs that it cannot make by itself. *)
let guide () =
  let text = Build.read_file "../guide/WRITING.md" in
  let shown = Shown.read text in
  let entries = List.map Shown.entry (read_list "guide.txt") in
  let missing name got = check ("guide/WRITING.md and guide.txt: " ^ name) ~got:(String.concat "\n" got) ~wanted:"" in
  let left = List.concat_map fst shown.table and right = List.concat_map snd shown.table in
  let first lines = List.hd lines in
  let has_block (entry : Shown.entry) = List.exists (fun lines -> Some (first lines) = entry.block) shown.blocks in
  let of_block lines = List.filter (fun (e : Shown.entry) -> e.block = Some (first lines)) entries in
  let run name program ~wanted =
    let said () =
      match mistakes "p.tes" program with
      | Error found -> found
      | Ok program -> let o = Eval.run_tests program in if o.code = 0 then "good" else o.out ^ o.err
    in
    evaluated (fun () -> [ { Eval.out = said (); err = ""; code = 0 } ]) (fun outcomes -> check ("guide: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) ~wanted)
  in
  let not_there, there = List.partition (fun name -> List.mem ("std." ^ name) left) (Shown.modules text) in
  (* The program of an entry, with what the guide shows. *)
  let whole (entry : Shown.entry) =
    match List.find_opt (fun lines -> Some (first lines) = entry.block) shown.blocks with
    | Some lines when entry.rest ->
        let texts, single, entry = Shown.left_out entry in
        Shown.filled entry (Shown.program (Shown.without texts ~single lines))
    | Some lines -> Shown.filled entry (Shown.program lines)
    | None when entry.name = "the results in the text and in the lists" -> Shown.filled entry (String.concat "\n" (Shown.results shown ~modules:not_there))
    | None -> entry.program
  in
  missing "a block of guide.txt that the guide no longer shows" (List.filter_map (fun (e : Shown.entry) -> if e.block <> None && not (has_block e) then Some e.name else None) entries);
  let entries = List.map (fun entry -> (entry, whole entry)) (List.filter (fun (e : Shown.entry) -> e.block = None || has_block e) entries) in
  List.iter (fun ((e : Shown.entry), program) -> run e.name program ~wanted:e.wanted) entries;
  List.iter
    (fun lines ->
      match of_block lines with
      | [] -> run (first lines) (Shown.program lines) ~wanted:"good"
      | of_it ->
          (* A program that is written out has all lines of its block. *)
          let written (e : Shown.entry) = if e.rest || List.mem "…" (String.split_on_char '\n' e.program) then None else Some e.program in
          let gone = List.concat_map (fun program -> List.filter (fun line -> not (Shown.contains program (String.trim line))) lines) (List.filter_map written of_it) in
          missing ("lines of block " ^ first lines) gone)
    shown.blocks;
  let stands ~where form = List.exists (fun (e, program) -> where e && Shown.stands_in program form) entries in
  let gone ~where forms = List.filter (fun form -> not (stands ~where form)) forms in
  missing "a form with a length or a limit that stands in no program of guide.txt" (gone ~where:(fun _ -> true) (Shown.forms shown));
  let items (e : Shown.entry) = e.not_built in
  let all_items = List.concat_map (fun (e, _) -> items e) entries in
  let is_module form = List.exists (fun name -> form = "std." ^ name) not_there in
  List.iter (fun name -> run ("the module " ^ name) (Printf.sprintf "a ← std.%s.b\n" name) ~wanted:(Printf.sprintf "1:5: there is no module std.%s, or it is not built yet" name)) not_there;
  List.iter (fun name -> run ("the module " ^ name) (Printf.sprintf "a ← std.%s.b\n" name) ~wanted:(Printf.sprintf "1:5: there is no std.%s.b, or it is not built yet" name)) there;
  (* Whoever finds a name on the page takes it for one that there is. Each in a program of its own, since a mistake in how one is written hides the others. *)
  let names = List.filter (fun name -> not (is_module (String.concat "." (List.filteri (fun i _ -> i < 2) (String.split_on_char '.' name))))) (Shown.library_names text) in
  let is_there name =
    match mistakes "p.tes" (Printf.sprintf "f() → I64 ← %s\n" name) with
    | Ok _ -> true
    (* It is there, and is no I64. *)
    | Error said -> not (Shown.contains said "not built yet" || Shown.contains said "there is no" || Shown.contains said "expected a" || Shown.contains said "std stands only in front")
  in
  missing "shown as if it were there, but it is not built, and the table does not say so"
    (List.filter (fun name -> not (List.mem name left || is_there name)) names);
  missing "on the left of the table, but guide.txt has no program that is refused for it" (List.filter (fun form -> not (List.mem form all_items || is_module form)) left);
  missing "not built, but not on the left of the table" (List.filter (fun item -> not (List.mem item left)) all_items);
  missing "not built, but its program has not got it" (List.concat_map (fun (e, program) -> List.filter (fun item -> not (Shown.stands_in program item)) (items e)) entries);
  missing "said to be not built, but the program is refused for something else"
    (List.concat_map (fun ((e : Shown.entry), program) -> List.filter (fun item -> not (Shown.is_about item ~program e.wanted)) (items e)) entries);
  missing "said to be not built, and accepted" (List.filter_map (fun ((e : Shown.entry), _) -> if items e <> [] && e.wanted = "good" then Some e.name else None) entries);
  missing "refused as not built, but the table does not say so"
    (List.filter_map (fun ((e : Shown.entry), _) -> if items e = [] && Shown.contains e.wanted "not built yet" && not (Shown.contains e.wanted "there is no module") then Some e.name else None) entries);
  missing "on the right of the table, but in no program `until then`" (gone ~where:(fun (e : Shown.entry) -> e.until_then && e.wanted = "good") right);
  let blocks = List.map (fun lines -> String.concat "\n" lines ^ "\n") shown.blocks in
  let one name =
    let path = Printf.sprintf "../programs/%s/program.tes" name in
    let got = if List.mem (Build.read_file path) blocks then "in the guide" else "not in the guide" in
    check (path ^ " and guide/WRITING.md") ~got ~wanted:"in the guide"
  in
  List.iter one [ "birds"; "scores" ];
  (* What tessera explain memory says about the slow loop there, and that the advice helps. *)
  let explained text =
    match Files.program ~read:Build.try_read "slow.tes" text with
    | Ok program, _ -> Explain.show ~texts:[ ("slow.tes", text) ] (Explain.memory program "counts")
    | Error found, _ -> String.concat "\n" (List.map snd found)
  in
  let is_there = Shown.contains text in
  match List.find_opt (String.starts_with ~prefix:"counts(xs: Array I64") blocks with
  | None -> check "the slow loop in guide/WRITING.md" ~got:"not there" ~wanted:"there"
  | Some slow ->
      let said = explained slow in
      check "guide/WRITING.md shows what explain memory says" ~got:(if is_there ("```text\n" ^ said ^ "```\n") then "it does" else said) ~wanted:"it does";
      let better = "if seen[x] = 9 then seen else update(seen, x, k ↦ k + 1)" in
      let quick = List.hd (Str.split (Str.regexp_string "    more ←") slow) ^ "    " ^ better ^ ")\n" in
      let none = "copies: none" in
      let helps = is_there ("`" ^ better ^ "`") && is_there ("`" ^ none ^ "`") && List.mem ("  " ^ none) (String.split_on_char '\n' (explained quick)) in
      check "the advice about explain memory in guide/WRITING.md helps" ~got:(if helps then "yes" else explained quick) ~wanted:"yes"

let () = part __FILE__ ~side:"small ones" guide
