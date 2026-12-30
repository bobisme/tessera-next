(* Is it true what tessera explain memory says? Programs run with the runtime that counts (made.ml), and each place in their machine code is compared.

     explained FILE [INPUT…]       this program, with these inputs, one after the other
     explained FILE -- WORDS       once, with these words, and what this program gets as input
     explained --random FIRST COUNT   programs of random_programs, given as texts by its `text SEED`
     explained --loops FOLDER      all .tes files there; and does it say what stands in forms.txt, if that is there?

   A fault is: at a place that explain does not name, something was copied or made; or where it says always, not each time. Once for `main`, with all that
   it calls, and once for each function that ran, on its own: there `depends on the caller` is enough. *)
open Tessera

let failed = ref 0
let programs = ref 0
let places = ref 0 (* that were compared, of those that ran *)
let copying = ref 0 (* of these, where something was copied *)
let said = Hashtbl.create 8 (* how many rows have which word *)

let fail name format = Printf.ksprintf (fun text -> incr failed; if !failed <= 12 || Sys.getenv_opt "ALL" <> None then Printf.printf "FAILED %s: %s\n%!" name text) format
let without_numbers name = Str.global_replace (Str.regexp " #[0-9]+") "" name

(* Added up by function, operation and place: how often it ran, what was copied, what was made. *)
let counted runs =
  let all = Hashtbl.create 256 in
  let add (site : Made.site) =
    let key = (without_numbers site.site.func, site.site.op, site.site.mark.pos) in
    let runs, copies, made, appended = Option.value (Hashtbl.find_opt all key) ~default:(0, 0, 0, 0) in
    Hashtbl.replace all key (runs + site.runs, copies + site.copies, made + Array.fold_left ( + ) 0 site.made, appended + site.appended)
  in
  List.iter (fun (found : Made.counts) -> List.iter add found.sites) runs;
  all

(* What explain says of the same key, from all ways to it. *)
let told (answer : Explain.answer) =
  let all = Hashtbl.create 256 in
  let add (found : Explain.found) =
    let site = found.site in
    let key = (without_numbers found.inside, site.op, site.pos) in
    Hashtbl.replace all key ((site.about, found.said, site.why = "first") :: Option.value (Hashtbl.find_opt all key) ~default:[])
  in
  List.iter add answer.all;
  all

let known (rows : Explain.row list) = List.iter (fun (row : Explain.row) -> let key = (row.what, row.known) in Hashtbl.replace said key (1 + Option.value (Hashtbl.find_opt said key) ~default:0)) rows

let compare_one name counts (answer : Explain.answer) ~only =
  let told = told answer in
  let one ((func, op, (pos : Syntax.pos)) as key) (runs, copies, made, appended) =
    (* What runs around `main` is no function of the program. *)
    if only func && runs > 0 && func <> Core.entry then (
      incr places;
      if copies > 0 then incr copying;
      let here = Option.value (Hashtbl.find_opt told key) ~default:[] in
      let of_ about = List.filter (fun (other, _, _) -> other = about) here in
      (* `No_items` says that nothing is copied. *)
      let is_said about = List.exists (fun (_, said, _) -> said <> None && not (about = Explain.Copies && said = Some Explain.No_items)) (of_ about) in
      let always about = of_ about <> [] && List.for_all (fun (_, said, first) -> said = Some Explain.Always && not first) (of_ about) in
      let where = Printf.sprintf "%s, asked for %s: %s in %s, line %d:%d" name answer.id op func pos.line pos.col in
      if copies > 0 && not (is_said Copies) then fail where "%d copies in %d runs, and explain names none" copies runs;
      if appended > 0 && not (is_said Again) then fail where "all items written behind others %d times in %d runs, and explain does not say so" appended runs;
      if appended < runs && op = "Array_append" && always Again then fail where "always all items again, it says, but it was so %d times in %d runs" appended runs;
      if made > 0 && not (is_said New || is_said Copies) then fail where "made %d in %d runs, and explain names nothing new" made runs;
      if copies < runs && always Copies then fail where "always a copy, it says, but there were %d in %d runs" copies runs;
      (* The text of a file is made while it is read, in tes_fs_load. *)
      if made < runs && always New && op <> "fs_loaded" then fail where "always new memory, it says, but it was made %d times in %d runs" made runs)
  in
  Hashtbl.iter one counts

let judge ?(words = []) name text inputs =
  match Files.program ~read:Build.try_read name text with
  | Error ((pos, why) :: _), _ | (exception Syntax.Mistake (pos, why)) -> fail name "line %d: %s" pos.line why
  | Error [], _ -> assert false
  | Ok program, _ -> (
      incr programs;
      let run, away = Made.counter program in
      let runs = List.filter_map (fun input -> match run input words with found, _, _ -> Some found | exception Made.Stopped _ -> None) inputs in
      away ();
      let counts = counted runs in
      let ran = Hashtbl.create 64 in
      Hashtbl.iter (fun (func, _, _) (runs, _, _, _) -> if runs > 0 then Hashtbl.replace ran func ()) counts;
      match Explain.memory program "main" with
      | exception problem -> fail name "%s" (Printexc.to_string problem)
      | answer ->
          known answer.rows;
          compare_one name counts answer ~only:(fun _ -> true);
          let own id (f : Typed.func) = if not (Explain.is_library f.at || f.body = None || id = "main" || f.types <> []) && Hashtbl.mem ran id then
            match Explain.memory program id with
            | exception problem -> fail name "%s: %s" id (Printexc.to_string problem)
            | answer ->
                known answer.rows;
                let inside = answer.func.name in
                compare_one name counts answer ~only:(fun func -> func = inside)
          in
          Hashtbl.iter own (Hashtbl.copy program.functions))

(* Its very words, for the forms in which programs copy. Not in the usual suite, which has no room for it: 200 M instructions. And what it says of the library. *)
let words folder =
  let path = Filename.concat folder "forms.tes" and wanted = Filename.concat folder "forms.txt" in
  if Sys.file_exists wanted then
    let text = Build.read_file path in
    match Files.program ~read:Build.try_read path text with
    | Error _, _ -> () (* `judge` says so *)
    | Ok program, _ ->
        List.iter (fun wrong -> fail "library" "%s" wrong) (Library_answers.judged program);
        let texts = [ (path, text) ] in
        let said name =
          match Explain.memory program (Explain.wanted program name) with
          | answer -> if name = "swapped" then Explain.json ~texts answer else if name = "middle" then Explain.show ~most_unknown:0 ~texts answer else Explain.show ~texts answer
          | exception Explain.Not_there why -> why ^ "\n"
        in
        let got = String.concat "" (List.map said [ "whole"; "guard"; "row"; "failing"; "fromStart"; "steps"; "swapped"; "over"; "round"; "ahead"; "fromEmpty"; "middle"; "relatives"; "flat"; "pairs"; "states"; "turning"; "lastOne"; "summed"; "rounds"; "main"; "hole"; "map"; "nothingLikeIt" ]) in
        let rec first n = function a :: x, b :: y when a = b -> first (n + 1) (x, y) | a, b -> (n, List.nth_opt a 0, List.nth_opt b 0) in
        if got <> Build.read_file wanted then (
          let line, now, before = first 1 (String.split_on_char '\n' got, String.split_on_char '\n' (Build.read_file wanted)) in
          let shown = Option.value ~default:"nothing" in
          fail wanted "line %d is now %s\n  and was %s\n  EXPLAINED_WORDS=write writes them down anew" line (shown now) (shown before);
          if Sys.getenv_opt "EXPLAINED_WORDS" = Some "write" then Build.write_file wanted got)

let result () =
  let total about = Hashtbl.fold (fun (other, _) n all -> if other = about then all + n else all) said 0 in
  let line about title =
    let all = max 1 (total about) in
    let one (word, name) = match Hashtbl.find_opt said (about, word) with Some n -> Some (Printf.sprintf "%s %.1f%%" name (100. *. float n /. float all)) | None -> None in
    Printf.printf "  %s, %d rows: %s\n" title (total about)
      (String.concat ", "
         (List.filter_map one
            [ (Explain.Always, "always"); (Caller, "caller"); (Handed_function, "function handed in"); (Length_of, "length"); (Unknown, "unknown"); (No_items, "without items") ]))
  in
  Printf.printf "explained: %d programs, %d places compared, %d of them copy, %d faults\n" !programs !places !copying !failed;
  if !places = 0 then fail "nothing" "was compared";
  line Copies "copies";
  line Again "all items again";
  line New "new memory";
  if !failed > 0 then exit 1

let () =
  Fun.protect ~finally:(fun () -> ()) (fun () ->
      match List.tl (Array.to_list Sys.argv) with
      | "--random" :: generator :: first :: count :: _ ->
          let first = int_of_string first in
          for seed = first to first + int_of_string count - 1 do
            let from = Unix.open_process_in (Printf.sprintf "%s text %d" (Filename.quote generator) seed) in
            let text = In_channel.input_all from in
            ignore (Unix.close_process_in from);
            judge (Printf.sprintf "random %d" seed) text (List.init 32 string_of_int)
          done
      | [ "--loops"; folder ] ->
          words folder;
          Array.iter (fun file -> if Filename.check_suffix file ".tes" then let path = Filename.concat folder file in judge path (Build.read_file path) [ "0"; "7"; "40" ]) (Sys.readdir folder)
      | file :: "--" :: words -> judge ~words file (Build.read_file file) [ (if Unix.isatty Unix.stdin then "" else In_channel.input_all stdin) ]
      | file :: inputs -> judge file (Build.read_file file) (if inputs = [] then [ "" ] else inputs)
      | [] -> prerr_endline "explained FILE [INPUT…]"; exit 2);
  result ()
