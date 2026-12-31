(* Is it true what tessera explain memory says? Programs run with the runtime that counts (made.ml), and each place in their machine code is compared.

     explained FILE [INPUT…]       this program, with these inputs, one after the other
     explained FILE -- WORDS       once, with these words, and what this program gets as input
     explained --random GENERATOR FIRST COUNT [handed]   programs of random_programs, given as texts by its `text SEED`, or those about functions that are handed on
     explained --loops FOLDER      all .tes files there; and does it say what stands in forms.txt and callers.txt, if they are there?

   A fault is: at a place that explain does not name, something was copied or made; or where it says always, not each time. Once for `main`, with all that
   it calls, and once for each function that ran, on its own: there `depends on the caller` is enough. Each time the runtime also says from which line of that
   function it came to the place, and what explain says of this line has to be so. And what it says of those who call a function has to be what it says if one
   asks for them, which is compared with the runtime as well. *)
open Tessera

let failed = ref 0
let programs = ref 0
let places = ref 0 (* that were compared, of those that ran *)
let copying = ref 0 (* of these, where something was copied *)
let all_ways = ref false (* these programs are written so that everything in them runs *)
let lines = ref 0 (* places, each with the line of the function that was asked for *)
let every = ref 0 (* pairs of a place and a line, when every line is asked for *)
let called = ref 0 (* what is said of one who calls a function, and was compared *)
let said = Hashtbl.create 8 (* how many rows have which word *)

let fail name format = Printf.ksprintf (fun text -> incr failed; if !failed <= 12 || Sys.getenv_opt "ALL" <> None then Printf.printf "FAILED %s: %s\n%!" name text) format
let without_numbers name = Str.global_replace (Str.regexp " #[0-9]+") "" name

(* Added up by function, operation and place: how often it ran, what was copied, what was made. `counts`: only these places. *)
let counted ?(counts = fun _ -> true) runs =
  let all = Hashtbl.create 256 in
  let add (site : Made.site) =
    let key = (without_numbers site.site.func, site.site.op, site.site.mark.pos) in
    let runs, copies, made, appended = Option.value (Hashtbl.find_opt all key) ~default:(0, 0, 0, 0) in
    Hashtbl.replace all key (runs + site.runs, copies + site.copies, made + Array.fold_left ( + ) 0 site.made, appended + site.appended)
  in
  List.iter (fun (found : Made.counts) -> List.iter (fun (site : Made.site) -> if counts site then add site) found.sites) runs;
  all

(* In a copy for a known function (src/known.ml) stands what the caller has handed in. That is its own affair: whoever asks for this function alone does not hear of it. *)
let is_own (answer : Explain.answer) id (site : Made.site) =
  let calls_what_it_gets = lazy (List.exists (fun (found : Explain.found) -> found.site.why = "called" && found.said <> None) answer.all) in
  let mark = site.site.mark in
  let at = if Explain.is_library mark.pos then mark.by else mark.pos in
  Explain.is_library at || at.line = 0 || answer.t.told.around at = Some id || not (Lazy.force calls_what_it_gets)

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
      let here =
        match Hashtbl.find_opt told key with
        | Some here -> here
        (* In a copy of this function `map` stands in the place of its call, and in the function itself it does not. Then explain finds the place in `map`. *)
        | None when Explain.is_library pos -> Hashtbl.fold (fun (_, other, at) said all -> if other = op && at = pos then said @ all else all) told []
        | None -> []
      in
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

(* The same for each line of the function that was asked for, from runs that were asked for it. *)
let compare_lines name (runs : Made.counts list) (answer : Explain.answer) =
  let counts = Hashtbl.create 64 and told = Hashtbl.create 64 in
  let add ({ at = site; line; runs; copies; made; appended; _ } : Made.line) =
    let key = (without_numbers site.func, site.op, site.mark.pos, line) in
    let a, b, c, d = Option.value (Hashtbl.find_opt counts key) ~default:(0, 0, 0, 0) in
    Hashtbl.replace counts key (a + runs, b + copies, c + made, d + appended)
  in
  List.iter (fun (found : Made.counts) -> List.iter add found.lines) runs;
  List.iter (fun (found : Explain.found) -> Hashtbl.add told (without_numbers found.inside, found.site.op, found.site.pos, found.row_line) found) answer.all;
  (* There a function is called that was handed in: what it does is its own affair. *)
  let is_called line = List.exists (fun (found : Explain.found) -> found.row_line = line && found.site.why = "called" && found.said <> None) answer.all in
  let one ((func, op, (pos : Syntax.pos), (line : Syntax.pos)) as key) (runs, copies, made, appended) =
    incr lines;
    let here =
      match Hashtbl.find_all told key with
      (* As in compare_one: there it stands in the place of a call, and here it does not. *)
      | [] when Explain.is_library pos -> Hashtbl.fold (fun (_, other, at, row) found all -> if other = op && at = pos && row = line then found :: all else all) told []
      | here -> here
    in
    let of_ about = List.filter (fun (found : Explain.found) -> found.site.about = about) here in
    let is_said about = is_called line || List.exists (fun (found : Explain.found) -> found.said <> None && not (about = Explain.Copies && found.said = Some No_items)) (of_ about) in
    let always about = of_ about <> [] && List.for_all (fun (found : Explain.found) -> found.said = Some Explain.Always && found.site.why <> "first") (of_ about) in
    let where = Printf.sprintf "%s, asked for %s, line %d:%d: %s in %s, line %d:%d" name answer.id line.line line.col op func pos.line pos.col in
    if copies > 0 && not (is_said Copies) then fail where "%d copies in %d runs, and explain names none in this line" copies runs;
    (* What stands in the answer: "always", if that is so on one of the ways from this line to the place. Then it has to copy there at least once, if all ways are
       taken. In drawn programs many are not, which nobody can tell from the counts. *)
    let one_says_always = List.exists (fun (found : Explain.found) -> found.said = Some Explain.Always && found.site.why <> "first") (of_ Copies) in
    if !all_ways && runs > 0 && copies = 0 && one_says_always then fail where "always a copy, it says of this line, but there was none in %d runs" runs;
    if copies < runs && always Copies then fail where "always a copy in this line, it says, but there were %d in %d runs" copies runs;
    if appended > 0 && not (is_said Again) then fail where "all items written again %d times in %d runs, and explain does not say so of this line" appended runs;
    if appended < runs && op = "Array_append" && always Again then fail where "always all items again in this line, it says, but it was so %d times in %d runs" appended runs;
    (* Without a run it was made by the runtime, which has no place of its own (reads a file, …). *)
    if made > 0 && runs > 0 && not (is_said New || is_said Copies) then fail where "made %d in %d runs, and explain names nothing new in this line" made runs;
    if made < runs && always New && op <> "fs_loaded" then fail where "always new memory in this line, it says, but it was made %d times in %d runs" made runs
  in
  Hashtbl.iter one counts

(* Every line of the program at once, as tessera explain memory FILE -- WORDS counts: nothing may be lost on the way to the lines, and what is made in a line of the
   program itself has to stand in that line. *)
let compare_every name (found : Made.counts) =
  let sums = Hashtbl.create 64 in
  let add (one : Made.line) =
    let made, copies, bytes = Option.value (Hashtbl.find_opt sums one.at) ~default:(0, 0, 0) in
    Hashtbl.replace sums one.at (made + one.made, copies + one.copies, bytes + one.bytes);
    let of_program (pos : Syntax.pos) = not (Explain.is_library pos) && Explain.around found.program pos <> None in
    let own = if of_program one.at.mark.pos then Some one.at.mark.pos else if of_program one.at.mark.by then Some one.at.mark.by else None in
    (* Without a run the runtime made it, while this was the last site. *)
    Option.iter (fun (pos : Syntax.pos) -> if one.runs > 0 && pos <> one.line then fail name "%s in line %d:%d is counted for line %d:%d" one.at.op pos.line pos.col one.line.line one.line.col) own;
    if one.line.line = 0 && one.at.func <> Core.entry && one.bytes > 0 then fail name "%d bytes of %s in %s belong to no line" one.bytes one.at.op one.at.func
  in
  List.iter add found.lines;
  let all = Array.fold_left ( + ) 0 in
  (* Several can look the same. *)
  let whole = Hashtbl.create 64 in
  let add (site : Made.site) =
    let made, copies, bytes, resized = Option.value (Hashtbl.find_opt whole site.site) ~default:(0, 0, 0, 0) in
    Hashtbl.replace whole site.site (made + all site.made, copies + site.copies, bytes + all site.bytes, resized + site.resized)
  in
  List.iter add found.sites;
  let one (site : Clif.site) (made', copies', bytes', resized) =
    let made, copies, bytes = Option.value (Hashtbl.find_opt sums site) ~default:(0, 0, 0) in
    if made <> made' || copies <> copies' then fail name "%s in %s: %d made and %d copied, but %d and %d for its lines" site.op site.func made' copies' made copies;
    (* An array that the system made larger has no memory of its own for that. *)
    if bytes < bytes' || (resized = 0 && bytes > bytes') then fail name "%s in %s: %d bytes, but %d for its lines" site.op site.func bytes' bytes
  in
  Hashtbl.iter one whole;
  every := !every + List.length found.lines

(* Nobody else holds it: then the one who calls has no row for this place, and if that is so of all who call, nothing was copied there. It copies: then there is a
   row that says always. Only for places in the function itself: others may be reached in more ways. *)
let compare_callers name counts (program : Typed.program) (asked : Explain.answer) =
  let copies = List.filter (fun (row : Explain.row) -> row.what = Copies && row.known <> No_items) asked.rows in
  let place (row : Explain.row) = Option.value row.place ~default:(asked.id, row.line) in
  let depends = List.filter (fun (row : Explain.row) -> row.known = Caller) copies in
  let clear = List.filter (fun (row : Explain.row) -> row.place = None) depends in
  let one (caller : Explain.caller) =
    let there () =
      let is_it (row : Explain.row) = row.what = Copies && row.known <> No_items && row.line = caller.at && List.exists (fun other -> Some (place other) = row.place) clear in
      List.filter is_it (Explain.memory program caller.by).rows
    in
    match caller.says with
    | Nobody when there () <> [] -> fail name "%s, called from %s in line %d: nobody else holds it, but asked for by itself that one copies there" asked.id caller.by caller.at.line
    | Copied (Always, _) when List.length clear = List.length depends && not (List.exists (fun (row : Explain.row) -> row.known = Always) (there ())) ->
        fail name "%s, called from %s in line %d: copies, but asked for by itself that one does not say so" asked.id caller.by caller.at.line
    | Nobody | Copied _ -> incr called
    | Once | Too_large_to_say -> ()
  in
  match Explain.callers program asked with
  | all ->
      List.iter one all;
      if all <> [] && List.for_all (fun (caller : Explain.caller) -> caller.says = Nobody) all then
        let look (func, _, pos) (_, copied, _, _) =
          if func = asked.func.name && copied > 0 && List.exists (fun (row : Explain.row) -> row.line = pos) clear then
            fail name "%s: nobody who calls it holds the array, but in line %d it was copied %d times" asked.id pos.Syntax.line copied
        in
        Hashtbl.iter look counts
  | exception problem -> fail name "who calls %s: %s" asked.id (Printexc.to_string problem)

(* What explain says of this function. The small programs take hundredths of a second of CPU, and the largest one here less than one: whoever needs so much more does not come to
   an end. *)
exception Endless

let memory program id =
  let time seconds = ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = seconds }) in
  Sys.set_signal Sys.sigvtalrm (Signal_handle (fun _ -> raise Endless));
  time (if !all_ways then 1.0 else 10.0);
  Fun.protect ~finally:(fun () -> time 0.0) (fun () -> Explain.memory program id)

(* Has this function copies in the program, for functions that are known (src/known.ml)? Explain says what the function itself does, and a copy may save an object, or hold what a
   caller handed in. Of the programs that are all about this, only `main` is compared then: that takes in the copies. The others stay as they are: there nothing differs. *)
let only_without_copies = ref false
let left_out = ref 0
let has_copies (answer : Explain.answer) = Hashtbl.fold (fun name _ found -> found || (Core.original name = answer.func.name && name <> answer.func.name)) answer.t.functions false

let judge ?(words = []) ?title path text inputs =
  let name = Option.value title ~default:path in
  match Files.program ~read:Build.try_read path text with
  | Error ((pos, why) :: _), _ | (exception Syntax.Mistake (pos, why)) -> fail name "line %d: %s" pos.line why
  | Error [], _ -> assert false
  | Ok program, _ -> (
      incr programs;
      let run, away = Made.counter ~told:(Explain.told_of program) program in
      Fun.protect ~finally:away @@ fun () ->
      let ran_to_the_end only asked =
        List.filter_map (fun input -> match run ~asked input words with found, _, (result : Eval.outcome) -> if only && result.code = 101 then None else Some found | exception Made.Stopped _ -> None) inputs
      in
      (* What the message of a stop needs, explain leaves out. *)
      let ran_for = ran_to_the_end true in
      let runs = ran_for (Made.Of "main") in
      List.iter (compare_every name) (ran_to_the_end false Made.Every);
      let counts = counted runs in
      let ran = Hashtbl.create 64 in
      Hashtbl.iter (fun (func, _, _) (runs, _, _, _) -> if runs > 0 then Hashtbl.replace ran func ()) counts;
      match memory program "main" with
      | exception problem -> fail name "%s" (Printexc.to_string problem)
      | answer ->
          known answer.rows;
          compare_one name counts answer ~only:(fun _ -> true);
          compare_lines name runs answer;
          let own id (f : Typed.func) = if not (Explain.is_library f.at || f.body = None || id = "main" || f.types <> []) && Hashtbl.mem ran id then
            match memory program id with
            | exception problem -> fail name "%s: %s" id (Printexc.to_string problem)
            | answer when !only_without_copies && has_copies answer -> incr left_out
            | answer ->
                known answer.rows;
                let inside = answer.func.name in
                compare_one name (counted ~counts:(is_own answer id) runs) answer ~only:(fun func -> func = inside);
                compare_lines name (ran_for (Made.Of id)) answer;
                compare_callers name counts program answer
          in
          Hashtbl.iter own (Hashtbl.copy program.functions))

let forms = [ "whole"; "guard"; "row"; "failing"; "fromStart"; "steps"; "swapped"; "over"; "round"; "ahead"; "fromEmpty"; "middle"; "relatives"; "flat"; "twoOf"; "states"; "turning"; "lastOne"; "summed"; "rounds"; "main"; "hole"; "map"; "nothingLikeIt" ]

(* Its very words, for the forms in which programs copy. Not in the usual suite, which has no room for it: 200 M instructions. And what it says of the library. *)
let words folder (file, names) =
  (* `loop` in ways.tes would get a copy for each of its thirteen functions. A function that is too large for that has none. *)
  let before = !Known.on in
  if file = "ways" then Known.on := false;
  Fun.protect ~finally:(fun () -> Known.on := before) @@ fun () ->
  let path = Filename.concat folder (file ^ ".tes") and wanted = Filename.concat folder (file ^ ".txt") in
  if Sys.file_exists wanted then
    let text = Build.read_file path in
    match Files.program ~read:Build.try_read path text with
    | Error _, _ -> () (* `judge` says so *)
    | Ok program, _ ->
        List.iter (fun wrong -> fail "library" "%s" wrong) (Library_answers.judged program);
        let texts = [ (path, text) ] in
        let said name =
          match Explain.memory program (Explain.wanted program name) with
          | answer when file = "callers" ->
              let callers = Explain.callers ?most:(if name = "twice" then Some 3 else None) program answer in
              if name = "process" then Explain.json ~callers ~texts answer else Explain.show ~callers ~texts answer
          | answer -> if name = "swapped" then Explain.json ~texts answer else if name = "middle" then Explain.show ~most_unknown:0 ~texts answer else Explain.show ~texts answer
          | exception Explain.Not_there why -> why ^ "\n"
        in
        let got = String.concat "" (List.map said names) in
        let rec first n = function a :: x, b :: y when a = b -> first (n + 1) (x, y) | a, b -> (n, List.nth_opt a 0, List.nth_opt b 0) in
        if got <> Build.read_file wanted then (
          let line, now, before = first 1 (String.split_on_char '\n' got, String.split_on_char '\n' (Build.read_file wanted)) in
          let shown = Option.value ~default:"nothing" in
          fail wanted "line %d is now %s\n  and was %s\n  EXPLAINED_WORDS=write writes them down anew" line (shown now) (shown before);
          if Sys.getenv_opt "EXPLAINED_WORDS" = Some "write" then Build.write_file wanted got)

(* In a program with more than a thousand functions only three ways are told apart. *)
let large () =
  (* The copies for known functions would tell them apart. *)
  Known.on := false;
  Fun.protect ~finally:(fun () -> Known.on := true) @@ fun () ->
  let functions = List.init 1100 (fun i -> Printf.sprintf "f%d(n: I64) → I64 ← if n < 1 then %d else f%d(n - 1)\n" i i i) in
  let sums = List.init 11 (fun i -> Printf.sprintf "  s%d ← %s\n" i (String.concat " + " (List.init 100 (fun j -> Printf.sprintf "f%d(n)" ((100 * i) + j))))) in
  let text =
    "loop(xs: Array I64, n: I64, step: (Array I64, I64) → Array I64) → Array I64 ← if n = 0 then xs else loop(step(xs, n), n - 1, step)\n\
     put(xs: Array I64, i: I64, down: I64) → Array I64 ← if down > 0 then put(xs, i, down - 1) else must(set(xs, 0, i))\n\
     again(xs: Array I64, i: I64) → Array I64 ←\n  ys ← put(xs, i, 1)\n  must(set(ys, 1, sum(xs)))\n\
     two(xs: Array I64, i: I64) → Array I64 ← put(xs, 2 × i, 1)\nthree(xs: Array I64, i: I64) → Array I64 ← put(xs, 3 × i, 1)\nfour(xs: Array I64, i: I64) → Array I64 ← put(xs, 4 × i, 1)\n"
    ^ String.concat "" functions ^ "sums(n: I64) → I64 ←\n" ^ String.concat "" sums ^ "  " ^ String.concat " + " (List.init 11 (Printf.sprintf "s%d"))
    ^ "\nmain(input: String) → String ←\n  n ← sums(length(input))\n  a ← loop([n, 1], 3, two)\n  b ← loop([n, 2], 3, three)\n  c ← loop([n, 3], 3, four)\n  d ← loop([n, 4], 3, again)\n  f\"{a} {b} {c} {d}\"\n"
  in
  let name = "a program with 1,100 functions" in
  match Files.program ~read:Build.try_read "large.tes" text with
  | Error _, _ -> fail name "is refused"
  | Ok program, _ ->
      let run, away = Made.counter ~told:(Explain.told_of program) program in
      let counts, _, _ = Fun.protect ~finally:away (fun () -> run ~asked:(Made.Of "main") "abc" []) in
      let answer = Explain.memory program "main" in
      compare_lines name [ counts ] answer;
      let in_put = List.filter (fun (row : Explain.row) -> row.what = Copies && row.known <> No_items && match row.place with Some ("put", _) -> true | _ -> false) answer.rows in
      let mixed = List.filter (fun (row : Explain.row) -> row.known = Unknown && List.exists (String.starts_with ~prefix:"called in too many ways to tell apart: ask for ") row.reasons) in_put in
      if mixed = [] then fail name "no line says that it is called in too many ways, of %d" (List.length in_put)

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
  Printf.printf "explained: %d programs, %d places compared, %d of them copy, %d with their lines, %d for every line, %d callers, %d faults\n" !programs !places !copying !lines !every !called !failed;
  if !left_out > 0 then Printf.printf "  %d functions have copies, so they count only for main\n" !left_out;
  if !places = 0 then fail "nothing" "was compared";
  line Copies "copies";
  line Again "all items again";
  line New "new memory";
  if !failed > 0 then exit 1

let () =
  Fun.protect ~finally:(fun () -> ()) (fun () ->
      match List.tl (Array.to_list Sys.argv) with
      | "--random" :: generator :: first :: count :: kind ->
          only_without_copies := kind <> [];
          (* As in random_programs: nobody asks for these again. *)
          if Sys.getenv_opt "TESSERA_KEEP_CODE" = None then Unix.putenv "TESSERA_KEEP_CODE" "old";
          let first = int_of_string first in
          for seed = first to first + int_of_string count - 1 do
            let from = Unix.open_process_in (String.concat " " (Filename.quote generator :: kind @ [ "text"; string_of_int seed ])) in
            let text = In_channel.input_all from in
            ignore (Unix.close_process_in from);
            judge (String.concat " " ("random" :: kind @ [ string_of_int seed ])) text (List.init 32 string_of_int)
          done
      | [ "--loops"; folder ] ->
          all_ways := Filename.basename folder = "explained";
          only_without_copies := not !all_ways;
          List.iter (words folder) [ ("forms", forms); ("callers", [ "bump"; "twice"; "process"; "marked"; "raised"; "filled" ]); ("ways", [ "main"; "again" ]) ];
          if !all_ways then large ();
          Array.iter (fun file -> if Filename.check_suffix file ".tes" then let path = Filename.concat folder file in judge path (Build.read_file path) [ "0"; "7"; "40" ]) (Sys.readdir folder);
          (* The drawn ones once more with calls through values: a copy knows the function, so what is said of one that nobody knows would be seen by nobody. *)
          if !all_ways then (
            Known.on := false;
            List.iter (fun file -> let path = Filename.concat folder file in judge ~title:(path ^ ", no function known") path (Build.read_file path) [ "0"; "7"; "40" ]) [ "drawn1.tes"; "drawn2.tes"; "drawn3.tes" ];
            Known.on := true)
      | file :: "--" :: words -> judge ~words file (Build.read_file file) [ (if Unix.isatty Unix.stdin then "" else In_channel.input_all stdin) ]
      | file :: inputs -> all_ways := Filename.basename file = "holders.tes"; judge file (Build.read_file file) (if inputs = [] then [ "" ] else inputs)
      | [] -> prerr_endline "explained FILE [INPUT…]"; exit 2);
  result ()
