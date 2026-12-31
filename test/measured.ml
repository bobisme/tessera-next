(* `tessera explain memory FILE -- WORDS` from outside: its words for the programs of measured/, and that a program that it runs behaves as with `tessera run`, however it ends.
   In ./check all, since it needs the runtime that counts. MEASURED_WORDS=write writes the .txt files anew. What the numbers are worth: explained.ml, compare_every. *)
open Tessera

let failed = ref false
let fail name format = Printf.ksprintf (fun text -> failed := true; Printf.printf "FAILED %s: %s\n%!" name text) format
let same name ~got ~wanted = if got <> wanted then fail name "\n  got    %s\n  wanted %s" (String.escaped got) (String.escaped wanted)
let compiler = List.find Sys.file_exists [ "../bin/main.exe"; "../_build/default/bin/main.exe" ] (* the second one by hand, from test/ *)
let has text part = match Str.search_forward (Str.regexp_string part) text 0 with _ -> true | exception Not_found -> false

(* The words are kept, and the program does the same as with `tessera run`. *)
let program ?(options = []) ?(words = []) ?(input = "") ~into name =
  let path = "measured/" ^ name ^ ".tes" and wanted = "measured/" ^ into in
  let run = Build.execute ~input compiler ("run" :: path :: "--" :: words) in
  let counted = Build.execute ~input compiler (("explain" :: "memory" :: path :: options) @ ("--" :: words)) in
  same (into ^ ", what it prints") ~got:counted.out ~wanted:run.out;
  same (into ^ ", its code") ~got:(string_of_int counted.code) ~wanted:(string_of_int run.code);
  if not (String.starts_with ~prefix:(run.err ^ "\n") counted.err) then fail into "its errors %S are not in front of %S" run.err counted.err
  else
    (* The lines of the library change with every other edit of it. *)
    let said = Str.global_replace (Str.regexp "library:[0-9]+") "library:N" @@ String.sub counted.err (String.length run.err + 1) (String.length counted.err - String.length run.err - 1) in
    let before = Result.value (Build.try_read wanted) ~default:"" in
    if said <> before then (
      if Sys.getenv_opt "MEASURED_WORDS" = Some "write" then Build.write_file wanted said;
      fail into "it says now\n%s  and said\n%s  MEASURED_WORDS=write writes it down anew" said before)

(* Starts it, waits until the program has printed a line, and then does this to it. *)
let ended ?(ignored = false) name act wanted check =
  let out, into_out = Unix.pipe ~cloexec:true () in
  let folder = Filename.temp_dir "tessera-measured" "" in
  let report = Filename.concat folder "report" in
  let nothing = Unix.openfile "/dev/null" [ Unix.O_RDWR ] 0 in
  if ignored then Sys.set_signal Sys.sigint Sys.Signal_ignore;
  let pid = Child.start compiler [| compiler; "explain"; "memory"; "measured/endless.tes"; "-o"; report; "--" |] (Unix.environment ()) nothing into_out nothing in
  if ignored then Sys.set_signal Sys.sigint Sys.Signal_default;
  Unix.close into_out;
  let line = Bytes.create 6 in
  let rec read n = if n < 6 then match Unix.read out line n (6 - n) with 0 -> () | more -> read (n + more) in
  read 0;
  same (name ^ ", its first line") ~got:(Bytes.to_string line) ~wanted:"ready\n";
  Unix.sleepf 0.1;
  act pid;
  let _, status = Unix.waitpid [] pid in
  (* The pipe is at its end only when nobody has it any more: the program is gone too. *)
  let left = match Unix.select [ out ] [] [] 5.0 with [], _, _ -> true | _ -> Unix.read out line 0 6 <> 0 in
  if left then fail name "the program still runs";
  if status <> wanted then fail name "it ended in another way";
  check name (Result.value (Build.try_read report) ~default:"");
  if Sys.file_exists report then Sys.remove report;
  Sys.rmdir folder;
  Unix.close out;
  Unix.close nothing

let counts_until who name text =
  if not (has text ("was ended by " ^ who ^ ": counts up to there")) then fail name "the counts do not say who ended it: %S" text;
  if not (has text "why measured/endless.tes:2 copies: tessera explain memory measured/endless.tes turn\n") then fail name "no copies in line 2: %S" text

(* The runtime that counts has to be of the same sources as the normal one. *)
let stale () =
  let backend = Lazy.force Build.backend in
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let folder = Filename.temp_dir "tessera-measured" "" in
  let ( / ) = Filename.concat in
  let counting = folder / "a" / "count" / "release" and normal = folder / "a" / "release" in
  Build.make_folder counting;
  Build.make_folder normal;
  let files = [ "tessera-object"; "tessera-runtime.o"; "tessera-libc.so"; "of" ] in
  List.iter (fun name -> Unix.symlink (absolute (backend / name)) (normal / name)) files;
  List.iter (fun name -> Unix.symlink (absolute (Filename.dirname backend / Counted.runtime_folder / name)) (counting / name)) [ "tessera-runtime.o"; "tessera-libc.so" ];
  Build.write_file (counting / "of") "another\n";
  let before = Sys.getenv_opt "TESSERA_BACKEND" in
  Unix.putenv "TESSERA_BACKEND" normal;
  let got = Build.execute compiler [ "explain"; "memory"; "measured/stops.tes"; "--" ] in
  Unix.putenv "TESSERA_BACKEND" (Option.value before ~default:backend);
  if got.code <> 1 || not (has got.err "does not belong to the runtime beside it") then fail "an old runtime that counts" "is taken: code %d, %s" got.code got.err;
  List.iter (fun name -> Sys.remove (normal / name)) files;
  List.iter (fun name -> Sys.remove (counting / name)) (List.tl files);
  List.iter Sys.rmdir [ counting; Filename.dirname counting; normal; folder / "a"; folder ]

(* SHA-256 without the instructions of the processor for it, which not all have: the runtime that counts can be told so. *)
let plain_digest () =
  Build.write_file "digest.tes"
    "main(input: String) → String ← join(map(0..<140, n ↦ must(std.hash.sha256(Stream.from([Bytes.from(take(toRunes(input), n) → String.from), Bytes.from(input)])))), \"\\n\")\n";
  let input = String.concat "" (List.init 300 (fun i -> String.make 1 (Char.chr (33 + (i * i mod 90))))) in
  let run plain = Unix.putenv "TESSERA_PLAIN_SHA" plain; Build.execute ~input compiler [ "explain"; "memory"; "digest.tes"; "--" ] in
  let got = run "1" in
  Sys.remove "digest.tes";
  let rec wanted n = if n = 140 then [] else Sha256.finish (Sha256.add "" (String.sub input 0 n ^ input)) :: wanted (n + 1) in
  if String.trim got.out <> String.concat "\n" (wanted 0) then fail "SHA-256 without the instructions for it" "is another one: %s%s" got.out got.err

(* What the guide shows of a run of its slow loop. *)
let guide () =
  let text = Build.read_file "../guide/WRITING.md" in
  let blocks = List.map (fun piece -> match Str.bounded_split_delim (Str.regexp "^```") piece 2 with block :: _ -> block | [] -> "") (List.tl (Str.split_delim (Str.regexp "^```tessera\n") text)) in
  let loop = Option.value (List.find_opt (String.starts_with ~prefix:"counts(xs: Array I64") blocks) ~default:"" in
  Build.write_file "slow.tes" (loop ^ "\nmain(input: String) → String ← f\"{sum(counts(map(lines(input), line ↦ length(line)), 1000))}\"\n");
  let got = Build.execute ~input:(String.concat "" (List.init 5000 (fun i -> String.make (i mod 40) 'x' ^ "\n"))) compiler [ "explain"; "memory"; "slow.tes"; "--" ] in
  Sys.remove "slow.tes";
  if not (has text ("```text" ^ got.err ^ "```\n")) then fail "guide/WRITING.md" "it does not show what a run of the slow loop says:%s" got.err

let () =
  (* Who starts this in the background of a script has them ignored, and that is passed on. *)
  List.iter (fun signal -> Sys.set_signal signal Sys.Signal_default) [ Sys.sigint; Sys.sigterm ];
  let input = "one two\nthree\nfour five six\n" in
  program "lines" ~into:"lines.txt" ~input ~words:[ "--all"; "x y" ];
  program "lines" ~into:"all.txt" ~options:[ "--all" ] ~input ~words:[ "--all"; "x y" ];
  program "lines" ~into:"json.txt" ~options:[ "--json" ] ~input;
  program "stops" ~into:"stops.txt" ~input:"abc";
  program "fails" ~into:"fails.txt";
  (* A report that finds no place is not lost: the run may have been long. /dev/full: there it shows only when the text is written out. *)
  List.iter
    (fun place ->
      let got = Build.execute compiler [ "explain"; "memory"; "measured/stops.tes"; "-o"; place; "--" ] in
      if not (has got.err "so the counts stand here" && has got.err "measured/stops.tes: copied") then fail ("-o " ^ place) "the counts are lost: %S" got.err)
    [ "/proc/nope/report"; "/dev/full" ];
  let kill signal pid = Unix.kill pid signal in
  (* Ctrl-C reaches both, tessera and the program. *)
  let both signal pid =
    let children = Result.value (Build.try_read (Printf.sprintf "/proc/%d/task/%d/children" pid pid)) ~default:"" in
    if String.trim children = "" then fail "Ctrl-C" "tessera has started nobody";
    List.iter (fun child -> if child <> "" then kill signal (int_of_string child)) (String.split_on_char ' ' (String.trim children));
    kill signal pid
  in
  ended "Ctrl-C" (both Sys.sigint) (Unix.WSIGNALED Sys.sigint) (counts_until "INT");
  ended "TERM" (kill Sys.sigterm) (Unix.WSIGNALED Sys.sigterm) (counts_until "TERM");
  ended "INT" (kill Sys.sigint) (Unix.WSIGNALED Sys.sigint) (counts_until "INT");
  ended "KILL" (kill Sys.sigkill) (Unix.WSIGNALED Sys.sigkill) (fun name text -> same name ~got:text ~wanted:"");
  ended ~ignored:true "INT that is ignored" (fun pid -> both Sys.sigint pid; Unix.sleepf 0.1; kill Sys.sigterm pid) (Unix.WSIGNALED Sys.sigterm) (counts_until "TERM");
  stale ();
  guide ();
  plain_digest ();
  if !failed then exit 1;
  print_endline "measured: 14 runs, all as they should be"
