(* Does the disk in memory that tests have answer like the real one? outside.tes with these words tries everything that needs no links and no permissions:
   `everywhere` in a fixed order, `steps SEED` by chance. Its main uses the real disk, in an empty folder; the same functions run in tests too.

   The suite does two (both_disks.txt), and ./check disks SEED COUNT as many as you like. *)
open Tessera

let path = "outside.tes"

(* Each of these runs of `main` in a new, empty folder. *)
let on_real_disk where run words =
  Unix.mkdir where 0o755;
  let before = Sys.getcwd () in
  Sys.chdir where;
  Fun.protect
    ~finally:(fun () ->
      Sys.chdir before;
      let rec remove path =
        if (Unix.lstat path).st_kind = S_DIR then (Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path) else Unix.unlink path
      in
      remove where)
    (fun () -> run words)

let said (o : Eval.outcome) = if o.code = 0 then o.out else Printf.sprintf "%s%s(code %d)\n" o.out o.err o.code

(* The program with a test for each of these runs, which wants to hear what the real disk said. *)
let with_tests text answers =
  let one (words, answer) =
    let call = match words with [ "steps"; seed ] -> Printf.sprintf "steps(%s)" seed | _ -> "everywhere()" in
    (* One text: an assertion for each line made the suite 1.5 G instructions slower. *)
    Printf.sprintf "\ntest \"%s\"\n  assert join([..%s, \"\"], \"\\n\") = %s\n" (String.concat " " words) call (Str.global_replace (Str.regexp_string "\000") "\\\\0" (Place.quoted answer))
  in
  text ^ String.concat "" (List.map one answers)

(* What stands on the real disk is not there in a test, by whatever name. `own`: a folder in which before.tes stands. *)
let not_the_real_one own =
  let named name = Place.quoted name in
  let not_there name = Printf.sprintf "  assert std.fs.info(%s) = Ok(None)\n  assert ¬isOk(std.fs.readText(%s)) ∧ ¬isOk(std.fs.list(%s))\n" (named name) (named name) (named name) in
  "\ntest \"not the real disk\"\n"
  ^ String.concat "" (List.map not_there [ own; own ^ "/before.tes"; "/" ^ own ^ "//before.tes"; "outside.tes"; "../test/outside.tes"; "/etc/passwd"; "/dev/null"; "/proc/self/environ" ])
  ^ Printf.sprintf "  assert ¬isOk(std.fs.removeAll(%s)) ∧ ¬isOk(std.fs.remove(%s))\n" (named own) (named (own ^ "/before.tes"))
  ^ Printf.sprintf "  assert isOk(std.fs.createDir(%s)) ∧ isOk(std.fs.writeText(%s, \"other\")) ∧ isOk(std.fs.append(%s, \"\"))\n" (named own) (named (own ^ "/before.tes")) (named (own ^ "/new"))
  ^ Printf.sprintf "  assert std.fs.rename(%s, \"/away\") = Ok(()) ∧ std.fs.removeAll(\"/away\") = Ok(())\n" (named own)

let wanted count =
  "FAILED \"stops with an open file that has no name any more\"\n  stopped: line LINE: index 1 is out of bounds, the length is 1\n\
   FAILED \"what fails is worked out once\"\n  line LINE: this does not hold: 3.0 = 9.0 ± 0.5\nFAILED \"stops with something on the disk\"\n  stopped: line LINE: index 2 is out of bounds, the length is 1\n\
   FAILED \"smaller values start with an empty disk too\"\n  line LINE: this does not hold\n  with n = 0\n"
  ^ Printf.sprintf "%d tests run, 4 failed\n(code 1)" count

let without_lines text = Str.global_replace (Str.regexp "line [0-9]+:") "line LINE:" text

(* Whoever asks the system past Disk would do that in tests too. *)
let past_disk ~read =
  let words pattern text =
    let rec go from found = match Str.search_forward (Str.regexp pattern) text from with i -> go (i + 1) (Str.matched_group 1 text :: found) | exception Not_found -> found in
    List.sort_uniq compare (go 0 [])
  in
  let rust name = name ^ ": " ^ String.concat " " (words "libc::\\([a-z_]+\\)(" (read ("../backend/runtime/src/" ^ name))) in
  let ocaml = "outside.ml: " ^ String.concat " " (words "\\(\\(Unix\\|Sys\\|In_channel\\|Out_channel\\)\\.\\(LargeFile\\.\\)?[a-z_]+\\)" (read "../src/outside.ml")) in
  String.concat "\n" [ rust "files.rs"; rust "changes.rs"; rust "streams.rs"; ocaml ]

let allowed =
  "files.rs: __errno_location free getenv malloc realloc strlen\nchanges.rs: __errno_location free getpid malloc snprintf strlen\nstreams.rs: close free malloc memchr realloc\n\
   outside.ml: Sys.getenv_opt Sys.set_signal Sys.signal Sys.sigpipe Sys.sigxfsz Unix.LargeFile.stats Unix.error_message Unix.getpid Unix.stderr Unix.stdout"

(* both_disks.txt: === and the words, and below that the answer, with \0 for the byte. *)
let to_text answers = Str.global_replace (Str.regexp_string "\000") "\\\\0" @@ String.concat "" (List.map (fun (words, answer) -> Printf.sprintf "=== %s\n%s" (String.concat " " words) answer) answers)

let of_text text =
  let one part = let i = String.index part '\n' in (String.split_on_char ' ' (String.sub part 0 i), String.sub part (i + 1) (String.length part - i - 1)) in
  List.map one (List.tl (Str.split_delim (Str.regexp "^=== ") (Str.global_replace (Str.regexp_string "\\0") "\000" text)))
