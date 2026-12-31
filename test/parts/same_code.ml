(* Machine code that is kept for the next program: backend/object/src/kept.rs. *)

open Tessera
open Harness

let program =
  "type Shape ← Dot | Circle(F64) | Box(F64, F64)\narea(s: Shape) → F64 ← match s\n  Dot → 0.0\n  Circle(r) → r × r × 3.0\n  Box(wide, high) → wide × high - 0.5\n\
   main(input: String) → String ←\n  n ← length(input)\n  shapes ← [Shape.Dot, Shape.Circle(F64.from(n)), Shape.Box(2.0, 1.5)]\n  f\"{sum(map(shapes, area))} {n × 3 - 7} {sort([n, 2])}\"\n"

let text_of program = Clif.program (Lower.run program)

(* A small program. Function 0 calls two others and needs its own argument behind that. *)
let small ?(sign = "tail") ?(names = [ "u0:1"; "u0:2" ]) ?(data = "u1:0") ?(added = 5) () =
  let own n more = Printf.sprintf "function u0:%d(i64) -> i64 tail {\nblock0(v0: i64):\n    v1 = iconst.i64 %d\n    v2 = iadd v0, v1\n    return v2\n}\n\n" n more in
  Printf.sprintf
    "function local f#0\nfunction local a#1\nfunction local b#2\nfunction local s#3\ndata d0 0011223344556677\ndata d1 8899aabbccddeeff\ndata d2 0000000000000000\ndata d3 0000000000000001\ncode\n\
     function u0:0(i64) -> i64 tail {\n    gv0 = symbol colocated %s\n    sig0 = (i64) -> i64 %s\n    fn0 = colocated %s sig0\n    fn1 = colocated %s sig0\n\
     block0(v0: i64):\n    v1 = call fn0(v0)\n    v2 = call fn1(v1)\n    v3 = symbol_value.i64 gv0\n    v4 = isub v2, v3\n    v5 = iconst.i64 %d\n    v6 = iadd v4, v5\n    v7 = isub v6, v0\n    return v7\n}\n\n%s%s\
     function u0:3(i64) -> i64 system_v {\nblock0(v0: i64):\n    return v0\n}\n"
    data sign (List.nth names 0) (List.nth names 1) added (own 1 1) (own 2 2)

let work () =
  Unix.putenv "TESSERA_KEPT_CODE_SAYS" "1";
  let number = ref 0 in
  let fresh () = incr number; Filename.concat folder (Printf.sprintf "code-%d" !number) in
  (* Without anything that is kept; each text once. *)
  let made = Hashtbl.create 16 in
  let make text = match Hashtbl.find_opt made text with Some one -> one | None -> let one = Kept_code.make folder text in Hashtbl.replace made text one; one in
  let same name store text = check (name ^ ": the same object") ~got:(Option.value ~default:"" (Kept_code.difference ~without:(make text) ~store folder text)) ~wanted:"" in
  let found name ?with_ store text wanted =
    let made = Kept_code.make ~store ?with_ folder text in
    let found, all = Kept_code.kept made in
    check (name ^ ": how many were kept") ~got:(if made.code <> 0 then "refused" else if found = all then "all" else if found = 0 then "none" else string_of_int (all - found) ^ " made") ~wanted;
    check (name ^ ": what is made") ~got:(Digest.to_hex (Digest.string made.bytes)) ~wanted:(Digest.to_hex (Digest.string (make text).bytes))
  in
  match mistakes "kept.tes" program with
  | Error found -> check "a program with many forms" ~got:found ~wanted:"a good program"
  | Ok program ->
      let text = text_of program in
      let store = fresh () in
      same "nothing kept" store text;
      found "all kept" store text "all";
      (* A writer that is started otherwise. *)
      let started name how =
        let path = Filename.concat folder name in
        Build.write_file path (Printf.sprintf "#!/bin/sh\n%s %s \"$@\"\n" how (Filename.quote (Kept_code.writer ())));
        Unix.chmod path 0o700;
        path
      in
      let hurried = started "hurried" "exec timeout 5" in
      (* How many were made anew: ./finish asks that. Everything the first time, nothing the next time, and what only another folder has does not count. *)
      let said = Filename.concat folder "made-anew" and counted = fresh () in
      let before = Option.value ~default:"" (Sys.getenv_opt Cost.made_file) in
      Unix.putenv Cost.made_file said;
      let count () = let n = if Sys.file_exists said then Cost.made_anew ~folder:counted (Build.read_file said) else 0 in (if Sys.file_exists said then Sys.remove said); string_of_int n in
      let first = ignore (Kept_code.make ~store:counted folder (small ())); count () in
      let again = ignore (Kept_code.make ~store:counted folder (small ())); count () in
      let edited = ignore (Kept_code.make ~store:counted folder (small ~added:6 ())); ignore (Kept_code.make ~store:(fresh ()) folder (small ())); count () in
      check "how many were made anew" ~got:(String.concat " " [ first; again; edited ]) ~wanted:"4 0 1";
      (* What was in the older file is written into the new one, and was not made. *)
      Sys.rename (Filename.concat counted "new") (Filename.concat counted "old");
      let from_old = ignore (Kept_code.make ~store:counted folder (small ())); count () in
      let locked = Unix.openfile (Filename.concat counted "lock") [ Unix.O_RDWR; Unix.O_CLOEXEC ] 0 in
      let is_locked = !Leftovers.try_lock locked = Ours in
      let nothing_kept = ignore (Kept_code.make ~store:counted ~with_:hurried folder (small ~added:7 ())); count () in
      Unix.close locked;
      check "how many were made anew: from the old file, and behind somebody else's lock" ~got:(Printf.sprintf "%s %b %s" from_old is_locked nothing_kept) ~wanted:"0 true 0";
      Unix.putenv "TESSERA_KEEP_CODE" "old";
      found "what is kept is used" counted (small ()) "all";
      found "and nothing new is kept" counted (small ~added:9 ()) "1 made";
      found "also the second time" counted (small ~added:9 ()) "1 made";
      Unix.putenv "TESSERA_KEEP_CODE" "";
      check "nor counted" ~got:(count ()) ~wanted:"0";
      check "the line about it" ~got:(Cost.made_line 0 ^ Cost.made_line 1 ^ Cost.made_line 7) ~wanted:"suite: 1 function got new machine code, kept for the next run\nsuite: 7 functions got new machine code, kept for the next run\n";
      Unix.putenv Cost.made_file before;
      let part name = Filename.concat store name in
      let good = Build.read_file (part "new") in
      found "other numbers" store (Kept_code.renumbered text) "1 made";
      check "few files" ~got:(String.concat " " (List.sort compare (Array.to_list (Sys.readdir store)))) ~wanted:"lock new";
      (* Each part of the key: two programs that differ only there, one after the other, both ways. *)
      let pair name other =
        let store = fresh () in
        same name store (small ()); same name store other; found (name ^ ", again") store other "all"; found (name ^ ", the first") store (small ()) "all";
        let store = fresh () in
        same name store other; same name store (small ())
      in
      pair "another number" (small ~added:6 ());
      pair "another signature of what it calls" (small ~sign:"system_v" ());
      (* Those two make the same code here. This one takes its argument in another register. Only Cranelift's own reader knows it, so it is not kept. *)
      let signs = fresh () in
      let reader = Option.value ~default:"" (Sys.getenv_opt "TESSERA_OWN_READER") in
      Unix.putenv "TESSERA_OWN_READER" "0";
      List.iter (fun sign -> same ("a call with " ^ sign) signs (small ~sign ())) [ "tail"; "windows_fastcall"; "tail" ];
      found "what only Cranelift's own reader can read" signs (small ~sign:"windows_fastcall" ()) "1 made";
      (* clif.ml calls no function so. *)
      let odd = "function local a#0\nfunction local b#1\ncode\nfunction u2:0(i64) -> i64 tail {\n    sig0 = (i64) -> i64 tail\n    fn0 = colocated u0:1 sig0\nblock0(v0: i64):\n    v1 = call fn0(v0)\n    return v1\n}\n" in
      same "a function in another space of names" signs odd;
      same "a function in another space of names, again" signs odd;
      Unix.putenv "TESSERA_OWN_READER" reader;
      pair "what it calls is called otherwise" (small ~sign:"system_v" ~names:[ "u0:3"; "u0:3" ] ());
      pair "two others in the other order" (small ~names:[ "u0:2"; "u0:1" ] ());
      pair "twice the same" (small ~names:[ "u0:1"; "u0:1" ] ());
      pair "itself" (small ~names:[ "u0:0"; "u0:1" ] ());
      pair "other data" (small ~data:"u1:3" ());
      pair "data with the number of a function" (small ~data:"u1:1" ());
      pair "data with the number of the function itself" (small ~names:[ "u0:0"; "u0:0" ] ~data:"u1:0" ());
      (* The address of a function and not of data. *)
      pair "a function in place of data" (small ~data:"u0:1" ());
      (* Another object writer, so another build ID: here only that is different. *)
      let writer = Build.read_file (Kept_code.writer ()) in
      let head = "\004\000\000\000\020\000\000\000\003\000\000\000GNU\000" in
      let other = Filename.concat folder "another-writer" in
      let at = Str.search_forward (Str.regexp_string head) (String.sub writer 0 4096) 0 + String.length head in
      Build.write_file other (Kept_code.replaced writer (at + 19, at + 20) (if writer.[at + 19] = 'x' then "y" else "x"));
      Unix.chmod other 0o700;
      found "another object writer" ~with_:other store text "none";
      found "the first one again" store text "all";
      (* Damage. *)
      let start = 4096 + (32768 * 256) in
      let with_new name bytes wanted = Build.write_file (part "new") bytes; found name store text wanted; found (name ^ ", repaired") store text "all" in
      with_new "cut off in front" (String.sub good 0 1000) "none";
      with_new "cut off behind the slots" (String.sub good 0 start) "none";
      with_new "empty" "" "none";
      with_new "a foreign file" (String.make 5000 'x') "none";
      with_new "a foreign file of the same size" (String.make (String.length good) 'x') "none";
      let broken = Bytes.of_string good in
      for i = start / 16 to (String.length good / 16) - 1 do Bytes.set broken (i * 16) (Char.chr (Char.code good.[i * 16] lxor 1)) done;
      with_new "each entry damaged" (Bytes.to_string broken) "none";
      (* Only the last byte of machine code in the file: one function. *)
      let last = ref (String.length good - 1) in
      while good.[!last] = '\000' do decr last done;
      Build.write_file (part "new") (Kept_code.replaced good (!last, !last + 1) (String.make 1 (Char.chr (Char.code good.[!last] lxor 16))));
      let kept, all = Kept_code.kept (Kept_code.make ~store folder text) in
      (* Twice, if the last entry is that of a function which stands twice in the program. *)
      check "one byte: only that function is made" ~got:(string_of_bool (all - kept = 1 || all - kept = 2)) ~wanted:"true";
      found "one byte, repaired" store text "all";
      (* An entry under the slot of another one: nobody takes it for that. *)
      let slots = ref [] in
      for i = 0 to (32768 * 16) - 1 do if String.get_int32_le good (4096 + (16 * i) + 12) <> 0l then slots := i :: !slots done;
      let slots = !slots in
      let places = List.map (fun i -> String.sub good (4096 + (16 * i) + 8) 8) slots in
      let mixed = Bytes.of_string good in
      List.iter2 (fun i place -> Bytes.blit_string place 0 mixed (4096 + (16 * i) + 8) 8) slots (List.tl places @ [ List.hd places ]);
      with_new "each slot with the entry of another one" (Bytes.to_string mixed) "none";
      let short = fresh () in
      found "no file may be as large as ours" ~with_:(started "short-files" "ulimit -f 2000; exec") short text "none";
      check "and nothing is kept" ~got:(string_of_bool (Sys.file_exists (Filename.concat short "new"))) ~wanted:"false";
      (* Who does not get the lock keeps nothing, and does not wait for long. *)
      let locked = Unix.openfile (part "lock") [ Unix.O_RDWR; Unix.O_CLOEXEC ] 0 in
      check "the lock is free" ~got:(string_of_bool (!Leftovers.try_lock locked = Ours)) ~wanted:"true";
      found "somebody else has the lock" ~with_:hurried store (small ()) "none";
      found "nothing was written meanwhile" ~with_:hurried store (small ()) "none";
      Unix.close locked;
      let pipes = fresh () in
      Sys.mkdir pipes 0o700;
      List.iter (fun name -> Unix.mkfifo (Filename.concat pipes name) 0o600) [ "new"; "old"; "lock"; "new.unfinished" ];
      found "pipes in place of files" ~with_:hurried pipes text "none";
      Unix.chmod (part "new") 0o400;
      found "a file that only can be read" store text "all";
      Unix.chmod (part "new") 0o600;
      (* What is old goes, what is used stays. *)
      Sys.remove (part "new");
      found "nothing there" store text "none";
      let number at n = Build.write_file (part "new") (Kept_code.replaced (Build.read_file (part "new")) (at, at + 8) (let b = Bytes.create 8 in Bytes.set_int64_le b 0 n; Bytes.to_string b)) in
      let made_at seconds = number 16 (Int64.of_float seconds) in
      let days n = Unix.gettimeofday () -. (n *. 86400.0) in
      let files () = String.concat " " (List.sort compare (Array.to_list (Sys.readdir store))) in
      made_at (days 6.0);
      found "six days" store (small ()) "none";
      check "after six days" ~got:(files ()) ~wanted:"lock new";
      made_at (days 8.0);
      found "eight days" store (small ~added:7 ()) "1 made";
      found "eight days, all known" store text "all";
      check "after eight days" ~got:(files ()) ~wanted:"lock new old";
      found "from the old file" store text "all";
      Sys.remove (part "old");
      found "what was used stands in the new file" store text "all";
      made_at (days (-3000.0));
      found "from a time to come" store text "all";
      found "from a time to come, something new" store (small ~added:8 ()) "none";
      check "a file from a time to come" ~got:(files ()) ~wanted:"lock new old";
      Sys.remove (part "old");
      number 24 262144L;
      found "too many functions" store (small ~added:9 ()) "1 made";
      check "a file with too many functions" ~got:(files ()) ~wanted:"lock new old";
      Unix.putenv "TESSERA_KEPT_CODE_MOST" "1000";
      let store = fresh () in
      for i = 1 to 30 do ignore (Kept_code.make ~store folder (small ~added:(100 + i) ())) done;
      let size name = (Unix.stat (Filename.concat store name)).st_size - start in
      check "no more than the limit" ~got:(String.concat " " (List.map (fun name -> string_of_bool (size name < 1500)) [ "new"; "old" ])) ~wanted:"true true";
      Unix.putenv "TESSERA_KEPT_CODE_MOST" "";
      (* The folder cannot be made: a file stands there. *)
      let nowhere = Filename.concat other "code" in
      same "no folder" nowhere text;
      (* The switch, and the way through Build. *)
      let home = fresh () in
      Sys.mkdir home 0o700;
      let before = Sys.getenv_opt "XDG_CACHE_HOME" in
      Unix.putenv "XDG_CACHE_HOME" home;
      let there () = string_of_bool (Sys.file_exists (Filename.concat home "tessera/code/new")) in
      let target = Filename.concat folder "switched" in
      let was = Option.value ~default:"" (Sys.getenv_opt "TESSERA_KEEP_CODE") in
      Unix.putenv "TESSERA_KEEP_CODE" "0"; Build.link_text text target;
      let off = there () in
      Unix.putenv "TESSERA_KEEP_CODE" "1"; Build.link_text text target;
      check "TESSERA_KEEP_CODE" ~got:(off ^ " " ^ there ()) ~wanted:"false true";
      Unix.putenv "TESSERA_KEEP_CODE" was;
      Unix.putenv "XDG_CACHE_HOME" (Option.value before ~default:"");
      (* Several at once, with changes and damage: ./check code SEED COUNT does more of it. *)
      let store = fresh () in
      let texts = [ text; small (); small (); small () ] in
      let one i =
        flush_all ();
        match Child.fork () with
        | 0 ->
            Random.init i;
            let _, wrong = Kept_code.rounds ~store ~folder ~count:8 ~harm:true texts in
            Unix._exit (List.length wrong)
        | pid -> pid
      in
      let pids = List.map one [ 1; 2; 3 ] in
      check "changes, damage, several at once" ~got:(String.concat " " (List.map (fun pid -> match Unix.waitpid [] pid with _, Unix.WEXITED n -> string_of_int n | _ -> "?") pids)) ~wanted:"0 0 0"

let () = part __FILE__ work
