(* The finished program that tessera run keeps: src/kept_program.ml. *)

open Tessera
open Harness

let work () =
  Keys.with_cache @@ fun cache ->
  let home = Filename.dirname (Filename.dirname cache) in
  let was = Option.value ~default:"" (Sys.getenv_opt "TESSERA_KEEP_CODE") in
  Unix.putenv "TESSERA_KEEP_CODE" "1";
  let package = Filename.concat folder "whole" in
  let src = Filename.concat package "src" in
  let main = Filename.concat src "main.tes" and other = Filename.concat src "other.tes" and manifest = Filename.concat package "tessera.toml" in
  let program = Filename.concat folder "linked" in
  let good () =
    Build.make_folder src;
    Build.write_file main "main(input: String) → String ← f\"{self.other.n}\\n\"\n";
    Build.write_file other "pub n ← 1\n";
    Build.write_file manifest "[package]\nname = \"whole\"\n"
  in
  let read path =
    let seen = ref [] in
    let disk = Kept_program.noted seen in
    (match disk.read path with
    | Ok text -> ( match Files.program ~disk ~read:disk.read path text with Ok _, _ -> () | Error ((_, why) :: _), _ -> failwith why | Error [], _ -> failwith "refused")
    | Error why -> failwith why);
    !seen
  in
  Build.write_file program "the program";
  let key = Kept_program.key ~setup:"setup" in
  let keep ?(still = true) ?(before = ignore) ?(meanwhile = ignore) path = let key = key path and manifest = Kept_program.manifest path in before (); let seen = read path in meanwhile (); Kept_program.keep ~key ~manifest ~still:(fun () -> still) seen program in
  let found ?(setup = "setup") path =
    match Kept_program.find ~key:(Kept_program.key ~setup path) with
    | None -> "new"
    | Some file ->
        ignore (Unix.lseek file 0 Unix.SEEK_SET);
        let text = really_input_string (Unix.in_channel_of_descr file) 11 in
        Unix.close file;
        if text = "the program" then "kept" else "wrong"
  in
  let check name ~got ~wanted = check ("a kept program: " ^ name) ~got ~wanted in
  good ();
  check "at first" ~got:(found main) ~wanted:"new";
  keep main;
  check "nothing has changed" ~got:(found main) ~wanted:"kept";
  check "another compiler" ~got:(found ~setup:"other" main) ~wanted:"new";
  check "the same file by another path" ~got:(found (Filename.concat src "../src/main.tes")) ~wanted:"new";
  Unix.putenv "TESSERA_JOINS" "0";
  let with_setting = found main in
  Unix.putenv "TESSERA_JOINS" "";
  let empty = found main in
  check "another setting" ~got:(with_setting ^ " " ^ empty) ~wanted:"new new";
  (* That one stays set, so what follows is kept with it. *)
  let change name work wanted = good (); keep main; let first = found main in work (); check name ~got:(first ^ " " ^ found main) ~wanted:("kept " ^ wanted) in
  let write path text () = Build.write_file path text in
  change "its text" (write main "main(input: String) → String ← \"\"\n") "new";
  change "the text of another file" (write other "pub n ← 2\n") "new";
  change "the same text once more" (write other "pub n ← 1\n") "kept";
  change "another file is gone" (fun () -> Sys.remove other) "new";
  let more = Filename.concat src "more.tes" in
  change "one more file" (write more "type T ← ⟨a: I64⟩\n") "new";
  Sys.remove more;
  change "a file that is no program" (write (Filename.concat src "notes.txt") "a") "kept";
  change "the package" (write manifest "[package]\nname = \"other\"\n") "new";
  change "no package" (fun () -> Sys.remove manifest) "new";
  (* What a package has that it uses, and what a package has that this one uses, counts as much as its own files. *)
  let tools = Filename.concat folder "tools" and deep = Filename.concat folder "deep" in
  let lib = Filename.concat tools "src/lib.tes" and inner = Filename.concat tools "src/inner.tes" and deep_lib = Filename.concat deep "src/lib.tes" in
  let permissions = Filename.concat package Manifest.permissions_file in
  let good_package = good in
  let good () =
    good_package ();
    List.iter (fun one -> Build.make_folder (Filename.concat one "src")) [ tools; deep ];
    Build.write_file manifest "[package]\nname = \"whole\"\n[dependencies]\ntools = { path = \"../tools\" }\n";
    Build.write_file (Filename.concat tools "tessera.toml") "[package]\nname = \"tools\"\n[dependencies]\ndeep = { path = \"../deep\" }\n";
    Build.write_file (Filename.concat deep "tessera.toml") "[package]\nname = \"deep\"\n";
    Build.write_file main "main(input: String) → String ← f\"{self.other.n + tools.three}\\n\"\n";
    Build.write_file lib "pub three ← self.inner.two + deep.one\nleft(w: Width) → I64 ← w.n\n";
    Build.write_file inner "pub two ← 2\npub type Width ← ⟨n: I64⟩\n";
    Build.write_file deep_lib "pub one ← 1\n";
    if Sys.file_exists permissions then Sys.remove permissions
  in
  let change name work wanted = good (); keep main; let first = found main in work (); check name ~got:(first ^ " " ^ found main) ~wanted:("kept " ^ wanted) in
  change "with packages" ignore "kept";
  change "lib.tes of a package" (write lib "pub three ← 4\n") "new";
  change "another file of a package" (write inner "pub two ← 3\npub type Width ← ⟨n: I64⟩\n") "new";
  change "the package of a package" (write deep_lib "pub one ← 5\n") "new";
  change "tessera.toml of a package" (write (Filename.concat tools "tessera.toml") "[package]\nname = \"tools\"\n") "new";
  change "a permission file where there was none" (write permissions "[nobody]\nuses = [\"net\"]\n") "new";
  let with_permissions = "[tools]\nuses = [\"net\"]\n" in
  let kept_with_permissions name work =
    good (); write permissions with_permissions (); keep main;
    let first = found main in
    work (); check name ~got:(first ^ " " ^ found main) ~wanted:"kept new"
  in
  kept_with_permissions "less in the permission file" (write permissions "[tools]\nuses = []\n");
  kept_with_permissions "the permission file is gone" (fun () -> Sys.remove permissions);
  let second = Filename.concat tools "src/second.tes" in
  change "one more file in a package, with the same type" (write second "pub type Width ← ⟨a: I64⟩\n") "new";
  Sys.remove second;
  change "a package is gone" (fun () -> Sys.rename tools (tools ^ "-away")) "new";
  Sys.rename (tools ^ "-away") tools;
  (* The texts stay as they are, but a link leads somewhere else: then ../deep is another folder, or two folders are no longer one package. *)
  let away = Filename.concat folder "away" in
  let moved = Filename.concat away "tools" in
  let copy_deep into text =
    Build.make_folder (Filename.concat into "src");
    Build.write_file (Filename.concat into "tessera.toml") "[package]\nname = \"deep\"\n";
    Build.write_file (Filename.concat into "src/lib.tes") text
  in
  let move () = Build.make_folder away; Sys.rename tools moved; Unix.symlink moved tools in
  let move_back () = Sys.remove tools; Sys.rename moved tools in
  change "a package has moved, and a link leads there" move "new";
  move_back ();
  copy_deep (Filename.concat away "deep") "pub one ← 100\n";
  change "a package has moved to where its ../deep is another one" move "new";
  move_back ();
  let link = Filename.concat folder "deep-link" in
  Unix.symlink deep link;
  let good_packages = good in
  let good () =
    good_packages ();
    Build.write_file manifest "[package]\nname = \"whole\"\n[dependencies]\ntools = { path = \"../tools\" }\ndeep = { path = \"../deep-link\" }\n";
    Build.write_file main "main(input: String) → String ← f\"{self.other.n + tools.three + deep.one}\\n\"\n"
  in
  let link_to_tools = Filename.concat folder "tools-link" in
  let good_with_link () =
    good_packages ();
    Build.write_file manifest "[package]\nname = \"whole\"\n[dependencies]\ntools = { path = \"../tools-link\" }\n"
  and copy_tools into text =
    Build.make_folder (Filename.concat into "src");
    Build.write_file (Filename.concat into "tessera.toml") "[package]\nname = \"tools\"\n";
    Build.write_file (Filename.concat into "src/lib.tes") text
  in
  good (); keep main;
  let first = found main in
  Sys.remove link;
  copy_deep (Filename.concat away "deep") "pub one ← 1\n";
  Unix.symlink (Filename.concat away "deep") link;
  check "one package has become two" ~got:(first ^ " " ^ found main) ~wanted:"kept new";
  Sys.remove link;
  Sys.remove manifest;
  let good = good_package in
  let change name work wanted = good (); keep main; let first = found main in work (); check name ~got:(first ^ " " ^ found main) ~wanted:("kept " ^ wanted) in
  (* Whoever reads the pipe gets the same text. *)
  let writer = ref 0 in
  let pipe () =
    Sys.remove other;
    Unix.mkfifo other 0o600;
    flush_all ();
    match Child.fork () with
    | 0 ->
        let rec wait tries =
          match Unix.openfile other [ Unix.O_WRONLY; Unix.O_NONBLOCK ] 0 with
          | file -> ignore (Unix.write_substring file "pub n ← 1\n" 0 (String.length "pub n ← 1\n"))
          | exception Unix.Unix_error _ -> if tries > 0 then (Unix.sleepf 0.01; wait (tries - 1))
        in
        wait 300;
        Unix._exit 0
    | pid -> writer := pid
  in
  change "a pipe in place of a file" pipe "new";
  Unix.kill !writer Sys.sigkill;
  ignore (Unix.waitpid [] !writer);
  (* Nobody waits for one in the folder of a package: only for the one that was named. *)
  pipe ();
  check "a pipe among the files" ~wanted:": this is no file with text, pub n ← 1"
    ~got:(match Build.disk.read other with Ok _ -> "it was read" | Error why -> let base = String.length other in String.sub why base (String.length why - base) ^ ", " ^ String.trim (Result.value ~default:"" (Build.read_named Build.disk other)));
  ignore (Unix.waitpid [] !writer);
  (* A file without a package, and then there is one. Nothing else changes. *)
  Sys.remove other;
  good ();
  let alone = Filename.concat src "alone.tes" in
  Build.write_file alone "main(input: String) → String ← \"a\"\n";
  Sys.remove manifest;
  keep alone;
  let first = found alone in
  good ();
  check "a package where there was none" ~got:(first ^ " " ^ found alone) ~wanted:"kept new";
  (* A folder there says nothing of what a file would say. *)
  Sys.remove manifest;
  (* What was kept without a package would be right again at the end. *)
  Sys.remove (Filename.concat (Kept_program.folder ()) (key alone));
  Sys.mkdir manifest 0o700;
  keep alone;
  let with_folder = found alone in
  Sys.rmdir manifest;
  Unix.mkfifo manifest 0o600;
  keep alone;
  let with_pipe = found alone in
  Sys.remove manifest;
  check "a package file that is none" ~got:(with_folder ^ " " ^ with_pipe ^ " " ^ found alone) ~wanted:"new new new";
  Sys.mkdir manifest 0o700;
  keep ~meanwhile:(fun () -> Sys.rmdir manifest; Build.write_file manifest "nonsense") alone;
  check "a package file that becomes one while it is built" ~got:(found alone) ~wanted:"new";
  Sys.remove alone;
  (* The same path, and then it leads to another folder with the same files. *)
  good ();
  let plain = Filename.concat package "plain" and link = Filename.concat package "link" in
  Sys.mkdir plain 0o700;
  List.iter (fun file -> Build.write_file (Filename.concat plain (Filename.basename file)) (Build.read_file file)) [ main; other ];
  Unix.symlink "src" link;
  let through = Filename.concat link "main.tes" in
  keep through;
  let first = found through in
  Sys.remove link;
  Unix.symlink "plain" link;
  check "another folder behind the link" ~got:(first ^ " " ^ found through) ~wanted:"kept new";
  let lead where = Sys.remove link; Unix.symlink where link in
  lead "src";
  keep ~meanwhile:(fun () -> lead "plain") through;
  check "another folder behind the link while it is built" ~got:(found through) ~wanted:"new";
  (* Without a package when it began. Then the link leads into one, the program is read there, and the link leads back. *)
  lead "plain";
  keep ~before:(fun () -> lead "src") through;
  lead "plain";
  check "a link that led into a package only while it was read" ~got:(found through) ~wanted:"new";
  (* Other tools than when the compiler began. *)
  let kept_in = Filename.concat home "tessera/programs" in
  let kept () = List.filter (fun name -> name <> "cleaned") (Array.to_list (Sys.readdir kept_in)) in
  List.iter (fun name -> Sys.remove (Filename.concat kept_in name)) (kept ());
  keep ~still:false main;
  check "other tools meanwhile" ~got:(found main) ~wanted:"new";
  (* Damage. *)
  keep main;
  check "one file for each program" ~got:(keep main; string_of_int (List.length (kept ()))) ~wanted:"1";
  let file = Filename.concat kept_in (List.hd (kept ())) in
  let text = Build.read_file file in
  let after text = Build.write_file file text; found main in
  let damaged = List.concat (List.init (String.length text) (fun i -> [ String.sub text 0 i; String.mapi (fun k c -> if k = i then Char.chr (Char.code c lxor 1) else c) text ])) in
  check "damaged or cut off" ~got:(String.concat " " (List.sort_uniq compare (List.map after damaged))) ~wanted:"new";
  check "whole again" ~got:(after text) ~wanted:"kept";
  Sys.remove file;
  Unix.mkfifo file 0o600;
  check "a pipe among the kept ones" ~got:(found main) ~wanted:"new";
  Sys.remove file;
  (* Nothing half done stays. *)
  Sys.mkdir file 0o700;
  keep main;
  check "a folder in the way" ~got:(Printf.sprintf "%s %d" (found main) (List.length (kept ()))) ~wanted:"new 1";
  Sys.rmdir file;
  let another = Filename.concat src "another.tes" in
  Build.write_file another (Build.read_file main);
  keep another; keep main;
  let names = kept () in
  let path name = Filename.concat kept_in name in
  let texts = List.map (fun name -> Build.read_file (path name)) names in
  List.iter2 (fun name text -> Build.write_file (path name) text) names (List.rev texts);
  check "the file of another program" ~got:(found main ^ " " ^ found another) ~wanted:"new new";
  Sys.remove another;
  (* What nobody uses goes. *)
  keep main;
  let days n = Unix.gettimeofday () -. (n *. 86400.0) in
  let clean () = Unix.utimes (path "cleaned") (days 1.0) (days 1.0); Kept_program.clean (); string_of_int (List.length (kept ())) in
  let six = List.iter (fun name -> Unix.utimes (path name) (days 6.0) (days 6.0)) (kept ()); clean () in
  let used = found main in
  List.iter (fun name -> let s = Unix.stat (path name) in if s.st_mtime < days 5.0 then Unix.utimes (path name) (days 8.0) (days 8.0)) (kept ());
  check "after a week" ~got:(Printf.sprintf "%s %s %s %s" six used (clean ()) (found main)) ~wanted:"2 kept 1 kept";
  let older = Filename.concat src "older.tes" in
  Build.write_file older (Build.read_file main);
  keep older; keep main;
  let size = List.fold_left (fun most name -> max most (Unix.stat (path name)).st_size) 0 (kept ()) in
  let is_of source name = name = key source in
  List.iter (fun name -> let at = days (if is_of older name then 2.0 else 1.0) in Unix.utimes (path name) at at) (kept ());
  Unix.utimes (path "cleaned") (days 1.0) (days 1.0);
  Kept_program.clean ~most_bytes:(size + 10) ();
  check "too much of it" ~got:(String.concat " " (List.map (fun name -> if is_of main name then "the newer" else "the older") (kept ()))) ~wanted:"the newer";
  Sys.remove older;
  Unix.putenv "TESSERA_KEEP_CODE" "0";
  check "switched off" ~got:(string_of_bool (Kept_program.is_on ())) ~wanted:"false";
  Unix.putenv "TESSERA_KEEP_CODE" "1";
  (* The command, three times: built, kept, and after a change. *)
  let run ?(words = []) () = show (Build.execute "../bin/main.exe" ([ "run"; main ] @ words)) in
  let count () = List.length (kept ()) in
  good ();
  let before_first = count () in
  let first = run () in
  let one_more = count () - before_first in
  let second = run () in
  Build.write_file other "pub n ← 2\n";
  let third = run () in
  check "tessera run" ~got:(String.concat "" [ first; second; third; string_of_int one_more ]) ~wanted:"1\n(code 0)1\n(code 0)2\n(code 0)1";
  (* The same with a package behind a link: the command itself has to note what it reads of it. *)
  Unix.symlink tools link_to_tools;
  good_with_link ();
  let first = run () in
  let second = run () in
  Build.write_file inner "pub two ← 3\npub type Width ← ⟨n: I64⟩\n";
  let third = run () in
  Sys.remove link_to_tools;
  let another = Filename.concat away "other" in
  copy_tools another "pub three ← 40\n";
  Unix.symlink another link_to_tools;
  let fourth = run () in
  check "tessera run with a package behind a link" ~got:(String.concat "" [ first; second; third; fourth ]) ~wanted:"4\n(code 0)4\n(code 0)5\n(code 0)41\n(code 0)";
  good ();
  Build.write_file other "pub n ← 2\n";
  ignore (run ());
  (* The second start takes what is kept: so what is kept in place of it runs. *)
  let newest = List.hd (List.sort (fun a b -> compare (Unix.stat (path b)).st_mtime (Unix.stat (path a)).st_mtime) (kept ())) in
  let whole = Build.read_file (path newest) in
  let key = newest in
  let about = Option.get (Kept_program.about_of key whole) in
  Build.write_file (path newest) (Kept_program.whole key (Build.read_file "/bin/echo") about);
  check "tessera run starts what is kept" ~got:(run ()) ~wanted:"\n(code 0)";
  check "with its words" ~got:(run ~words:[ "--"; "a"; "b c" ] ()) ~wanted:"a b c\n(code 0)";
  (* Without the tools a mistake in the program is still told. *)
  let backend = Option.value ~default:"" (Sys.getenv_opt "TESSERA_BACKEND") in
  Unix.putenv "TESSERA_BACKEND" home;
  Build.write_file main "f(n: I64) → String ← n\n";
  check "a mistake, and no tools" ~got:(string_of_bool (String.starts_with ~prefix:(main ^ ":1:22: expected String, got I64") (run ()))) ~wanted:"true";
  Unix.putenv "TESSERA_BACKEND" backend;
  Unix.putenv "TESSERA_KEEP_CODE" was

let () = part __FILE__ work
