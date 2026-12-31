(* The files, folders and variables that outside.tes finds, and what it leaves there. *)

open Tessera

(* Each of them is started with these words, one after the other in the same folder: the names of variables. *)
let runs = [ [ "TESSERA_TEST_SET"; "TESSERA_TEST_EMPTY"; "TESSERA_TEST_NOT_SET"; ""; "TESSERA_TEST_SET=a"; "TESSERA_TEST_SET\n"; "TESSERA_TEST_WRONG"; "TESSERA_TEST_\xff"; "TESSERA_TEST_\xc3" ^ File_names.of_bytes "\xa9" ] ]

let set_variables () =
  Unix.putenv "TESSERA_TEST_SET" "a=é\n";
  Unix.putenv "TESSERA_TEST_EMPTY" "";
  Unix.putenv "TESSERA_TEST_WRONG" "a\xff";
  Unix.putenv "TESSERA_TEST_\xff" "odd"

let make () =
  let folder name = Unix.mkdir name 0o755 in
  List.iter folder [ "bad"; "inner"; "locked"; "many" ];
  Build.write_file "a" "text\n";
  Build.write_file "before" "";
  Build.write_file ".hidden" "";
  Build.write_file "é" "";
  Build.write_file "Z" "";
  Build.write_file "read_only" "as it was";
  Build.write_file "bad/x\xff" "";
  (* More than the memory with which the runtime begins. *)
  for i = 1 to 30 do Build.write_file (Printf.sprintf "many/%d%s" (i * 7919 mod 100) (String.make 200 'x')) "" done;
  Unix.symlink "a" "to_a";
  Unix.symlink "inner" "to_inner";
  Unix.symlink "not there" "nowhere";
  Unix.symlink "circle" "circle";
  (* One more person may read this one, but its group may not. Beside the other, new files would get such a list from their folder. The person is
     the one who runs the tests: ./limited knows nobody else. *)
  Build.write_file "listed" "old";
  folder "in_listed";
  Build.write_file "in_listed/unlisted" "old";
  Unix.chmod "in_listed/unlisted" 0o644;
  if Sys.command "chmod 600 listed && setfacl -m u:$(id -u):r listed && setfacl -d -m u:$(id -u):rw in_listed" <> 0 then failwith "setfacl";
  Build.write_file "rights" "old";
  Unix.chmod "rights" 0o711;
  Unix.symlink "../rights" "inner/to_rights";
  Unix.symlink "to_inner/to_rights" "to_rights";
  List.iter folder [ "kept"; "tree"; "tree/below"; "tree/below/more"; "tree/empty"; "tree/shut"; "tree/one_more" ];
  Unix.chmod "tree/shut" 0;
  folder "fixed";
  Build.write_file "fixed/f" "";
  Unix.chmod "fixed" 0o555;
  Build.write_file "kept/k" "stays";
  List.iter (fun name -> Build.write_file ("tree/" ^ name) "") [ "a"; "x\xff"; "below/b"; "below/more/c"; "one_more/d"; "z" ];
  Unix.symlink "../kept" "tree/to_kept";
  Unix.symlink "../kept/k" "tree/below/to_k";
  Unix.symlink "kept" "to_kept";
  Unix.symlink "kept" "also_kept";
  Unix.mkfifo "pipe" 0o600;
  Unix.utimes "a" 5.5 5.5;
  (* 1.5 seconds before 1970, which Unix.utimes does not take. *)
  if Sys.command "touch -d '1969-12-31 23:59:58.5 UTC' before" <> 0 then failwith "touch";
  Unix.chmod "read_only" 0o444;
  (* It stays empty: if the test is ended, rm -rf cannot delete a folder with something in it that nobody may open. *)
  Unix.chmod "locked" 0

(* The names of all that is there, and what is in the files. *)
let left () =
  let rec all folder =
    let names = List.sort compare (Array.to_list (Sys.readdir folder)) in
    String.concat ""
      (List.map
         (fun name ->
           let path = if folder = "." then name else Filename.concat folder name in
           match (Unix.lstat path).st_kind with
           | S_DIR when name = "many" -> "many/\n"
           | S_DIR -> path ^ "/\n" ^ all path
           | S_REG when String.ends_with ~suffix:"listed" name ->
               let list = Build.execute "getfacl" [ "-c"; "-n"; "-p"; path ] in
               let line text = if text = Printf.sprintf "user:%d:r--" (Unix.getuid ()) then "user:me:r--" else text in
               Printf.sprintf "%s %S, %s\n" path (Build.read_file path) (String.concat " " (List.map line (List.filter (( <> ) "") (String.split_on_char '\n' list.out))))
           | S_REG when name = "rights" -> Printf.sprintf "%s %S, %o\n" path (Build.read_file path) (Unix.stat path).st_perm
           | S_REG -> Printf.sprintf "%s %S\n" path (Build.read_file path)
           | _ -> path ^ "\n")
         names)
  in
  all "."

(* So that outside.txt is a text. *)
let readable (o : Eval.outcome) =
  let part c = if c = '\000' then "\\0" else if c = '\xff' then "\\xff" else String.make 1 c in
  { o with out = String.concat "" (List.map part (List.of_seq (String.to_seq o.out))) }

(* A process that reads one byte from the pipe and leaves. It ends in any case, also if nobody writes. *)
let reader () =
  match Child.fork () with
  | 0 ->
      ignore (Unix.alarm 20);
      let pipe = Unix.openfile "pipe" [ Unix.O_RDONLY ] 0 in
      ignore (Unix.read pipe (Bytes.create 1) 0 1);
      Unix._exit 0
  | pid -> pid

let open_all () = List.iter (fun name -> if Sys.file_exists name then Unix.chmod name 0o755) [ "locked"; "tree/shut"; "fixed" ]

(* The outcomes of `work` in a new folder, and what is in it then. *)
let within where work =
  let before = Sys.getcwd () in
  Unix.mkdir where 0o755;
  Sys.chdir where;
  Fun.protect
    ~finally:(fun () ->
      open_all ();
      Sys.chdir before;
      let rec remove path =
        if (Unix.lstat path).st_kind = S_DIR then (
          Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
          Unix.rmdir path)
        else Unix.unlink path
      in
      remove where)
    (fun () ->
      make ();
      let pid = reader () in
      let outcomes = Fun.protect ~finally:(fun () -> Unix.kill pid Sys.sigkill; ignore (Unix.waitpid [] pid)) work in
      open_all ();
      List.map readable (outcomes @ [ { Eval.out = left (); err = ""; code = 0 } ]))
