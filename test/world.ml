(* The files, folders and variables that outside.tes finds, and what it leaves there. *)

open Tessera

(* Each of them is started with these words, one after the other in the same folder: the names of variables. *)
let runs = [ [ "TESSERA_TEST_SET"; "TESSERA_TEST_EMPTY"; "TESSERA_TEST_NOT_SET"; ""; "TESSERA_TEST_SET=a"; "TESSERA_TEST_SET\n"; "TESSERA_TEST_WRONG" ] ]

let set_variables () =
  Unix.putenv "TESSERA_TEST_SET" "a=é\n";
  Unix.putenv "TESSERA_TEST_EMPTY" "";
  Unix.putenv "TESSERA_TEST_WRONG" "a\xff"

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

(* The outcomes of `work` in a new folder, and what is in it then. *)
let within where work =
  let before = Sys.getcwd () in
  Unix.mkdir where 0o755;
  Sys.chdir where;
  Fun.protect
    ~finally:(fun () ->
      if Sys.file_exists "locked" then Unix.chmod "locked" 0o755;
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
      Unix.chmod "locked" 0o755;
      List.map readable (outcomes @ [ { Eval.out = left (); err = ""; code = 0 } ]))
