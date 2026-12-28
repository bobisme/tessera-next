(* From the text for Cranelift to a finished program: the object writer, then the linker. *)

exception Failed of string

(* The two Rust parts stand in backend/, somewhere above this program. *)
let backend =
  lazy
    (match Sys.getenv_opt "TESSERA_BACKEND" with
    | Some folder -> folder
    | None ->
        let rec up folder =
          let here = Filename.concat folder "backend/target/release" in
          (* dune copies them into _build for the tests; those can be old. *)
          let copied = List.mem "_build" (String.split_on_char '/' folder) in
          if (not copied) && Sys.file_exists (Filename.concat here "tessera-object") then here
          else
            let parent = Filename.dirname folder in
            if parent = folder then raise (Failed "backend/target/release is missing; run: cd backend && cargo build --release")
            else up parent
        in
        up (Filename.dirname Sys.executable_name))

let read_file path = In_channel.with_open_bin path In_channel.input_all
let try_read path = try Ok (read_file path) with Sys_error why -> Error why
let write_file path text = Out_channel.with_open_bin path (fun out -> Out_channel.output_string out text)

(* Runs a program with this input. `check`: a program of ours, with the checking mode for memory (memory.rs). *)
let execute ?(input = "") ?(check = false) program arguments =
  (* With the number of this process: processes that were forked from one would all choose the same names. *)
  let folder = Filename.temp_dir (Printf.sprintf "tessera-%d-" (Unix.getpid ())) "" in
  let file name = Filename.concat folder name in
  write_file (file "in") input;
  let from = Unix.openfile (file "in") [ Unix.O_RDONLY ] 0 in
  let into name = Unix.openfile (file name) [ Unix.O_WRONLY; Unix.O_CREAT ] 0o600 in
  let out = into "out" and err = into "err" in
  let others = List.filter (fun entry -> not (String.starts_with ~prefix:"TESSERA_CHECK=" entry)) (Array.to_list (Unix.environment ())) in
  let environment = Array.of_list (if check then "TESSERA_CHECK=1" :: others else others) in
  let pid = Unix.create_process_env program (Array.of_list (program :: arguments)) environment from out err in
  List.iter Unix.close [ from; out; err ];
  let _, status = Unix.waitpid [] pid in
  let result =
    {
      Eval.out = read_file (file "out");
      err = read_file (file "err");
      code = (match status with Unix.WEXITED code -> code | Unix.WSIGNALED n | Unix.WSTOPPED n -> 1000 + abs n);
    }
  in
  List.iter (fun name -> Sys.remove (file name)) [ "in"; "out"; "err" ];
  Sys.rmdir folder;
  result

(* All tests together have a limit, so that they stay quick: change something, run everything. It counts the time that the
   processor works in our own code. The time on the clock depends on what else the machine does, and that in the system on
   how full its memory is. If this fails, make tests cheaper or the compiler quicker. Only Bob raises a limit. *)
let within_limit name seconds =
  let t = Unix.times () in
  let used = t.tms_utime +. t.tms_cutime in
  Printf.printf "%s: %.1f of at most %.0f s of CPU\n" name used seconds;
  used <= seconds

(* Seconds that all cores together worked and rested since the machine started. *)
let cores () =
  match String.split_on_char ' ' (In_channel.with_open_bin "/proc/stat" (fun file -> Option.get (In_channel.input_line file))) with
  | "cpu" :: "" :: numbers -> (
      match List.map (fun n -> float_of_string n /. 100.0) numbers with
      | user :: nice :: system :: idle :: waiting :: irq :: softirq :: _ -> Some (user +. nice +. system +. irq +. softirq, idle +. waiting)
      | _ -> None)
  | _ -> None
  | exception (Sys_error _ | Invalid_argument _ | Failure _) -> None

(* `ours`: seconds of these tests. Two threads share a core, so from about half of the machine on, everybody's work takes
   more seconds. A third for the others, since ours come on top. *)
let is_busy ~before ~after ~ours =
  match (before, after) with
  | Some (worked, rested), Some (worked', rested') ->
      let all = worked' -. worked +. rested' -. rested in
      all > 0.0 && (worked' -. worked -. ours) /. all > 1.0 /. 3.0
  | _ -> false

let must what program arguments =
  let result = execute program arguments in
  if result.code <> 0 then raise (Failed (Printf.sprintf "%s failed:\n%s%s" what result.out result.err))

(* What turns TARGET.clif into TARGET: a name for messages, the program, its words. *)
let commands ~backend target =
  let object_file = target ^ ".o" in
  let symbols = if Sys.getenv_opt "TESSERA_SYMBOLS" = None then [ "-s" ] else [] in
  [
    ("the object writer", Filename.concat backend "tessera-object", [ target ^ ".clif"; object_file ]);
    ( "the linker",
      "cc",
      symbols
      @ [ "-fuse-ld=mold"; "-Wl,--gc-sections,--threads=1,--no-fork"; "-o"; target; object_file; Filename.concat backend "libtessera_runtime.a" ] );
  ]

(* `code`: the text for Cranelift. *)
let link_text code target =
  let backend = Lazy.force backend in
  write_file (target ^ ".clif") code;
  List.iter (fun (what, program, words) -> must what program words) (commands ~backend target);
  Sys.remove (target ^ ".clif");
  Sys.remove (target ^ ".o")

let link code target = link_text (Clif.program code) target
