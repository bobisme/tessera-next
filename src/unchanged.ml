(* Which tests do not have to run again: those that passed before with exactly the same code.

   The key of a test is a digest of its finished code (Core) and that of all functions it reaches, together with the compiler, the
   runtime and the linker. It is taken behind the checker and behind everything that is derived from types, so nobody has to list
   what a test depends on: what does not stand in this code does not run. Names, lines and the words of messages do not count.

   A test without a key always runs: one that reaches something from outside, or something that this file does not know. *)

open Core

(* Count this up if the tests of a program are run in another way. *)
let version = "2"

(* What the runtime does with nothing but its arguments, the random numbers that each test starts anew, and the disk that is empty then. Everything else,
   such as env_values, may give another answer the next time. Hashes (mix) do, but no program can see one, not even by the order of a Dict. *)
let only_arguments = function
  | "Array_append" | "Array_exchange" | "Array_join" | "Array_push" | "Array_put" | "Array_repeat" | "Array_slice" | "Array_sortByKeys" | "Array_sortInPlace" | "Array_withRoom" | "F64_formatFixed"
  | "F64_read" | "F64_sumsOfLines" | "F64_text" | "I64_sumOf" | "I64_text" | "Rune_isLetter" | "Rune_isLower" | "Rune_isUpper" | "Rune_text" | "String_byteAt"
  | "String_byteSlice" | "String_compare" | "String_equal" | "String_from" | "String_hash" | "String_lower" | "String_runeAtByte" | "String_upper" | "mix"
  | "fs_addText" | "fs_enter" | "fs_entries" | "fs_line" | "fs_load" | "fs_loaded" | "fs_look" | "fs_looked" | "fs_makeFolder" | "fs_move" | "fs_nextChunk" | "fs_nextLine" | "fs_open" | "fs_removeOne" | "fs_removeTree" | "fs_replaceText"
  | "hash_add" | "hash_finish" | "http_ask" | "http_clock" (* no test has a network: Clif.runtime_name *) | "io_reason" | "randomBelow" | "random_bits" | "random_derived" | "startRandom" | "stop" | "testFail" | "testFailed" | "testRound"
  | "task_all" | "task_enter" | "task_leave" | "task_left" ->
      true
  | _ -> false

(* ---- the code of one function ---- *)

(* The same code with other names: variables and labels get numbers in the order in which they stand there, `name` gives those of
   functions. Messages go. What is forgotten here makes a test run too often, except for the name of a function: a
   new kind of code that has one must call `name`. *)
let plain ~name params body =
  let numbers = Hashtbl.create 16 in
  let number v =
    match Hashtbl.find_opt numbers v with
    | Some n -> n
    | None ->
        let n = Hashtbl.length numbers in
        Hashtbl.replace numbers v n;
        n
  in
  let params = List.map (fun (v, kind) -> (number v, kind)) params in
  (* From left to right, since the numbers depend on it. *)
  let rec all = function
    | [] -> []
    | e :: rest ->
        let e = go e in
        e :: all rest
  and go e =
    match e with
    | Var v -> Var (number v)
    | Int _ | Str _ | Plain _ -> e
    | Message _ -> Message ""
    | Stop _ -> Stop ""
    | Let (v, a, b) ->
        let a = go a in
        let v = number v in
        Let (v, a, go b)
    | If (a, b, c) -> (
        match all [ a; b; c ] with [ a; b; c ] -> If (a, b, c) | _ -> assert false)
    | Call (f, es, _) ->
        let f = name f in
        Call (f, all es, nowhere.pos)
    | Closure (f, es, _) ->
        let f = name f in
        Closure (f, all es, nowhere)
    | Runtime (f, es, _) -> Runtime (f, all es, nowhere)
    | Apply (f, es, kind, _) ->
        let f = go f in
        Apply (f, all es, kind, nowhere.pos)
    | Object (case, es, _) -> Object (case, all es, nowhere)
    | Case (a, layout) -> Case (go a, layout)
    | Array (es, flag, _) -> Array (all es, flag, nowhere)
    | Join (es, _) -> Join (all es, nowhere)
    (* How many cases there are changes no code: with a new one, a test that does not name it is not run again. *)
    | Tag (a, _) -> Tag (go a, 0)
    | Length a -> Length (go a)
    | Part (a, i, layout) -> Part (go a, i, layout)
    | Item (a, b, kind) ->
        let a = go a in
        Item (a, go b, kind)
    | Byte (a, b) ->
        let a = go a in
        Byte (a, go b)
    | Op (op, es) -> Op (op, all es)
    | Checked (op, a, b, place) ->
        let a = go a in
        let b = go b in
        Checked (op, a, b, go place)
    | Finite (a, place) ->
        let a = go a in
        Finite (a, go place)
    | Block (label, a, b) ->
        let label = number label in
        let a = go a in
        Block (label, a, go b)
    | Jump label -> Jump (number label)
    | Return a -> Return (go a)
    (* The name says only which constant it is, and each has a function of its own. *)
    | Once (_, a, kind) -> Once ("", go a, kind)
    | StopNumbers (place, a, _, b, _) ->
        let a = go a in
        let b = go b in
        StopNumbers (go place, a, "", b, "")
    | Fixed _ | Many _ | Words _ | Sure _ | Gone _ | Dup _ | Drop _ | Open _ | Reuse _ | Release _ -> failwith "this is put in only behind the keys"
  in
  let body = go body in
  (params, body)

(* The functions that this code names, and whether all it asks of the runtime depends only on arguments. *)
let named body =
  let found = ref [] and known = ref true in
  let rec go e =
    match e with
    | Var _ | Int _ | Str _ | Message _ | Plain _ | Fixed _ | Jump _ | Stop _ -> ()
    | Call (f, es, _) | Closure (f, es, _) ->
        found := f :: !found;
        List.iter go es
    | Runtime (f, es, _) ->
        if not (only_arguments f) then known := false;
        List.iter go es
    | Object (_, es, _) | Array (es, _, _) | Join (es, _) | Op (_, es) -> List.iter go es
    | Apply (f, es, _, _) -> List.iter go (f :: es)
    | Tag (a, _) | Length a | Part (a, _, _) | Case (a, _) | Return a | Once (_, a, _) -> go a
    | Let (_, a, b) | Item (a, b, _) | Byte (a, b) | Finite (a, b) | Block (_, a, b) -> go a; go b
    | If (a, b, c) | Checked (_, a, b, c) | StopNumbers (a, b, _, c, _) -> go a; go b; go c
    | Many _ | Words _ | Sure _ | Gone _ | Dup _ | Drop _ | Open _ | Reuse _ | Release _ -> known := false
  in
  go body;
  (List.sort_uniq compare !found, !known)

(* ---- keys ---- *)

(* The text of a value, with all that is in it. *)
let digest value = Digest.string (Marshal.to_string value [ Marshal.No_sharing ])

(* None: a test that reaches this function always runs. *)
type key = string option

type node = { func : func; calls : string list; known : bool; mutable index : int; mutable low : int; mutable waiting : bool }

(* The keys of all functions, each behind those that it calls. Functions that call each other get theirs together (Tarjan's
   algorithm). *)
let function_keys functions =
  let nodes = Hashtbl.create 1024 and keys : (string, key) Hashtbl.t = Hashtbl.create 1024 in
  List.iter
    (fun (func : func) ->
      let calls, known = named func.body in
      Hashtbl.replace nodes func.name { func; calls; known; index = -1; low = -1; waiting = false })
    functions;
  let node name = Hashtbl.find nodes name in
  (* `group` call each other, and nobody else whose key is not there yet. *)
  let group_keys group =
    let mine = Hashtbl.create 4 in
    List.iter (fun one -> Hashtbl.replace mine one.func.name ()) group;
    let outside one = List.filter (fun name -> not (Hashtbl.mem mine name)) one.calls in
    let known = List.for_all (fun one -> one.known && List.for_all (fun name -> Hashtbl.find keys name <> None) (outside one)) group in
    (* From this function on, the others of the group get numbers in the order in which they are met. *)
    let from (first : node) =
      let numbers = Hashtbl.create 4 and next = Queue.create () in
      let number name =
        match Hashtbl.find_opt numbers name with
        | Some n -> n
        | None ->
            let n = Hashtbl.length numbers in
            Hashtbl.replace numbers name n;
            Queue.add name next;
            n
      in
      let name f = if Hashtbl.mem mine f then "#" ^ string_of_int (number f) else Option.get (Hashtbl.find keys f) in
      ignore (number first.func.name);
      let rec go found =
        match Queue.take_opt next with
        | None -> List.rev found
        | Some f ->
            let { func; _ } = node f in
            go ((plain ~name func.params func.body, func.results) :: found)
      in
      digest (go [])
    in
    List.iter (fun one -> Hashtbl.replace keys one.func.name (if known then Some (from one) else None)) group
  in
  let count = ref 0 and stack = ref [] in
  let rec visit one =
    one.index <- !count;
    one.low <- !count;
    incr count;
    one.waiting <- true;
    stack := one :: !stack;
    List.iter
      (fun name ->
        let other = node name in
        if other.index < 0 then (
          visit other;
          one.low <- min one.low other.low)
        else if other.waiting then one.low <- min one.low other.index)
      one.calls;
    if one.low = one.index then (
      let rec take group = function
        | other :: rest ->
            other.waiting <- false;
            if other == one then (stack := rest; other :: group) else take (other :: group) rest
        | [] -> assert false
      in
      group_keys (take [] !stack))
  in
  List.iter (fun (func : func) -> let one = node func.name in if one.index < 0 then visit one) functions;
  keys

(* Everything behind the code: the compiler, the object writer, the runtime, the linker, the checking mode for memory, whether somebody looks at the memory plan, and what is switched off in the ways from Core to the machine
   code. Lower.joins changes Core itself, so the keys of the functions say that. *)
let setup () = digest (Build.compiler (), Build.setup (), Sys.getenv_opt "TESSERA_CHECK", !Flat.on, !Known.on, !In_loops.on, !Plan_check.on)

(* `setup`: as above. *)
let keys ~setup functions works : key list =
  let functions = function_keys functions in
  let one work =
    let calls, known = named work in
    if known && List.for_all (fun name -> Hashtbl.find functions name <> None) calls then
      Some (digest (version, setup, plain ~name:(fun name -> Option.get (Hashtbl.find functions name)) [] work))
    else None
  in
  List.map one works

(* The functions that this code reaches, in the same order as before. *)
let needed functions works =
  let calls = Hashtbl.create 1024 and reached = Hashtbl.create 1024 in
  List.iter (fun (func : func) -> Hashtbl.replace calls func.name func.body) functions;
  let rec reach = function
    | [] -> ()
    | name :: rest when Hashtbl.mem reached name -> reach rest
    | name :: rest ->
        Hashtbl.replace reached name ();
        reach (List.rev_append (fst (named (Hashtbl.find calls name))) rest)
  in
  List.iter (fun work -> reach (fst (named work))) works;
  List.filter (fun (func : func) -> Hashtbl.mem reached func.name) functions

(* ---- what passed ---- *)

(* Files in ~/.cache/tessera/passed, for all projects and workspaces: 256 of them, by the first byte of the key. Each holds a digest
   of all that follows, then 16 bytes for a key and 8 for the time when the test last ran. Whatever is wrong with a file, its
   tests run. *)

let day = 86400.0

(* Each test runs once a week, in case something counts that nobody thought of. *)
let most_days = 7.0

(* In each file; 24 bytes for each, so all together have at most 12 MB. *)
let most_keys = 2000

let folder () = Build.cache_folder "passed"
let make_folder = Build.make_folder

let file folder first = Filename.concat folder (Printf.sprintf "%02x" (Char.code first))

(* The keys of one file with their times. *)
let read path =
  let found = Hashtbl.create 64 in
  let now = Unix.gettimeofday () in
  (try
     let text = Build.read_file path in
     let size = String.length text - 16 in
     if size >= 0 && size mod 24 = 0 && Digest.substring text 16 size = String.sub text 0 16 then
       for i = 0 to (size / 24) - 1 do
         let at = 16 + (24 * i) in
         let time = Int64.float_of_bits (String.get_int64_le text (at + 16)) in
         (* Also none from the future: a clock was wrong. *)
         if time <= now && now -. time < most_days *. day then Hashtbl.replace found (String.sub text at 16) time
       done
   with Sys_error _ | End_of_file -> ());
  found

let write path keys =
  let newest = List.sort (fun (_, a) (_, b) -> Float.compare b a) (List.of_seq (Hashtbl.to_seq keys)) in
  let body = Buffer.create 4096 in
  List.iter
    (fun (key, time) ->
      Buffer.add_string body key;
      Buffer.add_int64_le body (Int64.bits_of_float time))
    (List.take most_keys newest);
  let body = Buffer.contents body in
  (* Under another name first, so that nobody ever reads half of it. *)
  let unfinished = Printf.sprintf "%s.%d" path (Unix.getpid ()) in
  Build.write_file unfinished (Digest.string body ^ body);
  Sys.rename unfinished path

(* For each key: when did it pass? *)
let times keys =
  let folder = folder () and files = Hashtbl.create 16 in
  let one key =
    let first = key.[0] in
    let known =
      match Hashtbl.find_opt files first with
      | Some known -> known
      | None ->
          let known = read (file folder first) in
          Hashtbl.replace files first known;
          known
    in
    Hashtbl.find_opt known key
  in
  List.map (fun key -> Option.bind key one) keys

let passed keys = List.map Option.is_some (times keys)

(* A test that passed can fail with the same code, for example if memory is short. Then nobody knows which files it counted for (setup_of_files), also in other programs. So
   each time another number comes here, which is in the keys of all files: the next run looks at every test, and the others need not run. *)
let fallen_back () = Option.value ~default:"" (Result.to_option (Build.try_read (Filename.concat (folder ()) "failed")))

(* `results`: keys of tests that ran, and when they passed, or None. A key that failed goes, even if it passed at another time. If nothing can be
   written, the tests just run again. *)
let note_at results =
  let folder = folder () in
  let failed = Hashtbl.create 16 and files = Hashtbl.create 16 in
  List.iter
    (fun (key, time) ->
      if time = None then Hashtbl.replace failed key ();
      Hashtbl.replace files key.[0] ((key, time) :: Option.value ~default:[] (Hashtbl.find_opt files key.[0])))
    results;
  if results <> [] then
    try
      make_folder folder;
      (* One after the other, so that two processes do not lose what the other one adds. *)
      let lock = Unix.openfile (Filename.concat folder "lock") [ Unix.O_RDWR; Unix.O_CREAT; Unix.O_CLOEXEC ] 0o644 in
      Fun.protect
        ~finally:(fun () -> Unix.close lock)
        (fun () ->
          Unix.lockf lock Unix.F_LOCK 0;
          (* What a process left behind that was ended while it wrote. *)
          Array.iter (fun name -> if String.contains name '.' then Sys.remove (Filename.concat folder name)) (Sys.readdir folder);
          let known_in = List.map (fun first -> (first, read (file folder first))) (List.of_seq (Hashtbl.to_seq_keys files)) in
          (* Before the test itself goes, so that nobody sees the one without the other. *)
          if List.exists (fun (_, known) -> Seq.exists (Hashtbl.mem known) (Hashtbl.to_seq_keys failed)) known_in then (
            let path = Filename.concat folder "failed" in
            let unfinished = Printf.sprintf "%s.%d" path (Unix.getpid ()) in
            Build.write_file unfinished (Printf.sprintf "%h %d" (Unix.gettimeofday ()) (Unix.getpid ()));
            Sys.rename unfinished path);
          Hashtbl.iter
            (fun first keys ->
              let path = file folder first in
              let known = List.assoc first known_in in
              List.iter (fun (key, time) -> if Hashtbl.mem failed key then Hashtbl.remove known key else Hashtbl.replace known key (Option.get time)) keys;
              write path known)
            files)
    with Sys_error _ | Unix.Unix_error _ -> ()

let note results =
  let now = Unix.gettimeofday () in
  note_at (List.map (fun (key, passed) -> (key, if passed then Some now else None)) results)

(* ---- the tests of a file, all together ---- *)

(* For Check.Tests: the key of all tests of a file, from what they reach (Reach). It says less often than the keys of the tests that nothing has changed, but nobody has
   to read these files. What Core is made with counts too, and any setting can: TESSERA_JOINS. *)
let setup_of_files setup =
  let settings = List.filter (String.starts_with ~prefix:"TESSERA_") (Array.to_list (Unix.environment ())) in
  digest ("files", version, setup, fallen_back (), List.sort compare settings)
