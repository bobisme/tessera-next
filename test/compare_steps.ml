(* The types in Tessera against those in OCaml: files of random steps, half of them with the types of our programs.

   compare_steps SEED COUNT FOLDER   COUNT files of about 150 steps; the programs stand somewhere in this folder
   compare_steps FILE                only prints what OCaml says to it *)

open Tessera
open Types

let pick list = List.nth list (Random.int (List.length list))
let chance percent = Random.int 100 < percent

(* The files so far, as lines, the last one first, and how many types they have. *)
type file = { mutable lines : string list; mutable count : int; known : (string, int) Hashtbl.t; unknowns : (int, int) Hashtbl.t; table : table }

let write file words = file.lines <- String.concat "\t" words :: file.lines

let add file words =
  write file words;
  file.count <- file.count + 1;
  file.count - 1

let all numbers = String.concat " " (List.map string_of_int numbers)

(* The number of this type in the file. Its unknowns get new ones. *)
let rec put file ty =
  let ty = look ty in
  match ty with
  | Unknown u -> (
      match Hashtbl.find_opt file.unknowns u.id with
      | Some i -> i
      | None ->
          let i = add file [ "fresh" ] in
          Hashtbl.replace file.unknowns u.id i;
          i)
  | _ -> (
      let has_unknown = String.contains (show ~exact:true ty) '_' in
      let key = show ~exact:true ty in
      match if has_unknown then None else Hashtbl.find_opt file.known key with
      | Some i -> i
      | None ->
          let i =
            match ty with
            | Con (name, parts) ->
                let parts = match if is_kinds name then shape file.table name [] else Basic with Cases cases -> List.concat_map snd cases | _ -> parts in
                let parts = List.map (put file) parts in add file [ "con"; name; all parts ]
            | Tuple parts -> let parts = List.map (put file) parts in add file [ "tuple"; all parts ]
            | Fun (params, result) ->
                let params = List.map (put file) params in
                let result = put file result in
                add file [ "fun"; all params; string_of_int result ]
            | Var name -> add file [ "var"; name ]
            | Unknown _ -> assert false
          in
          if not has_unknown then Hashtbl.replace file.known key i;
          i)

let declare file (table : table) library name =
  let d = Hashtbl.find table name in
  let cases = match d.shape with Cases cases -> List.map (fun (case, parts) -> (case, List.map (put file) parts)) cases | _ -> [] in
  let fields = match d.shape with Record fields -> List.map (fun (field, ty) -> (field, put file ty)) fields | _ -> [] in
  let marks = (if d.ordered then [ "ordered" ] else []) @ (if d.opaque then [ "opaque" ] else []) @ if List.mem name library then [ "library" ] else [] in
  write file [ "type"; name; String.concat " " d.params; String.concat " " marks ];
  List.iter (fun (field, ty) -> write file ([ "field"; field; string_of_int ty ] @ if List.mem field d.defaults then [ "default" ] else [])) fields;
  List.iteri (fun tag (case, parts) -> write file ([ "case"; case; all parts ] @ Option.to_list (List.assoc_opt tag d.words))) cases;
  List.iter (fun (sign, asked) -> write file [ "own"; sign; String.concat " " (List.map (fun (group, i) -> Printf.sprintf "%s:%d" group i) asked) ]) d.own

(* ---- types that nobody wrote ---- *)

let con name = Con (name, [])
let kinds parts = Con ("(" ^ String.concat " | " (List.sort compare (List.map (show ~exact:true) parts)) ^ ")", [])
let wrong = Con ("Wrong", [ i64; option string ])

let own_types : table =
  let a = Var "a" and b = Var "b" in
  let kinds_of parts = match kinds parts with Con (name, _) -> (name, declared [] (Cases (List.sort compare (List.map (fun one -> (show ~exact:true one, [ one ])) parts)))) | _ -> assert false in
  let ordered d = { d with ordered = true } in
  Hashtbl.of_seq
    (List.to_seq
       [
         ("I64", declared [] Basic); ("Array", declared [ "a" ] Basic);
         ("Option", declared [ "a" ] (Cases [ ("None", []); ("Some", [ a ]) ]));
         ("Result", declared [ "a"; "e" ] (Cases [ ("Ok", [ a ]); ("Err", [ Var "e" ]) ]));
         ("Descending", declared [ "a" ] (Cases [ ("Descending", [ a ]) ]));
         ("IOError", declared [] (Cases [ ("fs.NotFound", []); ("io.Failed", [ string ]) ]));
         ("Row", { (declared [] (Record [ ("size", i64); ("in", bool); ("Size", option f64) ])) with defaults = [ "in" ] });
         ("Row'", declared [] (Record [ ("a'b", con "Row") ]));
         ("report/Row", { (declared [ "a" ] (Record [ ("a", a); ("more", Fun ([ a ], a)) ])) with opaque = true });
         ("moves/Row", declared [ "a" ] (Record [ ("a", a) ]));
         ("Size", { (ordered (declared [] (Cases [ ("Small", []); ("Large", []) ]))) with words = [ (1, "x-large") ] });
         ("Other", declared [] (Cases [ ("A", []); ("B", [ i64 ]) ]));
         ("Tree", ordered (declared [ "a" ] (Cases [ ("Leaf", []); ("Node", [ Con ("Tree", [ a ]); a; Con ("Tree", [ a ]) ]) ])));
         ("Grow", ordered (declared [ "a" ] (Cases [ ("Stop", []); ("On", [ a; Con ("Grow", [ Con ("Descending", [ a ]) ]) ]) ])));
         ("Pair", { (ordered (declared [ "a"; "b" ] (Cases [ ("First", [ a ]); ("Both", [ a; b ]) ]))) with words = [ (0, "first"); (1, "a \"b\"") ] });
         ("Wrong", declared [ "a"; "b" ] (Cases [ ("Left", [ a ]); ("Right", [ b; Tuple [ a; b ] ]) ]));
         ("Problem", declared [] (Cases [ ("Bad", []) ]));
         (* With operators, which can lead back to the type that holds them. *)
         ("Money", { (declared [] (Cases [ ("Cents", [ i64 ]) ])) with own = List.map (fun sign -> (sign, [])) [ "+"; "-"; "×"; "0"; "1"; "<" ] });
         ("Vec", { (declared [ "a" ] (Cases [ ("Vec", [ a ]) ])) with own = [ ("0", [ ("Num", 0) ]); ("+", [ ("Num", 0) ]) ] });
         ("Own", { (declared [ "a"; "b" ] (Cases [ ("Own", [ a ]); ("Not", [ b ]) ])) with own = [ ("<", [ ("Ord", 0); ("Num", 1) ]) ] });
         ("Ring", ordered (declared [ "a" ] (Cases [ ("End", []); ("Link", [ Con ("Own", [ Con ("Ring", [ a ]); a ]) ]) ])));
         ("Swell", ordered (declared [ "a" ] (Cases [ ("Flat", []); ("Up", [ Con ("Own", [ Con ("Swell", [ Con ("Descending", [ a ]) ]); i64 ]) ]) ])));
         kinds_of [ con "IOError"; con "Problem" ]; kinds_of [ con "IOError"; wrong; con "report/Problem" ];
       ])

let own_library = [ "I64"; "Array"; "Option"; "Result"; "Descending"; "IOError" ]

(* More than one for a name that is likely to matter. *)
let own_heads =
  [ ("I64", 0); ("I64", 0); ("F64", 0); ("String", 0); ("Bool", 0); ("Rune", 0); ("date.Date", 0); ("Array", 1); ("Array", 1); ("Option", 1); ("Option", 1); ("Result", 2); ("Result", 2);
    ("Dict", 2); ("Set", 1); ("Descending", 1); ("IOError", 0); ("Row", 0); ("Row'", 0); ("report/Row", 1); ("moves/Row", 1); ("Size", 0); ("Other", 0); ("Tree", 1);
    ("Pair", 2); ("Wrong", 2); ("Problem", 0); ("report/Problem", 0);
    ("Money", 0); ("Money", 0); ("Vec", 1); ("Own", 2); ("Own", 2); ("Ring", 1) ]

let some_kinds = [ kinds [ con "IOError"; con "Problem" ]; kinds [ con "IOError"; wrong; con "report/Problem" ] ]

(* Grow is refused by `belongs` at once or after 100 steps, each with a larger type: only now and then. *)
let rec random_type depth =
  let below () = random_type (depth - 1) in
  match Random.int 20 with
  | 0 | 1 -> Var (pick [ "a"; "b"; "e" ])
  | 2 | 3 when depth > 0 -> Tuple (List.init (2 + Random.int 2) (fun _ -> below ()))
  | 4 | 5 when depth > 0 -> Fun (List.init (Random.int 3) (fun _ -> below ()), below ())
  | 6 -> pick some_kinds
  | 7 -> pick [ con "IOError"; con "Problem"; wrong ]
  | 8 when depth > 0 && chance 20 -> Con (pick [ "Grow"; "Swell" ], [ i64 ])
  | 9 when depth > 0 -> result (below ()) (pick some_kinds)
  | _ ->
      let name, n = pick (if depth > 0 then own_heads else List.filter (fun (_, n) -> n = 0) own_heads) in
      Con (name, List.init n (fun _ -> below ()))

(* ---- types of our programs ---- *)

let rec files folder =
  let inside name =
    let path = Filename.concat folder name in
    if name.[0] = '.' || List.mem name [ "_build"; "target"; "node_modules" ] then []
    else if Sys.is_directory path then files path
    else if Filename.check_suffix name ".tes" then [ path ]
    else []
  in
  List.concat_map inside (List.sort compare (Array.to_list (Sys.readdir folder)))

let rec size ty = match look ty with Con (_, parts) | Tuple parts -> List.fold_left (fun n ty -> n + size ty) 1 parts | Fun (params, result) -> size (Tuple (result :: params)) | _ -> 1

let of_program path =
  match Files.program ~read:Build.try_read path (Build.read_file path) with
  | Ok program, _ ->
      let seen = Hashtbl.create 100 in
      let rec go (e : Typed.expr) =
        if size e.ty < 40 then Hashtbl.replace seen (show ~exact:true e.ty) e.ty;
        List.iter go (Typed.children e)
      in
      Hashtbl.iter (fun _ (f : Typed.func) -> if f.at.file <> "library" then Option.iter go (Typed.the_body f)) program.functions;
      let found = List.map snd (List.sort compare (List.of_seq (Hashtbl.to_seq seen))) in
      if List.length found < 5 then None else Some (program.types, found)
  | Error _, _ -> None

(* ---- a file ---- *)

(* The same type with some parts unknown, or with another part. *)
let rec changed unknown other ty =
  let inside = changed unknown other in
  if chance 12 then unknown ()
  else if chance 4 then other ()
  else
    match look ty with
    | Con (name, parts) -> Con (name, List.map inside parts)
    | Tuple parts -> Tuple (List.map inside parts)
    | Fun (params, result) -> Fun (List.map inside params, inside result)
    | ty -> ty

let names =
  [ "Row"; "report/Row"; "Row'"; "(moves/Problem | IOError)"; "a/b/c"; "/"; "x/"; "é/ü"; "größe"; "size"; "Size"; "in"; "match"; "a b"; "a'b"; "fs.NotFound"; "a.b.c"; "x="; "="; "_a"; "9a"; "a9"; "\"";
    "(A' | x/B' | y/C a/D)"; "日/本.x" ]

let make programs =
  let table, library, some =
    if chance 50 && programs <> [] then
      let table, found = pick programs in
      (table, List.of_seq (Hashtbl.to_seq_keys (Lazy.force Check.library |> fst).Scope.table), fun () -> pick found)
    else (own_types, own_library, fun () -> random_type 3)
  in
  let file = { lines = []; count = 0; known = Hashtbl.create 50; unknowns = Hashtbl.create 20; table } in
  (* The types of which a type speaks, and those of which these speak. *)
  let told = Hashtbl.create 20 in
  let rec tell ty =
    match ty with
    | Con (name, parts) ->
        List.iter tell parts;
        if Hashtbl.mem table name && not (Hashtbl.mem told name) then (
          Hashtbl.replace told name ();
          (match (Hashtbl.find table name).shape with Cases cases -> List.iter (fun (_, parts) -> List.iter tell parts) cases | Record fields -> List.iter (fun (_, ty) -> tell ty) fields | Basic -> ());
          declare file table library name)
    | Tuple parts -> List.iter tell parts
    | Fun (params, result) -> List.iter tell (result :: params)
    | Var _ | Unknown _ -> ()
  in
  let pool = List.init 8 (fun _ -> some ()) in
  List.iter tell pool;
  (* OCaml has the kinds of such a type only in the table. *)
  List.iter (fun name -> if is_kinds name then tell (con name)) (List.sort compare (List.of_seq (Hashtbl.to_seq_keys table)));
  if table == own_types then List.iter (fun name -> tell (con name)) (List.sort compare (List.of_seq (Hashtbl.to_seq_keys table)));
  List.iter (fun group -> if chance 50 then write file [ "given"; group; pick [ "a"; "b"; "e" ] ]) [ "Eq"; "Key"; "Ord"; "Num" ];
  let started = file.count in
  let unknowns = Array.init 6 (fun _ -> fresh ()) in
  (* Often one that is there already, so that something is known of it. *)
  let unknown () =
    if chance 30 then unknowns.(Random.int 6) <- fresh ();
    unknowns.(Random.int 6)
  in
  let one () = changed unknown (fun () -> if table == own_types then random_type 1 else pick pool) (if chance 80 then pick pool else some ()) in
  let two () = let ty = if chance 80 then pick pool else some () in let other () = pick pool in (changed unknown other ty, changed unknown other ty) in
  let number ty = string_of_int (put file ty) in
  let numbers list = all (List.map (put file) list) in
  let now () = (file.count, Hashtbl.copy file.known, Hashtbl.copy file.unknowns) in
  let return (count, known, unknowns) =
    let into table old = Hashtbl.reset table; Hashtbl.iter (Hashtbl.replace table) old in
    file.count <- count;
    into file.known known;
    into file.unknowns unknowns
  in
  let open_ = ref [] and just_back = ref false and undone = ref (now ()) in
  for _ = 1 to 60 + Random.int 60 do
    let back = !just_back in
    just_back := false;
    match Random.int 34 with
    | (0 | 1 | 2 | 3) when back -> write file [ "again" ]; return !undone
    | (4 | 5 | 6) when back && file.count > started -> write file [ "peek"; string_of_int (Random.int file.count) ]; just_back := chance 50
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 -> let a, b = if chance 70 then two () else (one (), one ()) in let a = put file a in let b = put file b in write file [ "unify"; all [ a; b ] ]; write file [ "show"; all [ a; b ] ]
    | 7 | 8 | 9 -> open_ := now () :: !open_; write file [ "attempt" ]
    | 10 | 11 | 12 when !open_ <> [] ->
        let before = List.hd !open_ in
        open_ := List.tl !open_;
        if chance 40 then write file [ "keep" ]
        else (
          write file [ "back" ];
          undone := now ();
          return before;
          just_back := true)
    | 10 | 11 | 12 | 13 -> if file.count > 0 then write file [ "show"; string_of_int (Random.int file.count) ]
    | 14 -> let u = unknown () in let a = put file u in let b = put file (one ()) in write file [ "holds"; all [ a; b ] ]
    | 15 | 16 | 17 -> let ty = number (one ()) in write file [ "group"; pick [ "Eq"; "Key"; "Ord"; "Num"; "Eq"; "Ord"; "Sum"; "Other" ]; ty ]
    | 18 -> let ty = number (one ()) in write file [ "order"; ty ]
    | 19 | 20 -> let ty = number (one ()) in write file [ "demand"; pick [ "Eq"; "Ord"; "Ord"; "Num"; "Sum" ]; ty ]
    | 21 | 22 | 23 ->
        let a, b =
          match Random.int 5 with
          | 0 -> let ty = one () in (ty, result ty (one ()))
          | 1 -> let ty = one () in (pick [ option ty; result ty (one ()) ], ty)
          | 2 -> let ty = one () in (array ty, array (pick [ option ty; result ty string ]))
          | 3 -> two ()
          | _ -> (one (), one ())
        in
        let a = put file a in let b = put file b in write file [ "expect"; all [ a; b ] ]
    | 24 -> let ty = number (pick [ one (); option (one ()); result (one ()) (one ()) ]) in write file [ "inside"; ty ]
    | 25 -> let ty = numbers (if chance 20 then [] else [ pick [ one (); result (one ()) (one ()); result (one ()) (pick (pick pool :: if table == own_types then some_kinds else [])) ] ]) in write file [ "returns"; ty ]
    | 26 | 27 -> let ty = one () in tell ty; let name, parts = (match look ty with Con (name, parts) when not (is_kinds name) -> (name, parts) | _ -> ("I64", [])) in let parts = numbers parts in write file [ "shape"; name; parts ]
    | 28 -> write file [ "names"; pick names ]
    | 29 -> let ty = number (one ()) in let a = put file (one ()) in let b = put file (one ()) in ignore (add file [ "put"; ty; "a b"; all [ a; b ] ])
    | 30 | 31 when table == own_types ->
        let want = put file (pick some_kinds) in
        let ty = put file (if chance 30 then one () else changed unknown (fun () -> i64) (pick (wrong :: con "IOError" :: con "Problem" :: con "report/Problem" :: some_kinds))) in
        write file [ "error"; all [ want; ty ] ]
    | _ when table == own_types ->
        let good, other = two () in
        let bad = pick (one () :: some_kinds) in
        let from = pick [ bad; unknown (); con "IOError"; con "Problem"; wrong; pick some_kinds; one () ] in
        let ty = if chance 5 then one () else result other from in
        let three = numbers [ good; bad; ty ] in
        write file [ "result"; three; pick [ "handOn"; "keep" ] ]
    | _ -> let a = put file (one ()) in let b = put file (one ()) in write file [ "error"; all [ a; b ] ]
  done;
  String.concat "\n" (List.rev file.lines) ^ "\n"

(* ---- both ---- *)

let workers = 4
let limit = 1500

let compare_all seed count folder =
  Random.init seed;
  let programs = List.filter_map of_program (List.filter (fun path -> Filename.check_suffix path "program.tes" || Filename.check_suffix path "main.tes") (files folder)) in
  let own = Filename.temp_dir "tessera-steps" "" in
  let command = Filename.concat own "steps" in
  let source = Filename.concat folder "programs/compiler/src/main.tes" in
  (match Files.program ~read:Build.try_read source (Build.read_file source) with
  | Ok program, _ -> Build.link (Lower.run program) command
  | Error ((at, message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" at.file at.line at.col message)
  | Error [], _ -> assert false);
  flush_all ();
  let worker n =
    match Child.fork () with
    | 0 ->
        let path = Filename.concat own (string_of_int n) in
        let differ = ref 0 and steps = ref 0 and large = ref 0 and newer = ref 0 in
        let seen = Hashtbl.create 100 in
        for i = 0 to count - 1 do
          if i mod workers = n then (
            Random.init ((seed * 1_000_000) + i);
            let text = make programs in
            match Steps.of_text ~limit text with
            | exception Steps.Too_large -> incr large
            | exception wrong -> Build.write_file "/tmp/opencode/tessera-steps" text; Printf.printf "file %d: %s\n%!" i (Printexc.to_string wrong); Unix._exit 1
            | wanted ->
                steps := !steps + List.length (String.split_on_char '\n' text) - 1;
                List.iter
                  (fun line ->
                    let rest = Str.global_replace (Str.regexp "expected .*, got [^;]*") "expected" line in
                    if String.length rest < 200 then Hashtbl.replace seen rest (1 + Option.value (Hashtbl.find_opt seen rest) ~default:0))
                  (String.split_on_char '\n' wanted.out);
                Build.write_file path text;
                let got = Build.execute command [ "types"; path ] in
                if !Steps.new_from <> None then incr newer;
                if not (Steps.same wanted got) then (
                  incr differ;
                  if !differ = 1 then (
                    let kept = Printf.sprintf "/tmp/opencode/tessera-steps-%d" i in
                    Build.write_file kept text;
                    let rec first n = function x :: a, y :: b when x = y -> first (n + 1) (a, b) | x :: _, y :: _ -> (n, x, y) | x :: _, [] -> (n, x, "nothing") | [], y :: _ -> (n, "nothing", y) | [], [] -> (n, "", "") in
                    let n, x, y = first 1 (String.split_on_char '\n' wanted.out, String.split_on_char '\n' (got.out ^ got.err)) in
                    Printf.printf "%s, line %d of the output:\n  OCaml   %s\n  Tessera %s\n%!" kept n x y)))
        done;
        (if Sys.file_exists path then Sys.remove path);
        Build.write_file (path ^ ".said") (Marshal.to_string (!steps, !large, !differ, !newer, List.of_seq (Hashtbl.to_seq seen)) []);
        Unix._exit 0
    | pid -> pid
  in
  let pids = List.init workers worker in
  let how pid = match snd (Unix.waitpid [] pid) with Unix.WEXITED 0 -> "" | WEXITED code -> Printf.sprintf "code %d" code | WSIGNALED n | WSTOPPED n -> Printf.sprintf "signal %d" n in
  (match List.filter (( <> ) "") (List.map how pids) with [] -> () | ended -> failwith ("a worker ended early: " ^ String.concat ", " ended));
  let said = List.init workers (fun n -> let path = Filename.concat own (string_of_int n ^ ".said") in let text = Build.read_file path in Sys.remove path; (Marshal.from_string text 0 : int * int * int * int * (string * int) list)) in
  Sys.remove command;
  Unix.rmdir own;
  let sum f = List.fold_left (fun n one -> n + f one) 0 said in
  let differ = sum (fun (_, _, n, _, _) -> n) in
  Printf.printf "types: %d files, %d steps, types of %d programs: %s (%d files left out, their types get too large)\n" count (sum (fun (n, _, _, _, _) -> n)) (List.length programs)
    (if differ = 0 then "all the same" else Printf.sprintf "%d files NOT the same" differ) (sum (fun (_, n, _, _, _) -> n));
  let newer = sum (fun (_, _, _, n, _) -> n) in
  if newer > 0 then Printf.printf "%d of them only up to a form that is new in OCaml\n" newer;
  if Sys.getenv_opt "TESSERA_MESSAGES" <> None then (
    let seen = Hashtbl.create 100 in
    List.iter (fun (_, _, _, _, lines) -> List.iter (fun (line, n) -> if String.starts_with ~prefix:"expected" line || String.starts_with ~prefix:"sort" line || List.mem line [ "good"; "no"; "true"; "false"; "known"; "none" ] then Hashtbl.replace seen line (n + Option.value (Hashtbl.find_opt seen line) ~default:0)) lines) said;
    List.iter (fun (line, n) -> Printf.printf "%7d %s\n" n line) (List.filteri (fun i _ -> i < 60) (List.sort (fun (_, a) (_, b) -> compare b a) (List.of_seq (Hashtbl.to_seq seen)))));
  if differ > 0 then (
    print_endline "A mistake in one of the two. Or a new form that only OCaml has: then say so in src/, see src/not_in_tessera.ml.";
    exit 1)

let () =
  match Array.to_list Sys.argv with
  | [ _; seed; count; folder ] -> compare_all (int_of_string seed) (int_of_string count) folder
  | [ _; file ] -> print_string (Steps.of_text (Build.read_file file)).out
  | _ -> prerr_endline "compare_steps SEED COUNT FOLDER, or compare_steps FILE"; exit 2
