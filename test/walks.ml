(* Does `tessera check` go through the whole program once for each file? Then four times as many files cost sixteen times as much. On 2026-12-30 it went through
   all types for each file, and 3.6 M lines took more than 16 minutes (bn-1uwq).

   So this goes the way of the command, with small files that have one of each form, and counts no time but the items of tables that were gone through one after
   the other (Hashtbl.walked), and the bytes that are kept. Both are exact, also on a busy PC. A walk through a list it does not see: ./check growth does.

   With n files that is a + b × n + c × n × n: a is the library, and c what every file costs for every other one. Three sizes give c. *)

open Tessera

let n = 8

(* Each file uses the first one and the one before it, so that all before it are below it; and the last one uses all.
   A form that the compiler looks at in a way of its own belongs here. All names have two digits, so that each file has as many bytes as any other. *)
let file f ~changed =
  (* Two chains through all files before this one: what is kept about the last of them hangs on the bodies of all. *)
  let chains =
    if f = 0 then "pub type Hold ← ⟨work: I64 → I64⟩\npub hand00(h: Hold) → I64 ← 1\npub go00(a: I64) → I64 ← a\n"
    else
      Printf.sprintf
        "pub hand##(h: Hold) → I64 ← self.file%02d.hand%02d(h) + 1\npub type S## ← ⟨hold: Hold⟩\n  f\"{s}\" ← f\"{hand##(s.hold)}\"\npub go##(a: I64) → I64 ← far##(a, 1)\nfar##(a: I64, n: I64) → I64\n  shrinks n\n  ← if n ≤ 0 then self.file%02d.go%02d(a) else far##(a, n - 1)\n"
        (f - 1) (f - 1) (f - 1) (f - 1)
  in
  let f = Printf.sprintf "%02d" f in
  Str.global_replace (Str.regexp_string "##") f
      (chains ^ "\
        pub type T## ← ⟨n: I64, name: String⟩\n\
        pub type K## ← A##(I64) | B##\n\
        pub type L## ← ⟨n: I64, xs: Array I64 [n], at: I64[0..<24]⟩\n\
        pub type D## ← ⟨month: I64, day: I64⟩\n\
       \  requires isDay##(month, day)\n\
        pub isDay##(m: I64, d: I64) → Bool ← m ≤ 12 ∧ d ≤ 31\n\
        pub first##: D## ← ⟨month: 2, day: 3⟩\n\
        pub made##() → L## ← L##⟨n: 2, xs: [1, 2], at: 3⟩\n\
        pub count##(n: I64) → I64\n\
       \  requires n ≥ 0\n\
       \  ← n + " ^ (if changed then "2" else "1") ^ "\n\
        power##(base: I64, n: I64) → I64\n\
       \  requires n ≥ 0\n\
       \  shrinks n\n\
       \  ← if n = 0 then 1 else base × power##(base, n - 1)\n\
        firsts##(xs: Array I64) → Array I64 ← take(xs, count##(2))\n\
        pub say##(s: String) → Result Unit IOError\n\
       \  uses stdout\n\
       \  ← std.io.print(s)\n\
        test count##\n\
       \  2 ⇒ " ^ (if changed then "4" else "3") ^ "\n")

let run files ~changed =
  let read path = let f = int_of_string (String.sub path 4 2) in Ok (file f ~changed:(changed && f = files / 2)) in
  let main = String.concat "" (List.init files (fun f -> Printf.sprintf "a%02d ← self.file%02d.first%02d\n" f f f)) ^ "main(input: String) → String ← input\n" in
  let before = !Hashtbl.walked in
  match Files.program ~keep:0 ~wanted:Mistakes ~on_call:ignore ~on_dropped:ignore ~on_unused:ignore ~package:Manifest.somewhere ~files:(fun () -> List.init files (Printf.sprintf "file%02d.tes")) ~read (Printf.sprintf "main%02d.tes" files) main with
  | Ok _, _ -> !Hashtbl.walked - before
  | Error (((pos : Syntax.pos), message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message)
  | Error [], _ -> assert false

(* In an empty cache: the items gone through and the bytes kept, at first, with nothing changed, and after a new body in one file. *)
let costs files =
  let folder = Build.cache_folder "checked" in
  let clear () = if Sys.file_exists folder then Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder) in
  clear ();
  let first = run files ~changed:false in
  (* What the evaluator has made ready: a function for the rule of each file, if all files share it. *)
  let ready = match !Fitting.asked with Some { known; _ } -> Eval.Known.length known.ready | None -> 0 in
  if ready < files then failwith (Printf.sprintf "%d functions are ready behind a check of %d files: the evaluator starts anew for each file or value (test/walks.ml)" ready files);
  let kept = Array.fold_left (fun sum name -> sum + (Unix.stat (Filename.concat folder name)).st_size) 0 (Sys.readdir folder) in
  let same = run files ~changed:false in
  let changed = run files ~changed:true in
  clear ();
  [ ("items at first", first); ("bytes kept", kept); ("items with nothing changed", same); ("items after a new body", changed) ]

(* What is wrong. Numbers of types and functions grow by a digit now and then, so a kept file may have a few bytes more; one path has more than ten. *)
let files () =
  let one ((what, one), ((_, two), (_, four))) =
    let c = float_of_int (four - (3 * two) + (2 * one)) /. float_of_int (6 * n * n) in
    if c < (if what = "bytes kept" then 4.0 else 0.5) then None
    else
      Some
        (Printf.sprintf "%s, with %d, %d and %d files: %d, %d, %d. That is %.1f for each file and each other one: something goes through the whole program for each file (test/walks.ml)" what n
           (2 * n) (4 * n) one two four c)
  in
  List.filter_map one (List.combine (costs n) (List.combine (costs (2 * n)) (costs (4 * n))))

(* Which files are below another one: bits against sets, for 200 files that each use up to three before them. As in the compiler, all are declared before the
   first question, so most questions are about files that came later than all the bits. *)
let below () =
  let numbers = Hashtbl.create 1 and state = Random.State.make [| 7 |] in
  let known = Array.make 200 (Below.none (), []) in
  let name = Printf.sprintf "file%d" in
  let declare i =
    let bits = Below.start numbers (name i) in
    let uses = if i = 0 then [] else List.init (Random.State.int state 4) (fun _ -> Random.State.int state i) in
    List.iter (fun other -> Below.use bits (fst known.(other))) uses;
    known.(i) <- (bits, List.sort_uniq compare (i :: List.concat_map (fun other -> snd known.(other)) uses))
  in
  List.iter declare (List.init 200 Fun.id);
  let one i =
    let bits, wanted = known.(i) in
    match List.filter (fun k -> Below.has bits (name k)) (List.init 210 Fun.id) with
    | has when has = wanted -> None
    | has -> Some (Printf.sprintf "below file%d are %s, not %s (test/walks.ml)" i (String.concat " " (List.map string_of_int wanted)) (String.concat " " (List.map string_of_int has)))
    | exception Invalid_argument why -> Some (Printf.sprintf "below file%d: %s (test/walks.ml)" i why)
  in
  (* A few files at a time, in any order. *)
  let sets round =
    let set = Below.empty () and state = Random.State.make [| round |] in
    let some = List.init (if round mod 4 = 3 then Below.most_few - 1 + (round mod 9) else 1 + (round mod 4)) (fun _ -> Random.State.int state 200) in
    List.iter (fun k -> Below.add set (fst known.(0)) (name k)) some;
    match List.find_opt (fun i -> Below.has_one_of (fst known.(i)) set <> List.exists (fun k -> List.mem k some) (snd known.(i))) (List.init 200 Fun.id) with
    | None -> None
    | Some i -> Some (Printf.sprintf "is one of %s below file%d? It says the opposite (test/walks.ml)" (String.concat " " (List.map string_of_int some)) i)
  in
  match List.filter_map one (List.init 200 Fun.id) @ List.filter_map sets (List.init 60 Fun.id) with first :: _ -> [ first ] | [] -> []
