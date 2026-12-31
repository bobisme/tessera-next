(* Does `tessera check` go through the whole program once for each file? Then four times as many files cost sixteen times as much. On 2026-12-30 it went through
   all types for each file, and 3.6 M lines took more than 16 minutes (bn-1uwq).

   So this goes the way of the command, with small files that have one of each form, and counts no time but the items of tables that were gone through one after
   the other (Hashtbl.walked), and the bytes that are kept. Both are exact, also on a busy PC. A walk through a list it does not see: ./check growth does.

   With n files that is a + b × n + c × n × n: a is the library, and c what every file costs for every other one. Three sizes give c. *)

open Tessera

let n = 8

(* Each file uses the first one, and the last one uses all. Not a chain: each file copies the names of all below it into world.reaches (bn-2lvh).
   A form that the compiler looks at in a way of its own belongs here. All names have two digits, so that each file has as many bytes as any other. *)
let file f ~changed =
  let f = Printf.sprintf "%02d" f in
  (if f = "00" then "" else "use self.file00\n")
  ^ Str.global_replace (Str.regexp_string "##") f
      ("use std.io\n\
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
       \  ← io.print(s)\n\
        test count##\n\
       \  2 ⇒ " ^ (if changed then "4" else "3") ^ "\n")

let run files ~changed =
  let read path = let f = int_of_string (String.sub path 4 2) in Ok (file f ~changed:(changed && f = files / 2)) in
  let main = String.concat "" (List.init files (Printf.sprintf "use self.file%02d\n")) ^ "main(input: String) → String ← input\n" in
  let before = !Hashtbl.walked in
  match Files.program ~keep:0 ~whole:false ~on_call:ignore ~on_dropped:ignore ~on_unused:ignore ~package:Manifest.somewhere ~read (Printf.sprintf "main%02d.tes" files) main with
  | Ok _, _ -> !Hashtbl.walked - before
  | Error (((pos : Syntax.pos), message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message)
  | Error [], _ -> assert false

(* In an empty cache: the items gone through and the bytes kept, at first, with nothing changed, and after a new body in one file. *)
let costs files =
  let folder = Build.cache_folder "checked" in
  let clear () = if Sys.file_exists folder then Array.iter (fun name -> Sys.remove (Filename.concat folder name)) (Sys.readdir folder) in
  clear ();
  let first = run files ~changed:false in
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
