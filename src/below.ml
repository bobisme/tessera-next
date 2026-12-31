(* Which files does a file use, also through others? Itself counts, too.

   One bit for each file of the program. That still grows with the square of the files, but 12,000 files have less than 10 MB, where a table of names for each of
   them had 4 GB (bn-2lvh). A file is declared behind all that it uses, so it needs no bits beyond its own. *)

type t = { numbers : (string, int) Hashtbl.t (* of all files of a program that were declared, in this order *); bits : Bytes.t }

let none () = { numbers = Hashtbl.create 1; bits = Bytes.empty }

(* A new file. `numbers`: one table for the whole program. *)
let start numbers name =
  let own = Hashtbl.length numbers in
  Hashtbl.replace numbers name own;
  let bits = Bytes.make (8 * ((own / 64) + 1)) '\000' in
  Bytes.set_uint8 bits (own / 8) (1 lsl (own land 7));
  { numbers; bits }

(* It uses this other one, and so all that is below it. *)
let use t other =
  for i = 0 to (Bytes.length other.bits / 8) - 1 do
    Bytes.set_int64_ne t.bits (8 * i) (Int64.logor (Bytes.get_int64_ne t.bits (8 * i)) (Bytes.get_int64_ne other.bits (8 * i)))
  done

let has_number t i = i / 8 < Bytes.length t.bits && Bytes.get_uint8 t.bits (i / 8) land (1 lsl (i land 7)) <> 0
let has t name = match Hashtbl.find_opt t.numbers name with Some i -> has_number t i | None -> false

(* A set of files for which somebody asks in every file: whether this one uses one of them costs next to nothing, however many there are. Most sets have only one file, and there can be
   one for each name in the program, so they get bits only with more than `most_few`. *)
type set = { mutable few : int list; mutable files : Bytes.t }

let most_few = 16
let empty () = { few = []; files = Bytes.empty }

let put set i =
  let n = Bytes.length set.files in
  if i / 8 >= n then (
    let grown = Bytes.make (max (8 * ((i / 64) + 1)) (2 * n)) '\000' in
    Bytes.blit set.files 0 grown 0 n;
    set.files <- grown);
  Bytes.set_uint8 set.files (i / 8) (Bytes.get_uint8 set.files (i / 8) lor (1 lsl (i land 7)))

(* This file, of the same program as `t`. *)
let add set t name =
  let i = Hashtbl.find t.numbers name in
  if Bytes.length set.files > 0 then put set i
  else if not (List.mem i set.few) then (
    set.few <- i :: set.few;
    if List.compare_length_with set.few most_few > 0 then (
      List.iter (put set) set.few;
      set.few <- []))

let has_one_of t set =
  let rec go i = i >= 0 && (Int64.logand (Bytes.get_int64_ne t.bits (8 * i)) (Bytes.get_int64_ne set.files (8 * i)) <> 0L || go (i - 1)) in
  List.exists (has_number t) set.few || go ((min (Bytes.length t.bits) (Bytes.length set.files) / 8) - 1)
