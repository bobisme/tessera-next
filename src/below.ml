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

let has t name = match Hashtbl.find_opt t.numbers name with Some i -> i / 8 < Bytes.length t.bits && Bytes.get_uint8 t.bits (i / 8) land (1 lsl (i land 7)) <> 0 | None -> false
