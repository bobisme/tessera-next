(* 16 bytes that stand for a text, as the keys of what is kept in ~/.cache/tessera. MD5, as in the standard library, takes ten times as long: for a program that
   nobody has changed, that was a tenth of the work. This is no protection against somebody who looks for two texts with one digest, but whoever can write such
   texts here can write the kept results as well.

   Four lanes, each of which takes every fourth word, as in XXH64. A lane is another one after a word that differs, and stays so until another word that differs
   brings it back by chance: once in 2^64. *)

external word : string -> int -> int64 = "%caml_string_get64u"
external set_word : Bytes.t -> int -> int64 -> unit = "%caml_bytes_set64u"

let p1 = 0x9E3779B185EBCA87L
let p2 = 0xC2B2AE3D27D4EB4FL
let p3 = 0x165667B19E3779F9L

let[@inline] turned x by = Int64.logor (Int64.shift_left x by) (Int64.shift_right_logical x (64 - by))
let[@inline] with_word lane w = Int64.mul (turned (Int64.add lane (Int64.mul w p2)) 31) p1

(* Each bit of x changes about half of the bits. *)
let[@inline] spread x =
  let x = Int64.mul (Int64.logxor x (Int64.shift_right_logical x 33)) p2 in
  let x = Int64.mul (Int64.logxor x (Int64.shift_right_logical x 29)) p3 in
  Int64.logxor x (Int64.shift_right_logical x 32)

let string text =
  let n = String.length text in
  let a = ref (Int64.add p1 p2) and b = ref p2 and c = ref 0L and d = ref p1 in
  let whole = n land lnot 31 in
  (* No function for the four lines that stand here twice: with one, OCaml makes an object for each number. *)
  let i = ref 0 in
  while !i < whole do
    a := with_word !a (word text !i);
    b := with_word !b (word text (!i + 8));
    c := with_word !c (word text (!i + 16));
    d := with_word !d (word text (!i + 24));
    i := !i + 32
  done;
  (* Zeros fill the rest up; the length tells such a text from one that ends in zeros. *)
  if whole < n then (
    let rest = Bytes.make 32 '\000' in
    Bytes.blit_string text whole rest 0 (n - whole);
    let rest = Bytes.unsafe_to_string rest in
    a := with_word !a (word rest 0);
    b := with_word !b (word rest 8);
    c := with_word !c (word rest 16);
    d := with_word !d (word rest 24));
  let all from = List.fold_left (fun found lane -> Int64.add (Int64.mul (Int64.logxor found (spread lane)) p1) p3) from in
  let length = Int64.of_int n in
  let found = Bytes.create 16 in
  set_word found 0 (spread (all length [ !a; !b; !c; !d ]));
  set_word found 8 (spread (all (Int64.logxor length p2) [ !d; !b; !a; !c ]));
  Bytes.unsafe_to_string found

let substring text from size = string (String.sub text from size)
let file path = string (In_channel.with_open_bin path In_channel.input_all)
let to_hex = Stdlib.Digest.to_hex
