(* A text that grows at its end by many short ones. Most have less than eight letters: a Buffer calls the C library for each of them. *)

type t = { mutable bytes : Bytes.t; mutable length : int }

external word_of : string -> int -> int64 = "%caml_string_get64u"
external set_word : Bytes.t -> int -> int64 -> unit = "%caml_bytes_set64u"

let create n = { bytes = Bytes.create (n + 8); length = 0 }

let more t n =
  let size = ref (2 * Bytes.length t.bytes) in
  while t.length + n + 8 > !size do size := 2 * !size done;
  let bytes = Bytes.create !size in
  Bytes.unsafe_blit t.bytes 0 bytes 0 t.length;
  t.bytes <- bytes

let add t text =
  let n = String.length text in
  if t.length + n + 8 > Bytes.length t.bytes then more t n;
  (* A text of OCaml ends in a word that belongs to it, so up to seven letters can be read there as one; and behind the end of `bytes` that counts there is always
     room for eight. *)
  if n < 8 then set_word t.bytes t.length (word_of text 0) else Bytes.unsafe_blit_string text 0 t.bytes t.length n;
  t.length <- t.length + n

let add_all t other =
  if t.length + other.length + 8 > Bytes.length t.bytes then more t other.length;
  Bytes.unsafe_blit other.bytes 0 t.bytes t.length other.length;
  t.length <- t.length + other.length

let contents t = Bytes.sub_string t.bytes 0 t.length
