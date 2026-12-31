(* Names of files as texts, for the evaluator: the same as backend/runtime/src/names.rs, where the reasons stand. *)

let first = 0x10FE80

let of_bytes name =
  let out = Buffer.create (String.length name) in
  let put c = Buffer.add_utf_8_uchar out (Uchar.of_int (first + Char.code c - 0x80)) in
  let rec go i =
    if i < String.length name then (
      let found = String.get_utf_8_uchar name i in
      let size = Uchar.utf_decode_length found and c = Uchar.to_int (Uchar.utf_decode_uchar found) in
      if not (Uchar.utf_decode_is_valid found) then (put name.[i]; go (i + 1))
      else (
        let part = String.sub name i size in
        if first <= c && c < first + 128 then String.iter put part else Buffer.add_string out part;
        go (i + size)))
  in
  go 0;
  Buffer.contents out

(* None: no name has this text. *)
let to_bytes text =
  let out = Buffer.create (String.length text) in
  let rec go i =
    if i < String.length text then (
      let found = String.get_utf_8_uchar text i in
      let size = Uchar.utf_decode_length found and c = Uchar.to_int (Uchar.utf_decode_uchar found) in
      if first <= c && c < first + 128 then Buffer.add_char out (Char.chr (0x80 + c - first)) else Buffer.add_string out (String.sub text i size);
      go (i + size))
  in
  go 0;
  let name = Buffer.contents out in
  if of_bytes name = text then Some name else None
