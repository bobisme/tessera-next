(* A place in a program, a mistake there, and texts and numbers as they stand in a program. The way to the machine code needs no more of what was written: in a
   file of its own, so that an edit of syntax.ml leaves what the tests keep of it (see test/results.ml). *)

(* A place in a file, both counted from 1. Columns count characters. *)
type pos = { file : string; line : int; col : int }

exception Mistake of pos * string

let error pos format = Printf.ksprintf (fun message -> raise (Mistake (pos, message))) format

(* In front of what a running program says. `main`: the file that the compiler was given; only the others are named. *)
let place ~main pos =
  if pos.file = "library" then Printf.sprintf "in the library, line %d: " pos.line
  else if pos.file = main then Printf.sprintf "line %d: " pos.line
  else
    (* Of a package: there can be two files with one name. *)
    let name = if Filename.dirname pos.file = Filename.dirname main then Filename.basename pos.file else pos.file in
    Printf.sprintf "in %s, line %d: " name pos.line

let utf8 rune =
  let buffer = Buffer.create 4 in
  Buffer.add_utf_8_uchar buffer (Uchar.of_int rune);
  Buffer.contents buffer

(* A text as it stands in a program. *)
let quoted ?(mark = '"') text =
  let buffer = Buffer.create (String.length text + 2) in
  Buffer.add_char buffer mark;
  String.iter
    (fun c ->
      match c with
      | '\n' -> Buffer.add_string buffer "\\n"
      | '\t' -> Buffer.add_string buffer "\\t"
      | '\r' -> Buffer.add_string buffer "\\r"
      | '\\' -> Buffer.add_string buffer "\\\\"
      | c when c = mark ->
          Buffer.add_char buffer '\\';
          Buffer.add_char buffer c
      | c -> Buffer.add_char buffer c)
    text;
  Buffer.add_char buffer mark;
  Buffer.contents buffer

(* As Rust writes it with {:?}: the shortest text that reads back as the same number. *)
let float_text x =
  let rec shortest n =
    let s = Printf.sprintf "%.*e" n x in
    if n >= 17 then s
    else if float_of_string s = x then upper n s
    else
      (* Above a power of two there is twice as much room as below: 2^-1017 is 7.120236347223045e-307, although ...0444e-307 is nearer to ...044. *)
      let up = next s in
      if float_of_string up = x then up else shortest (n + 1)
  (* The last digit is no 9 if this one is asked for: then a shorter text would have done. *)
  and next s =
    let e = String.index s 'e' in
    String.mapi (fun i c -> if i = e - 1 && c < '9' then Char.chr (Char.code c + 1) else c) s
  (* Exactly between two texts, as 999999999999990.25 is between .2 and .3: printf takes the even digit, Rust the upper one. *)
  and upper n s =
    let e = String.index s 'e' in
    let exact = Printf.sprintf "%.*e" (n + 60) x in
    let behind = String.sub exact (if n = 0 then e + 1 else e) 60 in
    if String.starts_with ~prefix:(String.sub s 0 e) exact && behind = "5" ^ String.make 59 '0' then
      let up = next s in
      if float_of_string up = x then up else s
    else s
  in
  if x = 0.0 then if 1.0 /. x < 0.0 then "-0.0" else "0.0"
  else
    let s = shortest 0 in
    let e = String.index s 'e' in
    let exponent = int_of_string (String.sub s (e + 1) (String.length s - e - 1) |> fun t -> if t.[0] = '+' then String.sub t 1 (String.length t - 1) else t) in
    let negative = s.[0] = '-' in
    let digits = String.concat "" (String.split_on_char '.' (String.sub s (Bool.to_int negative) (e - Bool.to_int negative))) in
    let n = String.length digits in
    let body =
      if exponent < -4 || exponent >= 16 then
        String.sub digits 0 1 ^ (if n > 1 then "." ^ String.sub digits 1 (n - 1) else "") ^ "e" ^ string_of_int exponent
      else if exponent < 0 then "0." ^ String.make (-exponent - 1) '0' ^ digits
      else if n <= exponent + 1 then digits ^ String.make (exponent + 1 - n) '0' ^ ".0"
      else String.sub digits 0 (exponent + 1) ^ "." ^ String.sub digits (exponent + 1) (n - exponent - 1)
    in
    (if negative then "-" else "") ^ body
