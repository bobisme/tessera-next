(* Letters of all languages, for the evaluator only: native programs use the tables of Rust. How the tables are written says
   test/letters.py, which makes them. *)

let numbers table = List.map int_of_string (String.split_on_char ' ' table)

(* One byte for each character: does it have the property? *)
let marks table =
  lazy
    (let all = Bytes.make 0x110000 '\000' in
     let step (at, on) count =
       if on then Bytes.fill all at count '\001';
       (at + count, not on)
     in
     ignore (List.fold_left step (0, false) (numbers table));
     all)

let has table code = Bytes.get (Lazy.force table) code <> '\000'
let is_letter = has (marks Letter_tables.alphabetic)
let is_upper = has (marks Letter_tables.uppercase)
let is_lower = has (marks Letter_tables.lowercase)
let is_cased = has (marks Letter_tables.cased)
let is_ignorable = has (marks Letter_tables.ignorable)

(* What a character becomes, for those that change. *)
let changes runs special =
  lazy
    (let all = Hashtbl.create 2048 in
     let rec simple = function
       | first :: last :: step :: distance :: rest ->
           let rec go code =
             if code <= last then (
               Hashtbl.replace all code [ code + distance ];
               go (code + step))
           in
           go first;
           simple rest
       | _ -> ()
     in
     let rec several = function
       | code :: count :: rest ->
           Hashtbl.replace all code (List.filteri (fun i _ -> i < count) rest);
           several (List.filteri (fun i _ -> i >= count) rest)
       | [] | [ _ ] -> ()
     in
     simple (numbers runs);
     several (numbers special);
     all)

let to_upper = changes Letter_tables.to_upper Letter_tables.special_upper
let to_lower = changes Letter_tables.to_lower Letter_tables.special_lower

let runes text =
  let rec go i found =
    if i = String.length text then Array.of_list (List.rev found)
    else
      let d = String.get_utf_8_uchar text i in
      go (i + Uchar.utf_decode_length d) (Uchar.to_int (Uchar.utf_decode_uchar d) :: found)
  in
  go 0 []

let changed table own text =
  let all = runes text in
  let out = Buffer.create (String.length text) in
  let one i code =
    let new_ = match own all i code with Some other -> [ other ] | None -> Option.value ~default:[ code ] (Hashtbl.find_opt (Lazy.force table) code) in
    List.iter (fun code -> Buffer.add_utf_8_uchar out (Uchar.of_int code)) new_
  in
  Array.iteri one all;
  Buffer.contents out

let upper = changed to_upper (fun _ _ _ -> None)

(* The sigma at the end of a word has a form of its own. *)
let lower =
  let rec letter_beside all i step =
    let i = i + step in
    i >= 0 && i < Array.length all && if is_ignorable all.(i) then letter_beside all i step else is_cased all.(i)
  in
  changed to_lower (fun all i code -> if code = 0x3A3 && letter_beside all i (-1) && not (letter_beside all i 1) then Some 0x3C2 else None)
