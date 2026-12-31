(* Is a program with machine code that was kept (backend/object/src/kept.rs) the same to the byte as one that is made without it? Here are the ways to ask that; the
   suite asks a little (parts/same_code.ml), and ./check code SEED COUNT more (code_says.ml). *)

open Tessera

let writer () = Filename.concat (Lazy.force Build.backend) Build.object_writer

type made = { said : string (* how many were kept, or why there is no object *); code : int; bytes : string }

(* `store`: the folder where machine code is kept. `with_`: another writer. *)
let make ?store ?(with_ = writer ()) folder text =
  let base = Filename.concat folder (Printf.sprintf "object-%d" (Unix.getpid ())) in
  Build.write_file (base ^ ".clif") text;
  (try Sys.remove (base ^ ".o") with Sys_error _ -> ());
  let o = Build.execute with_ ([ base ^ ".clif"; base ^ ".o" ] @ Option.to_list store) in
  { said = o.err; code = o.code; bytes = (if o.code = 0 then Build.read_file (base ^ ".o") else "") }

(* Numbers from "3 of 5 functions were kept". *)
let kept made = try Scanf.sscanf made.said "%d of %d" (fun found all -> (found, all)) with Scanf.Scan_failure _ | Failure _ | End_of_file -> (-1, -1)

(* None: the same with and without. Of two that make no program only that counts: the words name another step of the same refusal. *)
let difference ?without ~store folder text =
  let without = match without with Some made -> made | None -> make folder text in
  let with_ = make ~store folder text in
  if with_.code <> 0 && without.code <> 0 then None
  else if with_.code <> without.code then Some (Printf.sprintf "code %d and not %d: %s%s" with_.code without.code with_.said without.said)
  else if with_.bytes <> without.bytes then Some "another object"
  else None

(* ---- changes of a text for Cranelift ---- *)

let pick all = List.nth all (Random.int (List.length all))

(* The places where this pattern matches, as (from, until). *)
let places pattern text =
  let pattern = Str.regexp pattern in
  let rec go from found =
    match Str.search_forward pattern text from with
    | at -> let until = Str.match_end () in go (max until (at + 1)) ((at, until) :: found)
    | exception Not_found -> found
  in
  go 0 []

let replaced text (from, until) by = String.concat "" [ String.sub text 0 from; by; String.sub text until (String.length text - until) ]

(* Another word at one place where the pattern matches. *)
let one_place pattern by text = match places pattern text with [] -> text | all -> let from, until = pick all in replaced text (from, until) (by (String.sub text from (until - from)))

let cut text = let at = Str.search_forward (Str.regexp "\ncode\n") text 0 in (String.sub text 0 at, String.sub text (at + 6) (String.length text - at - 6))

(* One function more in front, so that all others have other numbers. *)
let renumbered text =
  let list, code = cut text in
  let next = Str.global_substitute (Str.regexp "u0:\\([0-9]+\\)") (fun all -> Printf.sprintf "u0:%d" (int_of_string (Str.matched_group 1 all) + 1)) code in
  let list = String.concat "\n" (List.map (fun line -> match String.split_on_char ' ' line with [ "code"; name; hex; n ] -> Printf.sprintf "code %s %s %d" name hex (int_of_string n + 1) | _ -> line) (String.split_on_char '\n' list)) in
  Printf.sprintf "function local more#%d\n%s\ncode\nfunction u0:0(i64) -> i64 tail {\nblock0(v0: i64):\n    return v0\n}\n\n%s" (String.length text) list next

let any_number _ = string_of_int (match Random.int 4 with 0 -> 0 | 1 -> Random.int 10 | 2 -> Random.int 300 | _ -> Random.bits ())

(* Many of these make no program any more: then both have to refuse it. *)
let changes =
  [
    one_place "iconst\\.i[0-9]+ -?[0-9]+" (fun was -> List.hd (String.split_on_char ' ' was) ^ " " ^ any_number was);
    one_place "[+-][0-9]+$" (fun was -> Printf.sprintf "+%d" (8 * (String.length was + Random.int 5)));
    one_place "u0:[0-9]+" (fun _ -> Printf.sprintf "u0:%d" (Random.int 12));
    one_place "u1:[0-9]+" (fun _ -> Printf.sprintf "u1:%d" (Random.int 6));
    one_place "u[01]:[0-9]+" (fun was -> (if was.[1] = '0' then "u1" else "u0") ^ String.sub was 2 (String.length was - 2));
    one_place " \\(tail\\|system_v\\)$" (fun was -> if was = " tail" then " system_v" else " tail");
    one_place "\\b\\(iadd\\|isub\\|band\\|bor\\)\\b" (fun _ -> pick [ "iadd"; "isub"; "band"; "bor"; "imul" ]);
    one_place "icmp [a-z]+" (fun _ -> "icmp " ^ pick [ "eq"; "ne"; "slt"; "sle"; "ult" ]);
    one_place "\\bv[0-9]+\\b" (fun _ -> Printf.sprintf "v%d" (Random.int 20));
    one_place "\\b\\(fn\\|sig\\|gv\\|block\\)[0-9]+" (fun was -> String.sub was 0 (String.length was - 1) ^ string_of_int (Random.int 5));
    one_place "colocated " (fun _ -> "");
    one_place "i64" (fun _ -> pick [ "i32"; "f64"; "i8" ]);
    one_place "\n    [^\n]*" (fun _ -> "");
    one_place "\n    [^\n]*" (fun was -> was ^ was);
    one_place "^data [a-z0-9]+ [0-9a-f]+" (fun was -> was ^ "00");
    renumbered;
  ]

(* ---- damage ---- *)

let file_names = [ "new"; "old" ]

(* Where something stands and not only zeros: in front, among the slots, or in the entries. *)
let damage store =
  let path = Filename.concat store (pick file_names) in
  match Unix.openfile path [ Unix.O_RDWR ] 0 with
  | exception Unix.Unix_error _ -> ()
  | file ->
      let size = (Unix.fstat file).st_size in
      let start = 4096 + (32768 * 256) in
      let write at bytes = ignore (Unix.lseek file at Unix.SEEK_SET); ignore (Unix.write_substring file bytes 0 (String.length bytes)) in
      let some n = String.init n (fun _ -> Char.chr (Random.int 256)) in
      (match Random.int 6 with
      | 0 -> Unix.ftruncate file (Random.int (size + 1))
      | 1 -> write (Random.int 32) (some 1)
      | 2 -> Unix.ftruncate file 0; write 0 (some 5000)
      | _ when size > start -> for _ = 1 to 1 + Random.int 20 do write (start + Random.int (size - start)) (some (1 + Random.int 8)) done
      | _ -> ());
      Unix.close file

(* `count` changes on top of each other, from these texts. Says each time where the kept machine code makes a difference. *)
let rounds ~store ~folder ~count ~harm texts =
  let wrong = ref [] and good = ref 0 in
  let now = ref (pick texts) in
  for _ = 1 to count do
    if harm && Random.int 25 = 0 then damage store;
    let next = (pick changes) !now in
    let without = make folder next in
    (match difference ~without ~store folder next with Some why -> wrong := (why, next) :: !wrong | None -> ());
    if without.code = 0 then (incr good; now := next);
    if Random.int 15 = 0 then now := pick texts
  done;
  (!good, !wrong)
