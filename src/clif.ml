(* Core to the text form of Cranelift's own language, one function at a time.

   Functions of the program use the calling convention `tail`: a call in the last place takes no room on the stack. A function
   that calls itself there is a loop.

   A new instruction, or a new way to write one, has to go into backend/object/src/reader.rs too. Without that everything works, only slower, and the
   tests fail (TESSERA_OWN_READER). *)

open Core
module M = Map.Make (Int)

(* Only for counted.ml: a program that counts what it makes, with calls to backend/runtime/src/count.rs between the usual instructions. What an
   ordinary program gets does not depend on it. A site is a place where something is made. *)
type site = { func : string; op : string; mark : mark; words : int }

type counting = {
  is_library : string -> bool;
  closures : (string, unit) Hashtbl.t; (* those whose first value is the function value itself *)
  mutable sites : site list; (* the last one first *)
  mutable site_count : int;
  counted : (string, int) Hashtbl.t; (* numbers of the functions *)
  mutable counted_list : string list; (* the last one first *)
  around : (Place.pos -> string option) option; (* only if somebody will ask from which line it came here: the function that a place is in *)
  by_line : bool; (* all places of a line are one *)
  places : (Place.pos, int) Hashtbl.t; (* numbers from 1 *)
  owners : (string, int) Hashtbl.t;
}

(* Functions and data have numbers, in the order in which they are met. *)
type numbers = {
  kinds : kind Table.t; (* of the variables *)
  sizes : (string, int * kind list) Hashtbl.t; (* how many parameters a function of the program has, and what it gives *)
  functions : (string, int) Hashtbl.t;
  mutable function_list : string list; (* lines for the object writer, the last one first *)
  data : (string, int) Hashtbl.t;
  mutable data_list : string list;
  counting : counting option;
  mutable is_test : bool; (* the program runs tests *)
  mutable has_brackets : bool; (* somebody uses task.bracket, so the program looks whether a signal came *)
}

let numbers ?counting kinds = { counting; kinds; sizes = Hashtbl.create 64; functions = Hashtbl.create 64; function_list = []; data = Hashtbl.create 64; data_list = []; is_test = false; has_brackets = false }

let function_number n kind name =
  (* A program may have a function that is called like one of the runtime. *)
  let key = kind ^ " " ^ name in
  match Hashtbl.find_opt n.functions key with
  | Some i -> i
  | None ->
      let i = Hashtbl.length n.functions in
      Hashtbl.replace n.functions key i;
      (* The number keeps it unique; the name is for perf and gdb. *)
      let symbol = if kind = "local" then Printf.sprintf "%s#%d" (String.map (fun c -> if c = ' ' then '_' else c) name) i else name in
      n.function_list <- Printf.sprintf "function %s %s" kind symbol :: n.function_list;
      i

let data_number n key line =
  match Hashtbl.find_opt n.data key with
  | Some i -> i
  | None ->
      let i = Hashtbl.length n.data in
      Hashtbl.replace n.data key i;
      n.data_list <- line i :: n.data_list;
      i

(* The text is mostly numbers. The functions of OCaml with these names ask the C library, which takes ten times as long. *)
let string_of_int n =
  let bytes = Bytes.create 20 in
  (* Below zero, since the smallest number has no other one above it. *)
  let rec go at n =
    Bytes.set bytes at (Char.chr (48 - (n mod 10)));
    if n > -10 then at else go (at - 1) (n / 10)
  in
  let first = go 19 (if n < 0 then n else -n) in
  let first = if n < 0 then (Bytes.set bytes (first - 1) '-'; first - 1) else first in
  Bytes.sub_string bytes first (20 - first)

(* v0, v1, … again for each function: so each is made once. *)
let numbered prefix =
  let known = Array.make 4096 "" in
  fun n ->
    if n < 0 || n >= Array.length known then prefix ^ string_of_int n
    else
      let name = Array.unsafe_get known n in
      if name != "" then name
      else
        let name = prefix ^ string_of_int n in
        known.(n) <- name;
        name

let string_of_int = numbered ""
let value_name = numbered "v"
let block_name = numbered "block"

module Int64 = struct
  include Int64

  let to_string n = if of_int (to_int n) = n then string_of_int (to_int n) else to_string n
end

let hex bytes = String.init (2 * String.length bytes) (fun i -> let c = Char.code bytes.[i / 2] in "0123456789abcdef".[if i land 1 = 0 then c lsr 4 else c land 15])

let word n =
  let bytes = Bytes.create 8 in
  Bytes.set_int64_le bytes 0 n;
  Bytes.to_string bytes

(* The word in front of an object, as in memory.rs: how many hold it, and its layout. *)
let header count layout = Int64.logor (Int64.shift_left layout 32) count
let forever = 0x40000000L
let object_layout size marks = Int64.logor (Int64.of_int ((if size > 64 then 127 else size) lsl 2)) (if size > 23 then 0L else Int64.shift_left marks 9)

(* Which of the 64 words from `from` on are references: a bit for each. *)
let marks refs from =
  let found = ref 0L in
  for i = from to min (from + 64) (Array.length refs) - 1 do
    if refs.(i) then found := Int64.logor !found (Int64.shift_left 1L (i - from))
  done;
  !found

let text_layout = 1L

type state = {
  n : numbers;
  self : string;
  mutable value : int;
  mutable block : int;
  declared : (string, string) Hashtbl.t; (* names of what stands at the top of the function *)
  counts : (string, int) Hashtbl.t; (* how many of them begin with fn, and so on *)
  called : (string, string) Hashtbl.t; (* of these, the functions by their names alone: half of all that is looked for *)
  used : (string, string) Hashtbl.t; (* the same for those of the runtime *)
  top : Out.t;
  mutable out : Out.t;
  cold : Out.t; (* the stops, behind everything else *)
  floats : (string, string) Hashtbl.t; (* the F64 that the bits in a value were made of *)
  wanted : unit Table.t; (* the variables that belong into a register for floats *)
  mutable in_loop : bool list; (* which parameters of the block for the next round do *)
  mutable loop : string; (* the block that a call of itself in the last place goes to *)
  mutable round : string; (* only for counted.ml: which call of this function it is *)
}

(* A line, given as its texts: a format would cost more than all that comes before it, from the checked program to here. *)
let line s texts =
  Out.add s.out "    ";
  List.iter (Out.add s.out) texts;
  Out.add s.out "\n"

let new_value s =
  s.value <- s.value + 1;
  value_name s.value

let new_block s =
  s.block <- s.block + 1;
  block_name s.block

let start_block s name =
  Out.add s.out name;
  Out.add s.out ":\n"

let compute s texts =
  let v = new_value s in
  line s (v :: " = " :: texts);
  v

(* Entries such as fn0, sig3 or gv2, one for each key. `text` is only asked for a new one. *)
let declare s prefix key text =
  let key = prefix ^ key in
  match Hashtbl.find_opt s.declared key with
  | Some name -> name
  | None ->
      let text = text () in
      let count = Option.value ~default:0 (Hashtbl.find_opt s.counts prefix) in
      let name = prefix ^ string_of_int count in
      Hashtbl.replace s.counts prefix (count + 1);
      Hashtbl.add s.declared key name;
      List.iter (Out.add s.top) [ "    "; name; " = "; text; "\n" ];
      name

let words count = String.concat ", " (List.init count (fun _ -> "i64"))

(* There are few, and each call asks for one. *)
let signatures : (int * int * string, string) Hashtbl.t = Hashtbl.create 64

let signature s ?(results = 1) count convention =
  let key = (count, results, convention) in
  let text =
    match Hashtbl.find_opt signatures key with
    | Some text -> text
    | None ->
        let text = String.concat "" [ "("; words count; ") -> "; words results; " "; convention ] in
        Hashtbl.add signatures key text;
        text
  in
  declare s "sig" text (fun () -> text)

let known names name make =
  match Hashtbl.find_opt names name with
  | Some found -> found
  | None ->
      let made = make () in
      Hashtbl.replace names name made;
      made

(* Who calls it knows nothing of `tail`. *)
let from_outside name = name = Core.entry || is_for_the_runtime name

let function_name s name =
  known s.called name @@ fun () ->
  let i = function_number s.n "local" name in
  declare s "fn" ("local " ^ name) (fun () ->
      let params, results = Hashtbl.find s.n.sizes name in
      String.concat "" [ "colocated u0:"; string_of_int i; " "; signature s ~results:(List.length results) params "tail" ])

let runtime_name s name count =
  known s.used name @@ fun () ->
  (* A test reaches no network, so it needs nothing of backend/web either. *)
  let name = (if s.n.is_test && String.starts_with ~prefix:"http_" name then "tes_no_" else "tes_") ^ name in
  let i = function_number s.n "import" name in
  declare s "fn" ("import " ^ name) (fun () -> String.concat "" [ "colocated u0:"; string_of_int i; " "; signature s count "system_v" ])

(* `behind`: this many bytes behind its beginning. *)
let address ?(behind = "") s i =
  let name = string_of_int i ^ behind in
  compute s [ "symbol_value.i64 "; declare s "gv" name (fun () -> "symbol colocated u1:" ^ name) ]

(* An object that stands in the program: a word for its count, then the others. *)
let static_number s key kind words layout tail =
  data_number s.n key (fun i -> Printf.sprintf "%s d%d %s%s" kind i (hex (word (header forever layout) ^ words)) tail)

let static s key kind words layout tail = address s ~behind:"+8" (static_number s key kind words layout tail)
let text_number s text = static_number s ("text " ^ text) "data" (word (Int64.of_int (String.length text)) ^ text) text_layout ""
let text_data s text = address s ~behind:"+8" (text_number s text)
let bare_number s tag = static_number s (Printf.sprintf "case %d" tag) "data" (word (Int64.of_int tag)) (object_layout 1 0L) ""
let closure_number s name = static_number s ("closure " ^ name) "code" "" (object_layout 1 0L) (Printf.sprintf " %d" (function_number s.n "local" name))

(* Data that holds addresses of other data. The same contents are there once. *)
let linked s layout words =
  let bytes = String.concat "" (List.map (function `Number n -> word n | `Behind _ -> word 0L) words) in
  let links = List.mapi (fun i word -> match word with `Number _ -> "" | `Behind (number, bytes) -> Printf.sprintf " %d:%d:%d" (8 * (i + 1)) number bytes) words in
  let links = String.concat "" links in
  static_number s (String.concat " " [ "linked"; Int64.to_string layout; bytes; links ]) (if links = "" then "data" else "linked") bytes layout links

let rec fixed_word s x =
  match x with
  | Number n -> `Number n
  | Text text -> `Behind (text_number s text, 8)
  | Bare tag -> `Behind (bare_number s tag, 8)
  | Function name -> `Behind (closure_number s name, 8)
  | Fields all ->
      let refs = Array.of_list (List.map (function Number _ -> false | _ -> true) all) in
      let words = List.map (fixed_word s) all in
      `Behind (linked s (object_layout (List.length all) (marks refs 0)) words, 8)
  (* As in lib.rs: the items, how many there is room for and how many there are; and the array, which knows where its first one is. *)
  | Items (all, references) ->
      let count = `Number (Int64.of_int (List.length all)) in
      let words = List.map (fixed_word s) all in
      let items = linked s (Int64.of_int (3 lor (references lsl 2))) (count :: count :: words) in
      `Behind (linked s 2L [ count; `Behind (items, 24); `Behind (items, 8) ], 8)

let fixed s x = match fixed_word s x with `Behind (number, _) -> address s ~behind:"+8" number | `Number n -> compute s [ "iconst.i64 "; Int64.to_string n ]

let runtime s name values =
  compute s [ "call "; runtime_name s name (List.length values); "("; String.concat ", " values; ")" ]

(* Code that ends the program stands in a cold block of its own. *)
let stop_block s make =
  let block = new_block s in
  let saved = s.out in
  s.out <- Out.create 256;
  make ();
  line s [ "trap user1" ];
  List.iter (Out.add s.cold) [ block; " cold:\n" ];
  Out.add_all s.cold s.out;
  s.out <- saved;
  block

(* An F64 travels as its bits, in an integer register. Cranelift does not see that two bitcasts cancel out, and going there and back takes longer than
   an addition. So the value that the bits were made of is used again. It was computed right in front of them, so it is there wherever they are. *)
let float s v = match Hashtbl.find_opt s.floats v with Some x -> x | None -> compute s [ "bitcast.f64 "; v ]

let bits s x =
  let v = compute s [ "bitcast.i64 "; x ] in
  Hashtbl.replace s.floats v x;
  v

let is_wanted s v = Table.mem s.wanted v

(* A word of an object or an array. Cranelift leaves out what nobody asks for. *)
let load s ~wanted texts = if wanted then bits s (compute s ("load.f64 notrap aligned " :: texts)) else compute s ("load.i64 notrap aligned " :: texts)

(* What a block gets: for a float its own register. `wants` may be shorter than the list of values. *)
let rec to_block s wants vs = match (wants, vs) with | true :: wants, v :: vs -> float s v :: to_block s wants vs | _ :: wants, v :: vs -> v :: to_block s wants vs | [], vs -> vs | _, [] -> []

(* Its head, and the values as everybody else names them. *)
let start_with s block wants count =
  let rec types wants i = if i = count then [] else match wants with want :: wants -> want :: types wants (i + 1) | [] -> false :: types [] (i + 1) in
  let all = List.map (fun want -> (new_value s, want)) (types wants 0) in
  let shown (v, want) = v ^ if want then ": f64" else ": i64" in
  start_block s (if all = [] then block else String.concat "" [ block; "("; String.concat ", " (List.map shown all); ")" ]);
  List.map (fun (v, want) -> if want then bits s v else v) all

(* ---- task.bracket: backend/runtime/src/task.rs ---- *)

(* No function of a program can have this name. *)
let the_release = "the release"

(* Calls a function value, for the runtime. *)
let release_code number =
  Printf.sprintf
    "\n; %s\nfunction u0:%d(i64, i64) -> i64 system_v {\n    sig0 = (i64, i64) -> i64 tail\nblock0(v0: i64, v1: i64):\n    v2 = load.i64 notrap aligned v0\n    v3 = call_indirect sig0, v2(v0, v1)\n    return v3\n}\n"
    the_release number

(* A word that is not 0 while the runtime wants to be asked. *)
let the_signal s = address s (data_number s.n "the signal" (fun i -> Printf.sprintf "zero d%d 16" i))

let look s =
  let there = compute s [ "load.i64 notrap aligned "; the_signal s ] in
  let asked = new_block s and after = new_block s in
  line s [ "brif "; there; ", "; asked; ", "; after ];
  let saved = s.out in
  s.out <- Out.create 256;
  ignore (runtime s "task_look" []);
  line s [ "jump "; after ];
  List.iter (Out.add s.cold) [ asked; " cold:\n" ];
  Out.add_all s.cold s.out;
  s.out <- saved;
  start_block s after

(* ⟨..s, f7: v⟩ of a wide record is made by the runtime, `tes_change`, a call for each new word. Written out, each such line reads all words, counts all that are references
   and writes all again. For a function with a line for each field that is the square of the fields. With fewer words, or more new ones, the calls take longer than that:
   measured with 32 words, a round takes 2.0 to 5.1 ns instead of 6.7 if nobody else holds the record, and 23 instead of 17 if somebody does. *)
let most_changed size = if size < 32 then 0 else 4

(* May it make something large? Then what it replaces has to go first, as it does if the object is taken apart: else both are there at once. *)
let rec builds e =
  match e with
  | Call _ | Apply _ | Array _ -> true
  | Runtime (name, _, _) when String.starts_with ~prefix:"Array_" name -> true
  | Dup (_, e) | Drop (_, e) | Release (_, e) | Open (_, _, _, _, e) -> builds e
  | Reuse (_, es, _) -> List.exists builds es
  | e -> List.exists builds (Cases.parts e)

(* Does it name one of these variables, also as what is counted or taken apart? *)
let rec touches is_one e =
  match e with
  | Var v -> is_one v
  | Dup (v, e) | Drop (v, e) | Release (v, e) | Open (v, _, _, _, e) -> is_one v || touches is_one e
  | Reuse (v, es, _) -> is_one v || List.exists (touches is_one) es
  | e -> List.exists (touches is_one) (Cases.parts e)

(* An object that is taken apart only to make the same one again with a few other words: then it is changed instead. What is worked out between the two may read numbers of it,
   but touch no other part: that one has its holder in the object now. *)
let changing ~kind_of v layout parts memory whole =
  let is_whole = Array.exists Fun.id layout.refs in
  let owns = Array.make layout.size (-1) in
  List.iter (fun (i, own) -> owns.(i) <- own) parts;
  let held own = List.exists (fun (i, (one : int)) -> one = own && is_ref layout i) parts in
  let is_free e = not (touches (fun w -> w = memory || held w) e) in
  let rec go = function
    | Let (w, a, e) when is_free a -> Option.map (fun e -> Let (w, a, e)) (go e)
    | Many (ws, a, e) when is_free a -> Option.map (fun e -> Many (ws, a, e)) (go e)
    | Dup (w, e) when not (held w) -> Option.map (fun e -> Dup (w, e)) (go e)
    | Drop (w, e) when not (held w) -> Option.map (fun e -> Drop (w, e)) (go e)
    | Return e -> Option.map (fun e -> Return e) (go e)
    | Reuse (m, es, mark) when m = memory && List.length es = layout.size && List.for_all2 (fun e is_ref -> is_object (kind_of e) = is_ref) es (Array.to_list layout.refs) ->
        let is_same (i, e) = match e with Var own -> owns.(i) = own | _ -> false in
        let others = List.filter (fun one -> not (is_same one)) (List.mapi (fun i e -> (i, e)) es) in
        (* The number of a case stays. *)
        let others = List.filter (fun (i, e) -> not (i = 0 && (not layout.always) && e = Int (Int64.of_int layout.case))) others in
        if List.compare_length_with others (most_changed layout.size) > 0 || not (List.for_all (fun (_, e) -> is_free e) others) then None
        else if List.exists (fun (i, _) -> is_ref layout i) others && builds whole then None
        else
          let one object_ (i, e) = Runtime ("change", [ object_; Int (Int64.of_int i); e; Int (if is_ref layout i then 1L else 0L) ], mark) in
          Some (List.fold_left one (Var v) others)
    | _ -> None
  in
  if most_changed layout.size = 0 || not is_whole then None
  else
    let read e (i, own) = if (not (is_ref layout i)) && touches (( = ) own) e then Let (own, Part (Var v, i, layout), e) else e in
    Option.map (fun e -> List.fold_left read e parts) (go whole)

let rec mentions found = function
  | Dup (_, e) | Drop (_, e) | Open (_, _, _, _, e) | Release (_, e) -> mentions found e
  | Reuse (_, es, _) -> List.exists (mentions found) es
  | e -> found e || List.exists (mentions found) (Cases.parts e)

let comparison = function
  | IEqual -> Some ("icmp eq", false)
  | INotEqual -> Some ("icmp ne", false)
  | ILess -> Some ("icmp slt", false)
  | ILessEqual -> Some ("icmp sle", false)
  | FEqual -> Some ("fcmp eq", true)
  | FNotEqual -> Some ("fcmp ne", true)
  | FLess -> Some ("fcmp lt", true)
  | FLessEqual -> Some ("fcmp le", true)
  | _ -> None

(* ---- for counted.ml ---- *)

(* Copies for known functions count as the function that they are copies of. *)
let function_index counting name =
  let name = original name in
  match Hashtbl.find_opt counting.counted name with
  | Some i -> i
  | None ->
      let i = Hashtbl.length counting.counted in
      Hashtbl.replace counting.counted name i;
      counting.counted_list <- name :: counting.counted_list;
      i

let counted s f = match s.n.counting with Some counting -> f counting | None -> ()
let note s name values = ignore (runtime s ("count_" ^ name) values)
let literal s n = compute s [ "iconst.i64 "; string_of_int n ]

(* For the function that is asked for: from here on it is in this line of it, until the round of the caller goes on. If it is in none of its lines, nothing changes. *)
let from_line s (mark : mark) =
  counted s (fun counting ->
      let one around (pos : Place.pos) =
        match if in_library pos then None else around pos with
        | None -> ()
        | Some owner ->
            let number all key = match Hashtbl.find_opt all key with Some i -> i | None -> let i = 1 + Hashtbl.length all in Hashtbl.replace all key i; i in
            note s "from" [ literal s (number counting.places (if counting.by_line then { pos with col = 0 } else pos)); literal s ((2 * number counting.owners owner) + if owner = original s.self then 1 else 0) ]
      in
      let both around =
        note s "back" [ s.round ];
        if mark.by <> mark.pos then one around mark.by;
        one around mark.pos
      in
      Option.iter both counting.around)

(* What is made next is made here. *)
let at_site s op mark words =
  from_line s mark;
  counted s (fun counting ->
      let i = counting.site_count in
      counting.site_count <- i + 1;
      counting.sites <- { func = original s.self; op; mark; words } :: counting.sites;
      note s "site" [ literal s i; s.round ])

let is_ref_var s = function Var v -> is_object (Table.find s.n.kinds v) | _ -> false

(* Something happens to those of these values that are references. *)
let note_refs s name es vs = counted s (fun _ -> List.iter2 (fun e v -> if is_ref_var s e then note s name [ v ]) es vs)
let in_function s name v = counted s (fun counting -> note s name [ v; literal s (function_index counting s.self) ])

(* Behind a call: this function goes on. *)
let back s kinds vs ~through =
  counted s (fun _ ->
      note s "back" [ s.round ];
      let one kind v =
        if is_object kind then (
          note s "returned" [ v ];
          if through then note s "through" [ v ])
      in
      List.iter2 one kinds vs)

(* ---- counts ---- *)

let load_count s v = compute s [ "load.i32 notrap aligned "; v; "-8" ]

let store_count s v count = line s [ "store notrap aligned "; count; ", "; v; "-8" ]

let changed s v by =
  let count = load_count s v in
  let by = compute s [ "iconst.i32 "; by ] in
  compute s [ "iadd "; count; ", "; by ]

let dup s v = store_count s v (changed s v "1")
let one_less s v = changed s v "-1"

(* A quarter of all code is this. The smaller count is written in any case, also into an object that then goes: so it takes two blocks, not four.
   Nothing that frees an object looks at its count. *)
let drop s v =
  let left = one_less s v in
  store_count s v left;
  let free = new_block s and after = new_block s in
  line s [ "brif "; left; ", "; after; ", "; free ];
  start_block s free;
  ignore (runtime s "free" [ v ]);
  line s [ "jump "; after ];
  start_block s after

(* A word that may be 0 has no count then. *)
let if_there s v name act =
  if Table.find s.n.kinds v <> Maybe then act s name
  else
    let there = new_block s and after = new_block s in
    line s [ "brif "; name; ", "; there; ", "; after ];
    start_block s there;
    act s name;
    line s [ "jump "; after ];
    start_block s after

(* `stand`: what was read out of the memory that a variable names, and where in it. *)
type env = {
  vars : string M.t;
  labels : (int * string) list;
  stand : (int * string) list M.t;
  wants : bool list; (* which of the words that this expression gives are wanted as floats; shorter if nobody asks *)
}

let wanting env wants = if env.wants = wants then env else { env with wants }

(* A way out of a long function drops all that it had by then. So many at once are a call of the runtime, one line and not seven for each: with 500 `?` one behind
   the other that is most of the code. Fewer are done in place, which takes less time. *)
let at_once = 8

(* All that is dropped here, and what comes then. `explain memory` wants to see each. *)
let rec drops vs = function Drop (v, e) -> drops (v :: vs) e | e -> (List.rev vs, e)

let drop_all s env e =
  let vs, e = drops [] e in
  let one v =
    in_function s "drop" (M.find v env.vars);
    if_there s v (M.find v env.vars) drop
  in
  let rec go vs left =
    if left < at_once || s.n.counting <> None then List.iter one vs
    else (
      ignore (runtime s "dropEight" (List.map (fun v -> M.find v env.vars) (List.take at_once vs)));
      go (List.drop at_once vs) (left - at_once))
  in
  go vs (List.length vs);
  e

let kind_of s = function Var v -> Table.find s.n.kinds v | _ -> Raw

(* Which words of an object are references. `code`: it is a function, whose first word is its code. *)
let refs_of s ?(code = false) es = Array.of_list ((if code then [ false ] else []) @ List.map (fun e -> is_object (kind_of s e)) es)

(* What stands in front of the count of an object with more than 23 words: its marks, or for more than 64 words the address of a table with the
   number of the words and the marks. All objects with the same marks share it. *)
let marks_word s refs =
  let size = Array.length refs in
  if size <= 64 then compute s [ "iconst.i64 "; Int64.to_string (marks refs 0) ]
  else
    let table = String.concat "" (word (Int64.of_int size) :: List.init ((size + 63) / 64) (fun i -> word (marks refs (64 * i)))) in
    static s ("marks " ^ table) "data" table text_layout ""

let fill ?(there = []) s at values =
  let stored v = Option.value (Hashtbl.find_opt s.floats v) ~default:v in
  List.iteri (fun i v -> if not (List.mem (i, v) there) then line s [ "store notrap aligned "; stored v; ", "; at; "+"; string_of_int (8 * i) ]) values

let create s refs values =
  let size = Array.length refs in
  let at =
    if size > 23 then
      runtime s "newWide" [ compute s [ "iconst.i64 "; string_of_int size ]; marks_word s refs ]
    else
      let bytes = compute s [ "iconst.i64 "; string_of_int (8 * size) ] in
      runtime s "new" [ bytes; compute s [ "iconst.i64 "; Int64.to_string (header 1L (object_layout size (marks refs 0))) ] ]
  in
  fill s at values;
  at

(* The names of the result, one for each of its words, or None if the code behind is never reached. In the last place (`last`) it always is
   None: the function has returned. *)
(* References of an object that are not among these parts of it. *)
let left_behind layout parts =
  let all = Array.fold_left (fun n is_ref -> if is_ref then n + 1 else n) 0 layout.refs in
  List.fold_left (fun n (i, _) -> if is_ref layout i then n - 1 else n) all parts

(* Beyond that, a `match` with a line for each field would drop all others in each line: 60 MB of text for 1,000 fields. Up to there it is quicker to
   take the record apart in place, by about a fifth. *)
let most_left_behind = 32

let rec emit s env ~last e =
  let give_all vs =
    if last then (
      line s [ "return "; String.concat ", " vs ];
      None)
    else Some vs
  in
  let give v = give_all [ v ] in
  (* All of them, from left to right. *)
  let apart = wanting env [] in
  let is_wanted_here = match env.wants with want :: _ -> want | [] -> false in
  let rec all es k =
    match es with
    | [] -> k []
    | e :: rest -> ( match one s apart e with None -> None | Some v -> all rest (fun vs -> k (v :: vs)))
  in
  let place_of = function Message text -> text_data s text | Var v -> M.find v env.vars | _ -> assert false in
  match e with
  | Var v -> give (M.find v env.vars)
  | Int n -> give (compute s [ "iconst.i64 "; Int64.to_string n ])
  | Str text | Message text -> give (text_data s text)
  | Plain tag -> give (address s ~behind:"+8" (bare_number s tag))
  | Closure (name, [], _) -> give (address s ~behind:"+8" (closure_number s name))
  | Fixed x -> give (fixed s x)
  | Let (v, value, body) -> (
      match one s (wanting env (if is_wanted s v then [ true ] else [])) value with
      | None -> None
      | Some name -> emit s { env with vars = M.add v name env.vars } ~last body)
  | Many (vs, value, body) -> (
      match emit s (wanting env (if List.exists (is_wanted s) vs then List.map (is_wanted s) vs else [])) ~last:false value with
      | None -> None
      | Some names -> emit s { env with vars = List.fold_left2 (fun vars v name -> M.add v name vars) env.vars vs names } ~last body)
  | Words es -> all es give_all
  | If (test, yes, no) ->
      (* No block for a side that only goes on to a label. *)
      let block_of = function Jump label -> (List.assoc label env.labels, false) | _ -> (new_block s, true) in
      let a, a_is_new = block_of yes in
      let b, b_is_new = block_of no in
      branch s apart test a b;
      join s env.wants ~last (fun side ->
          let go block is_new e =
            if is_new then (
              start_block s block;
              side e env)
          in
          go a a_is_new yes;
          go b b_is_new no)
  | Block (label, first, second) ->
      let other = new_block s in
      join s env.wants ~last (fun side ->
          side first { env with labels = (label, other) :: env.labels };
          start_block s other;
          side second env)
  | Jump label ->
      line s [ "jump "; List.assoc label env.labels ];
      None
  | Return e -> emit s env ~last:true e
  | Call (name, es, pos) ->
      all es (fun vs ->
          from_line s { nowhere with pos; by = pos };
          let arguments = String.concat ", " (if last && name = s.self then to_block s s.in_loop vs else vs) in
          if last && name = s.self then (
            line s [ "jump "; s.loop; "("; arguments; ")" ];
            None)
          else
            let f = function_name s name in
            if last && not (from_outside s.self) then (
              line s [ "return_call "; f; "("; arguments; ")" ];
              None)
            else
              let kinds = snd (Hashtbl.find s.n.sizes name) in
              let vs = List.map (fun _ -> new_value s) kinds in
              line s [ String.concat ", " vs; " = call "; f; "("; arguments; ")" ];
              back s kinds vs ~through:false;
              give_all vs)
  | Runtime ("stop", es, _) ->
      (* It does not come back, so nothing has to be kept for later. *)
      all es (fun vs ->
          ignore (runtime s "stop" vs);
          line s [ "trap user1" ];
          None)
  | Runtime ((("task_enter" | "task_all") as name), es, mark) ->
      all es (fun vs ->
          note_refs s "kept" es vs;
          at_site s name mark 0;
          let i = function_number s.n "local" the_release in
          let release = declare s "fn" ("local " ^ the_release) (fun () -> String.concat "" [ "colocated u0:"; string_of_int i; " "; signature s 2 "system_v" ]) in
          let release = compute s [ "func_addr.i64 "; release ] in
          give (runtime s name (vs @ [ the_signal s; release ])))
  | Runtime (name, es, mark) ->
      all es (fun vs ->
          if snd (Core.runtime name) = Ref || fst (Core.runtime name) <> [] then (
            note_refs s "kept" es vs;
            at_site s name mark 0)
          else from_line s mark;
          give (runtime s name vs))
  | Closure (name, es, mark) ->
      all es (fun vs ->
          note_refs s "kept" es vs;
          at_site s "function" mark (1 + List.length es);
          let code = compute s [ "func_addr.i64 "; function_name s name ] in
          give (create s (refs_of s ~code:true es) (code :: vs)))
  | Apply (f, es, kind, pos) ->
      all (f :: es) (fun vs ->
          from_line s { nowhere with pos; by = pos };
          note_refs s "through" es (List.tl vs);
          let code = compute s [ "load.i64 notrap aligned "; List.hd vs ] in
          let signature = signature s (List.length vs) "tail" in
          let arguments = String.concat ", " vs in
          if last && not (from_outside s.self) then (
            line s [ "return_call_indirect "; signature; ", "; code; "("; arguments; ")" ];
            None)
          else
            let v = compute s [ "call_indirect "; signature; ", "; code; "("; arguments; ")" ] in
            back s [ kind ] [ v ] ~through:true;
            give v)
  | Case _ | Sure _ | Gone _ -> assert false (* Memory has none any more *)
  | Object (_, es, mark) ->
      all es (fun vs ->
          at_site s "object" mark (List.length es);
          give (create s (refs_of s es) vs))
  | Array (es, flag, mark) ->
      all es (fun vs ->
          note_refs s "kept" es vs;
          at_site s "array" mark (List.length es);
          let size = compute s [ "iconst.i64 "; string_of_int (List.length vs) ] in
          let references = compute s [ "iconst.i64 "; string_of_int flag ] in
          let array = runtime s "array" [ size; references ] in
          if vs <> [] then fill s (compute s [ "load.i64 notrap aligned "; array; "+8" ]) vs;
          give array)
  | Join (es, mark) ->
      all es (fun vs ->
          at_site s "text" mark 0;
          (* Their addresses stand on the stack for a moment. *)
          let count = List.length vs in
          let slot = declare s "ss" (string_of_int s.value) (fun () -> Printf.sprintf "explicit_slot %d, align = 8" (8 * count)) in
          let at = compute s [ "stack_addr.i64 "; slot ] in
          fill s at vs;
          give (runtime s "join" [ at; compute s [ "iconst.i64 "; string_of_int count ] ]))
  | Tag (e, _) | Length e -> all [ e ] (fun vs -> give (compute s [ "load.i64 notrap aligned "; List.hd vs ]))
  | Part (e, i, _) -> all [ e ] (fun vs -> give (load s ~wanted:is_wanted_here [ List.hd vs; "+"; string_of_int (8 * i) ]))
  | Item (e, i, _) ->
      two s apart e i (fun a i ->
          let items = compute s [ "load.i64 notrap aligned "; a; "+8" ] in
          let three = compute s [ "iconst.i64 3" ] in
          let offset = compute s [ "ishl "; i; ", "; three ] in
          let at = compute s [ "iadd "; items; ", "; offset ] in
          give (load s ~wanted:is_wanted_here [ at ]))
  | Byte (e, i) ->
      two s env e i (fun text i ->
          let at = compute s [ "iadd "; text; ", "; i ] in
          give (compute s [ "uload8.i64 notrap aligned "; at; "+8" ]))
  | Op (op, es) -> all es (fun vs -> give (operation s op vs))
  | Checked (op, a, b, place) ->
      two s env a b (fun a b ->
          let name, sign = match op with CAdd -> ("sadd", "+") | CSub -> ("ssub", "-") | CMul -> ("smul", "×") in
          let result = new_value s in
          let overflow = new_value s in
          line s [ result; ", "; overflow; " = "; name; "_overflow "; a; ", "; b ];
          let stop = stop_block s (fun () -> stop_numbers s (place_of place) a (" " ^ sign ^ " ") b " does not fit into 64 bits") in
          let next = new_block s in
          line s [ "brif "; overflow; ", "; stop; ", "; next ];
          start_block s next;
          give result)
  | Finite (e, place) ->
      all [ e ] (fun vs ->
          let value = float s (List.hd vs) in
          (* 0.0, but no number for an infinite one. *)
          let nothing = compute s [ "fsub "; value; ", "; value ] in
          let good = compute s [ "fcmp ord "; nothing; ", "; nothing ] in
          let stop = stop_block s (fun () -> ignore (runtime s "stop" [ place_of place; text_data s "the result is too large for an F64" ])) in
          let next = new_block s in
          line s [ "brif "; good; ", "; next; ", "; stop ];
          start_block s next;
          give (List.hd vs))
  | Stop why ->
      ignore (runtime s "stop" [ text_data s ""; text_data s why ]);
      line s [ "trap user1" ];
      None
  | StopNumbers (place, a, sign, b, why) ->
      two s env a b (fun a b ->
          stop_numbers s (place_of place) a sign b why;
          line s [ "trap user1" ];
          None)
  | Dup (v, e) ->
      in_function s "dup" (M.find v env.vars);
      if_there s v (M.find v env.vars) dup;
      emit s env ~last e
  | Drop _ -> emit s env ~last (drop_all s env e)
  | Release (v, e) ->
      ignore (runtime s "release" [ M.find v env.vars ]);
      emit s env ~last e
  | Open (v, layout, parts, None, e) when left_behind layout parts > most_left_behind ->
      (* The same as below: if nobody else has it, freeing it takes one holder from each part again. *)
      let v = M.find v env.vars in
      in_function s "drop" v;
      let loaded = List.map (fun (i, own) -> (i, own, load s ~wanted:(is_wanted s own) [ v; "+"; string_of_int (8 * i) ])) parts in
      List.iter
        (fun (i, _, part) ->
          if is_ref layout i then (
            in_function s "dup" part;
            dup s part))
        loaded;
      drop s v;
      emit s { env with vars = List.fold_left (fun vars (_, own, part) -> M.add own part vars) env.vars loaded } ~last e
  | Open (v, layout, parts, memory, e) -> (
      match if s.n.counting = None then Option.bind memory (fun memory -> changing ~kind_of:(kind_of s) v layout parts memory e) else None with
      | Some e -> emit s env ~last e
      | None ->
      let v = M.find v env.vars in
      in_function s "open" v;
      let loaded = List.map (fun (i, own) -> (i, own, load s ~wanted:(is_wanted s own) [ v; "+"; string_of_int (8 * i) ])) parts in
      let left = one_less s v in
      let alone = new_block s and shared = new_block s and after = new_block s in
      line s [ "brif "; left; ", "; shared; ", "; alone ];
      start_block s alone;
      (* Nobody else has it: its parts move out, and the others go. *)
      let moves = Array.make layout.size false in
      List.iter (fun (i, _) -> moves.(i) <- true) parts;
      for i = 0 to layout.size - 1 do
        if is_ref layout i && not moves.(i) then
          ignore (runtime s "drop" [ compute s [ "load.i64 notrap aligned "; v; "+"; string_of_int (8 * i) ] ])
      done;
      if memory = None then ignore (runtime s "release" [ v ]);
      line s [ "jump "; after; "("; v; ")" ];
      start_block s shared;
      store_count s v left;
      List.iter
        (fun (i, _, part) ->
          if is_ref layout i then (
            in_function s "dup" part;
            dup s part))
        loaded;
      line s [ "jump "; after; "("; compute s [ "iconst.i64 0" ]; ")" ];
      let free = new_value s in
      start_block s (Printf.sprintf "%s(%s: i64)" after free);
      let vars = List.fold_left (fun vars (_, own, part) -> M.add own part vars) env.vars loaded in
      let env = { env with vars } in
      let env =
        match memory with
        | Some m -> { env with vars = M.add m free vars; stand = M.add m (List.map (fun (i, _, part) -> (i, part)) loaded) env.stand }
        | None -> env
      in
      emit s env ~last e)
  | Reuse (memory, es, mark) ->
      all es (fun vs ->
          at_site s "object" mark (List.length es);
          let refs = refs_of s es in
          let size = Array.length refs in
          let again = memory in
          let memory = M.find memory env.vars in
          let old = new_block s and fresh = new_block s and after = new_block s in
          line s [ "brif "; memory; ", "; old; ", "; fresh ];
          start_block s old;
          if size > 23 then line s [ "store notrap aligned "; marks_word s refs; ", "; memory; "-16" ];
          line s [ "store notrap aligned "; compute s [ "iconst.i64 "; Int64.to_string (header 1L (object_layout size (marks refs 0))) ]; ", "; memory; "-8" ];
          (* ⟨..r, line: 7⟩ writes only the line: nothing writes into this memory in between, so what was read out of it is still there. *)
          fill s memory vs ~there:(Option.value (M.find_opt again env.stand) ~default:[]);
          counted s (fun _ -> note s "again" [ memory ]);
          line s [ "jump "; after; "("; memory; ")" ];
          start_block s fresh;
          line s [ "jump "; after; "("; create s refs vs; ")" ];
          let v = new_value s in
          start_block s (Printf.sprintf "%s(%s: i64)" after v);
          give v)
  | Once (name, e, kind) -> (
      (* Two words: is it there, and the value. *)
      let number = data_number s.n ("constant " ^ name) in
      let at = address s (number (fun i -> Printf.sprintf "zero d%d 16" i)) in
      let there = compute s [ "load.i64 notrap aligned "; at ] in
      let old = new_block s and fresh = new_block s in
      line s [ "brif "; there; ", "; old; ", "; fresh ];
      start_block s old;
      let value = compute s [ "load.i64 notrap aligned "; at; "+8" ] in
      if kind = Ref then (
        in_function s "dup" value;
        dup s value);
      line s [ "return "; value ];
      start_block s fresh;
      match one s env e with
      | None -> None
      | Some v ->
          line s [ "store notrap aligned "; v; ", "; at; "+8" ];
          line s [ "store notrap aligned "; compute s [ "iconst.i64 1" ]; ", "; at ];
          if kind = Ref then (
            in_function s "dup" v;
            dup s v;
            ignore (runtime s "keep" [ v ]));
          line s [ "return "; v ];
          None)

(* A value of one word. *)
and one s env e = Option.map List.hd (emit s env ~last:false e)

and two s env a b k =
  match one s env a with
  | None -> None
  | Some a -> ( match one s env b with None -> None | Some b -> k a b)

(* Several ways that end with one value. *)
and join s wants ~last sides =
  if last then (
    sides (fun e env -> ignore (emit s env ~last:true e));
    None)
  else
    let after = new_block s in
    let reached = ref 0 in
    sides (fun e env ->
        match emit s env ~last:false e with
        | None -> ()
        | Some vs ->
            reached := List.length vs;
            line s [ "jump "; after; "("; String.concat ", " (to_block s wants vs); ")" ]);
    let vs = start_with s after wants (max 1 !reached) in
    if !reached > 0 then Some vs
    else (
      line s [ "trap user1" ];
      None)

(* Goes to one of two blocks. *)
and branch s env test yes no =
  match test with
  | Int n -> line s [ "jump "; (if n <> 0L then yes else no) ]
  | If (test, a, b) ->
      (* Here too: a side that is only true or false, as in a ∧ b, is one of the two blocks. *)
      let block_of = function Int n -> ((if n <> 0L then yes else no), false) | _ -> (new_block s, true) in
      let first, first_is_new = block_of a in
      let second, second_is_new = block_of b in
      branch s env test first second;
      let go block is_new e =
        if is_new then (
          start_block s block;
          branch s env e yes no)
      in
      go first first_is_new a;
      go second second_is_new b
  | Let (v, value, body) -> (
      match one s (wanting env (if is_wanted s v then [ true ] else [])) value with
      | None -> ()
      | Some name -> branch s { env with vars = M.add v name env.vars } body yes no)
  | Many (vs, value, body) -> (
      match emit s (wanting env (if List.exists (is_wanted s) vs then List.map (is_wanted s) vs else [])) ~last:false value with
      | None -> ()
      | Some names -> branch s { env with vars = List.fold_left2 (fun vars v name -> M.add v name vars) env.vars vs names } body yes no)
  | Dup (v, e) ->
      in_function s "dup" (M.find v env.vars);
      if_there s v (M.find v env.vars) dup;
      branch s env e yes no
  | Drop _ -> branch s env (drop_all s env test) yes no
  | Op (op, [ a; b ]) when comparison op <> None -> (
      match two s env a b (fun a b -> Some [ compare s op a b ]) with
      | None -> ()
      | Some cs -> line s [ "brif "; List.hd cs; ", "; yes; ", "; no ])
  | _ -> ( match one s env test with None -> () | Some v -> line s [ "brif "; v; ", "; yes; ", "; no ])

and compare s op a b =
  let name, floating = Option.get (comparison op) in
  let a, b = if floating then (float s a, float s b) else (a, b) in
  compute s [ name; " "; a; ", "; b ]

and operation s op vs =
  let floating name = match vs with [ a; b ] -> bits s (compute s [ name; " "; float s a; ", "; float s b ]) | _ -> assert false in
  let integer name = match vs with [ a; b ] -> compute s [ name; " "; a; ", "; b ] | _ -> assert false in
  match (op, vs) with
  | IAdd, _ -> integer "iadd"
  | ISub, _ -> integer "isub"
  | IAnd, _ -> integer "band"
  | IQuotient, _ -> integer "sdiv"
  | IRemainder, _ -> integer "srem"
  | IShiftRight, _ -> integer "ushr"
  | FAdd, _ -> floating "fadd"
  | FSub, _ -> floating "fsub"
  | FMul, _ -> floating "fmul"
  | FDiv, _ -> floating "fdiv"
  | FNegative, [ a ] -> bits s (compute s [ "fneg "; float s a ])
  | FRoot, [ a ] -> bits s (compute s [ "sqrt "; float s a ])
  | ToInt, [ a ] -> compute s [ "fcvt_to_sint_sat.i64 "; float s a ]
  | FromInt, [ a ] -> bits s (compute s [ "fcvt_from_sint.f64 "; a ])
  | _, [ a; b ] -> compute s [ "uextend.i64 "; compare s op a b ]
  | _ -> assert false

and stop_numbers s place a sign b why =
  ignore (runtime s "stopNumbers" [ place; a; text_data s sign; b; text_data s why ])

let counting ?around ?(by_line = false) is_library =
  { around; by_line; places = Hashtbl.create 64; owners = Hashtbl.create 64; is_library; closures = Hashtbl.create 64; sites = []; site_count = 1; counted = Hashtbl.create 64; counted_list = [] }

(* Not always in the last place, but then it only gets a block too many. *)
let calls name = mentions (function Call (other, _, _) -> other = name | _ -> false)

(* Writes it behind the others. *)
let func n code (f : func) =
  let entry = f.name = Core.entry in
  let number = (if entry then function_number n "export" "tessera_entry" else function_number n "local" f.name) in
  let s =
    { n; self = f.name; value = -1; block = 0; declared = Hashtbl.create 16; counts = Hashtbl.create 8; called = Hashtbl.create 8; used = Hashtbl.create 8; top = Out.create 256; out = Out.create 1024; cold = Out.create 256; floats = Hashtbl.create 16; wanted = Floats.wanted f; in_loop = []; loop = "block1"; round = "" }
  in
  let given = List.map (fun _ -> new_value s) f.params in
  let is_loop = calls f.name f.body in
  let list names = if names = [] then "" else "(" ^ String.concat ", " (List.map (fun v -> v ^ ": i64") names) ^ ")" in
  start_block s ("block0" ^ list given);
  let own =
    if not is_loop then given
    else (
      if Table.length s.wanted > 0 then s.in_loop <- List.map (fun (v, _) -> is_wanted s v) f.params;
      s.loop <- new_block s;
      let first = to_block s s.in_loop given in
      line s [ "jump "; s.loop; (if given = [] then "" else "(" ^ String.concat ", " first ^ ")") ];
      start_with s s.loop s.in_loop (List.length given))
  in
  let own = List.map2 (fun (v, _) own -> (v, own)) f.params own in
  (* Whatever takes long goes through a loop, or through functions that call others. *)
  if n.has_brackets && (is_loop || mentions (function Call _ | Apply _ -> true | _ -> false) f.body) then look s;
  counted s (fun counting ->
      let i = function_index counting f.name in
      s.round <- runtime s "count_enter" [ literal s ((2 * i) + if counting.is_library f.name then 1 else 0) ];
      (* A function with values gets itself first. Whoever calls it does not give it away by that: values handed over as arguments would do. *)
      let is_itself i = i = 0 && Hashtbl.mem counting.closures f.name in
      List.iteri (fun i ((_, kind), (_, own)) -> if is_object kind then note s (if is_itself i then "called" else "passed") [ own ]) (List.combine f.params own));
  ignore (emit s { vars = M.of_list own; labels = []; stand = M.empty; wants = [] } ~last:true f.body);
  List.iter (Out.add code)
    [ "\n; "; f.name; "\nfunction u0:"; string_of_int number; "("; words (List.length f.params); ") -> "; words (List.length f.results); (if from_outside f.name then " system_v {\n" else " tail {\n") ];
  List.iter (Out.add_all code) [ s.top; s.out; s.cold ];
  Out.add code "}\n"

(* The whole file for the object writer. *)
let program ?counting (functions, kinds) =
  let n = numbers ?counting kinds in
  let note_function counting (f : Core.func) =
    let rec functions = function
      | Function name -> if not (is_for_the_runtime name) then Hashtbl.replace counting.closures name ()
      | Fields all | Items (all, _) -> List.iter functions all
      | Number _ | Text _ | Bare _ -> ()
    in
    let rec closures e =
      (match e with Closure (name, _, _) -> functions (Function name) | Fixed x -> functions x | _ -> ());
      match e with
      | Dup (_, e) | Drop (_, e) | Open (_, _, _, _, e) | Release (_, e) -> closures e
      | Reuse (_, es, _) -> List.iter closures es
      | e -> List.iter closures (Cases.parts e)
    in
    closures f.body
  in
  Option.iter (fun counting -> List.iter (note_function counting) functions) counting;
  List.iter (fun (f : Core.func) -> Hashtbl.replace n.sizes f.name (List.length f.params, f.results)) functions;
  n.is_test <- List.exists (fun (f : Core.func) -> f.name = Core.entry && mentions (function Runtime ("tests", _, _) -> true | _ -> false) f.body) functions;
  n.has_brackets <- List.exists (fun (f : Core.func) -> mentions (function Runtime (("task_enter" | "task_all"), _, _) -> true | _ -> false) f.body) functions;
  let code = Out.create 65536 in
  List.iter (func n code) functions;
  if n.has_brackets then Out.add code (release_code (function_number n "local" the_release));
  String.concat "\n" (List.rev n.function_list @ List.rev n.data_list @ [ "code" ]) ^ Out.contents code
