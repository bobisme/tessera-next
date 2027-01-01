(* Which functions have passed lost.ml and plan_check.ml before: after an edit nearly all are as they were, and looking at them was most of what these two cost. Asked only by
   src/planned.ml, and only if somebody has said where the file is (`Planned.passed`).

   **The key** of a function is a digest of all that the two read of it:
   - its body in the plan, with the marks, and the kind of each variable in it (`kinds`);
   - of its body in front of the passes the steps that lost.ml counts, in their order, and how they lie in each other: it asks to which call both arms of an `If` come first;
   - its own parameters, results, what it takes over, and the tables of cases for them and for each Many;
   - the same of each function that it calls or names, but not the body of that;
   - the version: the digest of the whole compiler, so of the two checkers, core.ml and holds.txt too.
   Functions whose loops In_loops has filled are looked at a second time, by plan_check.ml alone. Their key has nothing of what stood in front of the passes, and says that it has not: so
   what passed one of the two looks never counts for the other.
   Whoever lets one of them read something else has to put it here. test/parts/passed_plans.ml changes one thing after the other in plans, and sees whether a key stayed that should not.

   An edit elsewhere gives other numbers to variables and labels, other places to all lines below it, and "#7" to a function that was "#6". The two only ask which of them are the same.
   So each stands in the key as its place in the order in which they come, texts too, and a place in a file as its distance from the one before it. The name of a function of the runtime counts as it is, and of `no_test` it is known that it is that.

   **The file** has room for 65,536 keys, in groups of 16. A key is all that stands there: a damaged one is one that nobody asks for, and a file of another size is as good as none. Two
   processes that write at once may lose keys of each other. In a full group a new one takes the place of any other. Only functions that passed are written down. *)

open Core

(* ---- the digest ---- *)

(* Two halves of 63 bits. A step turns `one` with the word in it into p, and `two` with p in it into q; then they change places. Each of the two is a bijection: of two states the step makes two,
   and another word gives another p and another q, whatever the state is. Of two rows of as many words from the same start that means:
   - if they differ in one word, or in two that are neighbors or have one word between them, the keys differ. To come back to the same state, the last word that differs has to hide that `one`
     differs, while `two` is the same again; and behind the first one that differs, and behind the word after that, `two` differs for certain.
   - with two or more equal words in between that is not certain any more: the halves may meet by chance, for some states. Nor is anything certain for three words that differ, or for rows of
     other lengths. What has to fit there is a difference of 63 bits that depends on all words before.
   That is no protection against somebody who calculates: who knows the constants can make such rows, and the best three differences found so far fit in 1 of 16,000 states. A plan would hardly have
   them: of two neighboring words at most one is a number of the program (`int64`), the others are small or from a digest.
   Before, the halves never met, and bit 62 of a word came out as bits 62 and 30 and nothing else: two words that a program can have made a wrong plan pass. *)
type key = { a : int; b : int }
type sum = { mutable one : int; mutable two : int }

let sum = { one = 0; two = 0 }

let[@inline] add x =
  let p = (sum.one lxor x) * 0x2E3779B185EBCA87 in
  let p = p lxor (p lsr 32) in
  let q = (sum.two lxor p) * 0x165667B19E3779F9 in
  sum.one <- q lxor (q lsr 32);
  sum.two <- p

let add_text text =
  let digest = Digest.string text in
  let half at = String.get_int64_le digest at in
  add (Int64.to_int (half 0)); add (Int64.to_int (half 8)); add (String.length text)

let start { a; b } = sum.one <- a; sum.two <- b
let sum_of from work = start from; work (); { a = sum.one; b = sum.two }
let nothing = { a = 1; b = 2 }

(* ---- what stands for a name ---- *)

(* `at`: its place in the order, plus where the numbers of this function begin. A smaller one is from another function. *)
type name = { mutable at : int; mutable says : key }

(* `line`: of the last place in it. *)
type file = { path : string; mutable line : int }

(* In front of the first place. Not "", which is the file of `nowhere`: then the plan would not name that one. *)
let in_no_file = { path = "\000"; line = 0 }

type t = {
  kinds : kind Table.t;
  of_many : (int, shaped list) Hashtbl.t;
  functions : (name * Plan_check.signature) Texts.t; (* `says`: all that a caller reads of it *)
  runtime : name Texts.t;
  texts : name Texts.t;
  (* For each variable, by its number: its place in the order, four bytes. A smaller one than `first` is none. *)
  mutable where : Bytes.t;
  labels : int Table.t;
  (* What the plan calls, in its order. In front of the passes it is mostly the same, down to the text: so `steps` finds nearly all of them here. *)
  mutable calls : string array;
  mutable called : name array;
  mutable count_of_calls : int;
  mutable at_call : int;
  mutable first : int; (* of this function *)
  mutable next : int;
  mutable files : file list; (* those with a place in this function *)
  mutable file : file; (* of the place that came last *)
}

(* It names a function that is not there, or has a step that does not belong there. So it is looked at each time, which refuses it. *)
exception No_key

(* Each part begins with a word that says what it is: below 64, and above that what else is small. *)
let[@inline] is what = add what
let[@inline] with_ what n = add (what lor (n lsl 6))

let says { a; b } = add a; add b

(* What there is to say of it stands behind it the first time: from then on its number stands for that too. *)
let name t what name =
  let is_new = name.at < t.first in
  if is_new then (name.at <- t.next; t.next <- t.next + 1);
  with_ what (name.at - t.first);
  if is_new then says name.says

let kind = function Raw -> 0 | Ref -> 1 | Maybe -> 2
let flag yes = if yes then 1 else 0

external get_32 : Bytes.t -> int -> int32 = "%caml_bytes_get32"
external set_32 : Bytes.t -> int -> int32 -> unit = "%caml_bytes_set32"

(* All bits are set, so none of them has a place: each is -1. *)
let room_for n = Bytes.make (4 * n) '\255'

let rec widen t v =
  let size = Bytes.length t.where in
  if 4 * v >= size then (
    let wider = room_for (size / 2) in
    Bytes.blit t.where 0 wider 0 size;
    t.where <- wider;
    widen t v)

let variable t what v =
  if 4 * v >= Bytes.length t.where then widen t v;
  let at = Int32.to_int (get_32 t.where (4 * v)) in
  if at >= t.first then with_ what (at - t.first)
  else (
    let at = t.next in
    t.next <- at + 1;
    set_32 t.where (4 * v) (Int32.of_int at);
    with_ what (at - t.first);
    add (match Table.find t.kinds v with k -> kind k | exception Not_found -> 3))

let label t what l =
  let at = match Table.find t.labels l with at when at >= t.first -> at | _ | (exception Not_found) -> let at = t.next in t.next <- at + 1; Table.replace t.labels l at; at in
  with_ what (at - t.first)

let found table make what =
  match Texts.find table what with
  | name -> name
  | exception Not_found ->
      let name = { at = -1; says = make what } in
      Texts.add table what name;
      name

let text t what text = name t what (found t.texts (fun _ -> nothing) text)
let stop t what why = text t what why; is (flag (why = no_test))

(* Which places are the same can be told from the distances, and lines that move together keep them. The first one in a file has none. *)
let place t (pos : Place.pos) =
  if pos.file != t.file.path && not (String.equal pos.file t.file.path) then (
    let file = match List.find_opt (fun file -> String.equal file.path pos.file) t.files with
      | Some file -> file
      | None -> let file = { path = pos.file; line = pos.line } in t.files <- file :: t.files; file in
    t.file <- file;
    text t 3 pos.file);
  let lines = pos.line - t.file.line in
  if pos.col land 4095 = pos.col then with_ 1 ((lines lsl 12) lor pos.col) else (with_ 2 lines; add pos.col);
  t.file.line <- pos.line

let nobody = { at = -1; says = nothing }

(* All that a caller reads of a function, worked out when the first one asks. *)
let not_yet = { a = -1; b = -1 }

let note_call t f one =
  let n = Array.length t.calls in
  if t.count_of_calls = n then (
    t.calls <- Array.append t.calls (Array.make n "");
    t.called <- Array.append t.called (Array.make n nobody));
  t.calls.(t.count_of_calls) <- f;
  t.called.(t.count_of_calls) <- one;
  t.count_of_calls <- t.count_of_calls + 1

(* The next one of them, if it is this very text. *)
let next_call t f otherwise =
  let i = t.at_call in
  if i < t.count_of_calls && Array.unsafe_get t.calls i == f then (t.at_call <- i + 1; Array.unsafe_get t.called i) else otherwise t f

let of_runtime t f = found t.runtime (fun f -> let before = { a = sum.one; b = sum.two } in let own = sum_of nothing (fun () -> add_text f) in start before; own) f

let int64 what n = with_ what (flag (Int64.compare n 0L < 0)); add (Int64.to_int n)

let layout { size; refs; always; case } =
  let many = Array.length refs in
  let small n = n land 1023 = n in
  if many <= 20 && small size && small case then (
    let bits = ref 0 in
    for i = 0 to many - 1 do bits := (2 * !bits) + flag (Array.unsafe_get refs i) done;
    with_ (7 + flag always) (size lor (case lsl 10) lor (many lsl 20) lor (!bits lsl 25)))
  else (
  is (10 + flag always); add size; add case;
  with_ 9 many;
  (* 32 of them in one word. *)
  let bits = ref 0 in
  for i = 0 to many - 1 do
    bits := (2 * !bits) + flag (Array.unsafe_get refs i);
    if i land 31 = 31 then (add !bits; bits := 0)
  done;
  add !bits)

let table all =
  let shape { numbers; there; opened } =
    with_ 2 (List.length numbers);
    List.iter (fun (at, n) -> int64 3 n; add at) numbers;
    with_ 4 (List.length there);
    List.iter add there;
    with_ 22 (List.length opened);
    List.iter (fun (at, all) -> add at; add (List.length all); List.iter layout all) opened
  in
  let value { first; last; shapes } = with_ 5 first; add last; add (List.length shapes); List.iter shape shapes in
  with_ 6 (List.length all);
  List.iter value all

let signature { Plan_check.func = f; takes; given; gives } =
  with_ (flag (is_for_the_runtime f.name)) (List.length f.params);
  List.iter (fun (_, k) -> add (kind k)) f.params;
  add (List.length f.results);
  List.iter (fun k -> add (kind k)) f.results;
  add (Array.length takes);
  Array.iter (fun one -> add (flag one)) takes;
  table given;
  table gives

let say one of_it =
  if one.says == not_yet then (
    let before = { a = sum.one; b = sum.two } in
    one.says <- sum_of nothing (fun () -> signature of_it);
    start before)

let called t what f =
  match Texts.find t.functions f with
  | exception Not_found -> raise No_key
  | one, signature -> say one signature; name t what one; one

let op = function
  | IAdd -> 0 | ISub -> 1 | IAnd -> 2 | IEqual -> 3 | INotEqual -> 4 | ILess -> 5 | ILessEqual -> 6 | IQuotient -> 7 | IRemainder -> 8 | IShiftRight -> 9
  | FAdd -> 10 | FSub -> 11 | FMul -> 12 | FDiv -> 13 | FNegative -> 14 | FEqual -> 15 | FNotEqual -> 16 | FLess -> 17 | FLessEqual -> 18
  | FRoot -> 19 | FromInt -> 20 | ToInt -> 21

let checked = function CAdd -> 0 | CSub -> 1 | CMul -> 2

let rec fixed t = function
  | Number n -> int64 10 n
  | Text _ -> is 11
  | Bare n -> with_ 12 n
  | Function f -> ignore (called t 13 f)
  | Fields all -> with_ 14 (List.length all); List.iter (fixed t) all
  | Items (all, mark) -> with_ 15 (List.length all); add mark; List.iter (fixed t) all

let named t = function Str one | Message one -> text t 18 one | _ -> is 19
let rec texts_in t = function [] -> () | (Str one | Message one) :: es -> text t 18 one; texts_in t es | _ :: es -> texts_in t es

let rec exp t e =
  match e with
  | Var v -> variable t 16 v
  | Int n -> int64 17 n
  (* What it says counts only for lost.ml, which reads it in a few steps: `named`, `texts_in`. *)
  | Str _ -> is 18
  | Message _ -> is 19
  | Let (v, a, b) -> variable t 20 v; exp t a; exp t b
  | Many (vs, a, b) ->
      with_ 21 (List.length vs);
      List.iter (variable t 0) vs;
      (match vs with first :: _ -> ( match Hashtbl.find t.of_many first with all -> table all | exception Not_found -> is 22) | [] -> ());
      exp t a; exp t b
  | Words es -> all t 23 es
  | If (a, b, c) -> is 24; exp t a; exp t b; exp t c
  | Call (f, es, pos) -> note_call t f (called t 25 f); place t pos; all t 26 es
  | Runtime (f, es, mark) -> let one = of_runtime t f in note_call t f one; name t 27 one; place t mark.pos; texts_in t es; all t 26 es
  | Closure (f, es, _) -> ignore (called t 28 f); all t 26 es
  | Apply (f, es, k, pos) -> with_ 29 (kind k); place t pos; exp t f; all t 26 es
  | Object (case, es, _) -> with_ 30 (flag case); all t 26 es
  | Gone ({ because; lost }, rest) ->
      (match because with
      | Is_not { value; asked; found } -> is 31; exp t value; int64 32 asked; int64 32 found
      | Is { value; found } -> is 33; exp t value; int64 32 found
      | Never_gives -> is 34
      | No_jump l -> label t 35 l
      | Left_out (v, part) -> variable t 37 v; exp t part);
      all t 26 lost;
      exp t rest
  | Sure _ | Case _ -> raise No_key
  | Plain n -> with_ 38 n
  | Array (es, mark, _) -> with_ 39 mark; all t 26 es
  | Join (es, _) -> all t 40 es
  | Tag (a, cases) -> with_ 41 cases; exp t a
  | Length a -> is 42; exp t a
  | Part (a, i, known) ->
      with_ 43 i;
      layout known;
      exp t a
  | Item (a, i, k) -> with_ 44 (kind k); exp t a; exp t i
  | Byte (a, i) -> is 45; exp t a; exp t i
  | Op (one, es) -> with_ 46 (op one); all t 26 es
  | Checked (one, a, b, at) -> with_ 47 (checked one); named t at; exp t a; exp t b; exp t at
  | Finite (a, at) -> is 48; named t at; exp t a; exp t at
  | Block (l, a, b) -> label t 49 l; exp t a; exp t b
  | Jump l -> label t 50 l
  | Return a -> is 51; exp t a
  | Once (name, a, k) -> text t 52 name; add (kind k); exp t a
  | Stop why -> stop t 53 why
  | StopNumbers (at, a, sign, b, why) -> text t 54 sign; text t 54 why; named t at; exp t at; exp t a; exp t b
  | Fixed one -> is 55; fixed t one
  | Dup (v, a) -> variable t 56 v; exp t a
  | Drop (v, a) -> variable t 57 v; exp t a
  | Release (v, a) -> variable t 58 v; exp t a
  | Open (v, known, parts, memory, a) ->
      variable t 59 v;
      layout known;
      with_ 60 (List.length parts);
      List.iter (fun (i, own) -> variable t 0 own; add i) parts;
      (match memory with Some m -> variable t 61 m | None -> is 62);
      exp t a
  | Reuse (m, es, _) -> variable t 63 m; all t 26 es

(* No `List.iter`: the functions that it would get here are so much memory that the collector has to come by more often. *)
and all t what es = with_ what (List.length es); each t es
and each t = function [] -> () | Var v :: es -> variable t 16 v; each t es | e :: es -> exp t e; each t es

let of_function t f = match Texts.find t.functions f with one, signature -> say one signature; one | exception Not_found -> raise No_key

(* In front of the passes: what lost.ml counts there (`Lost.step_of`), and nothing else. `is 36` ends the parts of a step, and each arm: so it is known what comes first in an arm. *)
let rec steps t e =
  match e with
  | Var _ | Int _ | Str _ | Message _ | Plain _ | Fixed _ -> ()
  | Jump _ -> is 50
  | Let (_, a, b) | Many (_, a, b) | Item (a, b, _) | Byte (a, b) -> steps t a; steps t b
  | Block (_, a, b) -> is 49; steps t a; steps t b; is 36
  | If (a, b, c) -> is 24; steps t a; is 36; steps t b; is 36; steps t c; is 36
  | Length a | Part (a, _, _) | Tag (a, _) | Case (a, _) | Sure (_, a) | Return a -> steps t a
  | Op (_, es) | Object (_, es, _) | Words es | Closure (_, es, _) | Array (es, _, _) | Join (es, _) -> each_steps t es
  | Call (f, es, pos) -> name t 25 (next_call t f of_function); place t pos; each_steps t es; is 36
  | Runtime (f, es, mark) -> name t 27 (next_call t f of_runtime); place t mark.pos; texts_in t es; is 28; each_steps t es; is 36
  | Apply (f, es, _, pos) -> is 29; place t pos; steps t f; each_steps t es; is 36
  | Checked (one, a, b, at) -> with_ 47 (checked one); named t at; steps t a; steps t b; steps t at; is 36
  | Finite (a, at) -> is 48; named t at; steps t a; steps t at; is 36
  | Once (name, a, _) -> text t 52 name; steps t a; is 36
  | Stop why -> stop t 53 why
  | StopNumbers (at, a, sign, b, why) -> text t 54 sign; text t 54 why; named t at; steps t at; steps t a; steps t b; is 36
  | Gone _ | Dup _ | Drop _ | Release _ | Open _ | Reuse _ -> raise No_key

and each_steps t = function [] -> () | (Var _ | Int _) :: es -> each_steps t es | e :: es -> steps t e; each_steps t es

(* ---- the keys of a program ---- *)

(* One for each function of the plan, in its order, and how to find a function by its name. None: it has to be looked at. So it is wherever a function does not stand at the same place in
   `before`, or twice: lost.ml relies on that. Without `before`: for who asks only plan_check.ml. `asked`: those that it is to look at; the others get no key. *)
let keys ~version ?(before : func list option) ?(asked = fun _ -> true) ~(shapes : Core.shapes) ~kinds (plan : Plan_check.signature list) =
  let count = List.length plan in
  let version = sum_of nothing (fun () -> add_text version; is (flag (before = None))) in
  let functions = Texts.create count in
  List.iter (fun (one : Plan_check.signature) -> Texts.replace functions one.func.name ({ at = -1; says = not_yet }, one)) plan;
  let t =
    { kinds; of_many = shapes.of_many; functions; runtime = Texts.create 64; texts = Texts.create 1024;
      where = room_for 65536; labels = Table.create 64; calls = Array.make 256 ""; called = Array.make 256 nobody; count_of_calls = 0; at_call = 0; first = 0; next = 0; files = []; file = in_no_file }
  in
  let each_once = Texts.length functions = count in
  let one { Plan_check.func = f; _ } (before : func option) =
    if not (each_once && asked f && match before with Some before -> String.equal f.name before.name | None -> true) then None
    else (
        t.first <- t.next;
        start version;
        match
          says (of_function t f.name).says;
          List.iter (fun (v, _) -> variable t 0 v) f.params;
          t.count_of_calls <- 0;
          t.at_call <- 0;
          t.files <- [];
          t.file <- in_no_file;
          exp t f.body;
          Option.iter (fun (before : func) ->
              (* Whether it is worked out once is asked of the whole body. *)
              is (match before.body with Once _ -> 1 | _ -> 0);
              steps t before.body) before
        with
        | () -> Some { a = sum.one; b = sum.two }
        | exception No_key -> None)
  in
  let rec go found plan before =
    match (plan, before) with
    | f :: plan, was :: before -> go (one f (Some was) :: found) plan before
    | _ :: plan, [] -> go (None :: found) plan []
    | [], _ -> List.rev found
  in
  ((match before with Some before -> go [] plan before | None -> List.map (fun f -> one f None) plan), fun f -> Option.map snd (Texts.find_opt functions f))

(* ---- the file ---- *)

(* `writes`: whether what is new is written down. *)
type where = { file : string; version : string Lazy.t; writes : bool }

let in_group = 16
let page = 4096
let size = 65536 * 16

(* `whole`: the file was as it should be, so only the pages that change are written. *)
type kept = { cells : Bytes.t; changed : bool array; mutable whole : bool }

(* Some systems say only when it is closed that the disk is full. Here that is no error either, and behind another one it must not hide that one. *)
let with_file file flags work =
  let it = Unix.openfile file (Unix.O_CLOEXEC :: Unix.O_NONBLOCK :: flags) 0o644 in
  Fun.protect ~finally:(fun () -> try Unix.close it with Unix.Unix_error _ -> ()) (fun () -> work it)

(* A file that may not get larger is an error then, and does not end the build. *)
let without_signal work =
  let before = Sys.signal Sys.sigxfsz Sys.Signal_ignore in
  Fun.protect ~finally:(fun () -> Sys.set_signal Sys.sigxfsz before) work

let read file =
  let cells = Bytes.make size '\000' in
  let whole =
    try
      with_file file [ Unix.O_RDONLY ] (fun from ->
          let stands = Unix.fstat from in
          let rec go at = at = size || (match Unix.read from cells at (size - at) with 0 -> false | n -> go (at + n)) in
          stands.st_kind = Unix.S_REG && stands.st_size = size && go 0)
    with Unix.Unix_error _ | Sys_error _ -> false
  in
  if not whole then Bytes.fill cells 0 size '\000';
  { cells; changed = Array.make (size / page) false; whole }

let half kept at = Int64.to_int (Bytes.get_int64_le kept.cells at)
let group { a; _ } = (a land ((size / 16 / in_group) - 1)) * in_group * 16

(* Zeros are a free place. *)
let place_of kept key =
  let from = group key in
  let rec go i = if i = in_group then None else let at = from + (16 * i) in if half kept at = key.a && half kept (at + 8) = key.b then Some at else go (i + 1) in
  if key.a = 0 then None else go 0

let mem kept key = place_of kept key <> None

let keep kept key =
  if key.a <> 0 && not (mem kept key) then (
    let from = group key in
    let rec free i = if i = in_group then key.b land (in_group - 1) else if half kept (from + (16 * i)) = 0 then i else free (i + 1) in
    let at = from + (16 * free 0) in
    Bytes.set_int64_le kept.cells at (Int64.of_int key.a);
    Bytes.set_int64_le kept.cells (at + 8) (Int64.of_int key.b);
    kept.changed.(at / page) <- true)

(* Nothing that goes wrong here ends a build: then they are looked at again the next time. *)
let write kept file =
  let rec folder path = if not (Sys.file_exists path) then (folder (Filename.dirname path); try Unix.mkdir path 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ()) in
  try
    if Array.mem true kept.changed then (
      folder (Filename.dirname file);
      without_signal @@ fun () ->
      with_file file [ Unix.O_WRONLY; Unix.O_CREAT ] (fun out ->
          let put at length = ignore (Unix.lseek out at Unix.SEEK_SET); ignore (Unix.write out kept.cells at length) in
          if (Unix.fstat out).st_kind <> Unix.S_REG then ()
          else if kept.whole then Array.iteri (fun i changed -> if changed then put (i * page) page) kept.changed
          else (Unix.ftruncate out 0; put 0 size);
          kept.whole <- true;
          Array.fill kept.changed 0 (Array.length kept.changed) false))
  with Unix.Unix_error _ | Sys_error _ -> ()
