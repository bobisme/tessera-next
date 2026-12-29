(* Core to the text form of Cranelift's own language, one function at a time.

   Functions of the program use the calling convention `tail`: a call in the last place takes no room on the stack. A function
   that calls itself there is a loop.

   A new instruction, or a new way to write one, has to go into backend/object/src/reader.rs too. Without that everything works, only slower, and the
   tests fail (TESSERA_OWN_READER). *)

open Core

(* Only for test/made.ml: a program that counts what it makes, with calls to backend/runtime/src/count.rs between the usual instructions. What an
   ordinary program gets does not depend on it. A site is a place where something is made. *)
type site = { func : string; op : string; mark : mark; words : int }

type counting = {
  is_library : string -> bool;
  results : (string, kind) Hashtbl.t; (* what each function gives *)
  closures : (string, unit) Hashtbl.t; (* those whose first value is the function value itself *)
  mutable sites : site list; (* the last one first *)
  mutable site_count : int;
  counted : (string, int) Hashtbl.t; (* numbers of the functions *)
  mutable counted_list : string list; (* the last one first *)
}

(* Functions and data have numbers, in the order in which they are met. *)
type numbers = {
  kinds : (int, kind) Hashtbl.t; (* of the variables *)
  sizes : (string, int) Hashtbl.t; (* how many parameters a function of the program has *)
  functions : (string, int) Hashtbl.t;
  mutable function_list : string list; (* lines for the object writer, the last one first *)
  data : (string, int) Hashtbl.t;
  mutable data_list : string list;
  counting : counting option;
}

let numbers ?counting kinds = { counting; kinds; sizes = Hashtbl.create 64; functions = Hashtbl.create 64; function_list = []; data = Hashtbl.create 64; data_list = [] }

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

let hex bytes = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (List.of_seq (String.to_seq bytes)))

let word n =
  let bytes = Bytes.create 8 in
  Bytes.set_int64_le bytes 0 n;
  Bytes.to_string bytes

(* The word in front of an object, as in memory.rs: how many hold it, and its layout. *)
let header count layout = Int64.logor (Int64.shift_left layout 32) count
let forever = 0x40000000L
let object_layout l = Int64.logor (Int64.of_int (l.size lsl 2)) (if l.size > 23 then 0L else Int64.shift_left l.refs 9)
let text_layout = 1L

type declared = { prefix : string; key : string; name : string; line : string }

type state = {
  n : numbers;
  self : string;
  mutable value : int;
  mutable block : int;
  mutable declared : declared list; (* what stands at the top of the function *)
  mutable out : Buffer.t;
  cold : Buffer.t; (* the stops, behind everything else *)
  floats : (string, string) Hashtbl.t; (* the F64 that the bits in a value were made of *)
  mutable loop : string; (* the block that a call of itself in the last place goes to *)
  mutable round : string; (* only for test/made.ml: which call of this function it is *)
}

let line s format =
  Buffer.add_string s.out "    ";
  Printf.kbprintf (fun out -> Buffer.add_char out '\n') s.out format

let new_value s =
  s.value <- s.value + 1;
  "v" ^ string_of_int s.value

let new_block s =
  s.block <- s.block + 1;
  Printf.sprintf "block%d" s.block

let start_block s name = Buffer.add_string s.out (name ^ ":\n")

let compute s format =
  let v = new_value s in
  List.iter (Buffer.add_string s.out) [ "    "; v; " = " ];
  Printf.kbprintf (fun out -> Buffer.add_char out '\n'; v) s.out format

(* Entries such as fn0, sig3 or gv2, one for each key. *)
let declare s prefix key text =
  match List.find_opt (fun one -> String.equal one.key key && String.equal one.prefix prefix) s.declared with
  | Some one -> one.name
  | None ->
      let name = prefix ^ string_of_int (List.length (List.filter (fun one -> String.equal one.prefix prefix) s.declared)) in
      s.declared <- { prefix; key; name; line = Printf.sprintf "    %s = %s\n" name text } :: s.declared;
      name

let signature s count convention =
  let text = Printf.sprintf "(%s) -> i64 %s" (String.concat ", " (List.init count (fun _ -> "i64"))) convention in
  declare s "sig" text text

let function_name s name =
  let i = function_number s.n "local" name in
  let signature = signature s (Hashtbl.find s.n.sizes name) "tail" in
  declare s "fn" ("local " ^ name) (Printf.sprintf "colocated u0:%d %s" i signature)

let runtime_name s name count =
  let i = function_number s.n "import" name in
  let signature = signature s count "system_v" in
  declare s "fn" ("import " ^ name) (Printf.sprintf "colocated u0:%d %s" i signature)

let address s i = compute s "symbol_value.i64 %s" (declare s "gv" (string_of_int i) (Printf.sprintf "symbol colocated u1:%d" i))

(* An object that stands in the program: a word for its count, then the others. *)
let static s key kind words layout tail =
  let number = data_number s.n key in
  let line i = Printf.sprintf "%s d%d %s%s" kind i (hex (word (header forever layout) ^ words)) tail in
  let at = address s (number line) in
  let eight = compute s "iconst.i64 8" in
  compute s "iadd %s, %s" at eight

let text_data s text = static s ("text " ^ text) "data" (word (Int64.of_int (String.length text)) ^ text) text_layout ""

let runtime s name values =
  compute s "call %s(%s)" (runtime_name s ("tes_" ^ name) (List.length values)) (String.concat ", " values)

(* Code that ends the program stands in a cold block of its own. *)
let stop_block s make =
  let block = new_block s in
  let saved = s.out in
  s.out <- Buffer.create 256;
  make ();
  line s "trap user1";
  Buffer.add_string s.cold (Printf.sprintf "%s cold:\n%s" block (Buffer.contents s.out));
  s.out <- saved;
  block

(* An F64 travels as its bits, in an integer register. Cranelift does not see that two bitcasts cancel out, and going there and back takes longer than
   an addition. So the value that the bits were made of is used again. It was computed right in front of them, so it is there wherever they are. *)
let float s v = match Hashtbl.find_opt s.floats v with Some x -> x | None -> compute s "bitcast.f64 %s" v

let bits s x =
  let v = compute s "bitcast.i64 %s" x in
  Hashtbl.replace s.floats v x;
  v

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

(* ---- for test/made.ml ---- *)

let function_index counting name =
  match Hashtbl.find_opt counting.counted name with
  | Some i -> i
  | None ->
      let i = Hashtbl.length counting.counted in
      Hashtbl.replace counting.counted name i;
      counting.counted_list <- name :: counting.counted_list;
      i

let counted s f = match s.n.counting with Some counting -> f counting | None -> ()
let note s name values = ignore (runtime s ("count_" ^ name) values)
let literal s n = compute s "iconst.i64 %d" n

(* What is made next is made here. *)
let at_site s op mark words =
  counted s (fun counting ->
      let i = counting.site_count in
      counting.site_count <- i + 1;
      counting.sites <- { func = s.self; op; mark; words } :: counting.sites;
      note s "site" [ literal s i; s.round ])

let is_ref_var s = function Var v -> Hashtbl.find s.n.kinds v = Ref | _ -> false

(* Something happens to those of these values that are references. *)
let note_refs s name es vs = counted s (fun _ -> List.iter2 (fun e v -> if is_ref_var s e then note s name [ v ]) es vs)
let in_function s name v = counted s (fun counting -> note s name [ v; literal s (function_index counting s.self) ])

(* Behind a call: this function goes on. *)
let back s kind v ~through =
  counted s (fun _ ->
      note s "back" [ s.round ];
      if kind = Ref then (
        note s "returned" [ v ];
        if through then note s "through" [ v ]))

(* ---- counts ---- *)

let load_count s v = compute s "load.i32 notrap aligned %s-8" v

let add_to_count s v count by =
  let by = compute s "iconst.i32 %d" by in
  line s "store notrap aligned %s, %s-8" (compute s "iadd %s, %s" count by) v

let dup s v = add_to_count s v (load_count s v) 1

let is_one s count =
  let one = compute s "iconst.i32 1" in
  compute s "icmp eq %s, %s" count one

let drop s v =
  let count = load_count s v in
  let free = new_block s and keep = new_block s and after = new_block s in
  line s "brif %s, %s, %s" (is_one s count) free keep;
  start_block s free;
  ignore (runtime s "free" [ v ]);
  line s "jump %s" after;
  start_block s keep;
  add_to_count s v count (-1);
  line s "jump %s" after;
  start_block s after

type env = { vars : (int * string) list; labels : (int * string) list }

let kind_of s = function Var v -> Hashtbl.find s.n.kinds v | _ -> Raw

let layout_of s ?(code = false) es =
  let kinds = (if code then [ Raw ] else []) @ List.map (kind_of s) es in
  if List.length kinds > 64 then failwith "an object with more than 64 words is not possible yet";
  let bit i kind = if kind = Ref then Int64.shift_left 1L i else 0L in
  { size = List.length kinds; refs = List.fold_left Int64.logor 0L (List.mapi bit kinds); always = true }

let fill s at values = List.iteri (fun i v -> line s "store notrap aligned %s, %s+%d" v at (8 * i)) values

let create s layout values =
  let at =
    if layout.size > 23 then
      runtime s "newWide" [ compute s "iconst.i64 %d" layout.size; compute s "iconst.i64 %Ld" layout.refs ]
    else
      let size = compute s "iconst.i64 %d" (8 * layout.size) in
      runtime s "new" [ size; compute s "iconst.i64 %Ld" (header 1L (object_layout layout)) ]
  in
  fill s at values;
  at

(* The name of the result, or None if the code behind is never reached. In the last place (`last`) it always is None: the
   function has returned. *)
let rec emit s env ~last e =
  let give v =
    if last then (
      line s "return %s" v;
      None)
    else Some v
  in
  (* All of them, from left to right. *)
  let rec all es k =
    match es with
    | [] -> k []
    | e :: rest -> ( match emit s env ~last:false e with None -> None | Some v -> all rest (fun vs -> k (v :: vs)))
  in
  let place_of = function Message text -> text_data s text | Var v -> List.assoc v env.vars | _ -> assert false in
  match e with
  | Var v -> give (List.assoc v env.vars)
  | Int n -> give (compute s "iconst.i64 %Ld" n)
  | Str text | Message text -> give (text_data s text)
  | Plain tag -> give (static s (Printf.sprintf "case %d" tag) "data" (word (Int64.of_int tag)) (object_layout { size = 1; refs = 0L; always = false }) "")
  | Closure (name, [], _) ->
      let number = function_number s.n "local" name in
      give (static s ("closure " ^ name) "code" "" (object_layout { size = 1; refs = 0L; always = false }) (Printf.sprintf " %d" number))
  | Let (v, value, body) -> (
      match emit s env ~last:false value with
      | None -> None
      | Some name -> emit s { env with vars = (v, name) :: env.vars } ~last body)
  | If (test, yes, no) ->
      let a = new_block s and b = new_block s in
      branch s env test a b;
      join s ~last (fun side ->
          start_block s a;
          side yes env;
          start_block s b;
          side no env)
  | Block (label, first, second) ->
      let other = new_block s in
      join s ~last (fun side ->
          side first { env with labels = (label, other) :: env.labels };
          start_block s other;
          side second env)
  | Jump label ->
      line s "jump %s" (List.assoc label env.labels);
      None
  | Return e -> emit s env ~last:true e
  | Call (name, es) ->
      all es (fun vs ->
          let arguments = String.concat ", " vs in
          if last && name = s.self then (
            line s "jump %s(%s)" s.loop arguments;
            None)
          else
            let f = function_name s name in
            if last && s.self <> Core.entry then (
              line s "return_call %s(%s)" f arguments;
              None)
            else
              let v = compute s "call %s(%s)" f arguments in
              counted s (fun counting -> back s (Hashtbl.find counting.results name) v ~through:false);
              give v)
  | Runtime ("stop", es, _) ->
      (* It does not come back, so nothing has to be kept for later. *)
      all es (fun vs ->
          ignore (runtime s "stop" vs);
          line s "trap user1";
          None)
  | Runtime (name, es, mark) ->
      all es (fun vs ->
          if snd (Core.runtime name) = Ref || fst (Core.runtime name) <> [] then (
            note_refs s "kept" es vs;
            at_site s name mark 0);
          give (runtime s name vs))
  | Closure (name, es, mark) ->
      all es (fun vs ->
          note_refs s "kept" es vs;
          at_site s "function" mark (1 + List.length es);
          let code = compute s "func_addr.i64 %s" (function_name s name) in
          give (create s (layout_of s ~code:true es) (code :: vs)))
  | Apply (f, es, kind) ->
      all (f :: es) (fun vs ->
          note_refs s "through" es (List.tl vs);
          let code = compute s "load.i64 notrap aligned %s" (List.hd vs) in
          let signature = signature s (List.length vs) "tail" in
          let arguments = String.concat ", " vs in
          if last && s.self <> Core.entry then (
            line s "return_call_indirect %s, %s(%s)" signature code arguments;
            None)
          else
            let v = compute s "call_indirect %s, %s(%s)" signature code arguments in
            back s kind v ~through:true;
            give v)
  | Object (es, mark) ->
      all es (fun vs ->
          at_site s "object" mark (List.length es);
          give (create s (layout_of s es) vs))
  | Array (es, flag, mark) ->
      all es (fun vs ->
          note_refs s "kept" es vs;
          at_site s "array" mark (List.length es);
          let size = compute s "iconst.i64 %d" (List.length vs) in
          let references = compute s "iconst.i64 %d" flag in
          let array = runtime s "array" [ size; references ] in
          if vs <> [] then fill s (compute s "load.i64 notrap aligned %s+8" array) vs;
          give array)
  | Join (es, mark) ->
      all es (fun vs ->
          at_site s "text" mark 0;
          (* Their addresses stand on the stack for a moment. *)
          let count = List.length vs in
          let slot = declare s "ss" (string_of_int s.value) (Printf.sprintf "explicit_slot %d, align = 8" (8 * count)) in
          let at = compute s "stack_addr.i64 %s" slot in
          fill s at vs;
          give (runtime s "join" [ at; compute s "iconst.i64 %d" count ]))
  | Tag e | Length e -> all [ e ] (fun vs -> give (compute s "load.i64 notrap aligned %s" (List.hd vs)))
  | Part (e, i, _) -> all [ e ] (fun vs -> give (compute s "load.i64 notrap aligned %s+%d" (List.hd vs) (8 * i)))
  | Item (e, i, _) ->
      two s env e i (fun a i ->
          let items = compute s "load.i64 notrap aligned %s+8" a in
          let three = compute s "iconst.i64 3" in
          let offset = compute s "ishl %s, %s" i three in
          let at = compute s "iadd %s, %s" items offset in
          give (compute s "load.i64 notrap aligned %s" at))
  | Byte (e, i) ->
      two s env e i (fun text i ->
          let at = compute s "iadd %s, %s" text i in
          give (compute s "uload8.i64 notrap aligned %s+8" at))
  | Op (op, es) -> all es (fun vs -> give (operation s op vs))
  | Checked (op, a, b, place) ->
      two s env a b (fun a b ->
          let name, sign = match op with CAdd -> ("sadd", "+") | CSub -> ("ssub", "-") | CMul -> ("smul", "×") in
          let result = new_value s in
          let overflow = new_value s in
          line s "%s, %s = %s_overflow %s, %s" result overflow name a b;
          let stop = stop_block s (fun () -> stop_numbers s (place_of place) a (" " ^ sign ^ " ") b " does not fit into 64 bits") in
          let next = new_block s in
          line s "brif %s, %s, %s" overflow stop next;
          start_block s next;
          give result)
  | Finite (e, place) ->
      all [ e ] (fun vs ->
          let value = float s (List.hd vs) in
          (* 0.0, but no number for an infinite one. *)
          let nothing = compute s "fsub %s, %s" value value in
          let good = compute s "fcmp ord %s, %s" nothing nothing in
          let stop = stop_block s (fun () -> ignore (runtime s "stop" [ place_of place; text_data s "the result is too large for an F64" ])) in
          let next = new_block s in
          line s "brif %s, %s, %s" good next stop;
          start_block s next;
          give (List.hd vs))
  | Stop why ->
      ignore (runtime s "stop" [ text_data s ""; text_data s why ]);
      line s "trap user1";
      None
  | StopNumbers (place, a, sign, b, why) ->
      two s env a b (fun a b ->
          stop_numbers s (place_of place) a sign b why;
          line s "trap user1";
          None)
  | Dup (v, e) ->
      in_function s "dup" (List.assoc v env.vars);
      dup s (List.assoc v env.vars);
      emit s env ~last e
  | Drop (v, e) ->
      in_function s "drop" (List.assoc v env.vars);
      drop s (List.assoc v env.vars);
      emit s env ~last e
  | Release (v, e) ->
      ignore (runtime s "release" [ List.assoc v env.vars ]);
      emit s env ~last e
  | Open (v, layout, parts, memory, e) ->
      let v = List.assoc v env.vars in
      in_function s "open" v;
      let loaded = List.map (fun (i, own) -> (i, own, compute s "load.i64 notrap aligned %s+%d" v (8 * i))) parts in
      let count = load_count s v in
      let alone = new_block s and shared = new_block s and after = new_block s in
      line s "brif %s, %s, %s" (is_one s count) alone shared;
      start_block s alone;
      (* Nobody else has it: its parts move out, and the others go. *)
      for i = 0 to layout.size - 1 do
        if is_ref layout i && not (List.mem_assoc i parts) then
          ignore (runtime s "drop" [ compute s "load.i64 notrap aligned %s+%d" v (8 * i) ])
      done;
      if memory = None then ignore (runtime s "release" [ v ]);
      line s "jump %s(%s)" after v;
      start_block s shared;
      add_to_count s v count (-1);
      List.iter
        (fun (i, _, part) ->
          if is_ref layout i then (
            in_function s "dup" part;
            dup s part))
        loaded;
      line s "jump %s(%s)" after (compute s "iconst.i64 0");
      let free = new_value s in
      start_block s (Printf.sprintf "%s(%s: i64)" after free);
      let vars = List.map (fun (_, own, part) -> (own, part)) loaded @ env.vars in
      let vars = match memory with Some m -> (m, free) :: vars | None -> vars in
      emit s { env with vars } ~last e
  | Reuse (memory, es, mark) ->
      all es (fun vs ->
          at_site s "object" mark (List.length es);
          let layout = layout_of s es in
          let memory = List.assoc memory env.vars in
          let old = new_block s and fresh = new_block s and after = new_block s in
          line s "brif %s, %s, %s" memory old fresh;
          start_block s old;
          if layout.size > 23 then line s "store notrap aligned %s, %s-16" (compute s "iconst.i64 %Ld" layout.refs) memory;
          line s "store notrap aligned %s, %s-8" (compute s "iconst.i64 %Ld" (header 1L (object_layout layout))) memory;
          fill s memory vs;
          counted s (fun _ -> note s "again" [ memory ]);
          line s "jump %s(%s)" after memory;
          start_block s fresh;
          line s "jump %s(%s)" after (create s layout vs);
          let v = new_value s in
          start_block s (Printf.sprintf "%s(%s: i64)" after v);
          give v)
  | Once (name, e, kind) -> (
      (* Two words: is it there, and the value. *)
      let number = data_number s.n ("constant " ^ name) in
      let at = address s (number (fun i -> Printf.sprintf "zero d%d 16" i)) in
      let there = compute s "load.i64 notrap aligned %s" at in
      let old = new_block s and fresh = new_block s in
      line s "brif %s, %s, %s" there old fresh;
      start_block s old;
      let value = compute s "load.i64 notrap aligned %s+8" at in
      if kind = Ref then (
        in_function s "dup" value;
        dup s value);
      line s "return %s" value;
      start_block s fresh;
      match emit s env ~last:false e with
      | None -> None
      | Some v ->
          line s "store notrap aligned %s, %s+8" v at;
          line s "store notrap aligned %s, %s" (compute s "iconst.i64 1") at;
          if kind = Ref then (
            in_function s "dup" v;
            dup s v;
            ignore (runtime s "keep" [ v ]));
          line s "return %s" v;
          None)

and two s env a b k =
  match emit s env ~last:false a with
  | None -> None
  | Some a -> ( match emit s env ~last:false b with None -> None | Some b -> k a b)

(* Several ways that end with one value. *)
and join s ~last sides =
  if last then (
    sides (fun e env -> ignore (emit s env ~last:true e));
    None)
  else
    let after = new_block s in
    let reached = ref false in
    sides (fun e env ->
        match emit s env ~last:false e with
        | None -> ()
        | Some v ->
            reached := true;
            line s "jump %s(%s)" after v);
    let v = new_value s in
    start_block s (Printf.sprintf "%s(%s: i64)" after v);
    if !reached then Some v
    else (
      line s "trap user1";
      None)

(* Goes to one of two blocks. *)
and branch s env test yes no =
  match test with
  | Int n -> line s "jump %s" (if n <> 0L then yes else no)
  | If (test, a, b) ->
      let first = new_block s and second = new_block s in
      branch s env test first second;
      start_block s first;
      branch s env a yes no;
      start_block s second;
      branch s env b yes no
  | Let (v, value, body) -> (
      match emit s env ~last:false value with
      | None -> ()
      | Some name -> branch s { env with vars = (v, name) :: env.vars } body yes no)
  | Dup (v, e) ->
      in_function s "dup" (List.assoc v env.vars);
      dup s (List.assoc v env.vars);
      branch s env e yes no
  | Drop (v, e) ->
      in_function s "drop" (List.assoc v env.vars);
      drop s (List.assoc v env.vars);
      branch s env e yes no
  | Op (op, [ a; b ]) when comparison op <> None -> (
      match two s env a b (fun a b -> Some (compare s op a b)) with
      | None -> ()
      | Some c -> line s "brif %s, %s, %s" c yes no)
  | _ -> ( match emit s env ~last:false test with None -> () | Some v -> line s "brif %s, %s, %s" v yes no)

and compare s op a b =
  let name, floating = Option.get (comparison op) in
  let a, b = if floating then (float s a, float s b) else (a, b) in
  compute s "%s %s, %s" name a b

and operation s op vs =
  let floating name = match vs with [ a; b ] -> bits s (compute s "%s %s, %s" name (float s a) (float s b)) | _ -> assert false in
  let integer name = match vs with [ a; b ] -> compute s "%s %s, %s" name a b | _ -> assert false in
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
  | FNegative, [ a ] -> bits s (compute s "fneg %s" (float s a))
  | FRoot, [ a ] -> bits s (compute s "sqrt %s" (float s a))
  | ToInt, [ a ] -> compute s "fcvt_to_sint_sat.i64 %s" (float s a)
  | FromInt, [ a ] -> bits s (compute s "fcvt_from_sint.f64 %s" a)
  | _, [ a; b ] -> compute s "uextend.i64 %s" (compare s op a b)
  | _ -> assert false

and stop_numbers s place a sign b why =
  ignore (runtime s "stopNumbers" [ place; a; text_data s sign; b; text_data s why ])

let counting is_library =
  { is_library; results = Hashtbl.create 64; closures = Hashtbl.create 64; sites = []; site_count = 1; counted = Hashtbl.create 64; counted_list = [] }

let func n (f : func) =
  let entry = f.name = Core.entry in
  let number = (if entry then function_number n "export" "tessera_entry" else function_number n "local" f.name) in
  let s =
    { n; self = f.name; value = -1; block = 0; declared = []; out = Buffer.create 1024; cold = Buffer.create 256; floats = Hashtbl.create 16; loop = "block1"; round = "" }
  in
  let given = List.map (fun _ -> new_value s) f.params in
  let own = List.map (fun (v, _) -> (v, new_value s)) f.params in
  s.loop <- new_block s;
  let list names = if names = [] then "" else "(" ^ String.concat ", " (List.map (fun v -> v ^ ": i64") names) ^ ")" in
  start_block s ("block0" ^ list given);
  line s "jump %s%s" s.loop (if given = [] then "" else "(" ^ String.concat ", " given ^ ")");
  start_block s (s.loop ^ list (List.map snd own));
  counted s (fun counting ->
      let i = function_index counting f.name in
      s.round <- runtime s "count_enter" [ literal s ((2 * i) + if counting.is_library f.name then 1 else 0) ];
      (* A function with values gets itself first. Whoever calls it does not give it away by that: values handed over as arguments would do. *)
      let is_itself i = i = 0 && Hashtbl.mem counting.closures f.name in
      List.iteri (fun i ((_, kind), (_, own)) -> if kind = Ref then note s (if is_itself i then "called" else "passed") [ own ]) (List.combine f.params own));
  ignore (emit s { vars = own; labels = [] } ~last:true f.body);
  let types = String.concat ", " (List.map (fun _ -> "i64") f.params) in
  Printf.sprintf "; %s\nfunction u0:%d(%s) -> i64 %s {\n%s%s%s}\n" f.name number types
    (if entry then "system_v" else "tail")
    (String.concat "" (List.rev_map (fun one -> one.line) s.declared))
    (Buffer.contents s.out) (Buffer.contents s.cold)

(* The whole file for the object writer. *)
let program ?counting (functions, kinds) =
  let n = numbers ?counting kinds in
  let note_function counting (f : Core.func) =
    let rec closures e =
      (match e with Closure (name, _, _) -> Hashtbl.replace counting.closures name () | _ -> ());
      match e with
      | Dup (_, e) | Drop (_, e) | Open (_, _, _, _, e) | Release (_, e) -> closures e
      | Reuse (_, es, _) -> List.iter closures es
      | e -> List.iter closures (Cases.parts e)
    in
    Hashtbl.replace counting.results f.name f.result;
    closures f.body
  in
  Option.iter (fun counting -> List.iter (note_function counting) functions) counting;
  List.iter (fun (f : Core.func) -> Hashtbl.replace n.sizes f.name (List.length f.params)) functions;
  let code = String.concat "\n" (List.map (func n) functions) in
  String.concat "\n" (List.rev n.function_list @ List.rev n.data_list @ [ "code"; code ])
