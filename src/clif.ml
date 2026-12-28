(* Core to the text form of Cranelift's own language, one function at a time.

   Functions of the program use the calling convention `tail`: a call in the last place takes no room on the stack. A function
   that calls itself there is a loop. *)

open Core

(* Functions and data have numbers, in the order in which they are met. *)
type numbers = {
  sizes : (string, int) Hashtbl.t; (* how many parameters a function of the program has *)
  functions : (string, int) Hashtbl.t;
  mutable function_list : string list; (* lines for the object writer, the last one first *)
  data : (string, int) Hashtbl.t;
  mutable data_list : string list;
}

let numbers () = { sizes = Hashtbl.create 64; functions = Hashtbl.create 64; function_list = []; data = Hashtbl.create 64; data_list = [] }

let function_number n kind name =
  match Hashtbl.find_opt n.functions name with
  | Some i -> i
  | None ->
      let i = Hashtbl.length n.functions in
      Hashtbl.replace n.functions name i;
      let symbol = if kind = "local" then Printf.sprintf "f%d" i else name in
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

type state = {
  n : numbers;
  self : string;
  mutable value : int;
  mutable block : int;
  mutable declared : (string * string) list; (* what stands at the top of the function: key, line *)
  mutable out : Buffer.t;
  cold : Buffer.t; (* the stops, behind everything else *)
  mutable loop : string; (* the block that a call of itself in the last place goes to *)
}

let line s format = Printf.ksprintf (fun text -> Buffer.add_string s.out ("    " ^ text ^ "\n")) format

let new_value s =
  s.value <- s.value + 1;
  Printf.sprintf "v%d" s.value

let new_block s =
  s.block <- s.block + 1;
  Printf.sprintf "block%d" s.block

let start_block s name = Buffer.add_string s.out (name ^ ":\n")

let compute s format =
  Printf.ksprintf
    (fun text ->
      let v = new_value s in
      line s "%s = %s" v text;
      v)
    format

(* Entries such as fn0, sig3 or gv2, one for each key. *)
let declare s prefix key text =
  let mine = List.filter (fun (k, _) -> String.starts_with ~prefix:(prefix ^ " ") k) s.declared in
  let full = prefix ^ " " ^ key in
  let rec place i = function (k, _) :: rest -> if k = full then i else place (i - 1) rest | [] -> -1 in
  let found = place (List.length mine - 1) mine in
  if found >= 0 then Printf.sprintf "%s%d" prefix found
  else
    let name = Printf.sprintf "%s%d" prefix (List.length mine) in
    s.declared <- (full, Printf.sprintf "    %s = %s\n" name text) :: s.declared;
    name

let signature s count convention =
  let text = Printf.sprintf "(%s) -> i64 %s" (String.concat ", " (List.init count (fun _ -> "i64"))) convention in
  declare s "sig" text text

let function_name s name =
  let i = function_number s.n "local" name in
  let signature = signature s (Hashtbl.find s.n.sizes name) "tail" in
  declare s "fn" name (Printf.sprintf "colocated u0:%d %s" i signature)

let runtime_name s name count =
  let i = function_number s.n "import" name in
  let signature = signature s count "system_v" in
  declare s "fn" name (Printf.sprintf "colocated u0:%d %s" i signature)

let address s i = compute s "symbol_value.i64 %s" (declare s "gv" (string_of_int i) (Printf.sprintf "symbol colocated u1:%d" i))

let text_data s text =
  let number = data_number s.n ("text " ^ text) in
  address s (number (fun i -> Printf.sprintf "data d%d %s" i (hex (word (Int64.of_int (String.length text)) ^ text))))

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

let float s v = compute s "bitcast.f64 %s" v
let bits s v = compute s "bitcast.i64 %s" v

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

type env = { vars : (int * string) list; labels : (int * string) list }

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
  match e with
  | Var v -> give (List.assoc v env.vars)
  | Int n -> give (compute s "iconst.i64 %Ld" n)
  | Str text -> give (text_data s text)
  | Plain tag ->
      let number = data_number s.n (Printf.sprintf "case %d" tag) in
      give (address s (number (fun i -> Printf.sprintf "data d%d %s" i (hex (word (Int64.of_int tag))))))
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
            if last && s.self <> "tessera_entry" then (
              line s "return_call %s(%s)" f arguments;
              None)
            else give (compute s "call %s(%s)" f arguments))
  | Runtime (name, es) -> all es (fun vs -> give (runtime s name vs))
  | Closure (name, es) ->
      all es (fun vs ->
          let code = compute s "func_addr.i64 %s" (function_name s name) in
          give (create s (code :: vs)))
  | Apply (f, es) ->
      all (f :: es) (fun vs ->
          let code = compute s "load.i64 notrap aligned %s" (List.hd vs) in
          let signature = signature s (List.length vs) "tail" in
          let arguments = String.concat ", " vs in
          if last && s.self <> "tessera_entry" then (
            line s "return_call_indirect %s, %s(%s)" signature code arguments;
            None)
          else give (compute s "call_indirect %s, %s(%s)" signature code arguments))
  | Object es -> all es (fun vs -> give (create s vs))
  | Array es ->
      all es (fun vs ->
          let size = compute s "iconst.i64 %d" (List.length vs) in
          let array = runtime s "array" [ size ] in
          if vs <> [] then (
            let items = compute s "load.i64 notrap aligned %s+8" array in
            List.iteri (fun i v -> line s "store notrap aligned %s, %s+%d" v items (8 * i)) vs);
          give array)
  | Word (e, i) -> all [ e ] (fun vs -> give (compute s "load.i64 notrap aligned %s+%d" (List.hd vs) (8 * i)))
  | Item (e, i) ->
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
          let stop = stop_block s (fun () -> stop_numbers s place a (" " ^ sign ^ " ") b " does not fit into 64 bits") in
          let next = new_block s in
          line s "brif %s, %s, %s" overflow stop next;
          start_block s next;
          give result)
  | Finite (e, place) ->
      all [ e ] (fun vs ->
          let value = float s (List.hd vs) in
          let size = compute s "fabs %s" value in
          let infinity = compute s "f64const +Inf" in
          let good = compute s "fcmp lt %s, %s" size infinity in
          let stop = stop_block s (fun () -> ignore (runtime s "stop" [ text_data s (place ^ "the result is too large for an F64") ])) in
          let next = new_block s in
          line s "brif %s, %s, %s" good next stop;
          start_block s next;
          give (List.hd vs))
  | Stop why ->
      ignore (runtime s "stop" [ text_data s why ]);
      line s "trap user1";
      None
  | StopNumbers (place, a, sign, b, why) ->
      two s env a b (fun a b ->
          stop_numbers s place a sign b why;
          line s "trap user1";
          None)
  | Once (name, e) -> (
      (* Two words: is it there, and the value. *)
      let number = data_number s.n ("constant " ^ name) in
      let at = address s (number (fun i -> Printf.sprintf "zero d%d 16" i)) in
      let there = compute s "load.i64 notrap aligned %s" at in
      let old = new_block s and fresh = new_block s in
      line s "brif %s, %s, %s" there old fresh;
      start_block s old;
      line s "return %s" (compute s "load.i64 notrap aligned %s+8" at);
      start_block s fresh;
      match emit s env ~last:false e with
      | None -> None
      | Some v ->
          line s "store notrap aligned %s, %s+8" v at;
          line s "store notrap aligned %s, %s" (compute s "iconst.i64 1") at;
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
  | IQuotient, _ -> integer "sdiv"
  | IRemainder, _ -> integer "srem"
  | IShiftRight, _ -> integer "ushr"
  | FAdd, _ -> floating "fadd"
  | FSub, _ -> floating "fsub"
  | FMul, _ -> floating "fmul"
  | FDiv, _ -> floating "fdiv"
  | FNegative, [ a ] -> bits s (compute s "fneg %s" (float s a))
  | FromInt, [ a ] -> bits s (compute s "fcvt_from_sint.f64 %s" a)
  | _, [ a; b ] -> compute s "uextend.i64 %s" (compare s op a b)
  | _ -> assert false

and create s values =
  let size = compute s "iconst.i64 %d" (8 * List.length values) in
  let at = runtime s "alloc" [ size ] in
  List.iteri (fun i v -> line s "store notrap aligned %s, %s+%d" v at (8 * i)) values;
  at

and stop_numbers s place a sign b why =
  ignore (runtime s "stopNumbers" [ text_data s place; a; text_data s sign; b; text_data s why ])

let func n (f : func) =
  let entry = f.name = "tessera_entry" in
  let number = function_number n (if entry then "export" else "local") f.name in
  let s =
    { n; self = f.name; value = -1; block = 0; declared = []; out = Buffer.create 1024; cold = Buffer.create 256; loop = "block1" }
  in
  let given = List.map (fun _ -> new_value s) f.params in
  let own = List.map (fun v -> (v, new_value s)) f.params in
  s.loop <- new_block s;
  let list names = if names = [] then "" else "(" ^ String.concat ", " (List.map (fun v -> v ^ ": i64") names) ^ ")" in
  start_block s ("block0" ^ list given);
  line s "jump %s%s" s.loop (if given = [] then "" else "(" ^ String.concat ", " given ^ ")");
  start_block s (s.loop ^ list (List.map snd own));
  ignore (emit s { vars = own; labels = [] } ~last:true f.body);
  let types = String.concat ", " (List.map (fun _ -> "i64") f.params) in
  Printf.sprintf "; %s\nfunction u0:%d(%s) -> i64 %s {\n%s%s%s}\n" f.name number types
    (if entry then "system_v" else "tail")
    (String.concat "" (List.rev_map snd s.declared))
    (Buffer.contents s.out) (Buffer.contents s.cold)

(* The whole file for the object writer. *)
let program functions =
  let n = numbers () in
  List.iter (fun (f : Core.func) -> Hashtbl.replace n.sizes f.name (List.length f.params)) functions;
  let code = String.concat "\n" (List.map (func n) functions) in
  String.concat "\n" (List.rev n.function_list @ List.rev n.data_list @ [ "code"; code ])
