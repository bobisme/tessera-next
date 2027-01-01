(* Small functions in the place of their calls, in the loops where a call is a good part of the work: notes/in-loops.md. Core to Core, behind everything else.

   Here the memory plan is made. A function lets go of what it takes over, and only looks at what it is lent, and its code does the same in the place of a call: each count goes up and down in the
   same order. So nothing is held for longer, and no array is copied that was not copied before. What `Cases` and `Late` do in front of the plan opens more, but has to ask for that each time.

   Only in a loop that has no other loop in it, the smallest functions first, and only as much as the whole program has room for.

   A loop that may come back to itself while one of its rounds waits gets nothing. Each round that waits keeps its values on the stack, and would keep those of the functions in it too: in one
   program that was 224 bytes and not 32, so it stopped at a seventh of the depth. *)

open Core
module M = Map.Make (Int)

let on = ref (Sys.getenv_opt "TESSERA_IN_LOOPS" <> Some "0")

(* For src/counted.ml, which says what each function makes, under its own name. The sums would be the same. *)
let without work = let was = !on in on := false; Fun.protect ~finally:(fun () -> on := was) work

(* All in pieces of Core. *)
let largest = 100 (* a function that is copied *)
let most_in_loop = 400 (* what comes into one loop *)
let least_room = 200 (* by how much a small program may grow *)
let room_in = 30 (* and a large one, in thousandths of it *)

(* `Cases.parts` with what only a finished plan has. *)
let below = function
  | Dup (_, e) | Drop (_, e) | Open (_, _, _, _, e) | Release (_, e) -> [ e ]
  | Reuse (_, es, _) -> es
  | e -> Cases.parts e

(* What one look at a function says. *)
type known = {
  func : func;
  size : int;
  often : (string * int) list; (* which functions it calls, at how many places *)
  seldom : (string * int) list; (* the same where the program ends behind it, whatever comes: nobody waits for that. And those that are only named, as a value. *)
  calls_itself : bool;
  is_loop : bool; (* it does, and only as its next round *)
  calls_values : bool; (* functions that it does not know, or the runtime does for it *)
  may_come : bool;
}

let together names = List.fold_left (fun all name -> match all with (last, n) :: rest when last = name -> (name, n + 1) :: rest | _ -> (name, 1) :: all) [] (List.sort String.compare names)

let look (f : func) =
  let size = ref 0 and often = ref [] and seldom = ref [] and goes_on = ref false and waits = ref false and calls_values = ref false and returns = ref false in
  (* The calls that were found since then. *)
  let seldom_since before =
    let rec move calls = if calls != before then match calls with name :: rest -> seldom := name :: !seldom; move rest | [] -> () in
    move !often;
    often := before
  in
  let rec constant = function Function name -> seldom := name :: !seldom | Fields all | Items (all, _) -> List.iter constant all | Number _ | Text _ | Bare _ -> () in
  (* Does the program end there? `last`: nothing comes behind it. *)
  let rec go ~last e =
    incr size;
    match e with
    | Call (name, es, _) ->
        List.iter inside es;
        often := name :: !often;
        if name = f.name then (if last then goes_on else waits) := true;
        false
    | Apply _ | Runtime (("task_enter" | "task_all"), _, _) -> calls_values := true; List.iter inside (below e); false
    | Stop _ | StopNumbers _ | Runtime ("stop", _, _) ->
        let before = !often in
        List.iter inside (below e);
        seldom_since before;
        true
    | Let (_, a, b) | Many (_, a, b) -> let ends = go ~last:false a in go ~last b || ends
    | If (a, b, c) -> inside a; let ends = way ~last b in way ~last c && ends
    | Block (_, a, b) -> let ends = go ~last a in go ~last b && ends
    | Dup (_, e) | Drop (_, e) | Open (_, _, _, _, e) | Release (_, e) -> go ~last e
    | Return e -> returns := true; go ~last:true e
    | Once _ -> returns := true; List.iter inside (below e); false
    | Closure (name, es, _) -> seldom := name :: !seldom; List.iter inside es; false
    | Fixed x -> constant x; false
    | Sure _ | Gone _ -> assert false (* a finished plan has none *)
    | _ -> List.iter inside (below e); false
  and inside e = ignore (go ~last:false e)
  (* One of two: if the program ends there, the calls in it are others than those found before. *)
  and way ~last e =
    let before = !often in
    let ends = go ~last e in
    if ends then seldom_since before;
    ends
  in
  ignore (go ~last:true f.body);
  let calls_itself = List.mem f.name !often || List.mem f.name !seldom in
  { func = f; size = !size; often = together !often; seldom = together !seldom; calls_itself; is_loop = !goes_on && not !waits; calls_values = !calls_values; may_come = not (!returns || calls_itself) }

type loop = { known : known; taken : (string, unit) Hashtbl.t; (* which functions stand there in the place of their calls *) waiting : (string, int) Hashtbl.t; (* at how many places the others are called *) mutable room : int }

type t = {
  fresh : unit -> int;
  kinds : kind Table.t;
  shapes : shapes;
  functions : (string, known) Hashtbl.t;
  uses : (string, int) Hashtbl.t; (* at how many places of the program each is called or named *)
  came : (string, unit) Hashtbl.t; (* those that stand in some loop now *)
  mutable room_left : int;
}

let uses t name = Option.value (Hashtbl.find_opt t.uses name) ~default:0
let change t by (name, n) = Hashtbl.replace t.uses name (uses t name + (by * n))

(* ---- which functions come into which loops ---- *)

module Queue = Set.Make (struct type t = int * int * string let compare = compare end)

(* Those that come at no cost first, since it was their only call, and then the smallest ones: the call is the largest part of what they do. *)
let choose t (loops : loop array) =
  let queue = ref Queue.empty in
  let wait i name places =
    let loop = loops.(i) in
    match Hashtbl.find_opt t.functions name with
    | Some known when known.may_come ->
        let places = places + Option.value (Hashtbl.find_opt loop.waiting name) ~default:0 in
        Hashtbl.replace loop.waiting name places;
        queue := Queue.add ((if uses t name = places then 0 else known.size), i, name) !queue
    | _ -> ()
  in
  (* Its size with all that has come into this loop already, and so stands in each copy of it. *)
  let whole loop name =
    let found = Hashtbl.create 8 in
    let rec size name =
      match Hashtbl.find_opt found name with
      | Some n -> n
      | None ->
          let known = Hashtbl.find t.functions name in
          let n = List.fold_left (fun n (g, places) -> if Hashtbl.mem loop.taken g then min 1_000_000 (n + (places * size g)) else n) known.size known.often in
          Hashtbl.replace found name n;
          n
    in
    size name
  in
  let rec enter i name places =
    let known = Hashtbl.find t.functions name in
    change t (-1) (name, places);
    (* If nobody calls it any more, it is gone with its own calls. *)
    let copies = if uses t name = 0 then places - 1 else places in
    List.iter (change t copies) known.often;
    List.iter (fun (g, n) -> if Hashtbl.mem loops.(i).taken g then enter i g (n * places) else wait i g (n * places)) known.often
  in
  Array.iteri (fun i loop -> List.iter (fun (name, places) -> if name <> loop.known.func.name then wait i name places) loop.known.often) loops;
  while not (Queue.is_empty !queue) do
    let ((_, i, name) as first) = Queue.min_elt !queue in
    queue := Queue.remove first !queue;
    let loop = loops.(i) in
    match Hashtbl.find_opt loop.waiting name with
    | Some places when not (Hashtbl.mem loop.taken name) ->
        let known = Hashtbl.find t.functions name in
        (* First what costs nothing to ask: a large function can be called in many loops. *)
        if (uses t name = 1 || known.size <= largest) && places * known.size <= loop.room then
          let all = places * whole loop name in
          let more = if uses t name = places then all - known.size else all in
          if (more = 0 || known.size <= largest) && all <= loop.room && more <= t.room_left then (
            Hashtbl.replace loop.taken name ();
            Hashtbl.replace t.came name ();
            loop.room <- loop.room - all;
            t.room_left <- t.room_left - more;
            enter i name places)
    | _ -> ()
  done

(* ---- their code there ---- *)

(* The code of a function with these arguments, and names of its own. *)
let code t (f : func) es =
  let own v =
    let n = t.fresh () in
    Option.iter (Table.replace t.kinds n) (Table.find_opt t.kinds v);
    n
  in
  let rec go vars labels e =
    let again = go vars labels in
    let name v = match M.find_opt v vars with Some (Var w) -> w | _ -> v in
    let with_own vs k = let names = List.map own vs in k names (List.fold_left2 (fun vars v n -> M.add v (Var n) vars) vars vs names) in
    match e with
    | Var v -> Option.value (M.find_opt v vars) ~default:e
    | Int _ | Str _ | Message _ | Plain _ | Stop _ | Fixed _ -> e
    | Let (v, a, b) -> let a = again a in with_own [ v ] (fun names vars -> Let (List.hd names, a, go vars labels b))
    | Many (vs, a, b) ->
        let a = again a in
        with_own vs (fun names vars ->
            Option.iter (Hashtbl.replace t.shapes.of_many (List.hd names)) (Hashtbl.find_opt t.shapes.of_many (List.hd vs));
            Many (names, a, go vars labels b))
    | If (a, b, c) -> let a = again a in let b = again b in If (a, b, again c)
    | Block (l, a, b) ->
        let n = t.fresh () in
        let a = go vars (M.add l n labels) a in
        Block (n, a, again b)
    | Jump l -> Jump (Option.value (M.find_opt l labels) ~default:l)
    | Dup (v, e) -> Dup (name v, again e)
    | Drop (v, e) -> Drop (name v, again e)
    | Release (v, e) -> Release (name v, again e)
    | Open (v, layout, parts, memory, e) ->
        let places, words = List.split parts in
        with_own (words @ Option.to_list memory) (fun names vars ->
            let count = List.length words in
            Open (name v, layout, List.combine places (List.take count names), List.nth_opt names count, go vars labels e))
    | Reuse (v, es, mark) -> Reuse (name v, List.map again es, mark)
    | Return _ | Once _ -> assert false (* `may_come` *)
    | _ -> let es, rebuild = operands e in rebuild (List.map again es)
  in
  (* A number or a name can stand wherever the parameter does. Whatever else gets a name in front, in the order of the arguments. *)
  let rec arguments vars = function
    | (((v, kind), e) : (int * kind) * exp) :: rest -> (
        match e with
        | Var w when is_object kind = (match Table.find_opt t.kinds w with Some kind -> is_object kind | None -> false) -> arguments (M.add v e vars) rest
        | Int _ when kind = Raw -> arguments (M.add v e vars) rest
        | _ -> let n = own v in Let (n, e, arguments (M.add v (Var n) vars) rest))
    | [] -> go vars M.empty f.body
  in
  arguments M.empty (List.combine f.params es)

(* With what comes into this loop, and whether the program ends there. *)
let rec fill t (loop : loop) e =
  let go = fill t loop in
  let inside e = fst (go e) in
  let behind make e = let e, ends = go e in (make e, ends) in
  match e with
  | Call (name, es, pos) ->
      let es = List.map inside es in
      (* `look` has not asked whether the program always ends in there, so it does not count here either: the arm around it would stay as it was, with a call of what is gone. *)
      ((if Hashtbl.mem loop.taken name then inside (code t (Hashtbl.find t.functions name).func es) else Call (name, es, pos)), false)
  | Stop _ | StopNumbers _ | Runtime ("stop", _, _) -> (e, true)
  | Let (v, a, b) ->
      let a, ends = go a in
      let b, also = go b in
      (Let (v, a, b), ends || also)
  | Many (vs, a, b) ->
      (* What is said of the results of a function is now said of these words. *)
      let first = List.hd vs in
      (match a with
      | Call (name, _, _) when Hashtbl.mem loop.taken name && not (Hashtbl.mem t.shapes.of_many first) ->
          Option.iter (Hashtbl.replace t.shapes.of_many first) (Hashtbl.find_opt t.shapes.of_results name)
      | _ -> ());
      let a, ends = go a in
      let b, also = go b in
      (Many (vs, a, b), ends || also)
  | If (a, b, c) ->
      let a = inside a in
      let way e = let filled, ends = go e in ((if ends then e else filled), ends) in
      let b, ends = way b in
      let c, also = way c in
      (If (a, b, c), ends && also)
  | Block (l, a, b) ->
      let a, ends = go a in
      let b, also = go b in
      (Block (l, a, b), ends && also)
  | Dup (v, e) -> behind (fun e -> Dup (v, e)) e
  | Drop (v, e) -> behind (fun e -> Drop (v, e)) e
  | Release (v, e) -> behind (fun e -> Release (v, e)) e
  | Open (v, layout, parts, memory, e) -> behind (fun e -> Open (v, layout, parts, memory, e)) e
  | Return e -> behind (fun e -> Return e) e
  | Var _ | Int _ | Str _ | Message _ | Plain _ | Fixed _ | Jump _ | Once _ -> (e, false)
  | Reuse (v, es, mark) -> (Reuse (v, List.map inside es, mark), false)
  | _ -> let es, rebuild = operands e in (rebuild (List.map inside es), false)

let program fresh ~shapes (functions, kinds) =
  if not !on then functions
  else
    let t = { fresh; kinds; shapes; functions = Hashtbl.create 256; uses = Hashtbl.create 256; came = Hashtbl.create 64; room_left = 0 } in
    let all = List.map look functions in
    List.iter (fun known -> Hashtbl.replace t.functions known.func.name known; List.iter (change t 1) known.often; List.iter (change t 1) known.seldom) all;
    (* Who calls a function that it does not know may call each one that is a value somewhere. "" stands for these: nobody has that name. *)
    let calls known = (if known.calls_values then [ "" ] else []) @ List.map fst known.often @ List.map fst known.seldom in
    let circles = Circles.groups (("", List.sort_uniq String.compare (List.concat_map (fun known -> List.map fst known.seldom) all)) :: List.map (fun known -> (known.func.name, calls known)) all) in
    let members = Hashtbl.create 256 in
    Hashtbl.iter (fun _ circle -> Hashtbl.replace members circle (1 + Option.value (Hashtbl.find_opt members circle) ~default:0)) circles;
    let in_circle known = Hashtbl.find members (Hashtbl.find circles known.func.name) > 1 in
    (* Does it go round, or does it call one that does? *)
    let found = Hashtbl.create 64 in
    let rec reaches_loop name =
      match Hashtbl.find_opt found name with
      | Some answer -> answer
      | None -> (
          match Hashtbl.find_opt t.functions name with
          | None -> false
          | Some known ->
              let answer = known.calls_itself || in_circle known || has_loop known in
              Hashtbl.replace found name answer;
              answer)
    and has_loop known = List.exists (fun (name, _) -> name <> known.func.name && reaches_loop name) known.often in
    let inner = List.filter (fun known -> known.is_loop && not (in_circle known || has_loop known)) all in
    let loops = Array.of_list (List.map (fun known -> { known; taken = Hashtbl.create 8; waiting = Hashtbl.create 8; room = most_in_loop }) inner) in
    t.room_left <- max least_room (List.fold_left (fun n known -> n + known.size) 0 all * room_in / 1000);
    choose t loops;
    let changed = Hashtbl.create 16 in
    Array.iter (fun loop -> if Hashtbl.length loop.taken > 0 then Hashtbl.replace changed loop.known.func.name { loop.known.func with body = fst (fill t loop loop.known.func.body) }) loops;
    if Hashtbl.length changed = 0 then functions
    else
      let is_gone name = uses t name = 0 && Hashtbl.mem t.came name in
      List.filter_map (fun (f : func) -> match Hashtbl.find_opt changed f.name with Some f -> Some f | None -> if is_gone f.name then None else Some f) functions
