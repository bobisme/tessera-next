(* How the wrong value of a failed test came about: at most 12 lines, from the test down to the place where it was made.

   The program with the tests knows nothing about this and costs nothing more. Only behind the first row or block that fails, the evaluator runs that test once more, in a process of its
   own, and notes the value of each expression in the program's own files. If it does not say word for word what the program said, nothing of it is shown.

   From the wrong value it goes back: which part of it is different from what was wanted, and which call, binding, arm or literal did this part come from. Where nobody can say which
   one it was, it ends. The lines that are left then go to what was asked closest to that end: the conditions, and the bindings that they and the last expression use. So all that is
   shown did happen, but the mistake can stand beside this way. *)

open Types
open Typed

(* One expression that was worked out once. `value`: None if it ended the function around it, with ? or a guard. *)
type node = {
  e : expr;
  ty : ty; (* without the type parameters of the function around it *)
  vars : (string * ty) list; (* what the type parameters of that function stand for *)
  parent : node option;
  mutable value : Eval.value option;
  mutable below : node list; (* the last one first *)
  frame : (string * Eval.value list) option; (* it is the body of this function, called with this *)
  home : node option; (* it is the body of a lambda, and this is where that was made *)
}

exception Too_much

(* ---- the run ---- *)

(* All that has no parent: the two sides of a row, and what stands in the lines of a block. *)
let noted ~nodes program work =
  let roots = ref [] and now = ref None and count = ref 0 in
  let called = ref None and home = ref None in
  let around (e : expr) vars =
    if e.pos.file = "library" then None
    else
      let ty = substitute vars e.ty in
      Some
        (fun work ->
          incr count;
          if !count > nodes then raise Too_much;
          let parent = !now in
          let node = { e; ty; vars; parent; value = None; below = []; frame = !called; home = !home } in
          called := None;
          home := None;
          (match parent with None -> roots := node :: !roots | Some above -> above.below <- node :: above.below);
          now := Some node;
          let value = Fun.protect work ~finally:(fun () -> now := parent) in
          node.value <- Some value;
          match (e.e, value) with
          | Lambda _, Func f -> Eval.Func (fun arguments -> home := Some node; f arguments)
          | _ -> value)
  in
  let is_own id = match Hashtbl.find_opt program.functions id with Some (f : func) -> f.at.file <> "library" && f.body <> None | None -> false in
  (* Not what somebody has prepared before, who wanted to know less. *)
  let known = !Eval.known and constants = !Eval.constants in
  Eval.known := Eval.nothing_known ~counted:false;
  Eval.constants := Eval.Known.create 16;
  Eval.around := Some around;
  Eval.called := (fun id arguments -> if is_own id then called := Some (id, arguments));
  let found =
    Fun.protect work
      ~finally:(fun () -> Eval.around := None; Eval.known := known; Eval.constants := constants; Eval.called := fun _ _ -> ())
  in
  (found, List.rev !roots)

(* ---- what is wrong in it ---- *)

(* `wanted`: what should stand here, if that is known. `odd`: the part of the text of the first value that is not in what was wanted. `part`: it is this field of the value, and in
   that this one, for the value of `state` if `state.leaf` is wrong. *)
type wrong = { wanted : Eval.value option; odd : string; part : int list }

let common a b =
  let n = min (String.length a) (String.length b) in
  let rec front i = if i < n && a.[i] = b.[i] then front (i + 1) else i in
  let front = front 0 in
  let rec back i = if i < n - front && a.[String.length a - 1 - i] = b.[String.length b - 1 - i] then back (i + 1) else i in
  (front, back 0)

let odd_part got wanted = let front, back = common got wanted in String.sub got front (String.length got - front - back)

(* The longest piece that both have. Texts of some hundred characters at most. *)
let longest a b =
  let cut s = if String.length s > 2000 then String.sub s 0 2000 else s in
  let a = cut a and b = cut b in
  let n = String.length b in
  let row = Array.make (n + 1) 0 and best = ref 0 in
  String.iter
    (fun c ->
      for j = n downto 1 do
        row.(j) <- (if b.[j - 1] = c then row.(j - 1) + 1 else 0);
        if row.(j) > !best then best := row.(j)
      done)
    a;
  !best

(* All texts and numbers in a value, as they are and not as a program writes them. Characters side by side are a text. *)
let words program ty value =
  let out = Buffer.create 200 in
  let add text = Buffer.add_string out text; Buffer.add_char out '\n' in
  let rec go ty (value : Eval.value) =
    if Buffer.length out < 4000 then
      match (Eval.parts_of program ty, value) with
      | `Basic "Rune", I n -> Buffer.add_string out (Place.utf8 (Int64.to_int n))
      | `Array item, (A _ | G _ | R _) -> Array.iter (go item) (Eval.items value); Buffer.add_char out '\n'
      | `Product fields, P parts -> List.iter2 go (List.map snd fields) parts
      | `Cases (_, cases), C (tag, parts) -> List.iter2 go (snd (List.nth cases tag)) parts
      | `Dict (k, v), dict -> List.iter (fun (key, value) -> go k key; go v value) (Eval.pairs dict)
      | _, S text -> add text
      | _, I n -> add (Int64.to_string n)
      | _, F x -> add (Place.float_text x)
      | _ -> ()
  in
  (try go ty value with Failure _ | Invalid_argument _ -> ());
  Buffer.contents out

let is_empty (value : Eval.value) = match value with A _ | G _ | R _ -> Array.length (Eval.items value) = 0 | C (_, []) -> true | S "" -> true | _ -> false

let is_boxed value = Obj.is_block (Obj.repr value)

let same_head (a : Eval.value) (b : Eval.value) =
  match (a, b) with C (i, _), C (j, _) -> i = j | (A _ | G _ | R _), (A _ | G _ | R _) -> Array.length (Eval.items a) = 0 && Array.length (Eval.items b) = 0 | _ -> a = b

let has_wrong_head value wrong = match wrong.wanted with Some wanted -> not (same_head value wanted) && (match (value, wanted) with Eval.C _, _ | A [||], _ | I _, _ -> true | _ -> false) | None -> false

(* ---- back from it ---- *)

type step = { node : node; frame_of : node; is_beside : bool (* the way itself does not lead through it *); at : Place.pos; words : [ `Call | `Value of node (* a binding *) | `Asked of node (* match x, or x is ... *) | `If of bool | `Is of node (* the arm that x took *) | `Line ] }

(* Which part of the value has this name? None: an item of an array, which is not told apart. *)
let rec part_named name (pattern : pattern) =
  let among parts = List.find_map Fun.id (List.mapi (fun i one -> if List.mem_assoc name (bound one) then Some (Option.map (List.cons i) (part_named name one)) else None) parts) in
  match pattern.p with PName _ -> Some [] | PProduct parts | PCase (_, parts) -> Option.join (among parts) | _ -> None

let last_with (e : expr) node = List.find_opt (fun one -> one.e == e) node.below
let value_of node = match (node.value, node.parent) with Some value, _ -> Some value | None, Some above when node.frame <> None -> above.value | None, _ -> None

let rec frame_of node = if node.frame <> None then node else match (node.home, node.parent) with Some home, _ -> frame_of home | None, Some above -> frame_of above | None, None -> node

(* In which rounds of which lambdas it is: the body of each with this one run of it. *)
let rec rounds_of node =
  if node.frame <> None then []
  else match (node.home, node.parent) with Some home, _ -> (node.e, node) :: rounds_of home | None, Some above -> rounds_of above | None, None -> []

let by_line all =
  let found = Hashtbl.create 64 in
  List.iter (fun (e : expr) -> Hashtbl.add found (e.pos.file, e.pos.line) e) all;
  found

(* The expressions of a function itself, by line. What a call asks of its arguments stands in the function that is called, and a constant somewhere else. *)
let code_of program =
  let all = Hashtbl.create 16 in
  fun id ->
    match Hashtbl.find_opt all id with
    | Some found -> found
    | None ->
        let found = by_line (List.concat_map Places.all_of (Compare.code_in program id)) in
        Hashtbl.replace all id found;
        found

let on_line code (at : Place.pos) = Hashtbl.find_all code (at.file, at.line)

(* Is this all that stands on its line, but for the name in front of it? *)
let is_whole code (e : expr) =
  let own = Places.all_of e in
  List.for_all (fun other -> List.memq other own || match other.e with Let (_, value, _) -> List.memq e (Places.all_of value) || value == e | Keeps _ -> true | _ -> false) (on_line code e.pos)

let is_on_one_line (e : expr) = List.for_all (fun (one : expr) -> one.pos.line = e.pos.line && one.pos.file = e.pos.file) (Places.all_of e)

let back program (roots : node list) (first : node) wrong =
  let steps = ref [] and seen = Hashtbl.create 32 and is_beside = ref false in
  let code = code_of program in
  let add node (at : Place.pos) words =
    let frame = frame_of node in
    let belongs = match frame.frame with Some (id, _) -> List.memq node.e (on_line (code id) node.e.pos) | None -> false in
    if belongs then steps := { node; frame_of = frame; is_beside = !is_beside; at; words } :: !steps
  in
  (* What had a say in it, the last one first. *)
  let asked = Queue.create () and asked_on_the_way = ref [] in
  let beside nodes = if !is_beside then List.iter (fun one -> Queue.add one asked) nodes else asked_on_the_way := nodes :: !asked_on_the_way in
  (* How likely is it that the wrong part came from here? 0: nothing says so. *)
  let suspicion value ty wrong one =
    match value_of one with
    | None -> 0
    | Some found ->
        if is_boxed found && Option.fold ~none:false ~some:(fun value -> value == found) value then 1000
        else if Option.fold ~none:false ~some:(fun value -> has_wrong_head value wrong && look one.ty = look ty && same_head value found) value then 900
        else if (match (value, found, one.ty, ty) with Some (Eval.C (i, _) as value), C (j, _), Con (a, _), Con (b, _) -> has_wrong_head value wrong && a = b && i = j | _ -> false) then 800
        else if value <> None && is_empty (Option.get value) then if is_empty found then 600 else 0
        else if wrong.odd = "" then 0
        else
          let n = longest (words program one.ty found) wrong.odd in
          if 2 * n >= min 6 (String.length wrong.odd) then min 700 n else 0
  in
  let best node wrong nodes =
    let value = value_of node in
    let all = List.map (fun one -> (suspicion value node.ty wrong one, one)) nodes in
    match List.stable_sort (fun (a, _) (b, _) -> compare b a) all with (n, one) :: _ when n > 0 -> Some (n, one) | _ -> None
  in
  (* Which value does this name have, and where did it get that? *)
  let rec bound_at name node =
    let binds pattern = List.mem_assoc name (bound pattern) in
    match node.parent with
    | _ when node.frame <> None -> `Parameter node
    | Some above when node.home <> None -> (
        let home = Option.get node.home in
        match home.e.e with
        | Lambda (params, _) when List.exists (fun (pattern, _) -> binds pattern) params -> `Item above
        | _ -> bound_at name home)
    | Some above -> (
        match above.e.e with
        | Let (pattern, value, _) when node.e != value && binds pattern -> `Value (last_with value above, part_named name pattern, `Named)
        | Match (value, arms) when List.exists (fun (arm : arm) -> (arm.body == node.e || arm.guard <> None) && binds arm.pattern) arms && node.e != value ->
            let arm = List.find (fun (arm : arm) -> (arm.body == node.e || arm.guard <> None) && binds arm.pattern) arms in
            `Value (last_with value above, part_named name arm.pattern, `Asked)
        | If (test, yes, _) when node.e != test -> (
            ignore yes;
            let rec tests (e : expr) = match e.e with Is (value, pattern) when binds pattern -> [ (value, part_named name pattern) ] | If (a, b, _) -> tests a @ tests b | _ -> [] in
            match tests test with (value, part) :: _ when last_with value above <> None -> `Value (last_with value above, part, `Asked) | _ -> bound_at name above)
        | _ -> bound_at name above)
    | None -> `Line
  in
  let rec visit node wrong =
    if Hashtbl.length seen < 500 && not (List.memq node (Hashtbl.find_all seen node.e.pos)) then (
      Hashtbl.add seen node.e.pos node;
      if node.frame <> None then add node node.e.pos `Call;
      let ended = node.value = None in
      let add node at words = match (node.e.e, words) with (Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _ | Lambda _), `Line when !is_beside -> () | _ -> add node at words in
      let only_below () = match node.below with one :: _ -> visit one wrong | [] -> () in
      let choose ?(among = node.below) () =
        match best node wrong among with
        | Some (n, one) ->
            let is_same = n >= 800 in
            visit one (if is_same && wrong.part = [] then wrong else { wrong with wanted = None; part = [] })
        | None -> ()
      in
      match node.e.e with
      | Let (_, value, rest) -> ( match last_with rest node with Some one -> visit one wrong | None -> Option.iter (fun one -> visit one wrong) (last_with value node))
      | Return one | Try one | Show one | Keeps { value = one; _ } -> Option.iter (fun one -> visit one wrong) (last_with one node)
      | If (_, yes, no) -> (
          let taken = List.find_opt (fun one -> one.e == yes || one.e == no) node.below in
          match taken with
          | Some { e = { e = Bool _; _ }; _ } | None -> ( match List.filter (fun one -> one.e != yes && one.e != no) node.below with one :: _ -> visit one wrong | [] -> ())
          | Some one ->
              add node node.e.pos (`If (match (yes.e, no.e, node.value) with (Bool _, _, Some value | _, Bool _, Some value) when look node.ty = bool -> value = I 1L | _ -> one.e == yes));
              beside (List.filter (fun other -> other != one) (List.rev node.below));
              visit one wrong)
      | Match (value, arms) -> (
          let taken = List.find_opt (fun one -> List.exists (fun (arm : arm) -> arm.body == one.e) arms) node.below in
          match taken with
          | Some one ->
              let arm = List.find (fun (arm : arm) -> arm.body == one.e) arms in
              Option.iter (fun subject -> add node arm.at (`Is subject)) (last_with value node);
              beside (List.filter (fun other -> other != one) (List.rev node.below));
              visit one wrong
          | None -> only_below ())
      | Call ({ e = Global (id, _); _ }, _) when (match node.below with { frame = Some (own, _); _ } :: _ -> own = id | _ -> false) -> visit (List.hd node.below) wrong
      | Local name -> (
          match bound_at name node with
          | `Value (Some one, part, how) ->
              (match one.e.e with Local _ -> () | _ -> add one one.e.pos (if how = `Named then `Value one else `Asked one));
              visit one (match part with Some part -> { wrong with part = part @ wrong.part } | None -> { wrong with wanted = None; part = [] })
          | `Value (None, _, _) -> ()
          | `Item above ->
              (* An item of what stands in the call. *)
              let arguments = List.filter (fun one -> one.home = None && one.frame = None && (match one.e.e with Lambda _ -> false | _ -> true)) above.below in
              let before = match node.value with Some value when is_boxed value -> List.find_opt (fun one -> one.home <> None && Option.fold ~none:false ~some:(( == ) value) one.value) above.below | _ -> None in
              (match before with
              | Some one -> visit one wrong
              | None -> Option.iter (fun (_, one) -> visit one { wrong with wanted = None; part = [] }) (best node { wrong with wanted = None } arguments))
          | `Parameter body -> (
              match (body.frame, body.parent) with
              | Some (id, _), Some ({ e = { e = Call ({ e = Global (own, _); _ }, given); _ }; _ } as call) when own = id -> (
                  let f = Hashtbl.find program.functions id in
                  match List.find_opt (fun ((pattern, _), _) -> List.mem_assoc name (bound pattern)) (List.combine f.params given) with
                  | Some ((pattern, _), e) ->
                      let wrong = match part_named name pattern with Some part -> { wrong with part = part @ wrong.part } | None -> { wrong with wanted = None; part = [] } in
                      Option.iter (fun one -> visit one wrong) (last_with e call)
                  | None -> ())
              | _, Some above -> choose ~among:(List.filter (fun one -> one != body && one.frame = None && one.home = None) above.below) ()
              | _ -> ())
          | `Line -> (
              let earlier = List.filter (fun root -> root != first) roots in
              match List.find_opt (fun root -> Option.equal ( == ) root.value node.value) earlier with
              | Some one -> add one one.e.pos (`Value one); visit one wrong
              | None -> ()))
      (* state.leaf: the value of state, and of that the leaf. *)
      | Part (one, i) ->
          if node.frame <> None then add node node.e.pos `Line;
          Option.iter (fun one -> visit one { wrong with part = i :: wrong.part }) (last_with one node)
      | Compare (Eq, a, b) when (match (node.value, wrong.wanted) with Some (I 0L), Some (I 1L) -> true | _ -> false) -> (
          match (last_with a node, last_with b node) with
          | Some a, Some b -> Option.iter (fun wrong -> visit a wrong) (compared a b)
          | _ -> ())
      | _ when ended -> only_below ()
      | Case (_, parts) | Product parts -> (
          add node node.e.pos `Line;
          beside (List.rev node.below);
          let given = List.filter_map (fun e -> last_with e node) parts in
          match (node.value, wrong.wanted) with
          | Some _, _ when wrong.part <> [] ->
              if List.length given = List.length parts then Option.iter (fun one -> visit one { wrong with part = List.tl wrong.part }) (List.nth_opt given (List.hd wrong.part))
          (* The case itself is wrong, and it was made here. *)
          | Some value, Some _ when has_wrong_head value wrong -> ()
          | Some (C (_, _) | P _), Some (C (_, wanted) | P wanted) when List.length wanted = List.length given -> (
              let differs (one, wanted) = match one.value with Some found -> not (Eval.equal program one.ty found wanted) | None -> false in
              match List.find_opt differs (List.combine given wanted) with
              | Some (one, wanted) -> visit one { wrong with wanted = Some wanted }
              | None -> choose ())
          | _ -> choose ())
      | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Global _ | Constant _ | Lambda _ -> add node node.e.pos `Line
      | _ ->
          add node node.e.pos `Line;
          beside (List.rev node.below);
          choose ())
  and compared a b =
    match (a.value, b.value) with
    | Some got, Some wanted -> Some { wanted = Some wanted; odd = odd_part (words program a.ty got) (words program b.ty wanted); part = [] }
    | _ -> None
  in
  visit first wrong;
  is_beside := true;
  List.iter (List.iter (fun one -> Queue.add one asked)) !asked_on_the_way;
  let nothing = { wanted = None; odd = ""; part = [] } in
  let known = Hashtbl.create 32 in
  let rec explore left =
    if left > 0 && not (Queue.is_empty asked) then (
      let node = Queue.pop asked in
      if not (List.memq node (Hashtbl.find_all known node.e.pos)) then (
        Hashtbl.add known node.e.pos node;
        match (node.e.e, node.below) with
        | Local name, _ -> (
            match bound_at name node with
            | `Value (Some one, _, how) ->
                (* A function has no text, and a literal stands there anyway. *)
                (match (one.value, (unkept one.e).e) with
                | (None | Some (Func _)), _ | _, (Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Local _) -> ()
                | _ -> add one one.e.pos (if how = `Named then `Value one else `Asked one));
                Queue.add one asked
            | `Parameter { frame = Some (id, _); parent = Some ({ e = { e = Call (_, given); _ }; _ } as call); _ } -> (
                let f = Hashtbl.find program.functions id in
                match List.find_opt (fun ((pattern, _), _) -> List.mem_assoc name (bound pattern)) (try List.combine f.params given with Invalid_argument _ -> []) with
                | Some (_, e) -> Option.iter (fun one -> Queue.add one asked) (last_with e call)
                | None -> ())
            | _ -> ())
        | _, ({ frame = Some _; _ } as body) :: arguments -> visit body nothing; List.iter (fun one -> Queue.add one asked) (List.rev arguments)
        | (If _ | Match _), _ -> visit node nothing
        | _, below -> List.iter (fun one -> Queue.add one asked) (List.rev below));
      explore (left - 1))
  in
  explore 300;
  List.rev !steps

(* ---- the lines ---- *)

let shortened ?(most = 60) ~around text =
  let text = String.concat "" (String.split_on_char '\n' text) in
  let runes = Letters.runes text in
  let n = Array.length runes in
  if n <= most then text
  else
    let from = match Smaller.find text around with Some at when around <> "" -> max 0 (min (n - most) (Array.length (Letters.runes (String.sub text 0 at)) - 20)) | _ -> 0 in
    let piece = String.concat "" (List.init most (fun i -> Place.utf8 runes.(from + i))) in
    Printf.sprintf "%s%s%s" (if from > 0 then "…" else "") piece (if from + most < n then "…" else "")

(* Which steps are worth a line: the end of the way, then what had a say there, then the way up to there. Each call takes a line of its own. *)
let chosen ~most steps =
  let way, others = List.partition (fun step -> not step.is_beside) steps in
  let way = List.rev way in
  let id_of step = Option.map fst step.frame_of.frame in
  let frames = ref [] and lines = Hashtbl.create 16 and count = ref 0 and left = ref 0 and calls_beside = ref 0 in
  (* Lines of two rounds of the same lambda side by side would tell of a run that never was. *)
  let rounds = ref [] in
  let is_other_round step = List.exists (fun (body, one) -> List.exists (fun (known, other) -> known == body && other != one) !rounds) (rounds_of step.node) in
  let take step =
    let key = (step.at.file, step.at.line) in
    let is_known = List.memq step.frame_of !frames in
    (* Of a function that calls itself the last call on the way. *)
    if (not is_known) && List.exists (fun frame -> Option.map fst frame.frame = id_of step) !frames then ()
    else if is_known && Hashtbl.mem lines key then ()
    else if step.words = `Call || is_other_round step then ()
    (* What a condition called is worth a look, but each call takes two lines with its values. The command shows all of them. *)
    else if step.is_beside && (not is_known) && !calls_beside >= most / 12 then incr left
    else
      let more = if is_known then 1 else 2 in
      if !count + more > most - 1 then incr left
      else (
        if not is_known then (frames := step.frame_of :: !frames; if step.is_beside then incr calls_beside);
        Hashtbl.replace lines key ();
        rounds := rounds_of step.node @ !rounds;
        count := !count + more)
  in
  let way = List.filter (fun step -> id_of step <> None) way in
  List.iter take (List.take 5 way);
  List.iter take (List.filter (fun step -> id_of step <> None) others);
  List.iter take (if most > 12 then way else List.take 8 way);
  (List.filter (fun step -> List.memq step.frame_of !frames && (step.words = `Call || (Hashtbl.mem lines (step.at.file, step.at.line) && not (is_other_round step)))) steps, !left)

(* Inside of a file that hides what is in a type from the file `from`, and in what is called there, no values are shown: is that so for this call, and for one that led to it? *)
let hiding program from =
  let code = code_of program in
  let known = Hashtbl.create 16 in
  let hides node =
    match node.frame with
    | None -> false
    | Some (id, _) when Hashtbl.mem known (id, node.vars) -> Hashtbl.find known (id, node.vars)
    | Some (id, _) ->
        let f = Hashtbl.find program.functions id in
        let own = file_of program f.at in
        let is_hidden name = hides_text program (Some from) (Con (name, [])) && not (hides_text program (Some own) (Con (name, []))) in
        (* Also if it only makes such a value itself. *)
        let types = Hashtbl.create 32 in
        List.iter (fun ty -> Hashtbl.replace types (Compare.closed (substitute node.vars ty)) ()) (f.result :: List.map snd f.params);
        Hashtbl.iter (fun _ (e : expr) -> Hashtbl.replace types (Compare.closed (substitute node.vars e.ty)) ()) (code id);
        let found = List.exists (fun ty -> List.exists is_hidden (Compare.types_in program ty)) (List.of_seq (Hashtbl.to_seq_keys types)) in
        Hashtbl.replace known (id, node.vars) found;
        found
  in
  let rec above_hides node = match node.parent with Some above -> hides (frame_of above) || above_hides (frame_of above) | None -> false in
  (hides, above_hides)

(* One call. `gave`: None if the next one gives the same. *)
type shown = { name : string; given : string; gave : string option; place : string; below : string list }

let lines ~most program ~texts ~pos steps odd =
  let steps, left = chosen ~most steps in
  let code = code_of program and from = file_of program pos in
  let hides, above_hides = hiding program from in
  let around = match String.split_on_char '\n' odd with one :: _ -> if String.length one > 12 then String.sub one 0 12 else one | [] -> "" in
  (* A Stream has no text. *)
  let show ?(most = 48) ty value = match Eval.show_from program pos ty value with text -> shortened ~most ~around text | exception Failure _ -> "…" in
  let source (at : Place.pos) =
    match List.assoc_opt at.file texts with
    | None -> ""
    | Some text -> ( match List.nth_opt (String.split_on_char '\n' text) (at.line - 1) with Some line -> shortened ~around:"" (String.trim line) | None -> "")
  in
  (* All steps of one call stand together, in the order of its lines; the call that was looked at last stands last. *)
  let rec groups = function
    | [] -> []
    | step :: before ->
        let own, others = List.partition (fun other -> other.frame_of == step.frame_of) before in
        (step.frame_of, List.rev (step :: own)) :: groups others
  in
  let way, others = List.partition (fun step -> not step.is_beside) steps in
  let on_the_way = List.rev (groups (List.rev way)) in
  let with_others = List.map (fun (frame, own) -> (frame, own @ List.filter (fun step -> step.frame_of == frame) others)) on_the_way in
  let further = List.rev (groups (List.rev (List.filter (fun step -> not (List.exists (fun (frame, _) -> frame == step.frame_of) on_the_way)) others))) in
  let contains text word = Smaller.find text word <> None in
  let is_only code (e : expr) =
    let test, is_written = match e.e with If (_, { e = Bool _; _ }, _) | If (_, _, { e = Bool _; _ }) -> (e, false) | If (test, _, _) -> (test, true) | _ -> (e, false) in
    let own = Places.all_of e in
    (* x > 3 ∧ x < 10 in count(xs, x ↦ x > 3 ∧ x < 10) says nothing about the line. *)
    (is_written || is_whole code e)
    && is_on_one_line test && test.pos.line = e.pos.line && List.for_all (fun (other : expr) -> match other.e with If _ -> List.memq other own | _ -> true) (on_line code e.pos)
  in
  (* match x, or if x is ..., and nothing else in front of it. *)
  let is_asked line (e : expr) =
    let behind_arrow at = String.trim (String.sub line (at + String.length "←") (String.length line - at - String.length "←")) in
    let line = match Smaller.find line "←" with Some at -> behind_arrow at | None -> line in
    is_on_one_line e && (String.starts_with ~prefix:"match " line || String.starts_with ~prefix:"if " line || String.starts_with ~prefix:"else if " line)
  in
  let of_line all =
    let first = List.hd all in
    let said =
      List.filter_map
        (fun step ->
          let code = match step.frame_of.frame with Some (id, _) -> code id | None -> Hashtbl.create 1 in
          let is_quiet = hides step.frame_of || above_hides step.frame_of in
          match step.words with
          (* One mark for a line: of the only condition on it, and only if all of that stands there. *)
          | `If _ when not (is_only code step.node.e) -> None
          | (`Is _ | `Value _ | `Asked _) when is_quiet -> None
          | `Value node when not (is_whole code node.e && (is_on_one_line node.e || contains (source step.at) "←")) -> None
          | `Asked node when not (is_asked (source step.at) node.e) -> None
          | `If yes -> Some (if yes then "true" else "false")
          (* None → says it already. *)
          | `Is node | `Asked node -> Option.bind (value_of node) (fun value -> let text = show node.ty value in if String.starts_with ~prefix:(text ^ " ") (source step.at) then None else Some ("is " ^ text))
          | `Value node -> Option.bind (value_of node) (fun value -> match show node.ty value with "…" -> None | text -> Some ("= " ^ text))
          | `Call | `Line -> None)
        all
    in
    Printf.sprintf "  %d  %s%s" first.at.line (source first.at) (match said with [] -> "" | first :: _ -> "   # " ^ first)
  in
  let of_group (frame, steps) =
    let steps = List.filter (fun step -> step.words <> `Call) steps in
    (* A bracket alone says nothing. *)
    let says at = String.exists (fun c -> not (String.contains "⟨[({" c)) (source at) in
    let numbers = List.sort_uniq compare (List.filter_map (fun step -> if says step.at then Some step.at.line else None) steps) in
    let below = List.map (fun n -> of_line (List.filter (fun step -> step.at.line = n) steps)) numbers in
    let id, given = Option.get frame.frame in
    let f = Hashtbl.find program.functions id in
    let name ((pattern : pattern), _) = match pattern.p with PName own -> List.hd (String.split_on_char '.' own) ^ ": " | _ -> "" in
    let given = List.map2 (fun ((_, ty) as param) value -> name param ^ show ~most:24 (substitute frame.vars ty) value) f.params given in
    let is_quiet = above_hides frame in
    let gave = if is_quiet then Some "…" else Option.map (show frame.ty) (value_of frame) in
    { name = id; given = (if is_quiet then "…" else String.concat ", " given); gave; place = Printf.sprintf "%s:%d" (Filename.basename f.at.file) f.at.line; below }
  in
  (* The same result is said once, with the last call that has it. *)
  let rec said_once = function
    | one :: (next :: _ as rest) when one.gave <> None && one.gave = next.gave -> { one with gave = None } :: said_once rest
    | one :: rest -> one :: said_once rest
    | [] -> []
  in
  (* `through`: calls that only hand on what the next one gives. With what a function was called matters most where the way ends. *)
  let rec as_lines through = function
    | [] -> []
    | one :: (_ :: _ as rest) when one.below = [] && one.gave = None -> as_lines (one.name :: through) rest
    | one :: rest ->
        let given = if List.length rest < 2 then "(" ^ one.given ^ ")" else "" in
        let head = Printf.sprintf "%s %s%s%s" one.place (String.concat "" (List.rev_map (fun name -> name ^ " → ") through)) one.name given in
        ((head ^ match one.gave with Some value -> " = " ^ value | None -> "") :: one.below) @ as_lines [] rest
  in
  let all = as_lines [] (said_once (List.map of_group with_others)) @ List.concat_map (fun one -> as_lines [] [ of_group one ]) further in
  if left = 0 then all else all @ [ "…" ]

(* `said`: what the program said, or None if nobody has run it. *)
type answer = Shown of string list | Other of string (* what the evaluator says instead *) | Nothing

let of_test ?said ~most ~nodes program ~texts test =
  let reasons, roots = noted ~nodes program (fun () -> List.concat_map snd (Eval.test_results { program with tests = [ test ] })) in
  (* The program moves the lines of a reason to the right. *)
  let plain reasons = List.map String.trim (List.concat_map (String.split_on_char '\n') reasons) in
  let same = match said with None -> true | Some said -> plain said = plain reasons in
  if not same then Other (match reasons with [] -> "there the test passes" | one :: _ -> one)
  else
    let from (got : node) (wanted : Eval.value option) =
      match got.value with
      | None -> Nothing
      | Some value ->
          let odd = match wanted with Some wanted -> odd_part (words program got.ty value) (words program got.ty wanted) | None -> "" in
          Shown (lines ~most program ~texts ~pos:got.e.pos (back program roots got { wanted; odd; part = [] }) odd)
    in
    let root e = List.find_opt (fun node -> node.e == e) (List.rev roots) in
    match test with
    | Row { actual; expected; _ } -> (
        match (root actual, root expected) with
        | Some got, Some { value = Some wanted; _ } -> from got (if reasons = [] then None else Some wanted)
        | _ -> Nothing)
    | Block { body; _ } -> (
        (* The one that failed is the last one that was asked. *)
        let rec failed_in (node : node) =
          match node.e.e with Call ({ e = Global (".failed", _); _ }, _) -> Some node | _ -> List.find_map failed_in node.below
        in
        let rec bound_above name (node : node) =
          match node.parent with
          | Some ({ e = { e = Let ({ p = PName own; _ }, value, _); _ }; _ } as above) when own = name -> last_with value above
          | Some above when node.home = None -> bound_above name above
          | _ -> None
        in
        (* Inside of a for: all_hold in definitions.ml says how that is built. *)
        let of_round test =
          match Option.bind (root test) failed_in with
          | Some { parent = Some ({ e = { e = If (test, _, _); _ }; _ } as asked); _ } -> (
              match test.e with
              | Compare (Eq, { e = Local a; _ }, { e = Local b; _ }) | Call ({ e = Global (("F64.isWithin" | "Array.isWithin"), _); _ }, { e = Local a; _ } :: { e = Local b; _ } :: _) -> (
                  match (bound_above a asked, bound_above b asked) with Some a, Some b -> Some (`Equal (a, b)) | _ -> None)
              | _ -> Option.map (fun one -> `Holds one) (last_with test asked))
          | _ -> None
        in
        let one = function
          | Assert (test, _) when has_said test -> if Option.is_none (root test) then None else Some (Option.value ~default:`Unknown (of_round test))
          | Assert (test, _) when tolerated test <> None -> (
              match tolerated test with Some ((_, a) :: (_, b) :: _, _) -> ( match (root a, root b) with Some a, Some b -> Some (`Equal (a, b)) | _ -> None) | _ -> None)
          | Assert ({ e = Compare (Eq, a, b); _ }, _) -> ( match (root a, root b) with Some a, Some b -> Some (`Equal (a, b)) | _ -> None)
          | Assert (test, _) -> Option.map (fun one -> `Holds one) (root test)
          | Bind (_, value) -> if reasons = [] then Option.map (fun one -> `Value one) (root value) else None
        in
        match List.rev (List.filter_map one body) with
        | `Equal (got, { value; _ }) :: _ when value <> None -> from got (if reasons = [] then None else value)
        | `Holds one :: _ -> from one (Some (I 1L))
        | `Value one :: _ -> from one None
        | _ -> Nothing)
    | Property _ -> Nothing

let name_of = function Row { name; _ } | Block { name; _ } | Property { name; _ } -> name

(* None: it took too much. *)
let if_enough seconds work =
  Option.join (Compare.apart seconds (fun () -> try Some (work ()) with Too_much | Stack_overflow | Out_of_memory | Failure _ | Invalid_argument _ | Not_found -> None))

(* Behind the first test that fails: at most a second. Else the command, which has more time. `apart`: only for our tests, where a process for each would cost more than all else. *)
let below_failed ?(nodes = 400_000) ?(apart = if_enough 1) program ~texts ~said test =
  match apart (fun () -> of_test ~said ~most:12 ~nodes program ~texts test) with
  | Some (Shown lines) -> lines
  | Some Nothing -> []
  | Some (Other why) -> [ "the evaluator says something else here, so nothing more is shown: " ^ why ]
  | None | (exception _) -> [ "how that came about: tessera explain values " ^ program.Typed.file ^ " " ^ Filename.quote (name_of test) ]

(* tessera explain values: up to 40 lines, and ten seconds. Of several tests the first one that fails. *)
let page ?(apart = if_enough 10) (program : program) ~texts name =
  let is_property = function Property _ -> true | _ -> false in
  let among = List.filter (fun test -> Smaller.find (name_of test) name <> None) program.tests in
  let same = List.filter (fun test -> List.mem (name_of test) [ name; "\"" ^ name ^ "\"" ]) among in
  let tests = List.filter (fun test -> not (is_property test)) (if same <> [] then same else among) in
  let work () =
    let why test = List.concat_map snd (Eval.test_results { program with tests = [ test ] }) in
    let test, reasons = match List.find_opt (fun (_, reasons) -> reasons <> []) (List.map (fun test -> (test, why test)) tests) with Some found -> found | None -> (List.hd tests, []) in
    (reasons, of_test ~most:40 ~nodes:4_000_000 program ~texts test)
  in
  if among = [] then Error (Printf.sprintf "%s: there is no test with %s in its name; for a function: tessera explain values FILE FUNCTION -- ARGUMENTS" program.file name)
  else if tests = [] then Error "a property draws many values; take one of them: tessera explain values FILE FUNCTION -- ARGUMENTS"
  else
  match apart work with
  | None -> Error "that takes too much time or memory for the evaluator; try a smaller input"
  | Some (reasons, found) -> (
      match (reasons, found) with
      | [], (Nothing | Shown [] | Other _) -> Error "there is nothing to show: the value was not made in this program"
      | reasons, Shown lines -> Ok (String.concat "\n" (reasons @ lines) ^ "\n")
      | reasons, _ -> Ok (String.concat "\n" reasons ^ "\n"))
