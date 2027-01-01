(* Random small programs in Core, run as they are and as Memory.placed plans them, with what In_loops makes of that plan. A small program knows its right answer, so this sees what no checker of plans can: a test that was
   decided wrongly, arms that were swapped, code at a wrong place. Compared are what is printed, how it ends, and in the plan that each object is given back exactly once and
   that nobody looks at one that is gone, or at a word of a case that is not there. ./check plans passes SEED COUNT; with `native` in place of `passes` the machine code runs too, which
   judges the interpreter below. It goes by what clif.ml and the runtime do.

   Not in them: function values, constants that are worked out once, F64, loops inside of `f`, and jumps out of a value. A fault is shown as small as it gets;
   with SHOW=1 in front also what stood in front of Flat, and the plan.

   A program has up to three small functions and `f`, which may call them. The entry makes the arguments of `f` from up to three digits, so there are 3, 9 or 27 inputs, and prints the result.
   In half of them a loop calls `f` twice with the same arguments and prints both results, so what is small comes into the place of its call there. *)

open Tessera
open Core
module M = Map.Make (Int)

(* ---- 1. programs ---- *)

type ty = Number | Text | Items (* an array of numbers with at least one *) | Rows (* the same of Items *) | Cases of ty list list | Record of ty list

let option = Cases [ []; [ Items ] ]
let pair = Record [ Number; Items ]

(* The same word is an array in one case and a record in another. *)
let mixed = Cases [ [ Number; Items ]; [ pair ]; [] ]
let state = Record [ Items; Number; option ]
let nested = Record [ pair; Items; Number; Number ]
let result = Cases [ [ Items ]; [ Text ] ]
let deep = Cases [ [ Rows; Items ]; [ Record [ pair; Items ] ]; [ option ] ]
(* Both cases with an object of its own records are at the same word, and the first word of them is an array in one and a record in the other. *)
let twins = Cases [ [ Record [ Items; Items ] ]; [ Record [ pair; Items ] ]; [] ]
let types =
  [ Number; Text; Items; Rows; option; option; mixed; deep; twins; twins; pair; state; nested; result;
    Cases [ [ Number ]; [ Text ] ]; Cases [ []; []; [] ]; Cases [ [ option; Number ]; [ state ]; [ mixed ] ]; Cases [ [ Record [ option; mixed ] ]; [ option ] ] ]

let kind_of = function Number -> Raw | _ -> Ref
let layout_of parts = { size = List.length parts; refs = Array.of_list (List.map (fun ty -> ty <> Number) parts); always = true; case = 0 }
let case_layout case parts = { (layout_of (Number :: parts)) with always = false; case }

let most_inputs = 27
let pick all = List.nth all (Random.int (List.length all))
let chance n = Random.int n = 0
let int n = Int (Int64.of_int n)
let is a n = Op (IEqual, [ a; int n ])
let print_text text = Runtime ("print", [ text ], nowhere)
let text_of number = Runtime ("I64_text", [ number ], nowhere)
let call name arguments = Call (name, arguments, nowhere.pos)
let part_of x parts i = Part (x, i, layout_of parts)
let positions test all = List.concat (List.mapi (fun i one -> if test one then [ i ] else []) all)

(* Some functions are updates of a record: ⟨..r, items: put(items, n)⟩. `Beside`: it gets the items besides the record that they are in.
   `Twice`: it gets two records, and takes over only one of them. *)
type update = Within | Beside of int | Twice
type drawn = { func : func; parameters : ty list; gives : ty; update : update option }

(* What belongs to the program that is drawn now. `left`: so many steps the function may still have. `named`: in front of all names, so that several programs can stand in one. *)
let last = ref 0
let labels = ref 0
let texts = ref 0
let left = ref 0
let named = ref ""
(* Every second program has the forms that the passes look for too, see `updated`. The others have more matches in matches, which some faults need. *)
let with_forms = ref false
let functions : drawn list ref = ref []

let next counter = incr counter; !counter
let fresh () = next last
let text () = Str (Printf.sprintf "s%d " (next texts))
let next_label () = next labels
let place () = Message (Printf.sprintf "at %d: " (next texts))
let bind made k = let v = fresh () in Let (v, made, k v)
let then_ made rest = bind made (fun _ -> rest)

(* What is there at a place. The newest variables come first. `can_be`: which cases a variable still can have. `label`: where an arm goes that does not fit. `result`: of the function. *)
type here = { variables : (int * ty) list; can_be : int list M.t; label : int option; result : ty }

let those here ty = List.filter_map (fun (v, own) -> if own = ty then Some v else None) here.variables
(* Mostly one of the last ones: so the same thing is asked and used again and again. *)
let recent all = if chance 2 then List.hd all else pick all
let is_cases (_, ty) = match ty with Cases _ -> true | _ -> false
let is_record (_, ty) = match ty with Record _ -> true | _ -> false
let parts_of = function Record parts -> parts | _ -> []
let cases_of here v = match List.assoc v here.variables with Cases all -> all | _ -> assert false
let can_be here v = match M.find_opt v here.can_be with Some all -> all | None -> List.mapi (fun i _ -> i) (cases_of here v)
let add here v ty = { here with variables = (v, ty) :: here.variables }
let hide here x = { here with variables = List.filter (fun (v, _) -> v <> x) here.variables }
let only here v i = { here with can_be = M.add v [ i ] here.can_be }
let without here v i = { here with can_be = M.add v (List.filter (( <> ) i) (can_be here v)) here.can_be }

(* ---- values and tests ---- *)

let number () = if chance 25 then pick [ Int Int64.max_int; Int Int64.min_int ] else int (Random.int 3)

let rec value ?(depth = 2) here ty =
  match those here ty with
  | _ :: _ as all when depth = 0 || not (chance 3) -> Var (recent all)
  | _ -> (
      let part = value ~depth:(max 0 (depth - 1)) here in
      match ty with
      | Number -> number ()
      | Text -> if depth > 0 && chance 4 then Join ([ part Text; text_of (part Number); Str " " ], nowhere) else text ()
      | Items | Rows ->
          let inner, flag = if ty = Items then (Number, 0) else (Items, 1) in
          if depth > 0 && those here ty <> [] && chance 2 then written here ty else Array (List.init (1 + Random.int 2) (fun _ -> part inner), flag, nowhere)
      | Record parts -> Object (false, List.map part parts, nowhere)
      | Cases cases -> ( let i = Random.int (List.length cases) in match List.nth cases i with [] -> Plain i | parts -> Object (true, int i :: List.map part parts, nowhere)))

and written here ty = put here (Var (recent (those here ty))) ty

and put here items ty =
  let x = value ~depth:0 here (if ty = Items then Number else Items) in
  if chance 3 then Runtime ("Array_push", [ items; x ], nowhere) else Runtime ("Array_put", [ items; int 0; x ], nowhere)

(* Sometimes with the same thing in two places. *)
let called here (f : drawn) =
  let one given ty = (match List.assoc_opt ty given with Some (Var _ as same) when chance 2 -> (ty, same) | _ -> (ty, value here ty)) :: given in
  call f.func.name (List.rev_map snd (List.fold_left one [] f.parameters))

let that_give ty = List.filter (fun (f : drawn) -> f.gives = ty) !functions
let compared a b = if chance 3 then (INotEqual, [ a; b ]) else (IEqual, [ a; b ])

(* A test, and what is known if it holds and if not. *)
let rec test here =
  let same = (here, here) in
  match Random.int 12 with
  | 0 -> (int (Random.int 2), same)
  | 1 -> let op, es = compared (number ()) (number ()) in (Op (op, es), same)
  | 2 | 3 | 4 when List.exists is_cases here.variables ->
      let x, _ = recent (List.filter is_cases here.variables) in
      let count = List.length (cases_of here x) in
      let i = Random.int count in
      let op, es = compared (Tag (Var x, count)) (int i) in
      let known = (only here x i, without here x i) in
      (Op (op, es), if op = IEqual then known else (snd known, fst known))
  | 5 -> let a, (here, _) = test here in let b, (here, _) = test here in (If (a, b, int 0), (here, snd same))
  (* Something happens in front of the test. *)
  | 6 -> let a, known = test here in (then_ (print_text (text ())) a, known)
  | 7 when that_give Number <> [] ->
      let a, (yes, _) = test here in
      (If (Op (IEqual, [ called here (pick (that_give Number)); number () ]), a, int 0), (yes, snd same))
  | _ -> let op, es = compared (value ~depth:0 here Number) (number ()) in (Op (op, es), same)

(* A number that hangs on v, and k of it. `writes`: an array in it is written to first. *)
let rec number_in ?(writes = false) here v ty k =
  match ty with
  | Number -> k v
  | Text -> bind (Length (Var v)) k
  | Items -> if writes then bind (put here (Var v) ty) (fun w -> bind (Length (Var w)) k) else bind (Length (Var v)) k
  | Rows -> bind (Item (Var v, int 0, Ref)) (fun w -> number_in ~writes here w Items k)
  | Record parts -> let i = Random.int (List.length parts) in bind (part_of (Var v) parts i) (fun w -> number_in ~writes here w (List.nth parts i) k)
  | Cases cases -> bind (Tag (Var v, List.length cases)) k

let looked_at here v ty rest = then_ (number_in here v ty (fun n -> print_text (text_of (Var n)))) rest

(* One or two parts of the record x are read, and looked at. *)
let read_behind here x k =
  let parts = parts_of (List.assoc x here.variables) in
  let rec go here n =
    if n = 0 then k here else let i = Random.int (List.length parts) in let ty = List.nth parts i in bind (part_of (Var x) parts i) (fun v -> looked_at here v ty (go (add here v ty) (n - 1)))
  in
  go here (1 + Random.int 2)

(* Mostly nobody needs x whole behind this. *)
let mostly_hidden here x = if chance 5 then here else hide here x

(* ---- a piece ---- *)

(* All ways to an array in a value of this type, through records. *)
let rec ways ty =
  match ty with
  | Items -> [ Fun.id ]
  | Rows -> [ (fun made -> Item (made, int 0, Ref)) ]
  | Record parts -> List.concat (List.mapi (fun i own -> List.map (fun way made -> bind (part_of made parts i) (fun v -> way (Var v))) (ways own)) parts)
  | _ -> []

let word_of_case x i cases j = Part (Var x, j + 1, case_layout i (List.nth cases i))

(* Instead of a value: it stops, or gives the result of the function. *)
let leaves here =
  match Random.int 3 with
  | 0 -> Stop (Printf.sprintf "stop %d" (next texts))
  | 1 -> StopNumbers (place (), value ~depth:0 here Number, " and ", number (), " do not fit")
  | _ -> Return (value here here.result)

let rec go here depth ty =
  decr left;
  if depth = 0 || !left < 0 then ends here ty
  else
    let next here = go here (depth - 1) ty in
    let with_new here made own = bind made (fun v -> next (add here v own)) in
    let updates = List.filter (fun f -> f.update <> None) !functions in
    match Random.int (if !with_forms then 28 else 20) with
    | 0 | 1 -> let own = pick types in with_new here (value here own) own
    | 2 when those here Items <> [] -> with_new here (written here Items) Items
    | 3 when those here Rows <> [] -> if chance 2 then with_new here (written here Rows) Rows else with_new here (Item (Var (recent (those here Rows)), int 0, Ref)) Items
    | (3 | 4) when !functions <> [] -> let f = pick !functions in with_new here (called here f) f.gives
    (* A value with arms of its own. Nobody jumps out of it. *)
    | 5 | 6 | 7 -> let own = if chance 2 then snd (recent here.variables) else pick types in with_new here (go { here with label = None } (depth / 2) own) own
    | 8 -> let made = Checked (pick [ CAdd; CSub; CMul ], value here Number, value here Number, place ()) in with_new here made Number
    | 9 -> then_ (print_text (value here Text)) (next here)
    | 10 | 11 | 12 -> let a, (yes, no) = test here in let b = next yes in If (a, b, next no)
    | 13 when those here result <> [] && (match here.result with Cases [ _; [ Text ] ] -> true | _ -> false) ->
        (* items ← result? *)
        let x = recent (those here result) in
        let good = Part (Var x, 1, case_layout 0 [ Items ]) and bad = Return (Case (Var x, case_layout 1 [ Text ])) in
        with_new (only here x 0) (If (is (Tag (Var x, 2)) 0, good, bad)) Items
    | (14 | 15) when List.exists is_record here.variables ->
        let x, record = recent (List.filter is_record here.variables) in
        let i = Random.int (List.length (parts_of record)) in
        with_new here (part_of (Var x) (parts_of record) i) (List.nth (parts_of record) i)
    | (20 | 21 | 22) when updates <> [] -> updated here (pick updates) next
    | 23 | 24 -> renewed here next
    | 25 -> read_twice here next
    | 26 | 27 when List.exists is_cases here.variables -> guarded here (fst (recent (List.filter is_cases here.variables))) next
    | _ when List.exists is_cases here.variables -> matched here (fst (recent (List.filter is_cases here.variables))) depth ty
    | _ -> let own = pick [ option; mixed; state ] in with_new here (value here own) own

and ends here ty =
  match (Random.int 14, here.label) with
  | (0 | 1 | 2 | 3), Some label -> Jump label
  | (4 | 5), _ -> leaves here
  | 6, _ when that_give ty <> [] -> called here (pick (that_give ty))
  | _ -> value here ty

(* A record of this type: one that is there, or a new one. *)
and with_record here ty k =
  (* What was an item of an array is one word, and so is all that flows into it: only then somebody holds the record itself. *)
  let whole here x = if chance 3 then k here x else then_ (print_text (text_of (Length (Array ([ Var x ], 1, nowhere))))) (k here x) in
  match those here ty with _ :: _ as all when Random.bool () -> whole here (recent all) | _ -> bind (value here ty) (fun x -> whole (add here x ty) x)

(* The forms that the passes look for (src/memory.ml). `updated` is for `with_its_part` and `early`: a call gets a record and beside it the items in it, or a record of which only numbers
   are read behind the call. *)
and updated here f next =
  let record = List.hd f.parameters in
  with_record here record @@ fun here x ->
  let parts = parts_of record in
  let behind arguments =
    bind (call f.func.name ((Var x :: arguments) @ [ value ~depth:0 here Number ])) @@ fun v ->
    let here = add here v f.gives in
    let numbers = positions (( = ) Number) parts in
    if chance 2 then
      let rec all here = function [] -> next (mostly_hidden here x) | i :: rest -> bind (part_of (Var x) parts i) (fun n -> looked_at here n Number (all (add here n Number) rest)) in
      all here numbers
    else read_behind here x (fun here -> next (mostly_hidden here x))
  in
  match f.update with
  | Some (Beside i) -> bind (part_of (Var x) parts i) (fun items -> behind [ Var items ])
  | Some Twice -> behind [ (if chance 3 then value here record else Var x) ]
  | _ -> behind []

(* ⟨..x, part: new⟩, where the function may end in between: then nobody uses the memory of x again. *)
and renewed here next =
  let ty = pick [ pair; state; nested ] in
  with_record here ty @@ fun here x ->
  let parts = parts_of ty in
  let i = Random.int (List.length parts) in
  bind (part_of (Var x) parts i) @@ fun old ->
  let own = List.nth parts i in
  let here = add here old own in
  let between k = if chance 3 then k here else let a, (yes, _) = test here in bind (If (a, value yes Number, leaves here)) (fun n -> k (add here n Number)) in
  between @@ fun here ->
  bind (if own = Items then put here (Var old) Items else value here own) @@ fun changed ->
  let rec others j words =
    if j = List.length parts then bind (Object (false, List.rev words, nowhere)) (fun v -> next (add (mostly_hidden here x) v ty))
    else if j = i then others (j + 1) (Var changed :: words)
    else bind (part_of (Var x) parts j) (fun v -> others (j + 1) (Var v :: words))
  in
  others 0 []

(* For `in_front`: a record in a record is taken apart on one way, and again behind it. *)
and read_twice here next =
  with_record here nested @@ fun here x ->
  let inner k = bind (part_of (Var x) (parts_of nested) 0) (fun v -> let i = Random.int 2 in bind (part_of (Var v) (parts_of pair) i) (fun w -> k w (List.nth (parts_of pair) i))) in
  let a, (yes, _) = test here in
  bind (If (a, inner (fun w own -> looked_at yes w own (value yes Number)), value here Number)) @@ fun n ->
  inner (fun w own -> next (add (add (mostly_hidden here x) n Number) w own))

(* Arms for one case, one behind the other, that look into it but never give a value: they stop, or go on to the next one. *)
and guarded here x next =
  let cases = cases_of here x in
  let count = List.length cases in
  let i = match positions (( <> ) []) cases with [] -> 0 | all -> pick all in
  let parts = List.nth cases i in
  let j = if parts = [] then 0 else Random.int (List.length parts) in
  let guard label =
    let inside = only here x i in
    let out n = let op, es = compared (Var n) (number ()) in If (Op (op, es), (match here.label with Some outer when chance 3 -> Jump outer | _ -> leaves inside), Jump label) in
    if parts = [] then bind (value inside Number) out else bind (word_of_case x i cases j) (fun v -> number_in ~writes:(chance 2) inside v (List.nth parts j) out)
  in
  let rec all n =
    if n = 0 then next here
    else
      let label = next_label () in
      let first = If (is (Tag (Var x, count)) i, guard label, Jump label) in
      Block (label, first, all (n - 1))
  in
  all (1 + Random.int 2)

(* The arms of a match of x. *)
and matched here x depth ty =
  let cases = cases_of here x in
  let count = List.length cases in
  let is_known = List.compare_length_with (can_be here x) 1 = 0 in
  match if is_known && chance 2 then 1 else Random.int 5 with
  (* One test behind the other, and the last case has none. *)
  | 0 -> bind (Tag (Var x, count)) (fun tag -> let rec all i = if i = count - 1 then arm here x i depth ty else let yes = arm here x i depth ty in If (is (Var tag) i, yes, all (i + 1)) in all 0)
  (* First which alternative it is, as a number, and then a test of that number: no test of the case stands in front of the read. *)
  | 1 ->
      let a = if is_known && chance 2 then List.hd (can_be here x) else Random.int count in
      (* A(p, _) | A(_, p): the same name from two places, and that more than once. *)
      let to_items = List.concat (List.mapi (fun j own -> List.map (fun way () -> way (word_of_case x a cases j)) (ways own)) (List.nth cases a)) in
      let rec names here n =
        if n = 0 then arm here x a depth ty
        else
          let test, _ = test here in
          let one = pick to_items () in
          bind (If (test, one, pick to_items ())) (fun v -> let here = add here v Items in if chance 2 then bind (written here Items) (fun w -> names (add here w Items) (n - 1)) else names here (n - 1))
      in
      bind (If (is (Tag (Var x, count)) a, int 0, int 1)) (fun chosen -> let yes = names here (if to_items = [] then 0 else Random.int 4) in If (is (Var chosen) 0, yes, go (without here x a) (depth - 1) ty))
  | _ ->
      (* In any order, and often with an arm for a case that it cannot have here. *)
      let rec arms here left =
        match can_be here x with
        | [ i ] when chance 2 -> arm here x i depth ty
        | _ when left = 0 -> go here (depth - 1) ty
        | possible ->
            let i = if possible = [] || chance 4 then Random.int count else pick possible in
            let label = next_label () in
            let first = arm { here with label = Some label } x i depth ty in
            Block (label, If (is (Tag (Var x, count)) i, first, Jump label), arms (if Cases.jumps_to label first then here else without here x i) (left - 1))
      in
      arms here (1 + Random.int count)

(* What stands behind the test for case i, with names for some of its words. *)
and arm here x i depth ty =
  let cases = cases_of here x in
  (* (a, (b, c)) as a pattern. *)
  let rec taken_apart here v ty k =
    match ty with
    | Record parts when chance 2 -> let i = Random.int (List.length parts) in let own = List.nth parts i in bind (part_of (Var v) parts i) (fun w -> taken_apart (add here w own) w own k)
    | _ -> k here
  in
  let rec all here j = function
    | [] -> if here.label <> None && chance 4 then let a, (yes, _) = test here in If (a, go yes (depth - 1) ty, Jump (Option.get here.label)) else go here (depth - 1) ty
    | own :: rest -> if chance 3 then all here (j + 1) rest else bind (word_of_case x i cases j) (fun v -> taken_apart (add here v own) v own (fun here -> all here (j + 1) rest))
  in
  all (only here x i) 0 (List.nth cases i)

(* ---- functions ---- *)

let func name parameters gives update body =
  let variables = List.map (fun ty -> (fresh (), ty)) parameters in
  let body = body { variables; can_be = M.empty; label = None; result = gives } in
  functions := { func = { name = !named ^ name; params = List.map (fun (v, ty) -> (v, kind_of ty)) variables; results = [ kind_of gives ]; body }; parameters; gives; update } :: !functions

let any_function name ~size ~depth =
  let parameters = List.init (1 + Random.int 3) (fun _ -> pick types) in
  let parameters = match parameters with first :: _ :: rest when chance 4 -> first :: first :: rest | all -> all in
  let gives = pick types in
  left := size;
  func name parameters gives None (fun here -> go here depth gives)

let update_function name =
  let record = pick [ pair; state; nested ] in
  let parts = parts_of record in
  let i = List.hd (positions (( = ) Items) parts) in
  let numbers = positions (( = ) Number) parts in
  let update = pick [ Within; Beside i; Twice ] in
  let also = match update with Within -> [] | Beside _ -> [ Items ] | Twice -> [ record ] in
  func name ((record :: also) @ [ Number ]) record (Some update) @@ fun here ->
  let r, second = match here.variables with (r, _) :: (second, _) :: _ -> (r, second) | _ -> assert false in
  let items k = match update with Beside _ -> k second | _ -> bind (part_of (Var r) parts i) k in
  (* One of its numbers may be read first: `update(s.items, i, x ↦ x + total(s))`. *)
  let with_number k = if chance 2 then k here else bind (part_of (Var r) parts (pick numbers)) (fun n -> k (add here n Number)) in
  with_number @@ fun here ->
  items @@ fun items ->
  bind (put here (Var items) Items) @@ fun written ->
  let rec all k words =
    if k = List.length parts then Object (false, List.rev words, nowhere)
    else if k = i then all (k + 1) (Var written :: words)
    else bind (part_of (Var (if update = Twice && List.nth parts k = Number then second else r)) parts k) (fun v -> all (k + 1) (Var v :: words))
  in
  all 0 []

(* Functions that print all that is in a value, and give 0. *)
let shows = ref []

let rec show ty =
  match List.assoc_opt ty !shows with
  | Some (f : Core.func) -> f.name
  | None ->
      let x = fresh () in
      let name = Printf.sprintf "show %s%d" !named x in
      let parts layout from all = List.mapi (fun i ty -> call (show ty) [ Part (Var x, i + from, layout) ]) all in
      let each first all = List.fold_right then_ (print_text (Str first) :: all) (int 0) in
      let body =
        match ty with
        | Number -> each "" [ print_text (text_of (Var x)); print_text (Str " ") ]
        | Text -> each "" [ print_text (Var x) ]
        | Items | Rows ->
            let n = Length (Var x) and inner = if ty = Items then Number else Items in
            let item i = call (show inner) [ Item (Var x, i, kind_of inner) ] in
            each "[" [ call (show Number) [ n ]; item (int 0); item (Op (ISub, [ n; int 1 ])) ]
        | Record all -> each "(" (parts (layout_of all) 0 all)
        | Cases cases ->
            let count = List.length cases in
            let one i all = each (Printf.sprintf "%d:" i) (parts (case_layout i all) 1 all) in
            let rec arms i = function [ last ] -> one i last | all :: rest -> If (is (Tag (Var x, count)) i, one i all, arms (i + 1) rest) | [] -> assert false in
            arms 0 cases
      in
      shows := (ty, { name; params = [ (x, kind_of ty) ]; results = [ Raw ]; body }) :: !shows;
      name

(* Twice the same: who changes what others still have, or keeps what is his, shows in the second round. *)
let rounds (f : drawn) =
  let left = fresh () and own = List.map (fun ty -> (fresh (), ty)) f.parameters in
  let name = !named ^ "rounds" and given = List.map (fun (v, _) -> Var v) own in
  let round = bind (call f.func.name given) (fun v -> then_ (call (show f.gives) [ Var v ]) (call name (Op (ISub, [ Var left; int 1 ]) :: given))) in
  { name; params = (left, Raw) :: List.map (fun (v, ty) -> (v, kind_of ty)) own; results = [ Raw ]; body = If (is (Var left) 0, int 0, round) }

(* Makes the arguments of `f` from the digits of the number of words that the program is started with, calls it, and shows what comes. Gives also which digits it uses. *)
let entry_for (f : drawn) =
  let used = Array.make 3 false and loop = ref [] in
  let digit n k = bind (Op (IQuotient, [ Var n; int k ])) (fun d -> Op (IRemainder, [ Var d; int 3 ])) in
  let body =
    bind (Length (Runtime ("cli_args", [], nowhere))) @@ fun n ->
    bind (digit n 1) @@ fun a -> bind (digit n 3) @@ fun b -> bind (digit n 9) @@ fun c ->
    let digits = [| a; b; c |] in
    let rec given at ty =
      let digit () = used.(at mod 3) <- true; Var digits.(at mod 3) in
      let inner i ty = given (at + i + 1) ty in
      let made =
        match ty with
        | Number -> digit ()
        | Text -> Join ([ Str "given "; text_of (digit ()); Str " " ], nowhere)
        | Items -> Array ([ digit (); int 7 ], 0, nowhere)
        | Rows -> Array ([ inner 0 Items; inner 1 Items ], 1, nowhere)
        | Record parts -> Object (false, List.mapi inner parts, nowhere)
        | Cases cases ->
            let one i = function [] -> Plain i | parts -> Object (true, int i :: List.mapi inner parts, nowhere) in
            let rec arms i = function [ last ] -> one i last | parts :: rest -> let test = is (digit ()) i in If (test, one i parts, arms (i + 1) rest) | [] -> assert false in
            arms 0 cases
      in
      (* An item of an array is one word, whatever Flat would do. *)
      if ty <> Number && chance 4 then Item (Array ([ made ], 1, nowhere), int 0, Ref) else made
    in
    let rec arguments at done_ = function
      | [] ->
          let done_ = List.rev done_ in
          let shown (v, ty) = call (show ty) [ Var v ] in
          (* Who is shown behind the call has two holders in it. *)
          let also = List.filter (fun _ -> chance 2) done_ in
          let given = List.map (fun (v, _) -> Var v) done_ and behind first = List.fold_right (fun one rest -> then_ (shown one) rest) (first @ also) (int 0) in
          if chance 2 then bind (call f.func.name given) (fun v -> behind [ (v, f.gives) ])
          else (
            loop := [ rounds f ];
            then_ (call (List.hd !loop).name (int 2 :: given)) (behind []))
      | ty :: rest -> bind (given at ty) (fun v -> arguments (at + 1) ((v, ty) :: done_) rest)
    in
    arguments 0 [] f.parameters
  in
  ({ name = entry; params = []; results = [ Raw ]; body } :: !loop, used)

(* `inputs`: with how many words it is to be started. Those that only differ in a digit that nobody uses are left out. *)
type program = { functions : func list; last : int; inputs : int list }

(* `first`: the variables up to there belong to others. *)
let draw ?(first = 0) ?named:(name = "") () =
  last := first; labels := 0; texts := 0; named := name; functions := []; shows := []; with_forms := Random.bool ();
  List.iter (fun i -> let name = Printf.sprintf "small %d" i in if !with_forms && Random.bool () then update_function name else any_function name ~size:8 ~depth:2) (List.init (Random.int 4) Fun.id);
  any_function "f" ~size:40 ~depth:5;
  let main, used = entry_for (List.hd !functions) in
  let is_new n = (used.(0) || n mod 3 = 0) && (used.(1) || n / 3 mod 3 = 0) && (used.(2) || n / 9 = 0) in
  { functions = (main @ List.map (fun f -> f.func) !functions) @ List.map snd !shows; last = !last; inputs = List.filter is_new (List.init most_inputs Fun.id) }

(* ---- 2. what a program does ---- *)

type word = N of int64 | O of block | Free of block (* the memory of an object that was taken apart *) | Several of word list (* from `Words`: a value for several variables *)
and block = { sort : sort; mutable words : word array; mutable holders : int; fixed : bool; mutable is_gone : bool }
and sort = Object_ | Items_ | Text_ of string

exception Wrong of string (* no program may do that *)
exception Stopped of string
exception Jumped of int
exception Returned of word

let wrong format = Printf.ksprintf (fun why -> raise (Wrong why)) format

type ending = { printed : string; stopped : string option }

(* Is each variable bound where it is used? Asked once for a program, so that `run` can keep all of them in one array. *)
let check_names functions =
  let there = Table.create 64 in
  let ask v = if not (Table.mem there v) then wrong "v%d is not there where it is used" v in
  let with_ vs walk = List.iter (fun v -> Table.replace there v ()) vs; walk (); List.iter (Table.remove there) vs in
  let rec go e =
    match e with
    | Var v -> ask v
    | Let (v, a, b) -> go a; with_ [ v ] (fun () -> go b)
    | Many (vs, a, b) -> go a; with_ vs (fun () -> go b)
    | Dup (v, e) | Drop (v, e) | Release (v, e) -> ask v; go e
    | Open (v, _, parts, memory, e) -> ask v; with_ (Option.to_list memory @ List.map snd parts) (fun () -> go e)
    | Reuse (v, es, _) -> ask v; List.iter go es
    | e -> List.iter go (Cases.parts e)
  in
  List.iter (fun (f : func) -> with_ (List.map fst f.params) (fun () -> go f.body)) functions

(* What `run` needs. `kinds`: of the variables of a plan. Then holders count and an array with one holder is written in place. Without: a program as it is drawn, where nothing ever goes. *)
type ready = { by_name : (string, func) Hashtbl.t; values : word array; kinds : kind option array option }

let ready ?kinds functions last =
  check_names functions;
  let by_name = Hashtbl.create 16 in
  List.iter (fun (f : func) -> Hashtbl.replace by_name f.name f) functions;
  { by_name; values = Array.make (last + 1) (N 0L); kinds = Option.map (fun kinds -> Array.init (last + 1) (Table.find_opt kinds)) kinds }

(* A word goes only where one of its kind is wanted. *)
let fits kind word = match word with N 0L -> kind <> Ref | N _ | Free _ -> kind = Raw | O _ -> kind <> Raw | Several _ -> false
let words_of = function Several words -> words | word -> [ word ]

(* No function calls itself but for the next round of a loop, where nobody needs the values of the last one. So each variable has one value at a time. *)
let most_calls = 10_000

let run { by_name; values; kinds } input =
  let out = Buffer.create 64 and alive = ref 0 and calls = ref 0 in
  let counts = kinds <> None in
  let kinds = Option.value kinds ~default:[||] in
  let block ?(fixed = false) sort words = if not fixed then incr alive; { sort; words; holders = 1; fixed; is_gone = false } in
  let make sort words = O (block sort words) in
  let use = function
    | O b -> if b.is_gone then wrong "an object is used that is gone" else b
    | N n -> wrong "%Ld is used as an object" n
    | Free _ -> wrong "free memory is used as an object"
    | Several _ -> wrong "several words are used as an object"
  in
  let hold b = if counts && not b.fixed then b.holders <- b.holders + 1 in
  let go_away b = if b.is_gone then wrong "an object goes twice"; b.is_gone <- true; decr alive in
  let rec drop b =
    if b.is_gone then wrong "an object is given back that is gone";
    if counts && not b.fixed then (
      b.holders <- b.holders - 1;
      if b.holders = 0 then (go_away b; Array.iter (function O part -> drop part | _ -> ()) b.words))
  in
  let text word = match (use word).sort with Text_ text -> text | _ -> wrong "this is no text" in
  let place = function Message text -> text | Var v -> text values.(v) | _ -> wrong "no place" in
  let put v word =
    (if counts then match kinds.(v) with Some kind when not (fits kind word) -> wrong "v%d gets a word of another kind" v | _ -> ());
    values.(v) <- word
  in
  let put_all vs words = if List.compare_lengths vs words <> 0 then wrong "%d words for %d variables" (List.length words) (List.length vs) else List.iter2 put vs words in
  let if_there v act = match values.(v) with N 0L when kinds.(v) = Some Maybe -> () | word -> act (use word) in
  let of_layout word layout =
    let b = use word in
    let is_right = b.sort = Object_ && Array.length b.words = layout.size && (layout.always || b.words.(0) = N (Int64.of_int layout.case)) in
    if not (is_right && Array.for_all2 (fun is_ref word -> match word with O _ -> is_ref | _ -> not is_ref) layout.refs b.words) then wrong "an object is read as another one than it is";
    b
  in
  (* As `own` in the runtime. *)
  let own b = if counts && b.holders = 1 && not b.fixed then b else (let copy = block Items_ (Array.copy b.words) in Array.iter (function O part -> hold part | _ -> ()) b.words; drop b; copy) in
  let items word = let b = use word in if b.sort <> Items_ then wrong "this is no array" else b in
  let at b i = match i with N i when i >= 0L && Int64.to_int i < Array.length b.words -> Int64.to_int i | _ -> wrong "an index out of bounds" in
  let truth b = N (if b then 1L else 0L) in
  let number = function N n -> n | _ -> wrong "an object is used as a number" in
  (* The runtime goes by this mark when it copies, writes or frees. *)
  let marked flag words = if List.exists (function O _ -> flag = 0 | _ -> flag <> 0) words then wrong "an array has other items than its mark says" else words in
  let rec fixed = function
    | Core.Number n -> N n
    | Core.Text text -> O (block ~fixed:true (Text_ text) [||])
    | Bare n -> fixed (Fields [ Core.Number (Int64.of_int n) ])
    | Fields all -> O (block ~fixed:true Object_ (Array.of_list (List.map fixed all)))
    | Core.Items (all, flag) -> O (block ~fixed:true Items_ (Array.of_list (marked flag (List.map fixed all))))
    | Function _ -> wrong "there are no functions as values here"
  in
  let rec go e =
    match e with
    | Var v -> values.(v)
    | Int n -> N n
    | Str text | Message text -> fixed (Text text)
    | Plain n -> fixed (Bare n)
    | Fixed x -> fixed x
    | Let (v, a, b) -> put v (go a); go b
    | Many (vs, a, b) -> put_all vs (words_of (go a)); go b
    | Words [ e ] -> go e
    | Words es -> Several (List.map go es)
    | If (a, b, c) -> if go a <> N 0L then go b else go c
    | Block (label, a, b) -> ( match go a with word -> word | exception Jumped l when l = label -> go b)
    | Jump label -> raise (Jumped label)
    | Return a -> raise (Returned (go a))
    | Call (name, es, _) ->
        let f = Hashtbl.find by_name name in
        incr calls;
        (* One that got smaller can have lost the test that ends its loop. *)
        if !calls > most_calls then wrong "it does not end";
        put_all (List.map fst f.params) (List.map go es);
        let word = try go f.body with Returned word -> word in
        let words = words_of word in
        if List.compare_lengths words f.results <> 0 || (counts && not (List.for_all2 fits f.results words)) then wrong "%s gives other words than it says" name;
        word
    | Runtime (name, es, _) -> (
        match (name, List.map go es) with
        | "print", [ word ] -> Buffer.add_string out (text word); N 0L
        | "cli_args", [] -> make Items_ (Array.init input (fun _ -> fixed (Text "x")))
        | "I64_text", [ N n ] -> make (Text_ (Int64.to_string n)) [||]
        | "Array_put", [ word; i; x ] ->
            let b = own (items word) in
            let i = at b i in
            (match b.words.(i) with O old -> drop old | _ -> ());
            b.words.(i) <- x;
            O b
        | "Array_push", [ word; x ] -> let b = own (items word) in b.words <- Array.append b.words [| x |]; O b
        | _ -> wrong "%s is not known here" name)
    | Object (_, es, _) -> make Object_ (Array.of_list (inside es))
    | Array (es, flag, _) -> make Items_ (Array.of_list (marked flag (inside es)))
    | Join (es, _) -> let words = List.map go es in make (Text_ (String.concat "" (List.map text words))) [||]
    | Case (a, layout) -> let word = go a in ignore (of_layout word layout); word
    | Tag (a, _) -> ( match use (go a) with { sort = Object_; words; _ } when words <> [||] -> words.(0) | _ -> wrong "a case is asked of what has none")
    | Length a -> let b = use (go a) in N (Int64.of_int (match b.sort with Text_ text -> String.length text | _ -> Array.length b.words))
    | Part (a, i, layout) -> (of_layout (go a) layout).words.(i)
    | Item (a, i, _) -> let b = items (go a) in let i = go i in b.words.(at b i)
    | Op (op, [ a; b ]) -> (
        let a = number (go a) in
        let b = number (go b) in
        match op with
        | IEqual -> truth (Int64.equal a b)
        | INotEqual -> truth (not (Int64.equal a b))
        | ISub -> N (Int64.sub a b)
        | IQuotient -> N (Int64.div a b)
        | IRemainder -> N (Int64.rem a b)
        | _ -> wrong "an operation that is not known here")
    | Checked (op, a, b, at) ->
        let a = number (go a) in
        let b = number (go b) in
        let sign, made, is_right =
          match op with
          | CAdd -> let c = Int64.add a b in ("+", c, (a >= 0L) <> (b >= 0L) || (c >= 0L) = (a >= 0L))
          | CSub -> let c = Int64.sub a b in ("-", c, (a >= 0L) = (b >= 0L) || (c >= 0L) = (a >= 0L))
          | CMul -> let c = Int64.mul a b in ("×", c, a = 0L || (not (a = -1L && b = Int64.min_int)) && Int64.div c a = b)
        in
        if is_right then N made else raise (Stopped (Printf.sprintf "%s%Ld %s %Ld does not fit into 64 bits" (place at) a sign b))
    | Stop why -> raise (Stopped why)
    | StopNumbers (at, a, sign, b, why) -> let a = number (go a) in raise (Stopped (Printf.sprintf "%s%Ld%s%Ld%s" (place at) a sign (number (go b)) why))
    | Dup (v, e) -> if_there v hold; go e
    | Drop (v, e) -> if_there v drop; go e
    | Open (v, layout, parts, memory, e) ->
        let b = of_layout values.(v) layout in
        let free =
          if b.fixed || b.holders > 1 then (List.iter (fun (i, _) -> match b.words.(i) with O part -> hold part | _ -> ()) parts; drop b; N 0L)
          else (
            go_away b;
            Array.iteri (fun i word -> match word with O part when not (List.mem_assoc i parts) -> drop part | _ -> ()) b.words;
            if memory = None then N 0L else (incr alive; Free b))
        in
        List.iter (fun (i, own) -> put own b.words.(i)) parts;
        Option.iter (fun m -> put m free) memory;
        go e
    | Release (v, e) -> took 0 values.(v); go e
    | Reuse (v, es, _) -> let words = inside es in took (List.length es) values.(v); make Object_ (Array.of_list words)
    | Op _ | Closure _ | Apply _ | Byte _ | Finite _ | Once _ | Sure _ | Gone _ -> wrong "a step that is not known here"
  (* Free memory is used once: then its block is no free one any more. The runtime has memory in steps of two words, and the count is one of them. *)
  and took size = function
    | Free b ->
        if (size + 2) / 2 > (Array.length b.words + 2) / 2 then wrong "an object goes into the memory of a smaller one";
        if b.holders < 0 then wrong "free memory is used twice";
        b.holders <- -1;
        decr alive
    | N 0L -> ()
    | _ -> wrong "this is no free memory"
  (* The marks of an object go by the kinds of the variables, and nobody who frees it looks for a 0. *)
  and inside es =
    let one e =
      let word = go e in
      (match e with Var v when counts && not (fits (if kinds.(v) = Some Raw then Raw else Ref) word) -> wrong "v%d goes into an object, but is of another kind" v | _ -> ());
      (match word with O _ -> ignore (use word) | _ -> ());
      word
    in
    List.map one es
  in
  let stopped =
    match go (Hashtbl.find by_name entry).body with
    | _ -> if counts && !alive <> 0 then wrong "%d objects are never given back" !alive; None
    | exception Stopped why -> Some why
  in
  { printed = Buffer.contents out; stopped }

(* ---- 3. both ---- *)

let shown { printed; stopped } = Printf.sprintf "%S%s" printed (match stopped with Some why -> ", then the stop " ^ why | None -> "")
let program_text functions = String.concat "" (List.map print (List.filter (fun (f : func) -> not (String.starts_with ~prefix:"show" f.name)) functions))

type planned = { plan : func list; kinds : kind Table.t; before : func list (* in front of Flat *); alone : func list (* without In_loops *); doubts : string list (* what the checker of plans says of `plan` and not of `alone` *); largest : int (* variable *) }

let planned { functions; last; _ } =
  let next = ref last and before = ref [] in
  let shapes = Planned.no_shapes () and fresh () = incr next; !next in
  let marked, kinds, modes = Memory.placed ~shapes ~before:(fun functions -> before := functions) functions fresh in
  let alone = List.map (fun (f : func) -> { f with body = without_marks f.body }) marked in
  let plan = In_loops.program fresh ~shapes (alone, kinds) in
  (* Now and then one asks whether a case is 2 where the type has no such case. The checker refuses that, and the compiler writes no such thing. *)
  let faults functions = Plan_check.faults ~shapes (functions, kinds, modes) in
  let doubts = if plan == alone then [] else match faults plan with [] -> [] | all -> if faults alone = [] then all else [] in
  { plan; doubts; kinds; before = !before; alone; largest = !next }

(* What differs, and in which passes: None if nothing does. *)
let fault { functions; inputs; _ } made =
  let safely f = match f () with answer -> Ok answer | exception Wrong why -> Error ("WRONG: " ^ why) | exception e -> Error ("WRONG: it ends with " ^ Printexc.to_string e) in
  let answers ?kinds functions = match safely (fun () -> ready ?kinds functions made.largest) with Ok ready -> fun input -> safely (fun () -> run ready input) | Error why -> fun _ -> Error why in
  let wanted = answers functions and got = answers ~kinds:made.kinds made.plan in
  let shown = function Ok ending -> shown ending | Error why -> why in
  let differs input =
    match (wanted input, got input) with
    | Ok wanted, Ok got when wanted = got -> None
    | wanted, got ->
        let is_right ?kinds functions = answers ?kinds functions input = wanted in
        let where =
          if Result.is_error wanted then "the program itself is no right one"
          else if not (is_right made.before) then "in front of Flat"
          else if not (is_right ~kinds:made.kinds made.alone) then "from Flat on"
          else "in In_loops"
        in
        Some (Printf.sprintf "%s, with %d words:\n  wanted: %s\n  got:    %s" where input (shown wanted) (shown got))
  in
  match made.doubts with doubt :: _ -> Some ("the checker of plans, with functions in loops: " ^ doubt) | [] -> List.find_map differs inputs

let why_not program = match planned program with made -> fault program made | exception e -> Some ("the compiler ends with " ^ Printexc.to_string e)

(* The same with one piece less, in every way that leaves a program of the same types: one arm in place of the test, no step whose value nobody needs.
   A test stays in front of what reads a word of a case, since without it the program would be no right one: then only the other arm goes. *)
let rec smaller e =
  let needs_test = Cases.exists (function Part (_, _, layout) -> not layout.always | _ -> false) in
  let without_test all = List.filter (fun e -> not (needs_test e)) all in
  let nothing = Stop "" in
  let inside a back = Seq.map back (smaller a) in
  let uses v e = Cases.exists (( = ) (Var v)) e in
  let all first others = Seq.append (List.to_seq first) (Seq.concat (List.to_seq others)) in
  match e with
  | Let (v, a, b) -> all (if uses v b then [] else [ b ]) [ inside a (fun a -> Let (v, a, b)); inside b (fun b -> Let (v, a, b)) ]
  | If (a, b, c) ->
      let one_arm = if Cases.exists (function Tag _ -> true | _ -> false) a then [] else without_test [ b; c ] in
      let no_other = (if c = nothing || c = Int 0L then [] else [ If (a, b, nothing) ]) @ if b = nothing then [] else [ If (a, nothing, c) ] in
      all (one_arm @ no_other) [ inside a (fun a -> If (a, b, c)); inside b (fun b -> If (a, b, c)); inside c (fun c -> If (a, b, c)) ]
  | Block (l, a, b) -> all (without_test (if Cases.jumps_to l a then [ b ] else [ a; b ])) [ inside a (fun a -> Block (l, a, b)); inside b (fun b -> Block (l, a, b)) ]
  | Return a -> inside a (fun a -> Return a)
  | _ -> Seq.empty

(* As small as it gets with the same sort of fault: of the reason only the words up to the first comma count. *)
let rec shrunk program why =
  let sort why = List.hd (String.split_on_char ',' why) in
  let one i (f : func) = Seq.map (fun body -> { program with functions = List.mapi (fun j other -> if i = j then { f with body } else other) program.functions }) (smaller f.body) in
  let is_faulty program = match why_not program with Some other when sort other = sort why -> Some (program, other) | _ -> None in
  match Seq.find_map is_faulty (Seq.concat (List.to_seq (List.mapi one program.functions))) with Some (program, why) -> shrunk program why | None -> (program, why)

type found = { programs : int; faults : (int * string * program) list (* which one it was, what is wrong, and the program *) }

let look seed count =
  let one found i =
    (* So that one can be drawn again without those in front of it. *)
    Random.init (seed + i);
    let program = draw () in
    { programs = found.programs + 1; faults = (match why_not program with Some why -> (seed + i, why, program) :: found.faults | None -> found.faults) }
  in
  Seq.fold_left one { programs = 0; faults = [] } (Seq.init count Fun.id)

let said found =
  let one (seed, why, program) =
    let program, why = shrunk program why in
    (if Sys.getenv_opt "SHOW" <> None then
       match planned program with
       | made -> Printf.printf "in front of Flat:\n%s\nthe plan:\n%s\n" (program_text made.before) (program_text made.plan)
       | exception _ -> print_endline "there is no plan: the compiler ends");
    Printf.sprintf "seed %d: %s\n%s\n" seed why (program_text program.functions)
  in
  let first = List.fold_left (fun least (seed, _, _) -> min least seed) max_int found.faults in
  Printf.sprintf "%s%d small programs, %d of them do something else when they are planned%s" (String.concat "" (List.map one (List.take 2 found.faults))) found.programs (List.length found.faults)
    (if found.faults = [] then "" else Printf.sprintf ", the first one with seed %d" first)

(* ---- 4. the machine code says the same ---- *)

(* So many plans in one program, which is started once for each with one of its inputs: as many words as say which. For all inputs it would be a second for 40 programs. *)
let native seed count target =
  let one (first, all) i =
    Random.init (seed + i);
    let program = draw ~first ~named:(Printf.sprintf "%d " i) () in
    let made = planned program in
    (made.largest, (program, made) :: all)
  in
  let last, all = Seq.fold_left one (0, []) (Seq.init count Fun.id) in
  let all = List.rev all and kinds = Table.create 4096 in
  let entry_of i = Printf.sprintf "%d entry" i in
  let kept i (_, made) =
    Table.iter (Table.replace kinds) made.kinds;
    List.map (fun (f : func) -> if f.name = entry then { f with name = entry_of i } else f) made.plan
  in
  let functions = List.concat (List.mapi kept all) in
  let words = last + 1 and n = last + 2 and which = last + 3 in
  Table.replace kinds words Ref;
  List.iter (fun v -> Table.replace kinds v Raw) [ n; which ];
  let choice = List.fold_right (fun i rest -> If (is (Var which) i, call (entry_of i) [], rest)) (List.init count Fun.id) (int 0) in
  let body = Let (words, Runtime ("cli_args", [], nowhere), Let (n, Length (Var words), Drop (words, Let (which, Op (IQuotient, [ Var n; int most_inputs ]), choice)))) in
  Build.link ({ name = entry; params = []; results = [ Raw ]; body } :: functions, kinds) target;
  let compared i ((program : program), _) =
    let input = List.nth program.inputs ((seed + (7 * i)) mod List.length program.inputs) in
    let wanted = match run (ready program.functions program.last) input with { printed; stopped } -> (printed, match stopped with Some why -> "stopped: " ^ why ^ "\n" | None -> "") in
    let { Eval.out = printed; err = said; _ } = Build.execute ~check:true target (List.init ((i * most_inputs) + input) (fun _ -> "x")) in
    if (printed, said) = wanted then None else Some (Printf.sprintf "seed %d with %d words: the machine code says %S %S, but wanted is %S %S" (seed + i) input printed said (fst wanted) (snd wanted))
  in
  List.filter_map Fun.id (List.mapi compared all)
