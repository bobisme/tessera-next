(* Calls that are certain to break what a function requires, such as take(xs, -1). Everything is checked otherwise by now.

   Only what the arguments say themselves counts, not the value of a name: behind `if size > 0 then` a call with a constant `size` of 0
   would never happen. What this does not see is checked when the program runs. The same for places: [1, 2][5], xs[-1] and xs[length(xs)]. *)

open Types
open Typed
module Names = Map.Make (String)

type known =
  | N of int64 (* also characters *)
  | F of float
  | B of bool
  | S of string
  | A of known list
  | P of known list
  | C of int * known list
  | L of known Names.t * (pattern * ty) list * expr (* a lambda, and what was known around it *)
  | Open (* not known *)

type looking = {
  find : string -> func;
  constants : (string, expr) Hashtbl.t option; (* None: a constant is not known *)
  looked : string -> unit; (* gets the path of each file whose code counts for the answer *)
  mutable steps : int; (* that are left. A condition may call any function, also one that does not end *)
}

(* Nothing in it is Open. Counts steps too: a few steps make a tree that has the same part 2^45 times. *)
let rec is_closed t known =
  t.steps <- t.steps - 1;
  t.steps >= 0 && match known with Open | L _ -> false | A parts | P parts | C (_, parts) -> List.for_all (is_closed t) parts | N _ | F _ | B _ | S _ -> true

let finite x = if Float.is_finite x then F x else Open

let arithmetic op a b =
  match ((op : Syntax.arithmetic), a, b) with
  | Add, N a, N b ->
      let sum = Int64.add a b in
      if a < 0L = (b < 0L) && sum < 0L <> (a < 0L) then Open else N sum
  | Sub, N a, N b ->
      let rest = Int64.sub a b in
      if a < 0L <> (b < 0L) && rest < 0L <> (a < 0L) then Open else N rest
  | Mul, N a, N b when Int64.abs a < 0x40000000L && Int64.abs b < 0x40000000L && a <> Int64.min_int && b <> Int64.min_int -> N (Int64.mul a b)
  | Add, F a, F b -> finite (a +. b)
  | Sub, F a, F b -> finite (a -. b)
  | Mul, F a, F b -> finite (a *. b)
  | Div, F a, F b when b <> 0.0 -> finite (a /. b)
  | _ -> Open

let compared t op a b =
  let ordered = match (a, b) with N a, N b -> Some (Int64.compare a b) | F a, F b -> Some (compare a b) | S a, S b -> Some (compare a b) | _ -> None in
  let order test = match ordered with Some n -> B (test n) | None -> Open in
  let same () = is_closed t a && is_closed t b in
  match (op : Syntax.compare) with
  | Eq -> if same () then B (a = b) else Open
  | Ne -> if same () then B (a <> b) else Open
  | Lt -> order (fun n -> n < 0)
  | Le -> order (fun n -> n <= 0)
  | Gt -> order (fun n -> n > 0)
  | Ge -> order (fun n -> n >= 0)

(* The names of a pattern that always fits. *)
let rec names locals (pattern : pattern) value =
  let all locals parts values = if List.length parts = List.length values then List.fold_left2 names locals parts values else locals in
  match (pattern.p, value) with
  | PName name, _ -> Names.add name value locals
  | PProduct parts, P values | PCase (_, parts), C (_, values) -> all locals parts values
  | _ -> locals

(* What a function gives, if `value` says this of its body. A ? in it may end it with something else, whatever stands behind it. *)
let given body found = if found <> Open && Joined.returns body then Open else found

let rec value t locals (e : expr) =
  let go = value t locals in
  t.steps <- t.steps - 1;
  if t.steps < 0 then Open
  else
    match e.e with
    | Int n -> if look e.ty = i64 then N n else if look e.ty = f64 then F (Int64.to_float n) else Open
    | Float x -> F x
    | Text s -> S s
    | Rune r -> N (Int64.of_int r)
    | Bool b -> B b
    | Unit -> N 0L
    | Local name -> Option.value (Names.find_opt name locals) ~default:Open
    | Constant name -> ( match t.constants with Some all when Hashtbl.mem all name ->
        let found : expr = Hashtbl.find all name in
        (* For safety: a constant's text and the imports of its file count for those who use it anyway (Kept.header), and a function without pub cannot
           stand in for one of the library since bn-2sew. *)
        t.looked found.pos.file;
        value t Names.empty found
      | _ -> Open)
    | Case (tag, parts) -> C (tag, List.map go parts)
    | Product parts -> P (List.map go parts)
    | Part (whole, i) -> ( match go whole with P parts -> List.nth parts i | _ -> Open)
    | Array items ->
        let spread items =
          t.steps <- t.steps - List.length items;
          if t.steps < 0 then None else Some items
        in
        let one = function One x -> Some [ go x ] | Spread xs -> ( match go xs with A items -> spread items | _ -> None) in
        let found = List.map one items in
        if List.mem None found then Open else A (List.concat_map Option.get found)
    | Let (pattern, bound, body) -> value t (names locals pattern (go bound)) body
    | Keeps { value = inner; _ } -> go inner
    | If (test, yes, no) -> ( match go test with B true -> go yes | B false -> go no | _ -> Open)
    | Compare (op, a, b) -> compared t op (go a) (go b)
    | Arithmetic (op, a, b) -> arithmetic op (go a) (go b)
    | Index (xs, i) -> ( match (go xs, go i) with A items, N n when 0L <= n && n < Int64.of_int (List.length items) -> List.nth items (Int64.to_int n) | _ -> Open)
    | Negative a -> ( match go a with N n -> arithmetic Sub (N 0L) (N n) | F x -> F (-.x) | _ -> Open)
    | ToFloat a -> ( match go a with N n -> F (Int64.to_float n) | _ -> Open)
    | Call ({ e = Global (id, _); _ }, arguments) -> (
        let f = t.find id in
        t.looked f.at.file;
        match (id, List.map go arguments, the_body f) with
        | "Array.length", [ A items ], _ -> N (Int64.of_int (List.length items))
        | "String.byteLength", [ S s ], _ -> N (Int64.of_int (String.length s))
        (* Of a function of the library nothing comes out that is known. It would only cost steps, and the checker in Tessera would have to check it for that. *)
        | _, (_ :: _ as values), _ when f.at.file = "library" && List.for_all (( = ) Open) values -> Open
        | _, values, Some body -> given body (value t (opened f values) (whole f body))
        | _ -> Open)
    | Call ({ e = Local own; _ }, arguments) -> (
        match Names.find_opt own locals with
        | Some (L (around, params, body)) when List.compare_lengths params arguments = 0 ->
            given body (value t (List.fold_left2 (fun locals (pattern, _) x -> names locals pattern x) around params (List.map go arguments)) body)
        | _ -> Open)
    | Lambda (params, body) -> L (locals, params, body)
    | Join _ | Show _ | Global _ | Call _ | Itself _ | Match _ | Try _ | Return _ | Is _ -> Open

and opened f values = List.fold_left2 (fun locals (pattern, _) value -> names locals pattern value) Names.empty f.params values

(* As a program shows it, if that is easy. An item that is not known is a _. *)
let rec text ty value =
  match (look ty, value) with
  | Con ("I64", _), N n -> Some (Int64.to_string n)
  | Con ("Bool", _), B b -> Some (string_of_bool b)
  | Con ("String", _), S s -> Some (Syntax.quoted s)
  | Con ("Array", [ item ]), A items ->
      let all = List.map (fun one -> if one = Open then Some "_" else text item one) items in
      if List.mem None all then None else Some ("[" ^ String.concat ", " (List.map Option.get all) ^ "]")
  | _ -> None

(* `own`: the functions of one file, with its constants and tests. Gives the mistakes. *)
let check ?(file = "") ~find ~looked all_constants own constants tests =
  let found = ref [] in
  let look_at constants = { find; looked; constants; steps = 1000 } in
  let call around pos f types arguments =
    let locals = opened f (List.map (value (look_at None) around) arguments) in
    let vars = List.combine f.types types in
    let is_broken (c : condition) = value (look_at (Some all_constants)) locals c.test = B false in
    let shown (name, (e : expr)) = Option.map (fun text -> name ^ " = " ^ text) (text (substitute vars e.ty) (value (look_at (Some all_constants)) locals e)) in
    match List.find_opt is_broken f.requires with
    | Some c ->
        let values = List.filter_map shown c.shown in
        let advice = match Option.map (value (look_at (Some all_constants)) locals) c.advice with Some (S text) -> text | _ -> "" in
        found := (pos, Scope.seen_from ~file f.id c.words ^ (if values = [] then "" else ", but " ^ String.concat ", " values) ^ advice) :: !found
    | None -> ()
  in
  let place around pos xs i =
    let wrong format = Printf.ksprintf (fun text -> found := (pos, text) :: !found) format in
    let know = value (look_at None) around in
    let length_of xs (e : expr) =
      match (xs.e, e.e) with Local own, Call ({ e = Global ("Array.length", _); _ }, [ { e = Local other; _ } ]) when own = other -> Some (List.hd (String.split_on_char '.' own)) | _ -> None
    in
    match (know xs, know i, i.e) with
    | A items, N n, _ when n < 0L || n >= Int64.of_int (List.length items) -> wrong "index %Ld is out of bounds, the length is %d" n (List.length items)
    | _, N n, _ when n < 0L -> wrong "index %Ld is out of bounds: the first item has the index 0, and last(…) gives the last one as an Option" n
    | _, _, Arithmetic (Add, a, b) when (match know b with N n -> n >= 0L | _ -> false) && length_of xs a <> None -> wrong "this index is out of bounds: the last item of %s has the index length(%s) - 1" (Option.get (length_of xs a)) (Option.get (length_of xs a))
    | _ -> Option.iter (fun name -> wrong "index length(%s) is out of bounds: the last item has the index length(%s) - 1" name name) (length_of xs i)
  in
  (* `around`: what has a name only from the compiler, as the two sides of [1, 2] + [1, 2, 3]. *)
  let rec go around (e : expr) =
    let all = List.iter (go around) in
    match e.e with
    | Let (({ p = PName own; _ } as pattern), bound, body) when own.[0] = '?' ->
        go around bound;
        go (names around pattern (value (look_at None) around bound)) body
    | If (test, yes, no) -> (
        go around test;
        match value (look_at None) Names.empty test with
        | B true -> go around yes
        | B false -> go around no
        | _ -> all [ yes; no ])
    | Index (xs, i) ->
        place around e.pos xs i;
        all [ xs; i ]
    | Call ({ e = Global (id, types); _ }, arguments) ->
        let f : func = find id in
        if f.requires <> [] then call around e.pos f types arguments;
        all arguments
    | _ -> all (children e)
  in
  let go = go Names.empty in
  List.iter
    (fun id ->
      let f = find id in
      List.iter go (conditions f @ Option.to_list (the_body f)))
    own;
  List.iter go constants;
  let statement = function Assert (e, _) | Bind (_, e) -> go e in
  List.iter
    (function Row { actual; expected; _ } -> List.iter go [ actual; expected ] | Block { body; _ } | Property { body; _ } -> List.iter statement body)
    tests;
  !found
