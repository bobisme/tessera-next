(* Random programs about who holds what: random_programs held SEED COUNT.

   The other random programs did not find in many hours that a name in two alternatives, D(a, 1) | E(1, a), took its kind from the one that is never reached, so
   that an array was changed though somebody else had it (bn-1xbg, bn-2gut). They have alternatives with a name only for one shape of value, match nothing twice,
   and hardly ever look at an old name behind a change. So here
   - each program has cases of its own, with the same parts at different places;
   - values whose case is written out, or comes from an `if`, a small function or a loop, are matched by alternatives that all have the same names;
   - the same value is matched again, also in an arm of the first match;
   - something is changed while others still hold it, and then many of the names that are alive are written down. The evaluator says what they have to be.

   In some programs (`apart`) a value is asked two to four times, in an arm for one case, for another case with tuples in tuples at the same words, while each case
   is also needed as a whole: a valid program stopped with 'this pattern is known to fit' (bn-3oaw).

   Values are held by others too: by records, small and large, types with one case, dictionaries, texts that are parts of others, lambdas, and the state of a loop
   over an array or a stream. A program has only some of these (`has`), and every fourth none: so what was found without them is still found as quickly. *)

type ty = Num | Str | Arr of ty | Opt of ty | Two of ty * ty | Dict of ty | Own of int | Rec of int | Fn of ty (* from an I64 *)

let pick options = List.nth options (Random.int (List.length options))
let chance p = Random.float 1.0 < p
let sprintf = Printf.sprintf
let next = ref 0
let fresh letter = incr next; sprintf "%s%d" letter !next

(* What this program is about. *)
type has = { records : bool; one_case : bool; lambdas : bool; texts : bool; loops : bool; dicts : bool; twins : bool; programs : bool; apart : bool }

let has = ref { records = false; one_case = false; lambdas = false; texts = false; loops = false; dicts = false; twins = false; programs = false; apart = false }

(* The cases of each type. The last one of each is `End`, which no alternative has: so `_` behind them is always reached. Only a type with one case has none. *)
let types : (string * ty list) list array ref = ref [||]

(* The fields of each record. *)
let records : (string * ty) list array ref = ref [||]

(* The types of one's own in the order in which they were made: each holds only itself and those in front of it. *)
let defined : ty list ref = ref []

(* Of the names that have a type which is shown in its own way. *)
let kinds : (string, ty) Hashtbl.t = Hashtbl.create 256
let named letter ty = let x = fresh letter in Hashtbl.replace kinds x ty; x

let rec name = function
  | Num -> "I64"
  | Str -> "String"
  | Arr t -> "Array " ^ inner t
  | Opt t -> "Option " ^ inner t
  | Dict t -> "Dict I64 " ^ inner t
  | Two (a, b) -> sprintf "(%s, %s)" (name a) (name b)
  | Own i -> sprintf "T%d" i
  | Rec i -> sprintf "R%d" i
  | Fn (Fn _ as t) -> sprintf "I64 → (%s)" (name t)
  | Fn t -> "I64 → " ^ name t

and inner t = match t with Arr _ | Opt _ | Dict _ | Fn _ -> "(" ^ name t ^ ")" | _ -> name t

let shuffled_with list = List.map snd (List.sort (fun (a, _) (b, _) -> compare (a : int) b) (List.map (fun x -> (Random.bits (), x)) list))
let shuffled list = List.map snd (List.sort compare (List.map (fun x -> (Random.bits (), x)) list))

let small () = pick [ Num; Num; Arr Num; Arr Num; Str ]

(* A part of a case, or a field. `own`: the type itself, if it may hold itself there. *)
let part own =
  if chance 0.55 then small ()
  else
    let others = !defined and has = !has in
    let some = if others = [] then Arr Num else pick others in
    pick
      ([ Two (small (), small ()); Opt (small ()); Arr Str; Arr (Arr Num); Dict (Arr Num); Two (Opt Num, Arr Num) ]
      @ own @ others @ others
      @ (if has.lambdas then [ Fn (Arr Num); Fn (Arr Num); Fn Str; Fn some; Two (Fn (Arr Num), Arr Num) ] else [])
      @ (if has.dicts then [ Dict some; Dict some; Dict Str; Dict (Two (Num, Arr Num)) ] else [])
      @ if has.records then [ Arr some; Opt some; Two (some, Arr Num) ] else [])

(* As many numbers and references at the same places, but others: whoever takes one case for the other sees no difference in the shape. *)
let twin parts = List.map (function Num -> Num | _ -> pick [ Str; Arr Num; Arr Str; Two (Num, Two (small (), Arr Num)); Two (Two (Arr Num, Num), small ()); Two (Num, Two (Num, Two (Num, Arr Num))) ]) parts

let make_type () =
  let i = Array.length !types in
  let case k = (sprintf "%c%d" (Char.chr (65 + k)) i, List.init (pick [ 1; 2; 2; 3; 3; 4 ]) (fun _ -> part (if k = 0 then [] else [ Own i ]))) in
  let made =
    if !has.one_case && chance 0.4 then [ (sprintf "T%d" i, List.init (pick [ 1; 1; 2; 3 ]) (fun _ -> part [])) ]
    else
      let cases = List.init (2 + Random.int 2) case in
      (* One with the same parts at other places. *)
      let turned = (sprintf "T%d_" i, shuffled (snd (pick cases))) in
      let turned = if List.exists (fun t -> t = Own i) (snd turned) then [] else [ turned ] in
      let twins = if !has.twins then [ (sprintf "W%d" i, twin (snd (pick cases))) ] else [] in
      shuffled (cases @ turned @ twins) @ [ (sprintf "End%d" i, []) ]
  in
  types := Array.append !types [| made |];
  defined := !defined @ [ Own i ]

(* With more than eight words it never travels as its words, and with more than 23 the marks of its references stand elsewhere. *)
let make_record () =
  let i = Array.length !records in
  let inner = if i > 0 && chance 0.6 then [ Rec (i - 1) ] else [] in
  let few = inner @ List.init (3 + Random.int 2) (fun _ -> part []) in
  let others = pick [ 0; 0; 0; 0; 0; 0; 6; 6; 6; 21 ] in
  let fields = shuffled (few @ List.init others (fun _ -> pick [ Num; Num; Num; Str; Arr Num ])) in
  records := Array.append !records [| List.mapi (fun k t -> (sprintf "k%c" (Char.chr (97 + k)), t)) fields |];
  defined := !defined @ [ Rec i ]

(* Cases that hold tuples in tuples, and others with an array, a text or another tuple at the same word (bn-3oaw). *)
let deep_types : ty list ref = ref []

let make_deep () =
  let i = Array.length !types in
  let rec deep d =
    if d = 0 then pick [ Arr Num; Arr Num; Arr Num; Num; Str ]
    else
      let a = deep (d - 1) and b = if chance 0.4 then deep (d - 1) else pick [ Num; Arr Num ] in
      if chance 0.6 then Two (a, b) else Two (b, a)
  in
  let two = Two (Arr Num, Arr Num) in
  let large = Two (Two (two, Two (Arr Num, Num)), Num) in
  let dead = pick [ two; Two (two, Num); large; large; Two (Two (Num, Two (Num, Arr Num)), two); Two (two, two); deep 2; deep 3 ] in
  let live = pick [ Arr Num; Str; Arr Str; Arr (Arr Num); Two (Num, Arr Num); Two (Two (Num, Arr Num), Num); two; deep 1; deep 2 ] in
  let case letter t = (sprintf "%s%d" letter i, if chance 0.85 then [ t ] else [ t; Num ]) in
  let more letter t = if chance 0.4 then [ case letter t ] else [] in
  types := Array.append !types [| shuffled ([ case "A" dead; case "B" live ] @ more "C" dead @ more "D" live) @ [ (sprintf "End%d" i, []) ] |];
  deep_types := Own i :: !deep_types;
  defined := !defined @ [ Own i ]

let make_types () =
  deep_types := [];
  types := [||];
  records := [||];
  defined := [];
  Hashtbl.reset kinds;
  let some = chance 0.75 in
  let one p = some && chance p in
  let records = one 0.5 in
  has := { records; one_case = one 0.4; lambdas = one 0.45; texts = one 0.35; loops = one 0.45; dicts = one 0.4; twins = one 0.5; programs = one 0.1; apart = one 0.5 };
  let kinds = List.init (2 + Random.int 2) (fun _ -> make_type) @ if records then List.init (1 + Random.int 3) (fun _ -> make_record) else [] in
  let kinds = if !has.apart then make_deep :: kinds else kinds in
  List.iter (fun make -> make ()) (shuffled_with kinds)

let cases_of = function
  | Own i when List.length !types.(i) = 1 -> List.map (fun (case, parts) -> (case, case, parts)) !types.(i)
  | Own i -> List.map (fun (case, parts) -> (sprintf "T%d.%s" i case, case, parts)) !types.(i)
  | Opt t -> [ ("Some", "Some", [ t ]); ("None", "None", []) ]
  | _ -> []

let can_match ty = match ty with Rec _ -> true | _ -> cases_of ty <> []

(* What can be taken apart without a match: the parts, and how it is written. *)
let taken_apart = function
  | Two (a, b) -> Some ([ a; b ], fun ps -> sprintf "(%s)" (String.concat ", " ps))
  | Rec i -> Some (List.map snd !records.(i), fun ps -> sprintf "⟨%s⟩" (String.concat ", " (List.map2 (fun (f, _) p -> f ^ ": " ^ p) !records.(i) ps)))
  | Own i when List.length !types.(i) = 1 -> let case, parts = List.hd !types.(i) in Some (parts, fun ps -> sprintf "%s(%s)" case (String.concat ", " ps))
  | _ -> None

(* ---- values ---- *)

type env = { names : (string * ty) list; n : string }

let of_type env ty = List.filter_map (fun (x, t) -> if t = ty then Some x else None) env.names

(* How often a name stands there. For Str the first byte of ⟩ is a letter. *)
let count_of x text =
  let text = String.map (fun c -> if Char.code c > 127 then ' ' else c) text in
  List.length (List.filter (function Str.Delim _ -> true | _ -> false) (Str.full_split (Str.regexp ("\\b" ^ x ^ "\\b")) text))

let stands_in x text = count_of x text > 0

(* What can be read out of the names without a match: x.kb, x.0. *)
let inside_of env ty =
  let one (x, t) =
    match t with
    | Rec i -> List.filter_map (fun (f, t) -> if t = ty then Some (x ^ "." ^ f) else None) !records.(i)
    | Two (a, b) -> (if a = ty then [ x ^ ".0" ] else []) @ if b = ty then [ x ^ ".1" ] else []
    | _ -> []
  in
  List.concat_map one env.names

let call g argument = if String.contains g '.' then sprintf "(%s)(%s)" g argument else sprintf "%s(%s)" g argument

(* A text that is a part of another one, or made of it. *)
let text_of env x =
  pick
    [
      sprintf "slice(%s, 0, min(length(%s), 2))" x x; sprintf "slice(%s, min(length(%s), 1), length(%s))" x x x; sprintf "replace(%s, \"s\", \"ab\")" x;
      sprintf "removePrefix(%s, \"s\")" x; sprintf "f\"{%s}{%s}\"" x env.n; sprintf "join([%s, %s], \"-\")" x x; sprintf "trim(%s)" x; sprintf "padEnd(%s, 4, '.')" x;
      sprintf "getOr(last(split(%s, \"s\")), \"\")" x; sprintf "f\"{%s}\"" x;
    ]

let rec value ?(depth = 2) env ty =
  let known = of_type env ty in
  if known <> [] && chance 0.45 then pick known
  else
    match if chance 0.3 then inside_of env ty else [] with
    | _ :: _ as inside -> pick inside
    | [] -> (
        (* What an array, a dictionary or a lambda gives. *)
        let from (x, t) =
          match t with
          | Dict t when t = ty -> [ (fun () -> sprintf "getOr(%s[%s], %s)" x env.n (made ~depth:0 { env with names = [] } ty)) ]
          | Arr t when t = ty -> [ (fun () -> sprintf "getOr(get(%s, 0), %s)" x (made ~depth:0 { env with names = [] } ty)) ]
          | Fn t when t = ty -> [ (fun () -> call x env.n); (fun () -> call x "1") ]
          | _ -> []
        in
        match if (!has.dicts || !has.lambdas) && chance 0.25 then List.concat_map from env.names else [] with [] -> made ~depth env ty | some -> pick some ())

(* Not a name that is there already. *)
and made ?(depth = 2) env ty =
  let sub t = value ~depth:(depth - 1) env t in
  match ty with
  | Num -> pick [ env.n; env.n; env.n ^ " + 1"; "0"; "1"; "2" ]
  | Str when !has.texts && chance 0.5 && of_type env Str <> [] -> text_of env (pick (of_type env Str))
  | Arr Str when !has.texts && chance 0.4 && of_type env Str <> [] ->
      let x = pick (of_type env Str) in
      pick [ sprintf "split(%s, \"s\")" x; sprintf "words(f\"{%s} {%s}\")" x x; sprintf "split(%s, \"1\")" x ]
  | Rec i -> sprintf "R%d⟨%s⟩" i (String.concat ", " (List.map (fun (f, t) -> f ^ ": " ^ value ~depth:(depth - 1) env t) !records.(i)))
  | Fn t ->
      let k = fresh "k" in
      let body = value ~depth:(min 1 (depth - 1)) (if chance 0.7 then { env with n = k } else env) t in
      sprintf "(%s ↦ %s)" (if stands_in k body then k else "_") body
  | Str -> pick [ sprintf "f\"s{%s}\"" env.n; "\"a\""; "\"s1\"" ]
  | Arr t when depth <= 0 -> sprintf "[%s]" (made ~depth:0 env t)
  | Arr t -> pick [ (fun () -> sprintf "[%s]" (sub t)); (fun () -> sprintf "[%s, %s]" (sub t) (sub t)); (fun () -> sprintf "[..%s, %s]" (sub ty) (sub t)); (fun () -> written env (sub ty) ty) ] ()
  | Dict t -> if depth <= 0 || chance 0.6 then sprintf "Dict.from([(%s, %s)])" (made { env with names = [] } Num) (sub t) else written env (sub ty) ty
  | Two (a, b) -> sprintf "(%s, %s)" (sub a) (sub b)
  | Opt t -> if chance 0.75 then sprintf "Some(%s)" (sub t) else "None"
  | Own i ->
      let small (_, _, parts) = not (List.exists (function Own _ -> true | _ -> false) parts) in
      let all = cases_of ty in
      let all = match List.filter small all with _ :: _ as some when depth <= 0 -> some | _ -> all in
      let full = List.filter (fun (_, _, parts) -> parts <> []) all in
      ignore i;
      written_out env ~depth (if full <> [] && chance 0.9 then pick full else pick all)

and written_out env ~depth (whole, _, parts) =
  if parts = [] then whole else sprintf "%s(%s)" whole (String.concat ", " (List.map (value ~depth:(depth - 1) env) parts))

(* A new value out of an old one, which may be changed in place only if nobody else holds it. *)
and written env x ty =
  let item t = made ~depth:0 { env with names = [] } t in
  match ty with
  | Arr t ->
      pick
        [
          sprintf "getOr(set(%s, 0, %s), [])" x (item t); sprintf "getOr(set(%s, 0, %s), [])" x (item t); sprintf "getOr(set(%s, %s, %s), %s)" x env.n (item t) (if String.contains x ' ' then "[]" else x);
          sprintf "[..%s, %s]" x (item t); (if t = Num || t = Str then sprintf "sort(%s)" x else sprintf "reverse(%s)" x);
        ]
  | Dict t -> pick [ sprintf "insert(%s, %s, %s)" x env.n (item t); sprintf "insert(%s, 1, %s)" x (item t); sprintf "remove(%s, %s)" x env.n ]
  | _ -> x

(* The same for all types: what `x` holds is changed, and the rest goes on. `x` is a name or a field of one. *)
let rec renewed env x ty =
  let deep = List.length (String.split_on_char '.' x) > 2 in
  match ty with
  | Arr _ | Dict _ -> written env x ty
  | Str when !has.texts -> text_of env x
  | Two (a, b) when not (String.contains x '.') ->
      let one i t = let part = sprintf "%s.%d" x i in if chance 0.6 then renewed env part t else part in
      sprintf "(%s, %s)" (one 0 a) (one 1 b)
  | Rec i when not deep ->
      let holding = List.filter (fun (_, t) -> t <> Num) !records.(i) in
      let fields = if holding = [] || chance 0.1 then !records.(i) else holding in
      let field path (f, t) =
        match t with
        | Rec j when chance 0.6 -> let g, t = pick !records.(j) in sprintf "%s.%s: %s" f g (renewed env (sprintf "%s.%s.%s" path f g) t)
        | _ -> sprintf "%s: %s" f (if chance 0.7 then renewed env (path ^ "." ^ f) t else value ~depth:1 env t)
      in
      let first = pick fields in
      let second = List.filter (fun f -> f <> first) fields in
      sprintf "⟨..%s, %s⟩" x (String.concat ", " (List.map (field x) (first :: (if second <> [] && chance 0.4 then [ pick second ] else []))))
  | Fn (Arr _ as t) ->
      let k = fresh "k" in
      sprintf "(%s ↦ %s)" k (written { env with n = k } (call x k) t)
  | _ -> value ~depth:1 env ty

(* ---- patterns ---- *)

(* Can a name of this type stand somewhere in there? *)
let rec holds depth ty wanted =
  ty = wanted
  || depth > 0
     && match ty with
        | Two (a, b) -> holds depth a wanted || holds depth b wanted
        | Rec i -> List.exists (fun (_, t) -> holds (depth - 1) t wanted) !records.(i)
        | Arr t -> holds (depth - 1) t wanted
        | _ -> List.exists (fun (_, _, parts) -> List.exists (fun t -> holds (depth - 1) t wanted) parts) (cases_of ty)

(* A pattern with all of these names, or None. *)
let rec pattern depth ty names =
  match names with
  | [ (x, t) ] when t = ty && (depth <= 0 || chance 0.8) -> Some x
  | [] when chance 0.5 -> Some "_"
  | [] -> (
      match ty with
      | Num -> Some (pick [ "0"; "1"; "2"; "1..=2"; "0 | 2" ])
      | Str -> Some (pick [ "\"a\""; "\"s1\"" ])
      | Arr _ -> Some (pick [ "[]"; "[_, ..]"; "[_]" ])
      | Dict _ | Fn _ -> Some "_"
      | _ when depth <= 0 -> Some "_"
      | Rec _ -> a_record depth ty []
      | Two (a, b) -> Option.map (fun ps -> sprintf "(%s)" (String.concat ", " ps)) (spread (depth - 1) [ a; b ] [])
      | _ -> a_case depth ty [])
  | _ when depth <= 0 -> None
  | _ -> (
      match ty with
      | Two (a, b) -> Option.map (fun ps -> sprintf "(%s)" (String.concat ", " ps)) (spread depth [ a; b ] names)
      | Arr t -> Option.map (fun p -> pick [ sprintf "[%s, ..]" p; sprintf "[.., %s]" p; sprintf "[%s]" p ]) (pattern (depth - 1) t names)
      | Opt _ | Own _ -> a_case depth ty names
      | Rec _ -> a_record depth ty names
      | _ -> None)

and a_record depth ty names =
  let parts, whole = Option.get (taken_apart ty) in
  Option.map whole (spread (depth - 1) parts names)

and a_case depth ty names =
  let full = List.filter (fun (_, _, parts) -> parts <> []) (cases_of ty) in
  List.find_map (fun (_, case, parts) -> Option.map (fun ps -> sprintf "%s(%s)" case (String.concat ", " ps)) (spread (depth - 1) parts names)) (shuffled full)

(* Each name goes into one of the parts. *)
and spread depth parts names =
  let try_ () =
    let places = List.map (fun (x, t) -> ((x, t), List.filter (fun i -> holds (max depth 0) (List.nth parts i) t) (List.init (List.length parts) Fun.id))) names in
    if List.exists (fun (_, fits) -> fits = []) places then None
    else
      let places = List.map (fun (name, fits) -> (name, pick fits)) places in
      let one i ty =
        match List.filter_map (fun (name, j) -> if i = j then Some name else None) places with
        | [] when List.length parts > 4 && chance 0.8 -> Some "_"
        | here -> pattern depth ty here
      in
      let found = List.mapi one parts in
      if List.mem None found then None else Some (List.map Option.get found)
  in
  List.find_map try_ [ (); (); (); () ]

let head p = List.hd (String.split_on_char '(' p)
let is_record p = String.starts_with ~prefix:"⟨" p
let opens p = String.contains p '(' || is_record p

(* Two to four of them, mostly for different cases. *)
let alternatives ~most ty names =
  (* With one case only there is nothing to choose from. *)
  let alike = match ty with Rec _ -> 0.7 | _ -> if List.length (cases_of ty) = 1 then 0.7 else 0.3 in
  let same p q = (is_record p && is_record q) || head p = head q in
  let rec go tries found =
    if tries = 0 || List.length found = most then List.rev found
    else
      match pattern 2 ty names with
      | Some p when p <> "_" && opens p && (not (List.mem p found)) && ((not (List.exists (same p) found)) || chance alike) -> go (tries - 1) (p :: found)
      | _ -> go (tries - 1) found
  in
  go 12 []

(* ---- functions ---- *)

let pad lines = List.map (fun line -> "  " ^ line) lines

(* A lambda is shown only by what it gives. *)
let shown x =
  let called () = let q = fresh "q" in sprintf "%s ↦ %s(1)" q q in
  let fields i = List.filter_map (function f, Fn _ -> Some (sprintf "{(%s.%s)(1)}" x f) | _ -> None) !records.(i) in
  match Hashtbl.find_opt kinds x with
  | Some (Fn _) -> sprintf "{%s(%s)}" x (pick [ "1"; "2" ])
  | Some (Two (Fn _, _)) -> sprintf "{%s}{(%s.0)(1)}" x x
  | Some (Rec i) -> sprintf "{%s}%s" x (String.concat "" (fields i))
  | Some (Arr (Fn _)) -> sprintf "{map(%s, %s)}" x (called ())
  | Some (Dict (Fn _)) -> sprintf "{map(values(%s), %s)}" x (called ())
  | _ -> sprintf "{%s}" x

let show names = String.concat "" (List.map shown names)

let wanted_in ty =
  List.filter (fun t -> t <> ty && holds 2 ty t) ([ Arr Num; Arr Num; Arr Num; Str; Num; Arr Str; Arr (Arr Num); Dict (Arr Num); Opt Num; Two (Num, Arr Num) ] @ !defined @ if !has.lambdas then [ Fn (Arr Num); Fn (Arr Num); Fn Str ] else [])

(* A change of `x`: lines, and the new name with its type. What is no array goes into one twice, and is replaced there. *)
let change env (x, ty) =
  let y = named "w" ty in
  match ty with
  | Arr _ | Dict _ ->
      if chance 0.2 then
        let a = fresh "a" and i = fresh "i" in
        let body = written { names = []; n = i } a ty in
        ([ sprintf "%s: %s ← fold(0..<2, %s, (%s, %s) ↦ %s)" y (name ty) x a (if stands_in i body then i else "_") body ], (y, ty))
      else ([ sprintf "%s: %s ← %s" y (name ty) (written env x ty) ], (y, ty))
  | Rec _ | Two _ | Fn (Arr _) | Str when !has.records || !has.lambdas || (ty = Str && !has.texts) -> ([ sprintf "%s: %s ← %s" y (name ty) (renewed env x ty) ], (y, ty))
  | _ ->
      let two = named "z" (Arr ty) in
      Hashtbl.replace kinds y (Arr ty);
      ([ sprintf "%s: %s ← [%s, %s]" two (name (Arr ty)) x x; sprintf "%s: %s ← getOr(set(%s, 0, %s), [%s])" y (name (Arr ty)) two (made ~depth:1 env ty) two ^ "" ], (y, Arr ty))

let change env x =
  match change env x with
  | [ first; second ], y ->
      (* The array of two is needed behind the write now and then. *)
      let two = List.hd (String.split_on_char ':' first) in
      ([ first; Str.global_replace (Str.regexp_string (sprintf ", [%s])" two)) (if chance 0.5 then sprintf ", %s)" two else ", [])") second ], y)
  | lines, y -> (lines, y)

(* The same value once more in an arm for these alternatives: what stands in the case is taken apart, but gets no names. `outside`: the names that are not of the
   pattern. *)
let quiet env outside v ty alternatives =
  let rec opened depth t =
    match if depth > 0 && chance 0.8 then taken_apart t else None with
    | Some (parts, whole) -> whole (List.map (opened (depth - 1)) parts)
    | None -> "_"
  in
  let here = List.filter (fun (_, case, parts) -> parts <> [] && List.exists (fun p -> head p = case) alternatives) (cases_of ty) in
  let held = List.filter (fun (_, t) -> match t with Num | Fn _ -> false | _ -> true) outside.names in
  if held = [] || not (chance 0.35) then None
  else
    let x, t = pick held in
    (* Mostly a value of its own that nobody else needs: the last holder counts. *)
    let first, x =
      if chance 0.7 then let own = named "w" t in ([ sprintf "%s: %s ← %s" own (name t) (match t with Arr _ | Dict _ -> written env x t | _ -> made env t) ], own) else ([], x)
    in
    let pattern = match here with [] -> opened 2 ty | _ -> let _, case, parts = pick here in sprintf "%s(%s)" case (String.concat ", " (List.map (opened 2) parts)) in
    if pattern = "_" then None
    else
      let m = named "m" t in
      let changed, others = match t with Arr _ | Dict _ when chance 0.4 -> let y = named "w" t in ([ sprintf "%s: %s ← %s" y (name t) (written env m t) ], [ y ]) | _ -> ([], []) in
      Some (first @ [ sprintf "%s: %s ← match %s" m (name t) v; sprintf "  %s → %s" pattern x; sprintf "  _ → %s" (if chance 0.5 then renewed env x t else value env t) ] @ changed, m :: others)

(* One or two names for parts of a case, or for parts of a tuple in it, in a pattern that fits always; and patterns for all other cases. *)
let all_of_a_case ty =
  let names = ref [] in
  let rec one depth t =
    match if depth > 0 && chance 0.5 then taken_apart t else None with
    | Some (parts, whole) -> whole (List.map (one (depth - 1)) parts)
    | None -> if List.length !names < 2 && chance 0.7 then (let x = named "p" t in names := (x, t) :: !names; x) else "_"
  in
  match List.filter (fun (_, _, parts) -> parts <> []) (cases_of ty) with
  | [] -> None
  | full ->
      let _, last, parts = pick full in
      let text = sprintf "%s(%s)" last (String.concat ", " (List.map (one 2) parts)) in
      let others = List.filter_map (fun (_, case, parts) -> if case = last then None else Some (if parts = [] then case else sprintf "%s(%s)" case (String.concat ", " (List.map (fun _ -> "_") parts)))) (cases_of ty) in
      if !names = [] then None else Some (!names, text, if chance 0.5 then [ String.concat " | " others ] else others)

(* A match on `v` with alternatives that have the same names: its lines and its type. *)
let rec matching ?(depth = 1) env v ty =
  let names () =
    let wanted = wanted_in ty in
    if wanted = [] then [] else List.init (if chance 0.35 then 2 else 1) (fun _ -> let ty = pick wanted in (named "p" ty, ty))
  in
  (* One case, and in its arm the same value once more: there the case is known. *)
  let alone = depth > 0 && chance 0.25 in
  (* All cases are named, and no `_` stands behind them. So the last one, which gets the names, is taken without a test, and only what is read there says which one it is. *)
  let covered = if List.length (cases_of ty) > 1 && chance (if !has.twins then 0.55 else 0.35) then all_of_a_case ty else None in
  let alone = alone || (depth > 0 && covered <> None) in
  let rec find tries =
    if covered <> None then Option.map (fun (names, last, _) -> (names, [ last ])) covered
    else if tries = 0 then None
    else
      let names = names () in
      match if names = [] then [] else alternatives ~most:(if alone then 1 else pick [ 2; 2; 3; 4 ]) ty names with
      | [ one ] when alone -> Some (names, [ one ])
      | _ :: _ :: _ as found -> Some (names, found)
      | _ -> find (tries - 1)
  in
  match find 10 with
  | None -> None
  | Some (names, alternatives) ->
      let x, given = pick names in
      (* Now and then a new one of the same cases, made of the names. *)
      let again = can_match ty && chance 0.15 in
      let given = if again then ty else if chance 0.65 then given else Str in
      let inside = { env with names = names @ env.names } in
      let others = List.filter (fun (y, _) -> y <> x) names in
      (* All names of the alternatives have to be used. *)
      let before, more =
        List.fold_left
          (fun (lines, more) name -> if chance 0.5 then let new_, (y, _) = change inside name in (lines @ new_, more @ [ y; fst name ]) else (lines, more @ [ fst name ]))
          ([], [])
          (if given = Str || again then names else others)
      in
      let nested =
        if depth = 0 || ((not alone) && chance 0.6) then None
        else
          let v, ty = if alone || chance 0.7 then (v, ty) else pick ((v, ty) :: List.filter (fun (_, t) -> can_match t) names) in
          Option.map (fun (lines, t) -> let m = named "m" t in ((sprintf "%s: %s ←" m (name t) :: pad lines), [ m ])) (matching ~depth:(depth - 1) inside v ty)
      in
      let one_more = if covered <> None && depth > 0 && chance (if !has.twins then 0.7 else 0.4) then matching ~depth:0 inside v ty else None in
      (* Or one without names, of which only a name from outside is left: the case is known, and nobody needs what is read there (bn-2k8m). *)
      let nested = if nested = None || chance 0.2 then match quiet inside env v ty alternatives with None -> nested | found -> found else nested in
      let beside (before, more) = function None -> (before, more) | Some (lines, m) -> if chance 0.5 then (before @ lines, more @ m) else (lines @ before, more @ m) in
      let before, more = beside (before, more) nested in
      let before, more = beside (before, more) (Option.map (fun (lines, t) -> let m = named "m" t in (sprintf "%s: %s ←" m (name t) :: pad lines, [ m ])) one_more) in
      let last =
        if given = Str then sprintf "f\"%s\"" (show (more @ if chance 0.5 then [ x ] else []))
        else
          let other = if again then made { inside with names } ty else if chance 0.3 then written inside x given else x in
          if more = [] then other else sprintf "if f\"%s\" = \"zz\" then %s else %s" (show more) (value env given) other
      in
      let guard = if covered <> None || chance 0.8 then "" else " if " ^ pick [ env.n ^ " < 2"; env.n ^ " > 0" ] in
      let arm = sprintf "%s%s →" (String.concat " | " alternatives) guard in
      let arm = if before = [] then [ sprintf "%s %s" arm last ] else arm :: pad (before @ [ last ]) in
      let first = match if chance 0.25 then pattern 2 ty [] else None with Some p when p <> "_" -> [ sprintf "%s → %s" p (value env given) ] | _ -> [] in
      let second =
        match if chance 0.3 then pattern 2 ty [ (x, given) ] else None with
        | Some p when given <> Str && (not again) && opens p && not (List.mem p alternatives) -> [ sprintf "%s → %s" p (if chance 0.5 then x else written env x given) ]
        | _ -> []
      in
      let arms =
        match covered with
        | Some (_, _, others) -> first @ List.map (fun p -> sprintf "%s → %s" p (value env given)) others @ arm
        | None -> first @ arm @ second @ [ sprintf "_ → %s" (value env given) ]
      in
      Some (sprintf "match %s" v :: pad arms, given)

let written_down env = sprintf "said ← f\"{said}|%s\"" (show (List.filter (fun _ -> chance 0.6) (List.map fst env.names)))

(* A value of one's own type: written out, or from an `if`, a small function, one that is not small, or a loop. Gives also functions in front. *)
let start env f ty =
  let v = named "v" ty in
  let one env = made env ty in
  let helper body =
    let g = fresh (f ^ "_make") in
    ([ sprintf "%s(n: I64, ys: Array I64) → %s ← %s" g (inner ty) body ], sprintf "%s(%s, %s)" g env.n (value env (Arr Num)))
  in
  let inside = { names = [ ("ys", Arr Num) ]; n = "n" } in
  let used body = if stands_in "ys" body then body else sprintf "if length(ys) > 9 then %s else %s" (one { inside with names = [] }) body in
  let front, given =
    match Random.int 8 with
    | 0 | 1 | 2 -> ([], one env)
    | 3 -> ([], sprintf "if %s > 1 then %s else %s" env.n (one env) (one env))
    | 4 -> helper (used (one inside))
    | 5 -> helper (used (sprintf "if n > 0 then %s else %s" (one inside) (one inside)))
    | 6 -> let body = used (sprintf "if n = 1 then %s else %s" (one inside) (one inside)) in helper (sprintf "if n > 1000 then %s else %s" (one inside) body)
    | _ ->
        let xs = fresh "xs" in
        helper (sprintf "match set(ys, 0, n)\n    Some(%s) → %s\n    None → %s" xs (let body = one { inside with names = [ (xs, Arr Num) ] } in if stands_in xs body then body else sprintf "if length(%s) > 9 then %s else %s" xs (one inside) body) (one inside))
  in
  (front, sprintf "%s: %s ← %s" v (name ty) given, (v, ty))

(* The same in a function of its own, which gets the value and does not know its case. *)
let looked_at env f v ty =
  let g = fresh (f ^ "_look") and x = named "x" ty in
  match matching ~depth:2 { names = [ (x, ty) ]; n = "n" } x ty with
  | None -> None
  | Some (lines, given) ->
      let uses_n = stands_in "n" (String.concat "\n" lines) in
      let first = if uses_n || chance 0.5 then sprintf "if n > 1000 then %s(%s, n - 1000) else %s" g x (List.hd lines) else List.hd lines in
      let n = if stands_in "n" (first ^ String.concat "\n" lines) then "n" else "_" in
      Some ([ sprintf "%s(%s: %s, %s: I64) → %s ← %s" g x (name ty) n (inner given) first ] @ pad (List.tl lines), sprintf "%s(%s, %s)" g v env.n, given)

(* ---- the same value again and again, for cases that it cannot have there (bn-3oaw) ---- *)

(* The places in tuples of tuples, and a pattern with names at some of them. *)
let rec places path = function Two (a, b) -> places (0 :: path) a @ places (1 :: path) b | t -> [ (List.rev path, t) ]

let rec at_places named path ty =
  match (List.assoc_opt (List.rev path) named, ty) with
  | Some x, _ -> x
  | None, Two (a, b) -> (
      match (at_places named (0 :: path) a, at_places named (1 :: path) b) with "_", "_" -> "_" | a, b -> sprintf "(%s, %s)" a b)
  | None, _ -> "_"

let in_case case first parts = sprintf "%s(%s)" case (String.concat ", " (first :: List.map (fun _ -> "_") (List.tl parts)))

(* Two alternatives of one case with the same names at other places, or one. *)
let swapped (_, case, parts) =
  let ty = List.hd parts in
  let all = places [] ty in
  (* Mostly an array first, for which there may be another place. *)
  let arrays, rest = List.partition (fun (_, t) -> t = Arr Num) (shuffled_with all) in
  let most = 1 + Random.int 3 in
  let chosen = List.filteri (fun i _ -> i < most) (if chance 0.8 then arrays @ rest else rest @ arrays) in
  let names = List.map (fun (_, t) -> (named "q" t, t)) chosen in
  let one () =
    let fill (found, left) (x, t) =
      let place, _ = pick (List.filter (fun (_, u) -> u = t) left) in
      ((place, x) :: found, List.filter (fun (p, _) -> p <> place) left)
    in
    in_case case (at_places (fst (List.fold_left fill ([], all) names)) [] ty) parts
  in
  let first = one () in
  let rec other tries = if tries = 0 then [] else let p = one () in if p = first then other (tries - 1) else [ p ] in
  (names, String.concat " | " (first :: other (if chance 0.85 then 6 else 0)))

(* Uses all of these names, and gives a text or an array. *)
let from_names env names ty =
  let arrays = List.filter (fun (_, t) -> t = ty) names in
  if ty = Str || arrays = [] then
    let one (x, t) = match t with Arr _ when chance 0.35 -> sprintf "{%s}" (written env x t) | _ -> sprintf "{%s}" x in
    let text = sprintf "f\"%s\"" (String.concat "" (List.map one names)) in
    if ty = Str then text else sprintf "[length(%s)]" text
  else
    let x, _ = pick arrays in
    let given = if chance 0.5 then x else written env x ty in
    match List.filter (fun (y, _) -> y <> x) names with [] -> given | others -> sprintf "if f\"%s\" = \"zz\" then [] else %s" (show (List.map fst others)) given

let dead_arms env v ty =
  let full = List.filter (fun (_, _, parts) -> parts <> []) (cases_of ty) in
  let ((_, case, parts) as live) = pick full in
  let others = List.filter (fun c -> c <> live) full in
  (* Mostly the same one again and again, with arrays at several places. *)
  let arrays (_, _, parts) = List.length (List.filter (fun (_, t) -> t = Arr Num) (places [] (List.hd parts))) in
  let several = List.filter (fun c -> arrays c > 1) others in
  let usual = pick (if several = [] then others else several) in
  let t = List.hd parts in
  let names =
    match t with
    | Two (a, b) when chance 0.5 -> [ ([ 0 ], (named "p" a, a)); ([ 1 ], (named "p" b, b)) ]
    | _ -> if chance 0.85 then [ ([], (named "p" t, t)) ] else []
  in
  let arm = in_case case (at_places (List.map (fun (path, (x, _)) -> (path, x)) names) [] t) parts in
  let names = List.map snd names in
  let inside = { env with names = names @ env.names } in
  let again i =
    let given = if chance 0.5 then Str else Arr Num in
    let m = named "m" given in
    let qs, pattern = swapped (if i > 0 && chance 0.1 then live else if chance 0.75 then usual else pick others) in
    let read = if names <> [] && chance 0.45 then [ pick names ] else [] in
    let other = if read = [] then made ~depth:1 { env with names = [] } given else from_names inside read given in
    let second = if chance 0.2 then (let ps, p = swapped live in [ sprintf "  %s → %s" p (from_names inside ps given) ]) else [] in
    ([ sprintf "%s: %s ← match %s" m (name given) v; sprintf "  %s → %s" pattern (from_names inside qs given) ] @ second @ [ sprintf "  _ → %s" other ], m)
  in
  let ms = List.init (pick [ 2; 2; 3; 3; 4 ]) again in
  (* The word of the live case is read only behind them, or needed as a whole. *)
  let behind =
    if chance 0.4 then
      let ps, p = swapped live in
      let m = named "m" Str in
      ([ sprintf "%s: String ← match %s" m v; sprintf "  %s → %s" p (from_names inside ps Str); "  _ → \"-\"" ], [ m ])
    else ([], [])
  in
  let used = List.map snd ms @ snd behind @ List.map fst names in
  sprintf "match %s" v :: pad ((arm ^ " →") :: pad (List.concat_map fst ms @ fst behind @ [ sprintf "f\"%s\"" (show used) ]) @ [ "_ → \"o\"" ])

(* Lines, functions in front, and new names: the value, what `dead_arms` says of it, and what each case holds as a whole. *)
let apart env f ty =
  let full = List.filter (fun (_, _, parts) -> parts <> []) (cases_of ty) in
  let front, line, (v, _) =
    if chance 0.25 then start env f ty
    else
      let g = fresh (f ^ "_make") and v = named "v" ty in
      let one = written_out { names = []; n = "n" } ~depth:2 in
      let rec tests i = function [] -> assert false | [ c ] -> one c | c :: rest -> sprintf "if n = %d then %s else %s" i (one c) (tests (i + 1) rest) in
      let body = tests 0 (shuffled_with full) in
      let body = if chance 0.5 then sprintf "if n > 1000 then %s(n - 1000) else %s" g body else body in
      ([ sprintf "%s(n: I64) → %s ← %s" g (name ty) body ], sprintf "%s: %s ← %s(%s)" v (name ty) g env.n, (v, ty))
  in
  let said = named "m" Str in
  let front, look =
    if chance 0.35 then (front, sprintf "%s: String ←" said :: pad (dead_arms env v ty))
    else
      let g = fresh (f ^ "_look") and x = named "x" ty in
      let lines = dead_arms { names = []; n = "n" } x ty in
      let first = if chance 0.6 then sprintf "if n > 1000 then %s else %s" (if chance 0.5 then sprintf "%s(%s, n - 1000)" g x else "\"z\"") (List.hd lines) else List.hd lines in
      let n = if stands_in "n" (String.concat "\n" (first :: lines)) then "n" else "_" in
      (front @ [ sprintf "%s(%s: %s, %s: I64) → String ← %s" g x (name ty) n first ] @ pad (List.tl lines), [ sprintf "%s: String ← %s(%s, %s)" said g v env.n ])
  in
  let whole (_, case, parts) =
    let t = List.hd parts in
    if chance 0.05 then None
    else
      let k = named "k" (Arr t) and p = named "p" t in
      Some ([ sprintf "%s: %s ← match %s" k (name (Arr t)) v; sprintf "  %s → [%s]" (in_case case p parts) p; "  _ → []" ], (k, Arr t))
  in
  let wholes = List.filter_map whole full in
  let kept = List.concat_map fst wholes in
  let lines = if chance 0.5 then look @ kept else kept @ look in
  (front, line :: lines, ((said, Str) :: List.map snd wholes) @ [ (v, ty) ])

(* All parts of a value get a name, or most of them. *)
let bound env =
  match List.filter (fun (_, t) -> taken_apart t <> None) env.names with
  | [] -> None
  | some ->
      let x, ty = pick some in
      let parts, whole = Option.get (taken_apart ty) in
      let sure = Random.int (List.length parts) in
      let names = List.mapi (fun i t -> if i = sure || chance 0.6 then Some (named "b" t, t) else None) parts in
      Some ([ sprintf "%s ← %s" (whole (List.map (function Some (x, _) -> x | None -> "_") names)) x ], List.filter_map Fun.id names)

(* A lambda is called: here, in a function that gets it, or for each item. Gives also a function in front. *)
let called env f =
  let lambdas = List.filter_map (function x, Fn t -> Some (x, t) | _ -> None) env.names in
  let inside (x, t) = match t with Rec i -> List.filter_map (function f, Fn t -> Some (x ^ "." ^ f, t) | _ -> None) !records.(i) | Two (Fn t, _) -> [ (x ^ ".0", t) ] | _ -> [] in
  match lambdas @ lambdas @ List.concat_map inside env.names with
  | [] -> None
  | some ->
      let g, t = pick some in
      let y = named "y" (Arr t) in
      let front, given =
        match Random.int 4 with
        | 0 -> ([], sprintf "map(0..=1, %s)" g)
        | 1 -> ([], sprintf "[%s, %s]" (call g env.n) (call g (env.n ^ " + 1")))
        | _ ->
            let h = fresh (f ^ "_call") in
            let twice = pick [ "[g(n), g(n + 1)]"; "[g(1), g(n)]"; "map([n, 2], g)" ] in
            ([ sprintf "%s(g: %s, n: I64) → %s ← %s" h (name (Fn t)) (name (Arr t)) (if chance 0.6 then sprintf "if n > 1000 then %s(g, n - 1000) else %s" h twice else twice) ], sprintf "%s(%s, %s)" h g env.n)
      in
      Some (front, [ sprintf "%s: %s ← %s" y (name (Arr t)) given ], (y, Arr t))

(* A lambda with a match in it. *)
let local env =
  match List.filter (fun (_, t) -> can_match t) env.names with
  | [] -> None
  | some -> (
      let v, ty = pick some and k = fresh "k" in
      match matching { env with n = k } v ty with
      | None -> None
      | Some (lines, t) ->
          let g = named "g" (Fn t) in
          Some (sprintf "%s: %s ← %s ↦" g (name (Fn t)) (if stands_in k (String.concat "\n" lines) then k else "_") :: pad lines, (g, Fn t)))

(* A loop with a state that holds others, over an array or a stream. A stream can stand in nothing and is used once, so it has a name only here. *)
let loop env ~process =
  let used x body = if stands_in x body then x else "_" in
  let of_name = pick env.names in
  let state = if chance 0.5 then snd of_name else Two (snd of_name, pick [ Arr Num; snd (pick env.names) ]) in
  let start = named "u" state in
  let before = [ sprintf "%s: %s ← %s" start (name state) (value env state) ] in
  let env = { env with names = (start, state) :: env.names } in
  let arrays = List.filter_map (function x, Arr t -> Some (x, t) | _ -> None) env.names in
  let items, t =
    if arrays <> [] && chance 0.7 then pick arrays
    else let x, t = pick env.names in (sprintf "[%s, %s]" x (value ~depth:1 env t), t)
  in
  let of_stream (before, stream, t, error) =
    let s = fresh "s" in
    (* Something that the stream holds is changed before anybody reads it. *)
    let between, others = if chance 0.4 then let lines, y = change env (pick env.names) in (lines, [ y ]) else ([], []) in
    ((before @ [ sprintf "%s: Stream %s %s ← %s" s (inner t) error stream ]) @ between, Some s, "", t, others)
  in
  let lines, stream, items, t, others =
    match if process then 6 else Random.int 6 with
    | 0 -> ([], None, "0..<3", Num, [])
    | 1 | 2 -> ([], None, items, t, [])
    | 3 -> of_stream ([], sprintf "Stream.from(%s)" items, t, "String")
    | 4 ->
        let q = named "q" t in
        let x, other = pick env.names in
        let body = if chance 0.5 then renewed env x other else value { env with names = (q, t) :: env.names } other in
        of_stream ([], sprintf "Stream.from(%s) → map(%s ↦ %s)" items (used q body) body, other, "String")
    | 5 ->
        let x, t = pick env.names in
        let q = fresh "q" and i = fresh "i" in
        Hashtbl.replace kinds q t;
        of_stream ([], sprintf "Stream.unfold((%s, 0), ((%s, %s)) ↦ if %s > 1 then Ok(None) else Ok(Some((%s, (%s, %s + 1)))))" x q i i q (renewed env q t) i, t, "String")
    | _ -> of_stream ([], sprintf "std.process.lines(\"printf\", [f\"s{%s}\\\\nb\\\\n\"])" env.n, Str, "std.process.Error")
  in
  let c = named "c" state and i = named "i" t and y = named "r" state in
  let inside = { env with names = (c, state) :: (i, t) :: (i, t) :: env.names } in
  let step = if chance 0.7 then renewed inside c state else value inside state in
  let step = if chance 0.3 then sprintf "if %s > 0 then %s else %s" (if t = Num then i else env.n) step (if chance 0.5 then c else value inside state) else step in
  let lambda body = sprintf "(%s, %s) ↦ %s" (used c body) (used i body) body in
  let said = sprintf "%s: %s ←" y (name state) in
  let loop =
    match stream with
    | None -> [ sprintf "%s fold(%s, %s, %s)" said items start (lambda step) ]
    | Some s when chance 0.4 -> [ sprintf "%s must(fold(%s, %s, %s))" said s start (lambda step) ]
    | Some s ->
        let q = fresh "q" in
        [ sprintf "%s match tryFold(%s, %s, %s)" said s start (lambda (sprintf "Ok(%s)" step)); sprintf "    Ok(%s) → %s" q q; sprintf "    Err(_) → %s" start ]
  in
  (before @ lines @ loop, ((y, state) :: others) @ [ (start, state) ])

let func ~process f =
  let env = ref { names = []; n = "n" } and lines = ref [] and front = ref [] in
  let add new_ names = lines := !lines @ new_; env := { !env with names = names @ !env.names } in
  let start () =
    let before, line, x = start !env f (pick !defined) in
    front := !front @ before;
    add [ line ] [ x ]
  in
  let result (new_, t) = let y = named "r" t in add (sprintf "%s: %s ←" y (name t) :: pad new_) [ (y, t) ] in
  let old_step () =
    match Random.int 10 with
    | 0 -> start ()
    | 1 | 2 | 3 | 4 | 5 -> (
        let v, ty = pick (List.filter (fun (_, t) -> can_match t) !env.names) in
        if chance 0.3 then
          match looked_at !env f v ty with
          | None -> ()
          | Some (before, call, t) -> let y = named "r" t in front := !front @ before; add [ sprintf "%s: %s ← %s" y (name t) call ] [ (y, t) ]
        else match matching !env v ty with None -> () | Some found -> result found)
    | _ -> let new_, y = change !env (pick !env.names) in add new_ [ y ]
  in
  if chance 0.7 then add [ "xs: Array I64 ← [n, 5]" ] [ ("xs", Arr Num) ];
  start ();
  let written_down () = if chance 0.6 then add [ written_down !env ] [] in
  let looped ~process = let new_, names = loop !env ~process in add new_ names in
  (* A match that is asked again and again is as long as several other steps. *)
  for _ = 1 to (if !has.apart then 1 + Random.int 4 else 2 + Random.int 4) do
    let new_ =
      (if !has.lambdas then
         [ (fun () -> let t = Fn (pick [ Arr Num; Arr Num; Str; snd (pick !env.names) ]) in
             let t = match t with Fn (Fn t) -> Fn t | t -> t in
             let g = named "g" t in add [ sprintf "%s: %s ← %s" g (name t) (made !env t) ] [ (g, t) ]);
           (fun () -> match called !env f with None -> old_step () | Some (before, new_, y) -> front := !front @ before; add new_ [ y ]);
           (fun () -> match local !env with None -> old_step () | Some (new_, g) -> add new_ [ g ]) ]
       else [])
      @ (if !has.loops then [ (fun () -> looped ~process:false); (fun () -> looped ~process:false) ] else [])
      @ (if !has.records || !has.one_case then [ (fun () -> match bound !env with None -> old_step () | Some (new_, names) -> add new_ names) ] else [])
      @ if !has.dicts then [ (fun () -> let t = Dict (snd (pick !env.names)) in let y = named "d" t in add [ sprintf "%s: %s ← %s" y (name t) (made !env t) ] [ (y, t) ]) ] else []
    in
    if !has.apart && chance 0.3 then (let before, new_, names = apart !env f (pick !deep_types) in front := !front @ before; add new_ names)
    else if new_ <> [] && chance 0.45 then pick new_ () else old_step ();
    written_down ()
  done;
  if process then looped ~process:true;
  let text = String.concat "\n" !lines in
  let last = List.filter (fun (x, _) -> count_of x text < 2 || chance 0.4) !env.names in
  let all = String.concat "\n" (pad (("said ← \"\"" :: !lines) @ [ sprintf "f\"{said}|%s\"" (show (List.map fst last)) ])) in
  String.concat "\n" (!front @ [ sprintf "%s(n: I64) → String%s ←\n%s" f (if process then " uses process" else "") all ])

let program size =
  make_types ();
  let case (case, parts) = if parts = [] then case else sprintf "%s(%s)" case (String.concat ", " (List.map name parts)) in
  let types =
    List.map
      (function
        | Rec i -> sprintf "type R%d ← ⟨%s⟩" i (String.concat ", " (List.map (fun (f, t) -> f ^ ": " ^ name t) !records.(i)))
        | Own i -> sprintf "type T%d ← %s" i (String.concat " | " (List.map case !types.(i)))
        | _ -> assert false)
      !defined
  in
  (* To start a program takes longer than all else, so only one function of a few programs does it. *)
  let functions = List.init size (fun i -> func ~process:(i = 0 && !has.programs) (sprintf "f%d" i)) in
  let cases = List.init size (fun i -> sprintf "  \"%d\" → join(map(0..=2, f%d), \"/\")" i i) in
  let uses = if !has.programs then " uses process" else "" in
  let one = sprintf "one(input: String) → String%s ← match input\n" uses ^ String.concat "\n" cases ^ "\n  _ → \"none\"" in
  String.concat "\n\n" (types @ functions @ [ one; sprintf "main(input: String) → String%s ← join(map(words(input), one), \"\\n\")\n" uses ])
