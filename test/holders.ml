(* Random programs about who holds what: random_programs held SEED COUNT.

   The other random programs did not find in many hours that a name in two alternatives, D(a, 1) | E(1, a), took its kind from the one that is never reached, so
   that an array was changed though somebody else had it (bn-1xbg, bn-2gut). They have alternatives with a name only for one shape of value, match nothing twice,
   and hardly ever look at an old name behind a change. So here
   - each program has cases of its own, with the same parts at different places;
   - values whose case is written out, or comes from an `if`, a small function or a loop, are matched by alternatives that all have the same names;
   - the same value is matched again, also in an arm of the first match;
   - something is changed while others still hold it, and then many of the names that are alive are written down. The evaluator says what they have to be. *)

type ty = Num | Str | Arr of ty | Opt of ty | Two of ty * ty | Dict of ty | Own of int

let pick options = List.nth options (Random.int (List.length options))
let chance p = Random.float 1.0 < p
let sprintf = Printf.sprintf
let next = ref 0
let fresh letter = incr next; sprintf "%s%d" letter !next

(* The cases of each type. The last one of each is `End`, which no alternative has: so `_` behind them is always reached. *)
let types : (string * ty list) list array ref = ref [||]

let rec name = function
  | Num -> "I64"
  | Str -> "String"
  | Arr t -> "Array " ^ inner t
  | Opt t -> "Option " ^ inner t
  | Dict t -> "Dict I64 " ^ inner t
  | Two (a, b) -> sprintf "(%s, %s)" (name a) (name b)
  | Own i -> sprintf "T%d" i

and inner t = match t with Arr _ | Opt _ | Dict _ -> "(" ^ name t ^ ")" | _ -> name t

let shuffled list = List.map snd (List.sort compare (List.map (fun x -> (Random.bits (), x)) list))

let make_types () =
  types := [||];
  for i = 0 to 1 + Random.int 2 do
    let part first =
      let small () = pick [ Num; Num; Arr Num; Arr Num; Str ] in
      let own = if first then [] else [ Own i ] and others = List.init i (fun j -> Own j) in
      if chance 0.65 then small ()
      else pick ([ Two (small (), small ()); Opt (small ()); Arr Str; Arr (Arr Num); Dict (Arr Num); Two (Opt Num, Arr Num) ] @ own @ others @ others)
    in
    let case k = (sprintf "%c%d" (Char.chr (65 + k)) i, List.init (pick [ 1; 2; 2; 3; 3; 4 ]) (fun _ -> part (k = 0))) in
    let cases = List.init (2 + Random.int 2) case in
    (* One with the same parts at other places. *)
    let turned = (sprintf "T%d_" i, shuffled (snd (pick cases))) in
    let turned = if List.exists (fun t -> t = Own i) (snd turned) then [] else [ turned ] in
    types := Array.append !types [| shuffled (cases @ turned) @ [ (sprintf "End%d" i, []) ] |]
  done

let cases_of = function
  | Own i -> List.map (fun (case, parts) -> (sprintf "T%d.%s" i case, case, parts)) !types.(i)
  | Opt t -> [ ("Some", "Some", [ t ]); ("None", "None", []) ]
  | _ -> []

(* ---- values ---- *)

type env = { names : (string * ty) list; n : string }

let of_type env ty = List.filter_map (fun (x, t) -> if t = ty then Some x else None) env.names

let rec value ?(depth = 2) env ty =
  let known = of_type env ty in
  if known <> [] && chance 0.45 then pick known else made ~depth env ty

(* Not a name that is there already. *)
and made ?(depth = 2) env ty =
  let sub t = value ~depth:(depth - 1) env t in
  match ty with
  | Num -> pick [ env.n; env.n; env.n ^ " + 1"; "0"; "1"; "2" ]
  | Str -> pick [ sprintf "f\"s{%s}\"" env.n; "\"a\""; "\"s1\"" ]
  | Arr t when depth <= 0 -> sprintf "[%s]" (made ~depth:0 env t)
  | Arr t -> pick [ (fun () -> sprintf "[%s]" (sub t)); (fun () -> sprintf "[%s, %s]" (sub t) (sub t)); (fun () -> sprintf "[..%s, %s]" (sub ty) (sub t)); (fun () -> written env (sub ty) ty) ] ()
  | Dict t -> if depth <= 0 || chance 0.6 then sprintf "Dict.from([(%s, %s)])" (made { env with names = [] } Num) (sub t) else written env (sub ty) ty
  | Two (a, b) -> sprintf "(%s, %s)" (sub a) (sub b)
  | Opt t -> if chance 0.75 then sprintf "Some(%s)" (sub t) else "None"
  | Own i ->
      let small (_, _, parts) = not (List.exists (function Own _ -> true | _ -> false) parts) in
      let all = cases_of ty in
      let all = if depth <= 0 then List.filter small all else all in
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

(* ---- patterns ---- *)

(* Can a name of this type stand somewhere in there? *)
let rec holds depth ty wanted =
  ty = wanted
  || depth > 0
     && match ty with
        | Two (a, b) -> holds depth a wanted || holds depth b wanted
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
      | Dict _ -> Some "_"
      | _ when depth <= 0 -> Some "_"
      | Two (a, b) -> Option.map (fun ps -> sprintf "(%s)" (String.concat ", " ps)) (spread (depth - 1) [ a; b ] [])
      | _ -> a_case depth ty [])
  | _ when depth <= 0 -> None
  | _ -> (
      match ty with
      | Two (a, b) -> Option.map (fun ps -> sprintf "(%s)" (String.concat ", " ps)) (spread depth [ a; b ] names)
      | Arr t -> Option.map (fun p -> pick [ sprintf "[%s, ..]" p; sprintf "[.., %s]" p; sprintf "[%s]" p ]) (pattern (depth - 1) t names)
      | Opt _ | Own _ -> a_case depth ty names
      | _ -> None)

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
      let one i ty = pattern depth ty (List.filter_map (fun (name, j) -> if i = j then Some name else None) places) in
      let found = List.mapi one parts in
      if List.mem None found then None else Some (List.map Option.get found)
  in
  List.find_map try_ [ (); (); (); () ]

let head p = List.hd (String.split_on_char '(' p)

(* Two to four of them, mostly for different cases. *)
let alternatives ~most ty names =
  let rec go tries found =
    if tries = 0 || List.length found = most then List.rev found
    else
      match pattern 2 ty names with
      | Some p when p <> "_" && String.contains p '(' && (not (List.mem p found)) && ((not (List.exists (fun q -> head p = head q) found)) || chance 0.3) -> go (tries - 1) (p :: found)
      | _ -> go (tries - 1) found
  in
  go 12 []

(* ---- functions ---- *)

let stands_in x text = Str.string_match (Str.regexp (".*\\b" ^ x ^ "\\b")) (String.map (fun c -> if c = '\n' then ' ' else c) text) 0
let pad lines = List.map (fun line -> "  " ^ line) lines
let show names = String.concat "" (List.map (fun x -> sprintf "{%s}" x) names)

let wanted_in ty =
  List.filter (fun t -> t <> ty && holds 2 ty t) ([ Arr Num; Arr Num; Arr Num; Str; Num; Arr Str; Arr (Arr Num); Dict (Arr Num); Opt Num; Two (Num, Arr Num) ] @ List.init (Array.length !types) (fun i -> Own i))

(* A change of `x`: lines, and the new name with its type. What is no array goes into one twice, and is replaced there. *)
let change env (x, ty) =
  let y = fresh "w" in
  match ty with
  | Arr _ | Dict _ ->
      if chance 0.2 then
        let a = fresh "a" and i = fresh "i" in
        let body = written { names = []; n = i } a ty in
        ([ sprintf "%s: %s ← fold(0..<2, %s, (%s, %s) ↦ %s)" y (name ty) x a (if stands_in i body then i else "_") body ], (y, ty))
      else ([ sprintf "%s: %s ← %s" y (name ty) (written env x ty) ], (y, ty))
  | _ ->
      let two = fresh "z" in
      ([ sprintf "%s: %s ← [%s, %s]" two (name (Arr ty)) x x; sprintf "%s: %s ← getOr(set(%s, 0, %s), [%s])" y (name (Arr ty)) two (made ~depth:1 env ty) two ^ "" ], (y, Arr ty))

let change env x =
  match change env x with
  | [ first; second ], y ->
      (* The array of two is needed behind the write now and then. *)
      let two = List.hd (String.split_on_char ':' first) in
      ([ first; Str.global_replace (Str.regexp_string (sprintf ", [%s])" two)) (if chance 0.5 then sprintf ", %s)" two else ", [])") second ], y)
  | lines, y -> (lines, y)

(* A match on `v` with alternatives that have the same names: its lines and its type. *)
let rec matching ?(depth = 1) env v ty =
  let names () =
    let wanted = wanted_in ty in
    if wanted = [] then [] else List.init (if chance 0.35 then 2 else 1) (fun _ -> (fresh "p", pick wanted))
  in
  (* One case, and in its arm the same value once more: there the case is known. *)
  let alone = depth > 0 && chance 0.25 in
  let rec find tries =
    if tries = 0 then None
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
      let again = cases_of ty <> [] && chance 0.15 in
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
          let v, ty = if alone || chance 0.7 then (v, ty) else pick ((v, ty) :: List.filter (fun (_, t) -> cases_of t <> []) names) in
          Option.map (fun (lines, t) -> let m = fresh "m" in ((sprintf "%s: %s ←" m (name t) :: pad lines), m)) (matching ~depth:(depth - 1) inside v ty)
      in
      let before, more = match nested with None -> (before, more) | Some (lines, m) -> if chance 0.5 then (before @ lines, more @ [ m ]) else (lines @ before, more @ [ m ]) in
      let last =
        if given = Str then sprintf "f\"%s\"" (show (more @ if chance 0.5 then [ x ] else []))
        else
          let other = if again then made { inside with names } ty else if chance 0.3 then written inside x given else x in
          if more = [] then other else sprintf "if f\"%s\" = \"zz\" then %s else %s" (show more) (value env given) other
      in
      let guard = if chance 0.8 then "" else " if " ^ pick [ env.n ^ " < 2"; env.n ^ " > 0" ] in
      let arm = sprintf "%s%s →" (String.concat " | " alternatives) guard in
      let arm = if before = [] then [ sprintf "%s %s" arm last ] else arm :: pad (before @ [ last ]) in
      let first = match if chance 0.25 then pattern 2 ty [] else None with Some p when p <> "_" -> [ sprintf "%s → %s" p (value env given) ] | _ -> [] in
      let second =
        match if chance 0.3 then pattern 2 ty [ (x, given) ] else None with
        | Some p when given <> Str && (not again) && String.contains p '(' && not (List.mem p alternatives) -> [ sprintf "%s → %s" p (if chance 0.5 then x else written env x given) ]
        | _ -> []
      in
      Some ((sprintf "match %s" v :: pad (first @ arm @ second @ [ sprintf "_ → %s" (value env given) ])), given)

let written_down env = sprintf "said ← f\"{said}|%s\"" (show (List.filter (fun _ -> chance 0.6) (List.map fst env.names)))

(* A value of one's own type: written out, or from an `if`, a small function, one that is not small, or a loop. Gives also functions in front. *)
let start env f ty =
  let v = fresh "v" in
  let one env = made env ty in
  let helper body =
    let g = fresh (f ^ "_make") in
    ([ sprintf "%s(n: I64, ys: Array I64) → %s ← %s" g (name ty) body ], sprintf "%s(%s, %s)" g env.n (value env (Arr Num)))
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
  let g = fresh (f ^ "_look") and x = fresh "x" in
  match matching ~depth:2 { names = [ (x, ty) ]; n = "n" } x ty with
  | None -> None
  | Some (lines, given) ->
      let uses_n = stands_in "n" (String.concat "\n" lines) in
      let first = if uses_n || chance 0.5 then sprintf "if n > 1000 then %s(%s, n - 1000) else %s" g x (List.hd lines) else List.hd lines in
      let n = if stands_in "n" (first ^ String.concat "\n" lines) then "n" else "_" in
      Some ([ sprintf "%s(%s: %s, %s: I64) → %s ← %s" g x (name ty) n (name given) first ] @ pad (List.tl lines), sprintf "%s(%s, %s)" g v env.n, given)

let func f =
  let env = ref { names = []; n = "n" } and lines = ref [] and front = ref [] in
  let add new_ names = lines := !lines @ new_; env := { !env with names = names @ !env.names } in
  let start () =
    let before, line, x = start !env f (Own (Random.int (Array.length !types))) in
    front := !front @ before;
    add [ line ] [ x ]
  in
  if chance 0.7 then add [ "xs: Array I64 ← [n, 5]" ] [ ("xs", Arr Num) ];
  start ();
  for _ = 1 to 2 + Random.int 4 do
    (match Random.int 10 with
    | 0 -> start ()
    | 1 | 2 | 3 | 4 | 5 -> (
        let v, ty = pick (List.filter (fun (_, t) -> cases_of t <> []) !env.names) in
        if chance 0.3 then
          match looked_at !env f v ty with
          | None -> ()
          | Some (before, call, t) -> let y = fresh "r" in front := !front @ before; add [ sprintf "%s: %s ← %s" y (name t) call ] [ (y, t) ]
        else match matching !env v ty with None -> () | Some (new_, t) -> let y = fresh "r" in add (sprintf "%s: %s ←" y (name t) :: pad new_) [ (y, t) ])
    | _ -> let new_, y = change !env (pick !env.names) in add new_ [ y ]);
    if chance 0.6 then add [ written_down !env ] []
  done;
  let text = String.concat "\n" !lines in
  let count x = List.length (Str.full_split (Str.regexp ("\\b" ^ x ^ "\\b")) text |> List.filter (function Str.Delim _ -> true | _ -> false)) in
  let last = List.filter (fun (x, _) -> count x < 2 || chance 0.4) !env.names in
  let all = String.concat "\n" (pad (("said ← \"\"" :: !lines) @ [ sprintf "f\"{said}|%s\"" (show (List.map fst last)) ])) in
  String.concat "\n" (!front @ [ sprintf "%s(n: I64) → String ←\n%s" f all ])

let program size =
  make_types ();
  let types = Array.to_list (Array.mapi (fun i cases ->
      sprintf "type T%d ← %s" i (String.concat " | " (List.map (fun (case, parts) -> if parts = [] then case else sprintf "%s(%s)" case (String.concat ", " (List.map name parts))) cases))) !types) in
  let functions = List.init size (fun i -> func (sprintf "f%d" i)) in
  let cases = List.init size (fun i -> sprintf "  \"%d\" → join(map(0..=2, f%d), \"/\")" i i) in
  let one = "one(input: String) → String ← match input\n" ^ String.concat "\n" cases ^ "\n  _ → \"none\"" in
  String.concat "\n\n" (types @ functions @ [ one; "main(input: String) → String ← join(map(words(input), one), \"\\n\")\n" ])
