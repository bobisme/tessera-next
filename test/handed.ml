(* Random programs about functions that are handed on: random_programs handed SEED COUNT, and a few of these functions in each of the other random programs.

   A function that is called with a lambda gets a copy in which the lambda is known (src/known.ml). So here nearly every value is a function or holds one:
   - as an argument, in a record, in a record of a record, in an array, as what another function gives back, by its name, with a gap;
   - helpers that call themselves and hand on what they got: the same, another one of theirs, or a new lambda around it in each round;
   - lambdas that take along arrays, other functions and records, and change the arrays while somebody else still has them;
   - streams made of all of that;
   - now and then something in there stops the program, which has to name the same place. *)

type ty = Num | Str | Arr | Two | Fn of ty list * ty | Rec of int | All of ty (* an array of functions *)

let pick options = List.nth options (Random.int (List.length options))
let chance p = Random.float 1.0 < p
let sprintf = Printf.sprintf
let next = ref 0
let fresh letter = incr next; sprintf "%s%dq" letter !next

let functions = [ Fn ([ Num ], Num); Fn ([ Num ], Num); Fn ([ Arr; Num ], Arr); Fn ([ Arr; Num ], Arr); Fn ([ Arr ], Num); Fn ([ Num ], Str); Fn ([ Two; Num ], Two); Fn ([ Num; Num ], Num); Fn ([ Num ], Fn ([ Num ], Num)) ]
let data = [ Num; Num; Arr; Arr; Str; Two ]

(* The fields of each record. *)
let records : (string * ty) list array ref = ref [||]

let rec name = function
  | Num -> "I64"
  | Str -> "String"
  | Arr -> "Array I64"
  | Two -> "(I64, Array I64)"
  | Fn ([ one ], result) -> sprintf "%s → %s" (inner one) (inner result)
  | Fn (all, result) -> sprintf "(%s) → %s" (String.concat ", " (List.map name all)) (inner result)
  | Rec i -> sprintf "Hr%d" i
  | All one -> sprintf "Array %s" (inner one)

and inner one = match one with Num | Str | Two | Rec _ -> name one | _ -> "(" ^ name one ^ ")"

let make_records () =
  records := [||];
  for i = 0 to 1 + Random.int 2 do
    let field () = pick (functions @ data @ data @ [ All (Fn ([ Num ], Num)) ] @ List.init i (fun j -> Rec j)) in
    let all = pick functions :: List.init (1 + Random.int 3) (fun _ -> field ()) in
    records := Array.append !records [| List.mapi (fun k ty -> (sprintf "p%d" k, ty)) all |]
  done

type helper = { called : string; params : ty list; result : ty; rounds : bool (* the last parameter says how many *) }

type env = { names : (string * ty) list; helpers : helper list; can_stop : bool }

(* No name is a part of another one: each ends in a q. *)
let count x text = List.length (List.filter (function Str.Delim _ -> true | _ -> false) (Str.full_split (Str.regexp_string x) text))
let if_used x body = if count x body > 0 then x else "_"
let of_type env ty = List.filter_map (fun (x, t) -> if t = ty then Some x else None) env.names

(* What of this type can be had from something in `env` without making anything: a name, a field, a field of a field. *)
let within env ty =
  let rec go depth (x, t) = (if t = ty then [ x ] else []) @ match t with Rec i when depth > 0 -> List.concat_map (fun (f, t) -> go (depth - 1) (x ^ "." ^ f, t)) !records.(i) | _ -> [] in
  List.concat_map (go 2) env.names

let rec value env depth ty =
  let there = within env ty in
  if there <> [] && chance (match ty with Fn _ | Rec _ -> 0.6 | _ -> 0.4) then pick there else made env depth ty

and made env depth ty =
  let sub ty = value env (depth - 1) ty in
  let small = depth <= 0 in
  (* Whoever gives something of this type: a function that is there, or a helper. *)
  let by_function () =
    let give = function Fn (_, result) as f when result = ty -> Some f | _ -> None in
    match List.filter_map give functions with [] -> None | all -> (
      match pick all with
      | Fn (params, _) as f ->
          let there = within env f in
          if there = [] || small then None else Some (sprintf "%s(%s)" (pick there) (String.concat ", " (List.map sub params)))
      | _ -> None)
  in
  let by_helper () =
    match List.filter (fun h -> h.result = ty) env.helpers with
    | [] -> None
    | _ when small -> None
    | all -> let h = pick all in Some (call env depth h)
  in
  let other () = plain env depth ty in
  match Random.int 10 with
  | 0 | 1 | 2 | 3 -> ( match by_function () with Some text -> text | None -> other ())
  | 4 | 5 -> ( match by_helper () with Some text -> text | None -> other ())
  | _ -> other ()

and call env depth h =
  let arguments = List.map (fun ty -> value env (depth - 1) ty) h.params in
  sprintf "%s(%s)" h.called (String.concat ", " (arguments @ if h.rounds then [ pick [ "0"; "1"; "2"; "3" ] ] else []))

and plain env depth ty =
  let small = depth <= 0 in
  let sub ty = value env (depth - 1) ty in
  let atom ty = value { env with helpers = [] } 0 ty in
  match ty with
  | Num when small -> pick ([ "0"; "1"; "2"; "7" ] @ of_type env Num @ of_type env Num)
  | Num -> (
      match Random.int 12 with
      | 0 | 1 | 2 -> sprintf "remainder(%s + %s, 1000)" (sub Num) (sub Num)
      | 3 -> sprintf "remainder(%s × 3, 1000)" (sub Num)
      | 4 | 5 -> sprintf "length(%s)" (sub Arr)
      | 6 -> sprintf "sum(map(%s, %s))" (sub Arr) (sub (Fn ([ Num ], Num)))
      | 7 -> sprintf "%s.0" (match of_type env Two with [] -> sprintf "((t: %s) ↦ t)(%s)" (name Two) (sub Two) | all -> pick all)
      | 8 when env.can_stop -> if chance 0.7 then sprintf "reverse(%s)[%s]" (sub Arr) (atom Num) else sprintf "(%s + 9223372036854775000)" (atom Num)
      | 9 -> sprintf "fold(%s, %s, %s)" (sub Arr) (atom Num) (sub (Fn ([ Num; Num ], Num)))
      | 10 -> sprintf "(if %s > 1 then %s else %s)" (atom Num) (sub Num) (sub Num)
      | _ -> plain env 0 Num)
  | Str -> if small then sprintf "f\"{%s}\"" (atom Num) else sprintf "f\"{%s} {%s}\"" (sub Num) (sub (pick [ Num; Arr; Two ]))
  | Arr when small -> pick ([ "[1]"; "[4, 2]"; sprintf "[%s]" (atom Num) ] @ of_type env Arr @ of_type env Arr)
  | Arr -> (
      match Random.int 11 with
      | 0 | 1 -> sprintf "[..%s, %s]" (sub Arr) (atom Num)
      | 2 | 3 -> sprintf "getOr(set(%s, 0, %s), [])" (sub Arr) (sub Num)
      | 4 -> sprintf "map(%s, %s)" (sub Arr) (sub (Fn ([ Num ], Num)))
      | 5 -> sprintf "fold(0..<3, %s, %s)" (sub Arr) (sub (Fn ([ Arr; Num ], Arr)))
      | 6 -> sprintf "%s.1" (match of_type env Two with [] -> sprintf "((t: %s) ↦ t)(%s)" (name Two) (sub Two) | all -> pick all)
      | 7 -> sprintf "sortBy(%s, %s)" (sub Arr) (sub (Fn ([ Num ], Num)))
      | 8 | 9 -> stream env (depth - 1)
      | _ -> sprintf "(if %s > 1 then %s else %s)" (atom Num) (sub Arr) (sub Arr))
  | Two -> sprintf "(%s, %s)" (sub Num) (sub Arr)
  | Rec i -> (
      match of_type env ty with
      | (_ :: _) as all when chance 0.7 ->
          let f, t = pick !records.(i) in
          sprintf "⟨..%s, %s: %s⟩" (pick all) f (sub t)
      | _ -> sprintf "Hr%d⟨%s⟩" i (String.concat ", " (List.map (fun (f, t) -> sprintf "%s: %s" f (sub t)) !records.(i))))
  | All one -> sprintf "[%s, %s]" (sub one) (sub one)
  | Fn (params, result) -> (
      let same = List.filter (fun h -> (not h.rounds) && h.params = params && h.result = result) env.helpers in
      let gaps = List.filter (fun h -> h.result = result && (not h.rounds) && List.length h.params > 1 && params = [ List.hd h.params ]) env.helpers in
      match Random.int 10 with
      | 0 | 1 when same <> [] -> (pick same).called
      | 2 when gaps <> [] && not small -> let h = pick gaps in sprintf "%s(_, %s)" h.called (String.concat ", " (List.map sub (List.tl h.params)))
      | 3 when not small -> sprintf "(if %s > 1 then %s else %s)" (atom Num) (sub ty) (sub ty)
      (* Which one it is only the run knows. *)
      | 4 when not small -> let one = sub ty in sprintf "getOr(get([%s, %s], %s), %s)" (sub ty) one (atom Num) one
      | _ -> lambda env depth params result)

and lambda env depth params result =
  let names = List.map (fun ty -> (fresh "a", ty)) params in
  (* Those that it gets are asked for more often than those from outside. *)
  let body = value { env with names = names @ names @ env.names } (min 1 (depth - 1)) result in
  sprintf "((%s) ↦ %s)" (String.concat ", " (List.map (fun (x, ty) -> let x = if_used x body in if x = "_" then "_: " ^ name ty else sprintf "%s: %s" x (name ty)) names)) body

(* An array that comes through a stream. *)
and stream env depth =
  let sub ty = value env (depth - 1) ty in
  let start =
    if chance 0.5 then sprintf "Stream.from(%s)" (sub Arr)
    else
      let s = fresh "s" in
      let item = value { env with names = [ (s, Num) ] @ env.names } (depth - 1) Num in
      sprintf "Stream.unfold(%s, (%s: I64) ↦ %s)" (pick [ "0"; "1" ]) s
        (if chance 0.3 then sprintf "if %s > 2 then Err(\"end\") else Ok(Some((%s, %s + 1)))" s item s else sprintf "Ok(if %s > 2 then None else Some((%s, %s + 1)))" s item s)
  in
  let start = sprintf "((s: Stream I64 String) ↦ s)(%s)" start in
  let stage text =
    match Random.int 4 with
    | 0 | 1 -> sprintf "map(%s, %s)" text (sub (Fn ([ Num ], Num)))
    | 2 -> let x = fresh "a" in sprintf "tryMap(%s, (%s: I64) ↦ if %s > 500 then Err(f\"{%s}\") else Ok(%s))" text x x x (value { env with names = (x, Num) :: env.names } 1 Num)
    | _ -> let x = fresh "a" in sprintf "mapErr(%s, (%s: String) ↦ f\"{%s} {%s}\")" text x x (value env 0 Num)
  in
  let rec stages n text = if n = 0 then text else stages (n - 1) (stage text) in
  let text = stages (Random.int 4) start in
  if chance 0.5 then sprintf "getOr(toArray(%s), [9])" text else sprintf "getOr(fold(%s, %s, %s), [8])" text (sub Arr) (sub (Fn ([ Arr; Num ], Arr)))

(* What of a value can be written down. *)
let rec shown env depth (x, ty) =
  match ty with
  | Num | Str | Arr | Two -> sprintf "{%s}" x
  | Fn (params, result) -> shown env depth (sprintf "%s(%s)" x (String.concat ", " (List.map (value env 0) params)), result)
  | All (Fn ([ Num ], Num)) -> sprintf "{map(%s, (f: I64 → I64) ↦ f(2))}" x
  | All _ -> sprintf "{length(%s)}" x
  | Rec i -> let f, t = pick !records.(i) in shown env (depth - 1) (x ^ "." ^ f, t)

(* ---- functions ---- *)

(* A helper takes one or two functions or records with functions, and something else. It may call itself, and then what it hands on is mostly what it got. *)
let helper env called =
  let result = if chance 0.15 then pick functions else pick data in
  let handed () = if chance 0.4 then Rec (Random.int (Array.length !records)) else pick functions in
  let params = (if chance 0.7 then [ result ] else []) @ [ handed () ] @ (if chance 0.5 then [ handed () ] else []) @ if chance 0.4 then [ pick data ] else [] in
  let params = if chance 0.5 then params else List.tl params @ [ List.hd params ] in
  let names = List.map (fun ty -> (fresh "p", ty)) params in
  let rounds = chance 0.6 in
  let env = { env with names } in
  let body =
    if not rounds then value env 3 result
    else
      let env = { env with names = ("n", Num) :: names } in
      let on (x, ty) =
        match ty with
        | (Fn (ps, r)) when chance 0.45 ->
            (* A new one around the old one. *)
            let inside = List.map (fun ty -> (fresh "a", ty)) ps in
            let old = sprintf "%s(%s)" x (String.concat ", " (List.map fst inside)) in
            let body = if r = Num then sprintf "remainder(%s + %s, 1000)" old (value { env with names = inside @ env.names } 0 Num) else if List.hd ps = r && chance 0.5 then
              sprintf "%s(%s)" x (String.concat ", " (old :: List.map fst (List.tl inside))) else old in
            sprintf "((%s) ↦ %s)" (String.concat ", " (List.map (fun (x, ty) -> let x = if_used x body in (if x = "_" then "_" else x) ^ ": " ^ name ty) inside)) body
        | _ when chance (match ty with Fn _ | Rec _ -> 0.6 | _ -> 0.2) -> x
        | _ -> value env 2 ty
      in
      let again = sprintf "%s(%s)" called (String.concat ", " (List.map on names @ [ "n - 1" ])) in
      let last = value env 1 result in
      let next =
        match result with
        | Num when chance 0.5 -> sprintf "remainder(%s + %s, 1000)" again (value env 1 Num)
        | Arr when chance 0.5 -> sprintf "[..%s, %s]" again (value env 0 Num)
        (* Looked at behind the call, so that this is not the last thing it does. *)
        | _ when chance 0.4 -> let y = fresh "y" in sprintf "\n    %s: %s ← %s\n    if f\"%s\" = \"zz\" then %s else %s" y (name result) again (shown env 1 (y, result)) last y
        | _ -> again
      in
      sprintf "if n ≤ 0 then %s else %s" last next
  in
  let head = sprintf "(%s) → %s ←" (String.concat ", " (List.map (fun (x, ty) -> sprintf "%s: %s" x (name ty)) names @ if rounds then [ "n: I64" ] else [])) (inner result) in
  (* A value that never comes, handed on beside real ones. Nobody gets there, but it has to be made. *)
  let body, never =
    if not (chance 0.15) then (body, "")
    else
      let ty = pick (Arr :: Two :: functions) in
      let given = String.concat ", " (List.map fst names @ if rounds then [ "n" ] else []) in
      ( sprintf "if %s > 9000 then %s_never(%s) else (%s)" (value { env with helpers = [] } 0 Num) called given body,
        let env = { env with names = ("w", ty) :: ("w", ty) :: names } in
        let last = value env 3 result in
        let last = if count "w" last > 0 then last else sprintf "if f\"%s\" = \"zz\" then %s else %s" (shown env 1 ("w", ty)) (value env 1 result) last in
        sprintf "\n%s_never%s\n  w: %s ← impossible(\"never\")\n  %s" called head (name ty) last )
  in
  let line = sprintf "%s%s %s%s" called head body never in
  ({ called; params; result; rounds }, line)

let func helpers called =
  let env = ref { names = [ ("n", Num) ]; helpers; can_stop = chance 0.15 } in
  let lines = List.init (2 + Random.int 4) (fun _ ->
      let ty = pick (functions @ data @ List.init (Array.length !records) (fun i -> Rec i) @ List.init (Array.length !records) (fun i -> Rec i)) in
      let x = fresh "v" in
      let text = made !env 3 ty in
      (* On one way there is only a name for something that never comes. *)
      let text =
        if chance 0.12 then sprintf "\n    if n > 9000 then\n      never: %s ← impossible(\"never\")\n      never\n    else %s" (name ty) text else text
      in
      env := { !env with names = (x, ty) :: !env.names };
      sprintf "  %s: %s ← %s" x (name ty) text)
  in
  let ends = List.init (1 + Random.int 2) (fun _ -> let h = pick helpers in shown !env 1 (call !env 2 h, h.result)) in
  let text = String.concat "\n" lines ^ String.concat " " ends in
  (* What nobody uses is refused, and what is used only once is looked at behind that now and then. *)
  let more = List.filter_map (fun ((x, _) as one) -> if x <> "n" && (count x text < 2 || chance 0.3) then Some (shown !env 1 one) else None) !env.names in
  sprintf "%s(n: I64) → String ←\n%s\n  f\"%s\"" called (String.concat "\n" lines) (String.concat " " (ends @ more))

(* Types, helpers and `count` functions from I64 to String whose names begin with `f`. *)
let part f count =
  make_records ();
  let types = Array.to_list (Array.mapi (fun i fields -> sprintf "type Hr%d ← ⟨%s⟩" i (String.concat ", " (List.map (fun (f, ty) -> sprintf "%s: %s" f (name ty)) fields))) !records) in
  let rec helpers i env lines =
    if i = 5 then (env.helpers, List.rev lines)
    else let one, line = helper { env with can_stop = chance 0.1 } (sprintf "%s_%d" f i) in helpers (i + 1) { env with helpers = one :: env.helpers } (line :: lines)
  in
  let all, lines = helpers 0 { names = []; helpers = []; can_stop = false } [] in
  let names = List.init count (fun i -> sprintf "%s%d" f i) in
  (types @ lines @ List.map (func all) names, names)

let program size =
  let texts, names = part "h" size in
  let cases = List.mapi (fun i f -> sprintf "  \"%d\" → join(map(0..=2, %s), \"/\")" i f) names in
  String.concat "\n\n" (texts @ [ "one(input: String) → String ← match input\n" ^ String.concat "\n" cases ^ "\n  _ → \"none\""; "main(input: String) → String ← join(map(words(input), one), \"\\n\")\n" ])
