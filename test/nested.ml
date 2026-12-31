(* Random programs about cases in cases: random_programs nested SEED COUNT.

   Small results, parameters and states of loops travel as their words (src/flat.ml), also Ok(Some((row, state))). The same word is an array in one inner case, a text or a
   record in another one, and nothing in a third. Whoever drops, copies, or looks into a word has to know which case it is, also of the inner one. So here
   - types hold each other: Option, Result, tuples, and cases of one's own with arrays, texts and records in the same place;
   - functions give such values back on several ways, call themselves with what they got or made, hand them on, or change one part deep inside;
   - matches ask for all at once, `Ok(Some((x, xs)))`, or first for the outer case and later for the inner one, and other names go on in between;
   - arrays are written to when they come out, while somebody else may still have them;
   - some values are needed whole, and some have more words than there are registers;
   - some cases are never made, though somebody asks for them;
   - some functions are called through an array, where each gives one word. *)

type ty = Num | Str | Arr | Box | Two of ty * ty | Opt of ty | Res of ty * ty | Own of int

let pick options = List.nth options (Random.int (List.length options))
let chance p = Random.float 1.0 < p
let sprintf = Printf.sprintf
let next = ref 0
let fresh letter = incr next; sprintf "%s%dq" letter !next

(* The cases of each type of the program: name and what is in them. *)
let types : (string * ty list) list array ref = ref [||]

(* The case of this type that is not made in this program, if there is one. *)
let never : (ty, int option) Hashtbl.t = Hashtbl.create 16

let not_made ty cases =
  match Hashtbl.find_opt never ty with
  | Some found -> found
  | None ->
      let found = if chance 0.2 then Some (Random.int cases) else None in
      Hashtbl.replace never ty found;
      found

let rec name = function
  | Num -> "I64"
  | Str -> "String"
  | Arr -> "Array I64"
  | Box -> "Nbox"
  | Two (a, b) -> sprintf "(%s, %s)" (name a) (name b)
  | Opt a -> "Option " ^ inner a
  | Res (a, b) -> sprintf "Result %s %s" (inner a) (inner b)
  | Own i -> sprintf "Nt%d" i

and inner one = match one with Arr | Opt _ | Res _ -> "(" ^ name one ^ ")" | _ -> name one

let leaf () = pick [ Num; Str; Arr; Arr; Box ]

(* `below`: only types of one's own with a smaller number, so that no type holds itself. *)
let rec some_type below depth =
  if depth = 0 then leaf ()
  else
    let sub () = some_type below (depth - 1) in
    match Random.int 9 with
    | 0 | 1 | 2 -> Opt (sub ())
    | 3 | 4 -> let a = sub () in Res (a, if chance 0.6 then leaf () else sub ())
    | 5 | 6 -> if chance 0.5 then Two (leaf (), sub ()) else Two (sub (), leaf ())
    | _ when below > 0 -> Own (Random.int below)
    | _ -> Opt (sub ())

let make_types () =
  types := [||];
  Hashtbl.reset never;
  for i = 0 to 1 + Random.int 2 do
    let one k = (sprintf "N%d%c" i (Char.chr (97 + k)), List.init (Random.int 3) (fun _ -> if chance 0.6 then leaf () else some_type i 1)) in
    types := Array.append !types [| List.init (2 + Random.int 3) one |]
  done

type helper = { called : string; params : ty list; result : ty }
type env = { names : (string * ty) list; helpers : helper list }

(* No name is a part of another one: each ends in a q. *)
let count x text = List.length (List.filter (function Str.Delim _ -> true | _ -> false) (Str.full_split (Str.regexp_string x) text))
let if_used x body = if count x body > 0 then x else "_"
let count_in x text = count x text > 0
let of_type env ty = List.filter_map (fun (x, t) -> if t = ty then Some x else None) env.names

(* Patterns for all cases of a value, with the names in them. Only one part is looked into further, or there would be too many. *)
let rec patterns depth ty =
  let whole letter = let x = fresh letter in [ (x, [ (x, ty) ]) ] in
  let among deep = function
    | [] -> [ ([], []) ]
    | parts ->
        let which = Random.int (List.length parts) in
        let each = List.mapi (fun i part -> if i = which && deep then patterns (depth - 1) part else patterns 0 part) parts in
        List.fold_right (fun one rest -> List.concat_map (fun (p, names) -> List.map (fun (ps, more) -> (p :: ps, names @ more)) rest) one) each [ ([], []) ]
  in
  let deep = depth > 1 && chance 0.7 in
  let case name parts = List.map (fun (ps, names) -> ((if ps = [] then name else sprintf "%s(%s)" name (String.concat ", " ps)), names)) (among deep parts) in
  if depth = 0 then whole "p"
  else
    match ty with
    | Num | Str | Arr | Box -> whole "p"
    | Two (a, b) -> List.map (fun (ps, names) -> (sprintf "(%s)" (String.concat ", " ps), names)) (among deep [ a; b ])
    | Opt a -> case "Some" [ a ] @ [ ("None", []) ]
    | Res (a, b) -> case "Ok" [ a ] @ case "Err" [ b ]
    | Own i -> List.concat_map (fun (name, parts) -> case name parts) !types.(i)

(* `Ok(Some(x)) | Err(x)`: two of them in one line, if the names in them have the same types. With a number in one of them that is asked for, `N0a(x, 1) | N0b(1, x)`, the line is not
   for all of these cases, so they stand further below once more. *)
let rec with_alternatives all =
  let renamed names (pattern, others) = List.fold_left2 (fun pattern (x, _) (y, _) -> Str.global_replace (Str.regexp ("\\b" ^ y ^ "\\b")) x pattern) pattern names others in
  let sorted names = List.stable_sort (fun (_, a) (_, b) -> compare a b) names in
  let fits a b = List.map snd (sorted a) = List.map snd (sorted b) in
  let asked (pattern, names) =
    match List.find_opt (fun (_, ty) -> ty = Num) names with
    | Some (x, _) when List.length names > 1 -> Some (Str.global_replace (Str.regexp ("\\b" ^ x ^ "\\b")) (string_of_int (Random.int 3)) pattern, List.remove_assoc x names)
    | _ -> None
  in
  let again (pattern, names) = let own = List.map (fun (_, ty) -> (fresh "p", ty)) names in (renamed own (pattern, names), own) in
  match all with
  | ((_, names) as one) :: rest when chance 0.5 -> (
      let first = if chance 0.5 then asked one else None in
      let its = match first with Some (_, names) -> names | None -> names in
      let candidates = List.concat_map (fun other -> (match asked other with Some (p, names) when first <> None -> [ (other, (p, names)) ] | _ -> []) @ if first = None then [ (other, other) ] else []) rest in
      match List.filter (fun (_, (_, others)) -> fits its others) candidates with
      | [] -> one :: with_alternatives rest
      | some ->
          let other, (pattern, others) = pick some in
          let its = sorted its in
          let joined p = (sprintf "%s | %s" p (renamed its (pattern, sorted others)), its) in
          (match first with
          | Some (p, _) -> joined p :: again one :: with_alternatives rest
          | None -> joined (fst one) :: with_alternatives (List.filter (( <> ) other) rest)))
  | one :: rest -> one :: with_alternatives rest
  | [] -> []

let has_cases = function Opt _ | Res _ | Own _ -> true | _ -> false

let rec value env depth ty =
  let there = of_type env ty in
  if there <> [] && chance (if depth <= 0 then 0.9 else 0.4) then pick there else made env depth ty

and made env depth ty =
  let small = depth <= 0 in
  let sub ty = value env (depth - 1) ty in
  let by_helper () =
    match List.filter (fun h -> h.result = ty) env.helpers with
    | [] -> None
    | _ when small -> None
    | all -> Some (call env depth (pick all))
  in
  let other () = plain env depth ty in
  match Random.int 10 with
  | 0 | 1 | 2 -> ( match by_helper () with Some text -> text | None -> other ())
  | 3 | 4 when not small -> matched env depth ty
  | 5 when not small -> sprintf "(if %s then %s else %s)" (test env) (sub ty) (sub ty)
  | _ -> other ()

and test env =
  let n = value { env with helpers = [] } 0 Num in
  pick [ sprintf "remainder(%s, 2) = 0" n; sprintf "%s > %d" n (Random.int 5); sprintf "remainder(%s, 3) = 1" n ]

and call env depth h =
  let arguments () = String.concat ", " (List.map (fun ty -> value env (depth - 1) ty) h.params) in
  let count = pick [ "0"; "1"; "2"; "3" ] in
  if h.result <> Num && List.mem_assoc "n" env.names && chance 0.06 then
    let one () = let j = fresh "j" in sprintf "%s ↦ %s(%s, %s)" j h.called (arguments ()) j in
    let first = one () in
    sprintf "[%s, %s][remainder(abs(n), 2)](%s)" first (one ()) count
  else sprintf "%s(%s, %s)" h.called (arguments ()) count

(* Looks at something that is there, or that a function gives. *)
and matched env depth ty =
  let known = List.filter (fun (_, t) -> has_cases t || match t with Two (a, b) -> has_cases a || has_cases b | _ -> false) env.names in
  let from_helper = List.filter (fun h -> has_cases h.result) env.helpers in
  let looked_at =
    if known <> [] && (from_helper = [] || chance 0.7) then Some (pick known)
    else if from_helper <> [] then let h = pick from_helper in Some (call env (depth - 1) h, h.result)
    else None
  in
  match looked_at with
  | None -> plain env depth ty
  | Some (it, of_ty) -> arms env it of_ty (fun env -> value env (depth - 1) ty)

and arms env it of_ty body =
  let all = patterns (1 + Random.int 3) of_ty in
  let all = if List.length all > 6 then patterns 1 of_ty else all in
  let all = with_alternatives all in
  let line (pattern, names) =
    let text = body { env with names = names @ names @ env.names } in
    let used pattern (x, _) = Str.global_replace (Str.regexp ("\\b" ^ x ^ "\\b")) (if_used x text) pattern in
    sprintf "\n    %s → %s" (List.fold_left used pattern names) text
  in
  let lines = List.map line all in
  let count = List.length lines in
  (* The last ones in one line now and then. *)
  let lines = if count > 2 && chance 0.2 then List.filteri (fun i _ -> i < count - 2) lines @ [ sprintf "\n    _ → %s" (body env) ] else lines in
  (* A tuple of names has only one pattern, and that is no match. *)
  sprintf "(match %s%s)" it (String.concat "" lines)

and plain env depth ty =
  let small = depth <= 0 in
  let sub ty = value env (depth - 1) ty in
  let atom ty = value { env with helpers = [] } 0 ty in
  match ty with
  | Num when small -> pick ([ "0"; "1"; "3" ] @ of_type env Num)
  | Num -> (
      match Random.int 6 with
      | 0 -> sprintf "remainder(%s + %s, 1000)" (sub Num) (sub Num)
      | 1 -> sprintf "length(%s)" (sub Arr)
      | 2 -> sprintf "sum(%s)" (sub Arr)
      | 3 -> sprintf "%s.count" (match of_type env Box with [] -> "aBox" | all -> pick all)
      | 4 -> sprintf "length(%s)" (sub Str)
      | _ -> atom Num)
  | Str -> if small then pick ([ "\"w\""; sprintf "f\"{%s}\"" (atom Num) ] @ of_type env Str) else let ty = pick [ Num; Arr; Box; Str; some_type (Array.length !types) 1 ] in let s = fresh "s" in sprintf "((%s: %s) ↦ f\"{%s}\")(%s)" s (name ty) s (sub ty)
  | Arr when small -> pick ([ "[1]"; sprintf "[%s, 2]" (atom Num) ] @ of_type env Arr @ of_type env Arr)
  | Arr -> (
      match Random.int 7 with
      | 0 | 1 -> sprintf "[..%s, %s]" (sub Arr) (atom Num)
      | 2 | 3 -> sprintf "getOr(set(%s, 0, %s), [])" (sub Arr) (sub Num)
      | 4 -> sprintf "%s.xs" (match of_type env Box with [] -> "aBox" | all -> pick all)
      | 5 -> sprintf "writtenIn(%s, %s)" (sub Arr) (atom Num)
      | _ -> sprintf "map(%s, x ↦ x + 1)" (sub Arr))
  | Box when small -> pick ("aBox" :: of_type env Box @ [ sprintf "Nbox⟨xs: %s, word: \"b\", count: %s⟩" (atom Arr) (atom Num) ])
  | Box -> (
      match of_type env Box with
      | (_ :: _) as all when chance 0.6 -> let old = pick all in pick [ sprintf "⟨..%s, xs: getOr(set(%s.xs, 0, %s), [])⟩" old old (atom Num); sprintf "⟨..%s, xs: %s⟩" old (sub Arr); sprintf "⟨..%s, count: %s⟩" old (atom Num) ]
      | _ -> sprintf "Nbox⟨xs: %s, word: %s, count: %s⟩" (sub Arr) (sub Str) (sub Num))
  | Two (a, b) -> sprintf "(%s, %s)" (sub a) (sub b)
  | Opt a ->
      let never = not_made ty 2 in
      if never <> Some 0 && (never = Some 1 || chance 0.25) then "None" else sprintf "Some(%s)" (sub a)
  | Res (a, b) ->
      let never = not_made ty 2 in
      if never <> Some 0 && (never = Some 1 || chance 0.3) then sprintf "Err(%s)" (sub b) else sprintf "Ok(%s)" (sub a)
  | Own i -> (
      let never = not_made ty (List.length !types.(i)) in
      match pick (List.filteri (fun k _ -> Some k <> never) !types.(i)) with
      | case, [] -> sprintf "Nt%d.%s" i case
      | case, parts -> sprintf "Nt%d.%s(%s)" i case (String.concat ", " (List.map sub parts)))

(* All of a value as one number, by looking at each case. *)
let rec seen env depth it ty =
  match ty with
  | Num -> sprintf "remainder(%s, 1000)" it
  | Str -> sprintf "length(%s)" it
  | Arr -> sprintf "remainder(sum(%s), 1000)" it
  | Box -> sprintf "(sum(%s.xs) + %s.count)" it it
  | _ when depth = 0 || chance 0.1 -> let s = fresh "s" in sprintf "length(((%s: %s) ↦ f\"{%s}\")(%s))" s (name ty) s it
  | _ -> arms env it ty (fun env' ->
      let fresh_ones = List.filter (fun (x, _) -> not (List.mem_assoc x env.names)) env'.names in
      match List.sort_uniq compare fresh_ones with
      | [] -> pick [ "0"; "7" ]
      | all -> String.concat " + " (List.map (fun (x, ty) -> seen { env' with names = [] } (depth - 1) x ty) all))

let helper env called =
  let count = Array.length !types in
  let result = some_type count (pick [ 2; 2; 3 ]) in
  (* Mostly it gets one like the one that it gives, as a state. *)
  let params = (if chance 0.6 then [ result ] else [ some_type count (1 + Random.int 2) ]) @ if chance 0.5 then [ leaf () ] else [] in
  let names = List.map (fun ty -> (fresh "p", ty)) params in
  let env = { env with names = ("n", Num) :: names } in
  let on (x, ty) = if chance 0.5 then x else value env 2 ty in
  let again () = sprintf "%s(%s, n - 1)" called (String.concat ", " (List.map on names)) in
  let last = made env 3 result in
  let body =
    match Random.int 4 with
    | 0 -> sprintf "if n ≤ 0 then %s else %s" last (again ())
    | 1 ->
        (* Not in the last place, so what comes back is looked at, and what it got may be needed behind that. *)
        let y = fresh "y" in
        let more = { env with names = (y, result) :: (y, result) :: env.names } in
        let behind = made more 2 result in
        let behind = if count_in y behind then behind else sprintf "if %s > 40 then %s else %s" (seen { more with names = [ (y, result) ] } 2 y result) behind y in
        sprintf "if n ≤ 0 then %s else\n    %s: %s ← %s\n    %s" last y (name result) (again ()) behind
    | 2 -> sprintf "if %s then %s else if n > 0 then %s else %s" (test env) last (again ()) (made env 2 result)
    | _ -> sprintf "if n > 100 then %s else %s" (again ()) last
  in
  let one (x, ty) = sprintf "%s: %s" x (name ty) in
  (* A parameter that nobody reads is refused. *)
  let unused = List.filter (fun (x, _) -> not (count_in x body)) names in
  let body = List.fold_left (fun body (x, ty) -> sprintf "if %s = 1001 then %s else (%s)" (seen { env with names = [ (x, ty) ] } 1 x ty) (made { env with helpers = [] } 1 result) body) body unused in
  ({ called; params; result }, sprintf "%s(%s, n: I64) → %s ←\n  %s" called (String.concat ", " (List.map one names)) (name result) body)

(* Tests the outer case once and what stands in it twice: the first time an array out of it is written to, the second time something else of it is read. Whoever takes the record
   apart in front of both has to know that there is one. *)
let twice env called =
  let holds (_, names) = List.exists (fun (_, t) -> has_cases t) names in
  let rec found () =
    let ty = if chance 0.5 then (pick env.helpers).result else some_type (Array.length !types) (2 + Random.int 2) in
    let all = patterns 1 ty in
    if List.exists holds all then (ty, all) else found ()
  in
  let ty, all = found () in
  let write (x, ty) =
    match ty with
    | Arr -> sprintf "sum(writtenIn(%s, n))" x
    | Box -> pick [ sprintf "sum(writtenIn(%s.xs, n))" x; sprintf "sum(writtenIn(%s.xs, n)) + %s.count" x x ]
    | ty -> seen { names = []; helpers = [] } 1 x ty
  in
  let read (x, ty) =
    match ty with
    | Arr -> pick [ sprintf "length(%s)" x; sprintf "sum(%s)" x ]
    | Box -> pick [ sprintf "%s.count" x; sprintf "length(%s.word)" x; sprintf "sum(%s.xs)" x; sprintf "sum(writtenIn(%s.xs, 2))" x ]
    | ty -> seen { names = []; helpers = [] } 1 x ty
  in
  let within it ty look more =
    let line (pattern, names) =
      let looked = List.filter (fun _ -> chance 0.8) names in
      let text = String.concat " + " (more @ List.map look looked @ [ string_of_int (Random.int 9) ]) in
      let used pattern (x, _) = if List.mem_assoc x looked then pattern else Str.global_replace (Str.regexp ("\\b" ^ x ^ "\\b")) "_" pattern in
      sprintf "\n        %s → %s" (List.fold_left used pattern names) text
    in
    sprintf "match %s%s" it (String.concat "" (List.map line (with_alternatives (patterns 1 ty))))
  in
  let arm (pattern, names) =
    let cases, others = List.partition (fun (_, t) -> has_cases t) names in
    match cases with
    | [] -> sprintf "\n    %s → %s" pattern (String.concat " + " ("n" :: List.map write others))
    | (it, inner) :: more ->
        let first = fresh "f" in
        let rest = List.map read (more @ others) in
        let again = if chance 0.3 then sprintf "\n      %s2 ← %s" first (within it inner write [ first ]) else "" in
        sprintf "\n    %s →\n      %s ← %s%s\n      %s" pattern first (within it inner write []) again (within it inner read ((if again = "" then first else first ^ "2") :: rest))
  in
  let head = sprintf "%s(v: %s, n: I64) → I64 ← if n > 100 then %s(v, n - 100) else match v" called (name ty) called in
  ({ called; params = [ ty ]; result = Num }, head ^ String.concat "" (List.map arm all))

let func helpers called =
  let env = ref { names = [ ("n", Num) ]; helpers } in
  let line () =
    let ty = if chance 0.8 then (pick helpers).result else leaf () in
    let x = fresh "v" in
    let text =
      match List.filter (fun h -> h.result = ty) helpers with
      | (_ :: _) as all when chance 0.6 -> call !env 2 (pick all)
      (* A loop that goes round with it. *)
      | _ when chance 0.3 -> let a = fresh "a" in sprintf "fold(0..<3, %s, (%s, _) ↦ %s)" (value !env 1 ty) a (let body = value { !env with names = (a, ty) :: (a, ty) :: !env.names } 2 ty in if count a body > 0 then body else a)
      (* Needed whole. *)
      | _ when chance 0.08 -> sprintf "[%s, %s][remainder(n, 2)]" (value !env 1 ty) (value !env 1 ty)
      | _ -> made !env 2 ty
    in
    env := { !env with names = (x, ty) :: !env.names };
    sprintf "  %s: %s ← %s" x (name ty) text
  in
  let lines = List.init (2 + Random.int 4) (fun _ -> line ()) in
  let text = String.concat "\n" lines in
  (* What nobody uses is refused, and what is used is looked at behind that now and then: then somebody still has it. *)
  let ends = List.filter_map (fun (x, ty) -> if x <> "n" && (count x text < 2 || chance 0.4) then Some (if chance 0.3 then x else seen { names = []; helpers = [] } 3 x ty) else None) !env.names in
  let ends = if ends = [] then [ "n" ] else ends in
  let named = List.map (fun e -> let x = fresh "e" in (sprintf "  %s ← %s" x e, sprintf "{%s}" x)) ends in
  sprintf "%s(n: I64) → String ←\n%s\n%s\n  f\"%s\"" called text (String.concat "\n" (List.map fst named)) (String.concat " " (List.map snd named))

let program size =
  make_types ();
  let one i cases = sprintf "type Nt%d ← %s" i (String.concat " | " (List.map (fun (case, parts) -> if parts = [] then case else sprintf "%s(%s)" case (String.concat ", " (List.map name parts))) cases)) in
  let head =
    [ "type Nbox ← ⟨xs: Array I64, word: String, count: I64⟩" ] @ Array.to_list (Array.mapi one !types)
    @ [ "aBox: Nbox ← ⟨xs: [5, 6], word: \"box\", count: 2⟩"; "writtenIn(xs: Array I64, n: I64) → Array I64 ← if n > 3 then writtenIn(xs, n // 2) else getOr(set([..xs, n], 0, n), [])" ]
  in
  let rec helpers i env lines = if i = 10 then (env.helpers, List.rev lines) else let one, line = helper env (sprintf "g%dq" i) in helpers (i + 1) { env with helpers = one :: env.helpers } (line :: lines) in
  let all, lines = helpers 0 { names = []; helpers = [] } [] in
  let both, more = List.split (List.init 5 (fun i -> twice { names = []; helpers = all } (sprintf "t%dq" i))) in
  let lines = lines @ more in
  let names = List.init size (sprintf "h%dq") in
  let cases = List.mapi (fun i f -> sprintf "  \"%d\" → join(map(0..=3, %s), \"/\")" i f) names in
  String.concat "\n\n"
    (head @ lines @ List.map (func (both @ all)) names
    @ [ "one(input: String) → String ← match input\n" ^ String.concat "\n" cases ^ "\n  _ → \"none\""; "main(input: String) → String ← join(map(words(input), one), \"\\n\")\n" ])
