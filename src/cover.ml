(* Does a match cover every case? If not, an example of what is missing.

   The usual way (Maranget, "Warnings for pattern matching"): look at the first column, split it into the kinds of values
   that the patterns tell apart, and go on with the parts of each kind. *)

open Types
open Typed

type kind =
  | KCase of int
  | KLater (* a case that a type of the library may get one day *)
  | KProduct
  | KBetween of int64 * int64
  | KText of string option (* None: any other text *)
  | KLength of int * int option (* Some front: this length or a longer one, with so many parts in front of the others *)

let any ty = { p = PAny; pty = ty }

let rec repeat n x = if n <= 0 then [] else x :: repeat (n - 1) x

let rec flatten pattern = match pattern.p with POr parts -> List.concat_map flatten parts | _ -> [ pattern ]

(* A row for each alternative in its first place. Nearly always there are none, and then nothing is made. *)
let one_by_one rows =
  let has_some = function { p = POr _; _ } :: _ -> true | _ -> false in
  if List.exists has_some rows then List.concat_map (fun row -> if has_some row then List.map (fun first -> first :: List.tl row) (flatten (List.hd row)) else [ row ]) rows
  else rows

(* Those of the last types of which `kinds` was asked, while one match is looked at: they come again with each step. Only those that no pattern changes. *)
let last_kinds : (ty * (kind * ty list) list) list ref = ref []

(* The kinds of values of this type, each with the types of its parts. The patterns are no alternatives. *)
let rec kinds ~grows table ty patterns =
  match List.assq_opt ty !last_kinds with
  | Some found -> found
  | None ->
      let found = kinds_of ~grows table ty patterns in
      (match look ty with
      | Con (("I64" | "Rune" | "String" | "Array"), _) -> ()
      | _ -> last_kinds := (ty, found) :: List.filteri (fun i _ -> i < 7) !last_kinds);
      found

and kinds_of ~grows table ty patterns =
  let numbers low high =
    let starts =
      List.concat_map
        (fun pattern ->
          let ends a b = a :: (if b < high then [ Int64.succ b ] else []) in
          match pattern.p with PInt n -> ends n n | PRange (a, b) -> ends a b | _ -> [])
        patterns
    in
    let rec go = function
      | a :: (b :: _ as rest) -> (KBetween (a, Int64.pred b), []) :: go rest
      | [ a ] -> [ (KBetween (a, high), []) ]
      | [] -> []
    in
    go (List.sort_uniq Int64.compare (low :: List.filter (fun n -> n > low) starts))
  in
  match look ty with
  | Con ("Bool", _) -> [ (KCase 0, []); (KCase 1, []) ]
  | Con ("I64", _) -> numbers Int64.min_int Int64.max_int
  | Con ("Rune", _) -> numbers 0L 0x10FFFFL
  | Con ("String", _) ->
      let texts = List.filter_map (fun pattern -> match pattern.p with PText t -> Some t | _ -> None) patterns in
      List.map (fun t -> (KText (Some t), [])) (List.sort_uniq compare texts) @ [ (KText None, []) ]
  | Con ("Array", [ item ]) ->
      let size pattern = match pattern.p with PArray (a, _, b) -> List.length a + List.length b | _ -> 0 in
      let most count = List.fold_left (fun n pattern -> max n (count pattern)) 0 patterns in
      let front = most (fun pattern -> match pattern.p with PArray (a, Some _, _) -> List.length a | _ -> 0) in
      let back = most (fun pattern -> match pattern.p with PArray (_, Some _, b) -> List.length b | _ -> 0) in
      (* From here on no place is counted from the front by one line and from the end by another: [_, true, ..] and [.., false, _]. *)
      let longest = max (most size + 1) (front + back) in
      List.init (longest + 1) (fun n -> (KLength (n, if n = longest then Some (n - back) else None), repeat n item))
  | Con (name, parts) -> (
      match shape table name parts with
      | Cases cases -> List.mapi (fun tag (_, parts) -> (KCase tag, parts)) cases @ if grows name then [ (KLater, []) ] else []
      | Record fields -> [ (KProduct, List.map snd fields) ]
      | Basic -> [ (KProduct, []) ])
  | Tuple parts -> [ (KProduct, parts) ]
  | _ -> [ (KProduct, []) ]

(* The patterns for the parts, if this pattern fits values of this kind. *)
let specialize kind parts pattern =
  let fits test = if test then Some [] else None in
  match (pattern.p, kind) with
  | (PAny | PName _), _ -> Some (List.map any parts)
  | PCase (tag, inner), KCase wanted -> if tag = wanted then Some inner else None
  | PProduct inner, KProduct -> Some inner
  | PInt n, KBetween (a, b) -> fits (n = a && n = b)
  | PRange (low, high), KBetween (a, b) -> fits (low <= a && b <= high)
  | PText t, KText wanted -> fits (Some t = wanted)
  | PArray (before, rest, after), KLength (n, more) ->
      let size = List.length before + List.length after in
      if size = n && (more = None || rest <> None) then Some (before @ after)
      else if size < n && rest <> None then Some (before @ List.filteri (fun i _ -> i < n - size) (List.map any parts) @ after)
      else None
  | _ -> None

let describe ~name table ty kind parts =
  let inside = function [] -> "" | parts -> "(" ^ String.concat ", " parts ^ ")" in
  match kind with
  | KBetween (a, b) when look ty = rune -> (
      match List.find_opt (fun n -> a <= n && n <= b) [ max a 32L; 10L; 9L; 13L; 0L ] with
      | Some 0L -> "'\\0'"
      | Some n -> Syntax.quoted ~mark:'\'' (Syntax.utf8 (Int64.to_int n))
      | None -> "any other character")
  | KBetween (a, b) -> if a = Int64.min_int then Int64.to_string b else Int64.to_string a
  | KLater -> Printf.sprintf "_ for the cases that %s may get later" (show ty)
  | KText (Some t) -> Syntax.quoted t
  | KText None -> "any other text"
  | KLength (_, None) -> "[" ^ String.concat ", " parts ^ "]"
  | KLength (_, Some front) -> "[" ^ String.concat ", " (List.filteri (fun i _ -> i < front) parts @ (".." :: List.filteri (fun i _ -> i >= front) parts)) ^ "]"
  | KCase tag -> (
      match look ty with
      | Con ("Bool", _) -> if tag = 1 then "true" else "false"
      | Con (type_name, arguments) -> (
          match (shape table type_name arguments, parts) with
          | Cases cases, [ "_" ] when is_kinds type_name -> (
              match List.nth cases tag with
              | _, [ Con (kind, []) ] -> "_ for " ^ name "type" kind (plain kind)
              | kind, _ -> "_ for " ^ plain kind)
          | Cases _, [ one ] when is_kinds type_name -> one
          | Cases cases, _ -> name "case" type_name (fst (List.nth cases tag)) ^ inside parts
          | _ -> "_")
      | _ -> "_")
  | KProduct -> (
      match look ty with
      | Con (name, arguments) -> (
          match shape table name arguments with
          | Record fields -> "⟨" ^ String.concat ", " (List.map2 (fun (field, _) part -> field ^ ": " ^ part) fields parts) ^ "⟩"
          | _ -> "_")
      | Tuple _ -> inside parts
      | _ -> "_")

(* Alternatives in many places of one line can take time without end. *)
exception Too_long

let steps = ref 0
let most_steps = ref 3_000_000

(* One value for each column that no row fits. *)
let rec missing ~grows ~name table types rows =
  let missing = missing ~grows ~name in
  let fits_all = List.for_all (fun pattern -> match pattern.p with PAny | PName _ -> true | _ -> false) in
  match types with
  | [] -> if rows = [] then Some [] else None
  | _ when List.exists fits_all rows -> None
  | ty :: others ->
      let rows = one_by_one rows in
      let column = List.map List.hd rows in
      steps := !steps + 1 + List.length rows;
      if !steps > !most_steps then raise Too_long;
      if fits_all column then
        Option.map (fun rest -> "_" :: rest) (missing table others (List.map List.tl rows))
      else
        List.find_map
          (fun (kind, parts) ->
            let rows =
              List.filter_map
                (fun row -> Option.map (fun inner -> inner @ List.tl row) (specialize kind parts (List.hd row)))
                rows
            in
            let split found =
              let n = List.length parts in
              let mine = List.filteri (fun i _ -> i < n) found and rest = List.filteri (fun i _ -> i >= n) found in
              describe ~name table ty kind mine :: rest
            in
            Option.map split (missing table (parts @ others) rows))
          (kinds ~grows table ty column)

(* Is there a value that `pattern` fits, and none of `above`? *)
let is_reached ~grows table ty above pattern =
  let is_any pattern = match pattern.p with PAny | PName _ -> true | _ -> false in
  let rec go types rows wanted =
    match (types, wanted) with
    | ty :: others, first :: more ->
        let rows = one_by_one rows in
        steps := !steps + 1 + List.length rows;
        if !steps > !most_steps then raise Too_long;
        if is_any first && List.for_all (fun row -> is_any (List.hd row)) rows then go others (List.map List.tl rows) more
        else
          let inside kind parts row = Option.map (fun inner -> inner @ List.tl row) (specialize kind parts (List.hd row)) in
          let kinds = kinds ~grows table ty (flatten first @ List.map List.hd rows) in
          let reaches first (kind, parts) =
            match inside kind parts (first :: more) with Some wanted -> go (parts @ others) (List.filter_map (inside kind parts) rows) wanted | None -> false
          in
          List.exists (fun first -> List.exists (reaches first) kinds) (flatten first)
    | _ -> rows = []
  in
  steps := 0;
  last_kinds := [];
  try go [ ty ] (List.map (fun pattern -> [ pattern ]) above) [ pattern ] with Too_long -> true

(* `grows`: may this type get new cases later? `name`: how this file writes a type, or a case of one. *)
let check ~grows ~name table pos ty patterns =
  steps := 0;
  last_kinds := [];
  match missing ~grows ~name table [ ty ] (List.map (fun pattern -> [ pattern ]) patterns) with
  | Some (example :: _) -> Syntax.error pos "this does not cover every case, such as %s" example
  | _ -> ()
  | exception Too_long -> Syntax.error pos "there are too many alternatives here to find out whether they cover every case; end it with _ → …, split it, or take fewer in one line"
