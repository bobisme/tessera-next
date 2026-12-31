open Syntax

(* A short expression in the words of the program, for a repair in a message: length(xs), order.count, (a + b) × 2. *)
let in_words (e : expr) =
  let exception Too_long in
  let rec go (e : expr) =
    let all es = String.concat ", " (List.map go es) in
    match e.e with
    | Name name -> name
    | Member ({ t = TName (typ, []); _ }, name) -> typ ^ "." ^ name
    | Int n -> Int64.to_string n
    | Text text -> quoted text
    | Field (whole, name) -> front whole ^ "." ^ name
    | Part (whole, i) -> Printf.sprintf "%s.%d" (match whole.e with Part _ -> "(" ^ go whole ^ ")" | _ -> front whole) i
    | Index (whole, i) -> Printf.sprintf "%s[%s]" (front whole) (go i)
    | Call (f, arguments) -> Printf.sprintf "%s(%s)" (go f) (all arguments)
    | Each (list, read) -> front list ^ "[]" ^ go read
    | Reads read -> go read
    | It -> "" (* only what is read from it has words *)
    | Try value -> front value ^ "?"
    | Arithmetic (op, a, b) -> Printf.sprintf "%s %s %s" (side a) (match op with FloorDiv -> "//" | op -> operator op) (side b)
    | Range (a, b, closed) -> go a ^ (if closed then "..=" else "..<") ^ go b
    | _ -> raise Too_long
  and side e = match e.e with Arithmetic _ | Range _ -> "(" ^ go e ^ ")" | _ -> go e
  (* In front of a dot, an index or a ?, which bind closer than any sign. *)
  and front e = match e.e with Each _ -> "(" ^ go e ^ ")" | _ -> side e in
  match go e with text when String.length text <= 60 -> text | _ | (exception Too_long) -> "…"
