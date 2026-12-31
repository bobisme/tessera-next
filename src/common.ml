(* What the written program and the checked one have in common: lengths and limits, operators, parts of names. The evaluator needs this and place.ml, and nothing of
   the written program: so an edit of syntax.ml leaves what the tests keep of it (see test/results.ml). *)

open Place

(* 2 × n + 1: each name with how often it is taken, and 1. *)
type amount = { names : (string * int64 * pos) list; plus : int64 }

(* What stands in the brackets of a type. Both ends of a range belong to it, so ..<n goes up to n - 1. *)
type size = Any (* _ *) | Exactly of amount | Between of amount * amount option

(* A length or limit in a type, as somebody wrote it at `sat`. `title`: the name that the type has there, or "". *)
type sized = { size : size; swords : string; title : string; sat : pos }

(* n × (m + 1), if n × m stands there. *)
let times n amount = { names = List.map (fun (name, k, at) -> (name, Int64.mul n k, at)) amount.names; plus = Int64.mul n amount.plus }

(* The same with this amount in place of the name. *)
let with_amount name (amount : amount) size =
  let inside (a : amount) =
    let one found (other, k, at) =
      let part = if other = name then times k amount else { names = [ (other, k, at) ]; plus = 0L } in
      let add names (m, k, at) = if List.exists (fun (n, _, _) -> n = m) names then List.map (fun (n, j, at) -> (n, (if n = m then Int64.add j k else j), at)) names else names @ [ (m, k, at) ] in
      { names = List.filter (fun (_, k, _) -> k <> 0L) (List.fold_left add found.names part.names); plus = Int64.add found.plus part.plus }
    in
    List.fold_left one { names = []; plus = a.plus } a.names
  in
  match size with Any -> Any | Exactly a -> Exactly (inside a) | Between (low, high) -> Between (inside low, Option.map inside high)

(* All lengths and limits in a type: its own one, and those of the types inside of it, each with the number of that type: 0 for the a of Option a, 1 for the second part of
   a tuple. Only those that say something stand in `inside`. *)
type limits = { own : sized option; inside : (int * limits) list }

let unlimited = { own = None; inside = [] }
let rec all_sized limits = Option.to_list limits.own @ List.concat_map (fun (_, limits) -> all_sized limits) limits.inside
let says_nothing limits = List.for_all (fun one -> one.size = Any) (all_sized limits)
let rec change_sizes f limits = { own = Option.map f limits.own; inside = List.map (fun (i, limits) -> (i, change_sizes f limits)) limits.inside }

(* As it stands between the brackets of a type. *)
let words_of_size size =
  let amount (a : amount) =
    let one (name, k, _) = if Int64.abs k = 1L then name else Printf.sprintf "%Ld × %s" (Int64.abs k) name in
    let add text (((_, k, _) as part)) = if text = "" then (if k < 0L then "-" else "") ^ one part else text ^ (if k < 0L then " - " else " + ") ^ one part in
    let text = List.fold_left add "" a.names in
    if text = "" then Int64.to_string a.plus else if a.plus = 0L then text else Printf.sprintf "%s %s %Ld" text (if a.plus < 0L then "-" else "+") (Int64.abs a.plus)
  in
  match size with
  | Any -> "_"
  | Exactly a -> amount a
  | Between (low, None) -> amount low ^ ".."
  | Between (low, Some high) when high.names <> [] -> amount low ^ "..<" ^ amount { high with plus = Int64.succ high.plus }
  | Between (low, Some high) -> amount low ^ "..=" ^ amount high

type compare = Eq | Ne | Lt | Le | Gt | Ge
type arithmetic = Add | Sub | Mul | Div | FloorDiv

(* Library types without a rule, whose fields the guide names. A program reads them, and makes such a value with a function. *)
let is_readable name = List.mem name [ "csv.CsvError"; "csv.Row"; "csv.RowOf"; "fs.Info"; "http.Request"; "process.Command"; "process.Output" ]

(* The modules of the library that are built so far. *)
let modules = [ "cli"; "csv"; "date"; "env"; "fs"; "hash"; "http"; "io"; "process"; "random"; "task"; "time" ]

(* What stands in front of every file and every module of the library: self.report.total, std.fs.readText. Nothing else is called like that. *)
let is_root name = name = "self" || name = "std"
let in_root name = String.starts_with ~prefix:"self." name || String.starts_with ~prefix:"std." name

(* fs.readText or std.fs.readText: the module, or "" if there is none, and the name in it. *)
let split_name name =
  let dot = String.index_opt name '.' in
  match if in_root name then String.index_from_opt name (Option.get dot + 1) '.' else dot with
  | Some i -> (String.sub name 0 i, String.sub name (i + 1) (String.length name - i - 1))
  | None -> ("", name)

(* Of a type or a case, also with a module in front. *)
let is_upper_name name =
  let _, own = split_name name in
  own <> "" && own.[0] >= 'A' && own.[0] <= 'Z'

(* What stands below a type without a name of its own, such as f"{Cents(n)}" ← …, is a function too, Money."". No program can write such a
   name, and other files need no pub: it counts wherever a value of the type is. *)
let own_look = "\"\""

(* Money.+, and Money.…× for (k: I64) × Cents(a), where only the right side is a Money. No / in it, which stands behind the name of a file. *)
let operator = function Add -> "+" | Sub -> "-" | Mul -> "×" | Div -> "÷" | FloorDiv -> "÷÷"
let from_right name = "…" ^ name
let own_negative = "-x"
let is_unnamed name = name <> "" && not ((name.[0] >= 'a' && name.[0] <= 'z') || name.[0] = '_')
