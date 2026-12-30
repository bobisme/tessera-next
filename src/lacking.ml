(* A function stops for inputs that its signature allows (tried.ml). Which `requires` is missing? Simple conditions about one or two parameters, looked at with the
   inputs that were tried: one that is false for all that stopped, and true for those that gave a result. Nothing here knows what the function means, so this
   is only a proposal, and the next run looks at it like at any other `requires`. *)

open Types
open Typed

(* What a condition can be about: a parameter, or a field of one. *)
type about = { words : string; kind : kind; find : Eval.value list -> Eval.value }
and kind = Number | Float | Items | Grid | Text

type condition = { says : string; is_true : Eval.value list -> bool }

let abouts program (f : func) params =
  let kind ty =
    match look ty with
    | Con ("I64", _) -> Some Number
    | Con ("F64", _) -> Some Float
    | Con ("String", _) -> Some Text
    | Con ("Array", [ item ]) -> Some (match look item with Con ("Array", _) -> Grid | _ -> Items)
    | _ -> None
  in
  let one words ty find = match kind ty with Some kind -> [ { words; kind; find } ] | None -> [] in
  let part find i input = match find input with Eval.P parts -> List.nth parts i | _ -> raise Not_found in
  let of_param i ((pattern : pattern), ty) =
    let find input = List.nth input i in
    match pattern.p with
    | PName own -> (
        let name = List.hd (String.split_on_char '.' own) in
        one name ty find
        @
        match look ty with
        | Con (key, arguments) when Hashtbl.mem program.types key && not (is_opaque program.types key) -> (
            match shape program.types key arguments with
            | Record fields -> List.concat (List.mapi (fun i (field, ty) -> one (name ^ "." ^ field_text field) ty (part find i)) fields)
            | _ -> [])
        | _ -> [])
    | PProduct parts -> List.concat (List.mapi (fun i (p : pattern) -> match p.p with PName own -> one (List.hd (String.split_on_char '.' own)) p.pty (part find i) | _ -> []) parts)
    | _ -> []
  in
  List.take 8 (List.concat (List.mapi of_param (List.map2 (fun (pattern, _) ty -> (pattern, ty)) f.params params)))

let number = function Eval.I n -> n | _ -> raise Not_found
let items = function Eval.A items -> items | _ -> raise Not_found
let length value = Int64.of_int (Array.length (items value))

let of_one ~row a =
  let make format is_true = { says = Printf.sprintf format a.words; is_true = (fun input -> is_true (a.find input)) } in
  let has_some = make "length(%s) > 0" (function Eval.S text -> text <> "" | value -> length value > 0L) in
  match a.kind with
  | Number -> [ make "%s ≠ 0" (fun n -> number n <> 0L); make "%s ≥ 0" (fun n -> number n >= 0L); make "%s > 0" (fun n -> number n > 0L) ]
  | Float ->
      let float = function Eval.F x -> x | _ -> raise Not_found in
      [ make "%s ≠ 0.0" (fun x -> float x <> 0.0); make "%s ≥ 0.0" (fun x -> float x >= 0.0); make "%s > 0.0" (fun x -> float x > 0.0) ]
  | Text -> [ has_some ]
  | Items -> [ has_some; make "length(%s) > 1" (fun xs -> length xs > 1L); make "length(%s) > 2" (fun xs -> length xs > 2L) ]
  | Grid ->
      let rows is_true grid = let all = items grid in Array.for_all (fun row -> is_true all (length row)) all in
      [
        has_some;
        { (make "%s" (rows (fun all n -> n = length all.(0)))) with says = Printf.sprintf "all(%s, %s ↦ length(%s) = length(%s[0]))" a.words row row a.words };
        { (make "%s" (rows (fun _ n -> n > 0L))) with says = Printf.sprintf "all(%s, %s ↦ length(%s) > 0)" a.words row row };
      ]

let of_two ~row a b =
  let make format is_true = { says = Printf.sprintf format a.words b.words; is_true = (fun input -> is_true (a.find input) (b.find input)) } in
  match (a.kind, b.kind) with
  | Number, (Items | Grid) ->
      let at format is_true = make format (fun n xs -> is_true (number n) (length xs)) in
      [
        at "%s < length(%s)" (fun n most -> n < most); at "%s ≤ length(%s)" (fun n most -> n <= most);
        at "0 ≤ %s < length(%s)" (fun n most -> 0L <= n && n < most); at "0 ≤ %s ≤ length(%s)" (fun n most -> 0L <= n && n <= most);
        at "1 ≤ %s ≤ length(%s)" (fun n most -> 1L <= n && n <= most);
      ]
  | Number, Number -> [ make "%s ≤ %s" (fun n m -> number n <= number m); make "%s < %s" (fun n m -> number n < number m) ]
  | (Items | Grid), (Items | Grid) ->
      let same = if a.words < b.words then [ make "length(%s) = length(%s)" (fun xs ys -> length xs = length ys) ] else [] in
      let rows = if a.kind = Grid && b.kind = Items then [ { (make "%s%s" (fun grid xs -> Array.for_all (fun row -> length row = length xs) (items grid))) with says = Printf.sprintf "all(%s, %s ↦ length(%s) = length(%s))" a.words row row b.words } ] else [] in
      same @ rows @ [ make "length(%s) ≤ length(%s)" (fun xs ys -> length xs <= length ys) ]
  | _ -> []

let is_true condition input = try condition.is_true input with Not_found | Invalid_argument _ | Failure _ -> false

(* Up to three that together refuse all that stopped, and nothing that gave a result. Without the last part it proposed nonsense: land.leveling < columns, for a
   quarter of the functions without a good answer (bn-2u9z). None: nothing simple fits. *)
let proposal program (f : func) params ~stopped ~ended =
  let abouts = abouts program f params in
  (* A name that has no value here, or the condition does not compile. *)
  let has name table = Hashtbl.fold (fun id _ found -> found || snd (split_file id) = name) table false in
  (* The names of lengths, as in Array I64 [n], stand only in the words of the conditions that are made of them. *)
  let stands_in name words = List.mem name (String.split_on_char ' ' (String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') then c else ' ') words)) in
  let is_taken name =
    List.exists (fun (pattern, _) -> List.exists (fun (own, _) -> List.hd (String.split_on_char '.' own) = name) (bound pattern)) f.params || has name program.constants || has name program.functions
    || List.exists (fun (c : Typed.condition) -> stands_in name c.words || match c.limit with Some limit -> stands_in name limit.wants | None -> false) f.requires
  in
  let row = Option.value (List.find_opt (fun name -> not (is_taken name)) [ "row"; "line"; "one"; "items" ]) ~default:"anyRow" in
  let two = List.concat_map (fun a -> List.concat_map (fun b -> if a == b then [] else of_two ~row a b) abouts) abouts in
  let good = List.filter (fun one -> List.for_all (is_true one) ended) (List.concat_map (of_one ~row) abouts @ two) in
  (* The one that refuses most of what is left; of two alike the first, which is the shorter one. *)
  let rec cover chosen left =
    if left = [] then Some (List.rev_map (fun one -> one.says) chosen)
    else if List.length chosen = 3 then None
    else
      let count one = List.length (List.filter (fun input -> not (is_true one input)) left) in
      let better best one = let n = count one in match best with Some (_, most) when most >= n -> best | _ -> if n > 0 then Some (one, n) else best in
      match List.fold_left better None good with Some (one, _) -> cover (one :: chosen) (List.filter (is_true one) left) | None -> None
  in
  if ended = [] || stopped = [] || has "length" program.functions || has "all" program.functions then None else cover [] stopped
