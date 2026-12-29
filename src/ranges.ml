(* 0..<n and 1..=n. A range is an array, made by one of these two functions of the library. But one that goes straight into a function that only
   goes through its first argument, such as map, fold or the lines of a for, need not be made: two numbers say all of it, the first one and how
   many there are. lower.ml makes a copy of such a function for them, and eval.ml has a value for them, so 1..=1000000000 is no problem. *)

open Typed

let below = "Array.range"
let through = "Array.through"

let ends (e : expr) = match e.e with Call ({ e = Global (id, _); _ }, [ low; high ]) when id = below || id = through -> Some (id, low, high) | _ -> None

(* How many numbers there are: these functions stop if an I64 cannot say it. *)
let count id = if id = below then "I64.countBelow" else "I64.countThrough"

(* What two numbers answer without any going through. *)
let is_known id = id = "Array.length" || id = "Array.sum" || id = "Array.contains"

(* Does this function of the library ask its first argument only for its length and for single items, itself or in others like it? *)
let goes_through functions =
  let known = Hashtbl.create 32 and believed = ref [] in
  let rec ask id =
    match Hashtbl.find_opt known id with
    | Some found -> found
    | None ->
        (* True for one that calls itself, as long as nothing else speaks against it. If something does, nobody who believed it may keep that. *)
        let before = !believed in
        Hashtbl.replace known id true;
        believed := id :: before;
        let found =
          match Hashtbl.find_opt functions id with
          | Some ({ params = ({ p = PName xs; _ }, _) :: _; requires = []; validates = []; ensures = []; body = Some _; _ } as f) when f.at.file = "library" -> only_reads xs (Option.get (the_body f))
          | _ -> false
        in
        if not found then (
          let rec forget all = if all != before then match all with one :: rest -> Hashtbl.remove known one; forget rest | [] -> () in
          forget !believed;
          believed := before;
          Hashtbl.replace known id false);
        found
  and only_reads xs (e : expr) =
    match e.e with
    | Local own -> own <> xs
    | Call ({ e = Global (id, _); _ }, { e = Local own; _ } :: rest) when own = xs -> (id = "Array.length" || ask id) && List.for_all (only_reads xs) rest
    | Index ({ e = Local own; _ }, i) when own = xs -> only_reads xs i
    (* A lambda would have to take it along. *)
    | Lambda _ | Itself _ -> places_of xs e = []
    | _ -> List.for_all (only_reads xs) (children e)
  in
  ask
