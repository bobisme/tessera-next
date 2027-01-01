(* A table for texts that are long and mostly tell themselves apart by where they begin or end, as the names of functions do: List.map<Report,String>#12. Three words of a text make its
   hash; with the whole of it, as in Hashtbl, that was half of what it cost to look a function up. *)

include Stdlib.Hashtbl.Make (struct
  type t = string

  let equal (a : t) (b : t) = a == b || String.equal a b

  let hash text =
    let n = String.length text in
    let word at = Int64.to_int (String.get_int64_ne text at) in
    let mixed x = let x = x * 0x2E3779B185EBCA87 in x lxor (x lsr 32) in
    let words = if n >= 8 then mixed (mixed (word 0 + n) + word ((n - 8) / 2)) + word (n - 8) else String.fold_left (fun x c -> (x * 256) + Char.code c) n text in
    mixed words land max_int
end)
