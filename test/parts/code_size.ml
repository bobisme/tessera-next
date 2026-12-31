(* What the machine code of a program must not have: the same twice, or what is proven. *)

open Tessera
open Harness

(* first gives its array away in the last place, so second has to take it over, and then third as well: else second would have to drop it behind the call, and each round
   would leave something on the stack. *)
let handed_on () =
  let text =
    "first(n: I64) → I64 ← if n = 0 then 0 else second([n, 1], n)\n\
     second(xs: Array I64, n: I64) → I64 ← if n = 77 then third(xs, n) else third(xs, n + 0 × length(xs))\n\
     third(xs: Array I64, n: I64) → I64 ← if xs[0] < 0 then 0 else first(n - xs[1])\n\
     main(input: String) → String ← f\"{first(length(input))}\"\n"
  in
  match mistakes "p.tes" text with
  | Error found -> check "handed on" ~got:found ~wanted:"a good program"
  | Ok program ->
      let second = List.find (fun (f : Core.func) -> f.name = "second") (fst (Lower.run program)) in
      check "what is handed on in the last place is taken over by all" ~got:(string_of_bool (List.length (Str.split_delim (Str.regexp_string "drop") (Core.print second)) > 1)) ~wanted:"false"

(* minBy calls its function in two places. If that stood in both, each level would double the code. *)
let calls_in_two_places () =
  let rec nested n = if n = 0 then "x0" else Printf.sprintf "getOr(minBy(xs, x%d ↦ x%d + %s), 0)" n n (nested (n - 1)) in
  let size n =
    match mistakes "p.tes" (Printf.sprintf "f(xs: Array I64, x0: I64) → I64 ← %s\nmain(input: String) → String ← f\"{f([1, 2], length(input))}\"\n" (nested n)) with
    | Error found -> check "minBy in minBy" ~got:found ~wanted:"a good program"; 0
    | Ok program -> String.length (Clif.program (Lower.run program))
  in
  let small = size 2 and large = size 8 in
  check "minBy in minBy: the code does not double at each level" ~got:(string_of_bool (large < 5 * small)) ~wanted:"true"

(* An arm that reads one field must not say what becomes of all others: with 1,000 fields that was 60 MB of text for Cranelift (bn-s255). *)
let one_field_for_each_arm () =
  let size n =
    let all sep one = String.concat sep (List.init n one) in
    let text =
      Printf.sprintf "type R ← ⟨%s⟩\nget(r: R, name: String) → String ← match name\n%s  _ → name\nmain(input: String) → String ← get(⟨%s⟩, input)\n"
        (all ", " (Printf.sprintf "f%d: String")) (all "" (fun i -> Printf.sprintf "  \"f%d\" → r.f%d\n" i i)) (all ", " (fun i -> Printf.sprintf "f%d: f\"{input}%d\"" i i))
    in
    match mistakes "p.tes" text with
    | Error found -> check "a field for each arm" ~got:found ~wanted:"a good program"; 0
    | Ok program -> String.length (Clif.program (Lower.run program))
  in
  let small = size 50 and large = size 200 in
  check "a field for each arm: the code grows with the fields, not with their square" ~got:(string_of_bool (large < 5 * small)) ~wanted:"true"

(* What is proven costs nothing when the program runs: no check, and no array that has to stay for one. *)
let proven_lengths () =
  let text = Build.read_file "files/proven_lengths.tes" in
  let code text = match mistakes "p.tes" text with Ok program -> Clif.program (Lower.run program) | Error found -> failwith found in
  let without = Made.without_lengths text in
  check "a length or limit in a type does not change the code" ~got:(Printf.sprintf "%b %b" (without <> text) (code text = code without)) ~wanted:"true true"

let () = part __FILE__ ~side:"stops" (fun () -> proven_lengths (); calls_in_two_places (); handed_on (); one_field_for_each_arm ())
