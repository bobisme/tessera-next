(* For messages about a name that nobody knows. *)

(* How many letters have to change to get from one to the other. *)
let distance a b =
  let a = Letters.runes a and b = Letters.runes b in
  let row = ref (Array.init (Array.length b + 1) Fun.id) in
  Array.iteri
    (fun i x ->
      let next = Array.make (Array.length b + 1) (i + 1) in
      Array.iteri (fun j y -> next.(j + 1) <- min (min next.(j) !row.(j + 1) + 1) (!row.(j) + if x = y then 0 else 1)) b;
      row := next)
    a;
  !row.(Array.length b)

(* The one that is meant most likely, if one is near enough. *)
let of_ name all =
  let near = List.filter (fun one -> distance name one <= max 1 ((String.length name + 2) / 3)) all in
  match List.stable_sort (fun a b -> compare (distance name a) (distance name b)) near with one :: _ -> Some one | [] -> None
