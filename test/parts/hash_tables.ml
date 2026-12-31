(* The tables of the compiler. *)

open Tessera
open Harness

(* Only two keys with the same hash are compared, and there hardly are such in a program: so this asks directly. *)
let tables () =
  let lengths = [ 0; 1; 7; 8; 9; 15; 16; 17; 40 ] in
  let changed text i = String.mapi (fun k c -> if k = i then Char.chr (Char.code c lxor 1) else c) text in
  let around n = let text = String.make n 'a' in text :: String.make n '\000' :: List.filter_map (fun i -> if i >= 0 && i < n then Some (changed text i) else None) [ 0; n / 2; n - 1 ] in
  let texts = List.concat_map around lengths in
  let wrong keys = List.concat_map (fun a -> List.filter_map (fun b -> if Hashtbl.equal a b = (compare a b = 0) then None else Some (a, b)) keys) keys in
  (* Texts of their own, not the same ones: those are equal before anybody asks. *)
  let again = List.map (fun text -> Bytes.to_string (Bytes.of_string text)) texts in
  check "two texts as keys" ~got:(String.concat ", " (List.map (fun (a, b) -> Printf.sprintf "%S and %S" a b) (wrong (texts @ again)))) ~wanted:"";
  let mixed = [ `Text "a"; `Pair ("a", 1); `Pair (String.make 1 'a', 1); `Pair ("a", 2); `Pair ("b", 1); `None; `Real 1.0; `Real 2.0; `Many [ 1; 2 ]; `Many [ 1; 3 ]; `Many [] ] in
  check "other keys" ~got:(string_of_int (List.length (wrong mixed))) ~wanted:"0";
  check "a text and what is none" ~got:(string_of_bool (Hashtbl.equal (Obj.repr "a") (Obj.repr 1) || Hashtbl.equal (Obj.repr "a") (Obj.repr ("a", 1)))) ~wanted:"false";
  (* Tables of variables against those of the standard library: the same steps, by chance, with few keys, so that many meet. *)
  let steps seed =
    let random = Random.State.make [| seed |] in
    let ours = Numbered.create 16 and theirs = Stdlib.Hashtbl.create 16 in
    let keys = Array.init 60 (fun i -> match i mod 4 with 0 -> i | 1 -> 1024 * i | 2 -> -i | _ -> max_int - i) in
    let step n =
      let key = keys.(Random.State.int random 60) in
      (match Random.State.int random 5 with
      | 0 | 1 -> Numbered.add ours key n; Stdlib.Hashtbl.add theirs key n
      | 2 -> Numbered.replace ours key n; Stdlib.Hashtbl.replace theirs key n
      | 3 -> Numbered.remove ours key; Stdlib.Hashtbl.remove theirs key
      | _ -> if n mod 97 = 0 then (Numbered.reset ours; Stdlib.Hashtbl.reset theirs));
      let all = ref [] in
      Numbered.iter (fun key n -> all := (key, n) :: !all) ours;
      Numbered.find_all ours key = Stdlib.Hashtbl.find_all theirs key
      && Numbered.find_opt ours key = Stdlib.Hashtbl.find_opt theirs key
      && Numbered.mem ours key = Stdlib.Hashtbl.mem theirs key
      && Numbered.length ours = Stdlib.Hashtbl.length theirs
      && List.sort compare !all = List.sort compare (List.of_seq (Stdlib.Hashtbl.to_seq theirs))
    in
    List.for_all step (List.init 300 Fun.id)
  in
  check "tables of variables" ~got:(string_of_bool (List.for_all steps [ 1; 2; 3 ])) ~wanted:"true"

(* Tables and their copies, which share cells, against those of the standard library: also the order of the items. *)
let copies () =
  let steps seed =
    let random = Random.State.make [| seed |] in
    let tables = Array.init 4 (fun _ -> (Hashtbl.create 16, Stdlib.Hashtbl.create 16)) in
    let key () = "key " ^ string_of_int (Random.State.int random 90) in
    let same (ours, theirs) =
      List.of_seq (Hashtbl.to_seq ours) = List.of_seq (Stdlib.Hashtbl.to_seq theirs)
      && Hashtbl.length ours = Stdlib.Hashtbl.length theirs
      && let key = key () in Hashtbl.find_all ours key = Stdlib.Hashtbl.find_all theirs key && Hashtbl.find_opt ours key = Stdlib.Hashtbl.find_opt theirs key
    in
    let step n =
      let at = Random.State.int random 4 and key = key () in
      let ours, theirs = tables.(at) in
      (match Random.State.int random 40 with
      | 0 | 1 -> tables.(Random.State.int random 4) <- (Hashtbl.copy ours, Stdlib.Hashtbl.copy theirs)
      | 2 when n mod 5 = 0 -> Hashtbl.reset ours; Stdlib.Hashtbl.reset theirs
      | k when k < 16 -> Hashtbl.add ours key n; Stdlib.Hashtbl.add theirs key n
      | k when k < 28 -> Hashtbl.replace ours key n; Stdlib.Hashtbl.replace theirs key n
      | _ -> Hashtbl.remove ours key; Stdlib.Hashtbl.remove theirs key);
      n mod 12 > 0 || Array.for_all same tables
    in
    List.for_all step (List.init 600 Fun.id)
  in
  check "copies of tables" ~got:(String.concat " " (List.map (fun seed -> string_of_bool (steps seed)) [ 1; 2; 3 ])) ~wanted:"true true true"

(* A table of 1024 places. By chance 1000 names would stand in 640 of them. *)
let names_apart () =
  let places name = List.length (List.sort_uniq compare (List.init 1000 (fun i -> Eval.hash_of_name (name i) land 1023))) in
  let forms = [ Printf.sprintf "step%04d"; Printf.sprintf "of_the_same_%04d"; Printf.sprintf "f%04d_of_the_same"; Printf.sprintf "f%d" ] in
  check "names that are alike have places of their own" ~got:(String.concat " " (List.map (fun form -> string_of_bool (places form > 400)) forms)) ~wanted:"true true true true"

(* src/asked.ml lives by this: whatever somebody asks a table tells its listener, by the key or as a question for all of it. Not what is written, nor what a copy is asked. *)
let heard () =
  let t : (string, int) Hashtbl.t = Hashtbl.create 4 and said = ref [] in
  Hashtbl.replace t "a" 1;
  Hashtbl.hear t ~one:(fun key _ -> said := key :: !said) ~all:(fun () -> said := "all" :: !said);
  let after work = said := []; work (); String.concat " " (List.rev !said) in
  let any (_ : int option) = () in
  let got =
    [
      ("find_opt", after (fun () -> any (Hashtbl.find_opt t "b")));
      ("find", after (fun () -> any (Some (Hashtbl.find t "a"))));
      ("mem", after (fun () -> ignore (Hashtbl.mem t "b")));
      ("find_all", after (fun () -> ignore (Hashtbl.find_all t "b")));
      ("length", after (fun () -> ignore (Hashtbl.length t)));
      ("iter", after (fun () -> Hashtbl.iter (fun _ _ -> ()) t));
      ("fold", after (fun () -> any (Hashtbl.fold (fun _ n _ -> Some n) t None)));
      ("to_seq", after (fun () -> ignore (List.of_seq (Hashtbl.to_seq_keys t))));
      ("replace", after (fun () -> Hashtbl.replace t "c" 1; Hashtbl.remove t "c"));
      ("copy", after (fun () -> ignore (Hashtbl.length (Hashtbl.copy t))));
    ]
  in
  check "what a table tells of the questions to it" ~got:(String.concat ", " (List.map (fun (name, said) -> name ^ ": " ^ said) got))
    ~wanted:"find_opt: b, find: a, mem: b, find_all: b, length: all, iter: all, fold: all, to_seq: all, replace: , copy: "

let () = part __FILE__ ~side:"small ones" (fun () -> tables (); copies (); names_apart (); heard ())
