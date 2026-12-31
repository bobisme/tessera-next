(* Is a value what the prover takes it for? Proven gives two expressions the same number if it takes them for one value, and all that it proves rests on that.
   Here the evaluator runs the program and writes down each value beside its number. Two values for one number in one call of a function are a mistake of the prover, whether
   a length or limit depends on it or not: so nobody has to ask at just the right place, as ./check proven does. It is a mistake as well if the number stands for 5 and the
   value is 1.

   And is what it knows of a value true? A limit that belongs to another type is a wrong fact about the right value. So behind the run it is asked for the opposite of what was
   seen: if n was 3 at most, does it prove there that n ≤ 2? If it does, the run has shown that this is wrong.

   one_value.txt has the kinds of wrong proofs that there were, and planted/one_value.txt plants them again: this test has to find each of them alone.

   It sees only what a run comes to: each program with the values of its own tests. What only an effect can change needs a program that has one, as those with `main` in one_value.txt.
   The conditions of another function are not compared at the call, only what follows from them there. *)

open Tessera
open Typed

(* A list of what is wrong, and how much was compared: without that, a mistake here would look like a prover that has none. *)
type found = { mutable wrong : string list; mutable compared : int; mutable expressions : int; mutable asked : int }

let nothing () = { wrong = []; compared = 0; expressions = 0; asked = 0 }

(* Bit by bit: 0.0 = -0.0, but their texts differ. A function is equal to nothing but itself, and nobody can look into it. *)
let rec same (a : Eval.value) (b : Eval.value) =
  a == b
  ||
  match (a, b) with
  | I a, I b -> Int64.equal a b
  | F a, F b -> Int64.equal (Int64.bits_of_float a) (Int64.bits_of_float b)
  | S a, S b -> String.equal a b
  | (A _ | G _), (A _ | G _) ->
      let a, n = Eval.view a and b, m = Eval.view b in
      let rec from i = i = n || (same a.(i) b.(i) && from (i + 1)) in
      n = m && from 0
  | P a, P b -> List.equal same a b
  | C (i, a), C (j, b) -> i = j && List.equal same a b
  | Func _, Func _ -> true
  | _ -> false

let rec shown (value : Eval.value) =
  let all values = String.concat ", " (List.map shown values) in
  match value with
  | I n -> Int64.to_string n
  | F x -> Printf.sprintf "%h" x
  | S s -> Printf.sprintf "%S" s
  | A _ | G _ -> "[" ^ all (Array.to_list (Eval.items value)) ^ "]"
  | R _ -> "a range"
  | P parts -> "(" ^ all parts ^ ")"
  | C (tag, parts) -> Printf.sprintf "case %d(%s)" tag (all parts)
  | Func _ -> "a function"

let short text = if String.length text <= 80 then text else String.sub text 0 80 ^ "…"

let is_exactly exactly (value : Eval.value) =
  match (exactly, value) with
  | `Whole n, I m -> Int64.equal (Int64.of_int n) m
  | `Real x, F y -> Int64.equal (Int64.bits_of_float x) (Int64.bits_of_float y)
  | `Text a, S b -> String.equal a b
  | `Truth a, I b -> Int64.equal (if a then 1L else 0L) b
  | _ -> false

let exact = function `Whole n -> string_of_int n | `Real x -> Printf.sprintf "%h" x | `Text s -> Printf.sprintf "%S" s | `Truth b -> string_of_bool b

(* So many values are kept at most. Then it begins anew: what is compared is mostly close together. *)
let most = 200_000

(* What the prover says of the expressions of these functions, by their places. An expression is itself only if it is the very same one: two can stand at one place,
   since the compiler makes some. *)
let expressions (program : program) functions =
  let known : (Syntax.pos, (expr * string * Proven.taken_for) list) Hashtbl.t = Hashtbl.create 1024 in
  (* At so many places a number stands in this function. *)
  let places = Hashtbl.create 1024 in
  let of_function (f : func) =
    let watch (e : expr) (said : Proven.taken_for) =
      let before = Option.value ~default:[] (Hashtbl.find_opt known e.pos) in
      if not (List.exists (fun (one, id, (other : Proven.taken_for)) -> one == e && id = f.id && other.term = said.term) before) then (
        Hashtbl.replace known e.pos ((e, f.id, said) :: before);
        Hashtbl.replace places (f.id, said.term) (1 + Option.value ~default:0 (Hashtbl.find_opt places (f.id, said.term))))
    in
    (* `on_limit`: it goes another way for lengths and limits than for hints, behind a `for` with a guard in it. Only what it says of these is not checked again. *)
    ignore (Proven.calls ~on_limit:ignore ~watch ~find:(Hashtbl.find program.functions) ~looked:ignore ~table:program.types ~has_rules:(Rules.any_rules program.types) program.constants [ f ])
  in
  List.iter of_function functions;
  (* Nothing to compare: the only one with this number, and another one in each call. Nor is there in a 5 that is written there. *)
  let is_wanted (e : expr) id (said : Proven.taken_for) =
    match e.e with
    | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Global _ | Lambda _ | Itself _ -> false
    | _ -> said.exactly <> None || said.within < said.around || Hashtbl.find places (id, said.term) > 1
  in
  fun (e : expr) -> List.filter_map (fun (one, id, said) -> if one == e then Some (id, said, is_wanted e id said) else None) (Option.value ~default:[] (Hashtbl.find_opt known e.pos))

(* What was seen of one expression: the least and the most of its values, or of their lengths; false is 0. *)
type range = { pos : Syntax.pos; id : string; said : Proven.taken_for; what : [ `Whole | `Truth | `Length ]; mutable least : int; mutable most : int }

let what_of (e : expr) = match Types.look e.ty with Con ("I64", _) -> Some `Whole | Con ("Bool", _) -> Some `Truth | Con (("Array" | "String"), _) -> Some `Length | _ -> None

let size what (value : Eval.value) =
  match (what, value) with
  (* Larger ones are only equal to themselves in the prover. *)
  | (`Whole | `Truth), I n -> if Int64.compare (Int64.abs n) 1_000_000_000_000L < 0 && n <> Int64.min_int then Some (Int64.to_int n) else None
  | `Length, (A _ | G _) -> Some (snd (Eval.view value))
  | `Length, S text -> Some (Proven.characters text)
  | _ -> None

let opposite found wrong one =
  let ask goal what why =
    found.asked <- found.asked + 1;
    if one.said.shows goal then wrong one.pos one.id (Printf.sprintf "the prover shows %s, but it was %s" what why)
  in
  let both below above of_it =
    ask (below one.most) (Printf.sprintf "%s < %d" of_it one.most) (string_of_int one.most);
    ask (above one.least) (Printf.sprintf "%s > %d" of_it one.least) (string_of_int one.least)
  in
  if one.least <= one.most then
    match one.what with
    | `Whole -> both (fun n -> `At_most (n - 1)) (fun n -> `At_least (n + 1)) "the value"
    | `Length -> both (fun n -> `Shorter n) (fun n -> `Longer n) "the length"
    | `Truth ->
        if one.most = 1 then ask (`Is false) "that it is false" "true";
        if one.least = 0 then ask (`Is true) "that it is true" "false"

(* `facts`: is what it knows of them true, too? *)
let watched ?(facts = true) found (program : program) functions run =
  let about = expressions program functions in
  let seen : (int * int, Eval.value * Syntax.pos) Hashtbl.t = Hashtbl.create 4096 in
  let wrong pos id why = found.wrong <- Printf.sprintf "%s%s: %s" (Syntax.place ~main:program.file pos) id why :: found.wrong in
  let ranges = ref [] in
  let see (e : expr) said ranges calls value =
    let one (id, (said : Proven.taken_for)) =
      Option.iter
        (fun exactly ->
          found.compared <- found.compared + 1;
          if not (is_exactly exactly value) then wrong e.pos id (Printf.sprintf "%s, which the prover takes for %s" (short (shown value)) (short (exact exactly))))
        said.exactly;
      (* The call of the lambda, or of the function, for which this number stands. *)
      if List.length calls <> said.around + 1 then wrong e.pos id "the evaluator and the prover count the lambdas around it in different ways"
      else
        let key = (List.nth calls (said.around - said.within), said.term) in
        match Hashtbl.find_opt seen key with
        | None ->
            if Hashtbl.length seen >= most then Hashtbl.reset seen;
            Hashtbl.replace seen key (value, e.pos)
        | Some (before, pos) ->
            found.compared <- found.compared + 1;
            if not (same before value) then
              wrong e.pos id (Printf.sprintf "%s, and at %d:%d %s, which the prover takes for the same" (short (shown value)) pos.line pos.col (short (shown before)))
    in
    (* No calls: it is worked out for a message. *)
    if calls <> [] then (
      List.iter (fun one -> Option.iter (fun n -> one.least <- min one.least n; one.most <- max one.most n) (size one.what value)) ranges;
      List.iter one said)
  in
  Eval.watch :=
    Some
      (fun e ->
        let all = about e in
        let own = match what_of e with Some what when facts -> List.map (fun (id, said, _) -> { pos = e.pos; id; said; what; least = max_int; most = min_int }) all | _ -> [] in
        match (List.filter_map (fun (id, said, is_wanted) -> if is_wanted then Some (id, said) else None) all, own) with
        | [], [] -> None
        | said, own ->
            found.expressions <- found.expressions + 1;
            ranges := own @ !ranges;
            Some (see e said own));
  let result = Fun.protect ~finally:(fun () -> Eval.watch := None; Eval.Known.reset !Eval.known.ready) run in
  List.iter (opposite found wrong) !ranges;
  result

(* Those of the program, or those of the library too, and its tests. Those that draw a value for a property are left out: `randomBelow` gives another number each time, and says so nowhere,
   since no program can call it. *)
let functions ~library (program : program) =
  let draws (f : func) = List.exists (fun part -> String.starts_with ~prefix:"random" part) (String.split_on_char '.' f.id) in
  let own = Hashtbl.fold (fun _ (f : func) all -> if f.at.file = "library" && ((not library) || draws f) then all else f :: all) program.functions [] in
  own @ List.concat_map (Proven.of_test Syntax.{ file = ""; line = 0; col = 0 }) program.tests

(* A program with lengths and limits that are wrong is good for this too: then more is wrong than one place. `refused`: gets those. *)
let load ?package ?(read = Build.try_read) ?(refused = ref []) path text =
  Check.let_through := Some refused;
  match Fun.protect ~finally:(fun () -> Check.let_through := None) (fun () -> Files.program ?package ~read path text) with Ok program, _ -> Ok program | Error why, _ -> Error why

let of_tests ?(library = false) found program = watched found program (functions ~library program) (fun () -> Eval.run_tests program)
let of_main ?(library = false) found program ~arguments = watched found program (functions ~library program) (fun () -> ignore (Eval.run_main ~arguments program ""))

let said found = List.sort_uniq compare found.wrong

(* The programs of one_value.txt, each with what is wrong with it. One with a `main` gets the name of an empty file. Behind -- refused: stand words of the reason. *)
let examples () =
  let one block =
    let lines = String.split_on_char '\n' block in
    let is_wanted line = String.starts_with ~prefix:"-- " line in
    let refused = Option.map (fun line -> List.nth (Str.bounded_split (Str.regexp "-- refused: ") line 2) 0) (List.find_opt is_wanted lines) in
    let name = List.hd lines and text = String.concat "\n" (List.filter (fun line -> not (is_wanted line)) (List.tl lines)) in
    match load "main.tes" text with
    | Error found ->
        let all = String.concat "\n" (List.map (fun ((pos : Syntax.pos), why) -> Printf.sprintf "%d:%d: %s" pos.line pos.col why) found) in
        let is_right = match refused with Some words -> ( match Str.search_forward (Str.regexp_string words) all 0 with _ -> true | exception Not_found -> false) | None -> false in
        (name, { (nothing ()) with wrong = (if is_right then [] else [ all ]) })
    | Ok program ->
        let found = nothing () in
        if refused <> None then found.wrong <- [ "it is not refused" ];
        if Hashtbl.mem program.functions "main" then (
          let folder = Own_folder.make "one-value" in
          Fun.protect ~finally:(fun () -> Own_folder.remove folder) (fun () -> of_main ~arguments:[ Filename.temp_file ~temp_dir:folder "file" "" ] found program);
          if Buffer.contents Eval.printed <> "done\n" then found.wrong <- "it did not come to its end" :: found.wrong)
        else (
          if (of_tests found program).code <> 0 then found.wrong <- "its tests do not pass" :: found.wrong);
        (name, found)
  in
  List.filter_map
    (fun block -> if String.trim block = "" then None else Some (one block))
    (Str.split (Str.regexp "^== ") (Build.read_file "one_value.txt"))

(* In the folder `test`. *)
let all_programs () =
  let rec files folder = List.concat_map (fun name -> let path = folder ^ "/" ^ name in if Sys.is_directory path then files path else if Filename.check_suffix path ".tes" then [ path ] else []) (List.sort compare (Array.to_list (Sys.readdir folder))) in
  "library.tes" :: "../programs/compiler/src/main.tes" :: "../programs/compiler/src/checker.tes" :: (files "good" @ files "files" @ List.filter (fun path -> Filename.basename path = "program.tes") (files "../programs"))
