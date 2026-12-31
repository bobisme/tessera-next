(* Which files does some code get to? So `build` and `test` read back only those of a large program, and all others stay on the disk. notes/kept-by-name.md has the reasons.

   A file too many costs time, one too few would make another program without a word: a type without its own look gets the usual one. So this asks for more
   than the code does. From an expression it goes to all functions and constants that stand in it and to all types that any part of it has; from a type to what is
   in it and to everything below it, since operators, texts, JSON and random values are chosen by the type. Whatever Lower asks for by a name has a file in front of
   that name, and this file is there. ./check kept compares the code that comes out with that of the whole program. *)

open Types
open Typed

(* What a program of files that are kept is wanted for. `Main` and `Tests` lack the functions of files that nobody gets to from there. *)
type wanted =
  | Mistakes (* only whether there are any: it lacks all that is the same as before *)
  | Whole
  | Main
  | Files of (files -> unit)
  | Tests of { setup : string; passed : string list -> bool list; on_part : part -> unit }

(* For tessera show: as with `Mistakes`, and each file only when it is asked for. *)
and files = {
  key_of : string -> string option; (* under which something can be kept beside what the check has found out about this file *)
  open_file : string -> opened; (* its functions stand in the program from then on. Kept.Lost if it is gone meanwhile *)
}

and opened = { own : func list; values : (string * expr) list; tests : test list }

(* The tests of the program are those of the files that have to be looked at. *)
and part = {
  looked_at : (string * int) list; (* the key of each of these files, and how many tests it has, in the order of the tests *)
  left_out : int; (* so many tests are in the other files, whose key has passed *)
  load : string -> unit; (* puts all of this file into the program, too *)
  for_all : bool list -> bool list; (* from which of the tests here have passed, that for all tests of the program *)
  everything : bool list -> program * bool list; (* the whole one. From which of the tests here have passed, that for all tests. Kept.Lost if a file is gone meanwhile *)
}

type file = { functions : func list; constants : (string * expr) list }

type node =
  | Value of string (* a function or a constant *)
  | Type of string
  | File of string (* all that is in it *)

(* Of one file: its values, and which of them stand below each type. *)
type index = { values : (string, node list Lazy.t) Hashtbl.t; below : (string, string) Hashtbl.t }

type t = {
  table : Types.table;
  is_library : string -> bool; (* of a type, a function or a constant: from there nothing leads back into the program *)
  load : string -> file;
  indexes : (string, index) Hashtbl.t;
  makers : bool; (* also all that is beside an opaque type: tried.ml makes its values so *)
}

let start ~makers ~table ~is_library ~load = { table; is_library; load; indexes = Hashtbl.create 64; makers }

(* ---- what stands in some code ---- *)

let nodes_of t collect =
  let found = Hashtbl.create 16 in
  let add node = if not (Hashtbl.mem found node) then Hashtbl.replace found node () in
  let value id = if not (t.is_library id) then add (Value id) in
  (* The same type stands in many places, one behind the other. *)
  let last = ref unit in
  let rec ty one =
    if one != !last then (
      last := one;
      match look one with
      | Con (name, parts) ->
          if not (t.is_library name) then add (Type name);
          List.iter ty parts
      | Tuple parts -> List.iter ty parts
      | Fun (params, result) -> List.iter ty params; ty result
      | Var _ | Unknown _ -> ())
  in
  let rec pattern p =
    ty p.pty;
    match p.p with
    | PCase (_, all) | PProduct all | POr all -> List.iter pattern all
    | PArray (a, rest, b) -> List.iter pattern a; Option.iter pattern rest; List.iter pattern b
    | PAny | PName _ | PInt _ | PText _ | PRange _ -> ()
  in
  let rec code (e : expr) =
    ty e.ty;
    (match e.e with
    | Global (id, types) -> value id; List.iter ty types
    | Constant id -> value id
    | Lambda (params, _) -> List.iter (fun (p, one) -> pattern p; ty one) params
    | Match (_, arms) -> List.iter (fun (arm : arm) -> pattern arm.pattern) arms
    | Is (_, p) | Let (p, _, _) -> pattern p
    | _ -> ());
    List.iter code (children e)
  in
  let condition c = code c.test; Option.iter code c.advice; List.iter (fun (_, e) -> code e) c.shown in
  collect ~ty ~pattern ~code ~condition;
  List.of_seq (Hashtbl.to_seq_keys found)

let of_function t (f : func) =
  nodes_of t (fun ~ty ~pattern ~code ~condition ->
      List.iter (fun (p, one) -> pattern p; ty one) f.params;
      ty f.result;
      List.iter condition f.requires;
      List.iter (fun (test, bad) -> code test; code bad) f.validates;
      List.iter (fun one -> List.iter pattern one.fits; List.iter pattern one.unless; condition one.holds) f.ensures;
      Option.iter code (the_body f))

let of_code t e = nodes_of t (fun ~ty:_ ~pattern:_ ~code ~condition:_ -> code e)

let of_test t test =
  nodes_of t (fun ~ty ~pattern ~code ~condition ->
      let statement = function Assert (e, _) -> code e | Bind (p, e) -> pattern p; code e in
      let rec bounds { between; parts } =
        Option.iter (fun (least, most) -> code least; Option.iter code most) between;
        List.iter (fun (_, one) -> bounds one) parts
      in
      match test with
      | Row { actual; expected; _ } -> code actual; code expected
      | Block { body; _ } -> List.iter statement body
      | Property { draws; fitting; body; _ } ->
          List.iter (fun (_, _, one) -> ty one) draws;
          Option.iter (fun fitting -> List.iter bounds fitting.bounds; List.iter condition fitting.conditions) fitting;
          List.iter statement body)

(* ---- the way ---- *)

let index t name =
  match Hashtbl.find_opt t.indexes name with
  | Some found -> found
  | None ->
      let { functions; constants } = t.load name in
      let found = { values = Hashtbl.create 64; below = Hashtbl.create 32 } in
      let add id nodes =
        Hashtbl.add found.values id nodes;
        Option.iter (fun i -> Hashtbl.add found.below (String.sub id 0 i) id) (String.rindex_opt id '.')
      in
      List.iter (fun (f : func) -> add f.id (lazy (of_function t f))) functions;
      List.iter (fun (id, value) -> add id (lazy (of_code t value))) constants;
      Hashtbl.replace t.indexes name found;
      found

(* Several kinds of errors have one name, (moves/Problem | IOError), and no file: what is in them is in the table. *)
let file_of_type name = if is_kinds name then None else Some (fst (split_file name))

let types_in (d : declared) =
  match d.shape with Basic -> [] | Record fields -> List.map snd fields | Cases cases -> List.concat_map snd cases

exception Too_far

(* The names of the files, those in which the way begins too. `most`: so many files at most, and `steps` so many nodes, or Too_far. *)
let files ?(most = max_int) ?(steps = max_int) t nodes =
  let seen = Hashtbl.create 64 and names = Hashtbl.create 8 and left = ref steps in
  let file name =
    if not (Hashtbl.mem names name) then (
      if Hashtbl.length names >= most then raise Too_far;
      Hashtbl.replace names name ());
    index t name
  in
  let next = function
    | Value id ->
        let { values; _ } = file (fst (split_file id)) in
        List.concat_map Lazy.force (Hashtbl.find_all values id)
    | File name ->
        let { values; _ } = file name in
        Hashtbl.fold (fun id _ all -> Value id :: all) values []
    | Type name -> (
        let own =
          match file_of_type name with
          | None -> []
          | Some from ->
              let { below; _ } = file from in
              (if t.makers && is_opaque t.table name then [ File from ] else []) @ List.map (fun id -> Value id) (Hashtbl.find_all below name)
        in
        match Hashtbl.find_opt t.table name with
        | None -> own
        | Some d -> own @ nodes_of t (fun ~ty ~pattern:_ ~code:_ ~condition:_ -> List.iter ty (types_in d)))
  in
  let rec go = function
    | [] -> ()
    | node :: rest when Hashtbl.mem seen node -> go rest
    | node :: rest ->
        Hashtbl.replace seen node ();
        decr left;
        if !left < 0 then raise Too_far;
        go (List.rev_append (next node) rest)
  in
  go nodes;
  List.sort compare (List.of_seq (Hashtbl.to_seq_keys names))
