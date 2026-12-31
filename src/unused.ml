(* A local name that nobody uses is refused. Most of the time it is a leftover, or a new state that was forgotten while the old one is
   used on: (value, rest) ← expr(p)? and then stages(p, value).

   Patterns note each name that they bind. When a definition is checked, `check` looks which of them stand in what came out of it. So a pattern
   that was checked twice, or `count` in count(xs), which means a function, does not matter. Parameters of named functions, names of results and
   the values of a property are not looked at: nobody hands them to `check`. *)

open Typed

type note = { name : string; pos : Syntax.pos; instead : string (* what to write *) }

let notes : (string, note) Hashtbl.t = Hashtbl.create 256
let note own pos name instead = Hashtbl.replace notes own { name; pos; instead }

(* All of them, and not only the first one of a definition: they are easy to change in one go. *)
let found : (Syntax.pos * string) list ref = ref []

(* `patterns`: of bindings that are no Let, in a test. *)
let check patterns expressions =
  let used = Hashtbl.create 64 and names = ref [] and functions = ref [] in
  let binds pattern = List.iter (fun (own, _) -> names := own :: !names) (bound pattern) in
  let rec go e =
    (match e.e with
    | Local own -> Hashtbl.replace used own ()
    | Lambda (params, _) -> List.iter (fun (p, _) -> binds p) params
    | Is (_, p) -> binds p
    | Let (p, value, _) ->
        binds p;
        (match (p.p, value.e) with PName own, Itself (inside, _) -> functions := (own, inside) :: !functions | _ -> ())
    | Match (_, arms) -> List.iter (fun (arm : arm) -> binds arm.pattern) arms
    | _ -> ());
    (* What a test only shows if it fails is not used by that. *)
    match e.e with Call ({ e = Global (".shown", _); _ }, _) -> () | _ -> List.iter go (children e)
  in
  List.iter binds patterns;
  List.iter go expressions;
  let forgotten own = if Hashtbl.mem used own then None else Option.map (fun note -> (note.pos, own, note)) (Hashtbl.find_opt notes own) in
  let one (pos, own, { name; instead; _ }) =
    let message =
      match List.assoc_opt own !functions with
      | Some inside when Hashtbl.mem used inside -> Printf.sprintf "only %s itself calls %s; leave it out" name name
      | Some _ -> Printf.sprintf "nobody uses this %s; leave it out" name
      | None -> Printf.sprintf "nobody uses this %s; %s" name instead
    in
    found := (pos, message) :: !found
  in
  List.iter one (List.sort compare (List.filter_map forgotten !names));
  (* Not in the library, which takes streams apart. *)
  match expressions with e :: _ when e.pos.file <> "library" -> Once.check ~found expressions | _ -> ()

(* What was found since the last time, each once: a condition in a line below ensures is looked at with its line and with its function. *)
let take () =
  let all = List.sort_uniq compare !found in
  found := [];
  all
