(* How many conditions of `requires` stand at the calls of these programs, and how many Proven can prove: ./check calls FILES. For notes/hints.md. *)
open Tessera

let () =
  let show = Array.mem "--list" Sys.argv in
  let files = List.filter (( <> ) "--list") (List.tl (Array.to_list Sys.argv)) in
  let seen = Hashtbl.create 100 in
  let total = Hashtbl.create 4 in
  let add key proven =
    let all, good = Option.value ~default:(0, 0) (Hashtbl.find_opt total key) in
    Hashtbl.replace total key (all + 1, if proven then good + 1 else good)
  in
  let one path =
    let on_call (c : Proven.call) =
      if not (Hashtbl.mem seen c) then (
        Hashtbl.replace seen c ();
        let of_library = Hashtbl.mem (snd (Lazy.force Check.library)) c.callee in
        add (if of_library then "library" else "own") c.is_proven;
        if show then Printf.printf "%s %s:%d:%d %s\n" (if c.is_proven then "proven" else "HINT  ") c.at.file c.at.line c.at.col c.words)
    in
    match Files.program ~on_call ~read:Build.try_read path (Build.read_file path) with
    | Ok program, _ ->
        add "programs" true;
        (* A test as a function without a name. `check` says nothing about these calls: the test runs them. *)
        let body statements =
          let one statement rest = match statement with Typed.Assert (e, _) -> { rest with Typed.e = Let ({ p = PAny; pty = e.ty }, e, rest) } | Bind (p, e) -> { rest with Typed.e = Let (p, e, rest) } in
          List.fold_right one statements { Typed.e = Unit; ty = Types.unit; pos = { file = path; line = 0; col = 0 } }
        in
        let bodies = function Typed.Row { actual; expected; _ } -> [ actual; expected ] | Block { body = all; _ } | Property { body = all; _ } -> [ body all ] in
        let func body = { Typed.id = "a test"; types = []; params = []; result = Types.unit; uses = []; requires = []; validates = []; ensures = []; body = Some (Here body); at = body.pos } in
        List.iter
          (fun (c : Proven.call) -> if not (Hashtbl.mem seen c) then (Hashtbl.replace seen c (); add "in tests" c.is_proven))
          (Proven.calls ~find:(Hashtbl.find program.functions) ~looked:ignore ~table:program.types ~has_rules:(Rules.any_rules program.types) program.constants (List.map func (List.concat_map bodies program.tests)))
    | Error _, _ | (exception Syntax.Mistake _) -> add "programs that do not compile" true
  in
  List.iter one files;
  Hashtbl.iter (fun key (all, good) -> if String.starts_with ~prefix:"programs" key then Printf.printf "%s: %d\n" key all else Printf.printf "%s: %d conditions, %d proven, %d hints\n" key all good (all - good)) total
