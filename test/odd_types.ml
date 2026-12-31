(* Random declarations of types that hold themselves, each other, or larger and larger ones, and something that is done with one of them. The compiler
   has to come to an end with each: a message, or a program.

   ./check ends SEED COUNT: so many programs, each with a limit of time, and as many with lengths and limits in their types. The suite does a few, and
   ./check checker compares what both checkers say to some. *)

open Tessera

let pick all = List.nth all (Random.int (List.length all))
let chance percent = Random.int 100 < percent
let some least most = List.init (least + Random.int (most - least + 1)) Fun.id

(* The types of a program, each with its parameters. *)
let names = [ "Ta"; "Tb"; "Tc"; "Td" ]

let rec typ all vars depth =
  let inside () = typ all vars (depth - 1) in
  match Random.int 10 with
  | (0 | 1 | 2) when vars <> [] -> pick vars
  | _ when depth = 0 || chance 15 -> pick [ "I64"; "Bool"; "String"; "F64"; "()" ]
  | 3 -> Printf.sprintf "(Option %s)" (inside ())
  | 4 -> Printf.sprintf "(Array %s)" (inside ())
  | 5 -> if chance 70 then Printf.sprintf "(%s, %s)" (inside ()) (inside ()) else pick [ "(I64 → I64)"; "(Set I64)"; "(Dict String I64)" ]
  | _ -> applied all vars depth

and applied all vars depth =
  let name, params = pick all in
  if params = [] then name else Printf.sprintf "(%s %s)" name (String.concat " " (List.map (fun _ -> typ all vars (max 0 (depth - 1))) params))

(* A field or a part of a case with a length or a limit. `own`: the length of the type itself. *)
let limited own ty =
  let inner = if ty.[0] = '(' then String.sub ty 1 (String.length ty - 2) else ty in
  let is_array = String.starts_with ~prefix:"(Array " ty in
  if ty = "I64" && chance 60 then ty ^ pick ([ "[1..]"; "[0..=9]"; "[5..=2]" ] @ if own then [ "[0..n]"; "[n..]" ] else [])
  else if is_array && chance 80 then inner ^ pick ([ " [1..]"; " [2]"; " [0..=3]"; " [_]" ] @ if own then [ " [n]"; " [n + 1]"; " [n..]" ] else [])
  else ty

let declaration ?(sized = false) all (name, params) =
  let depth = 1 + Random.int 3 in
  let own = sized && chance 40 in
  let head = String.concat " " (name :: params) in
  let types least most = List.map (fun _ -> (if sized then limited false else Fun.id) (typ all params depth)) (some least most) in
  let case i types = Printf.sprintf "%s%d%s" name i (if types = [] then "" else "(" ^ String.concat ", " types ^ ")") in
  match Random.int 10 with
  | _ when own ->
      let first = if chance 70 then Printf.sprintf "Array %s [n]" (typ all params depth) else "I64" in
      let others = List.mapi (fun i _ -> Printf.sprintf ", f%d: %s" i (limited true (typ all params depth))) (some 0 2) in
      let is_number = first = "I64" in
      Printf.sprintf "type %s%s ← ⟨%s: %s%s⟩\n" head (if is_number && chance 50 then "" else " [n]") (if is_number then "n" else "all") first (String.concat "" others)
  | 0 | 1 -> Printf.sprintf "type %s ← ⟨%s⟩\n" head (String.concat ", " (List.mapi (fun i ty -> Printf.sprintf "f%d: %s" i ty) (types 1 3)))
  | 2 | 3 -> Printf.sprintf "type %s ← %s\n" head (case 0 (types 1 1))
  | _ ->
      let first = if chance 80 then [] else types 1 2 in
      let cases = List.mapi case (first :: List.map (fun _ -> types 1 3) (some 1 2)) in
      Printf.sprintf "type %s ← %s\n%s" head
        (String.concat (if chance 20 then " < " else " | ") cases)
        (if chance 8 then Printf.sprintf "  toJson(x: %s) → String ← \"1\"\n" head else if chance 8 then Printf.sprintf "  f\"{x}\" ← \"text\"\n" else "")

let main = "main(input: String) → String ← "

let uses =
  [
    (fun ty -> Printf.sprintf "g(x: %s) → Bool ← x = x\nuse_(x: Option (%s)) → Bool ← x = None ∨ any(toArray(x), g)\n%sf\"{use_(None)}\"\n" ty ty main);
    (fun ty -> Printf.sprintf "g(x: %s) → Bool ← x < x\n%sf\"{length([g])}\"\n" ty main);
    (fun ty -> Printf.sprintf "g(x: Option (%s)) → String ← toJson([x])\n%sg(None)\n" ty main);
    (fun ty -> Printf.sprintf "g(x: %s) → String ← toJson(x)\n%sf\"{length([g])}\"\n" ty main);
    (fun ty -> Printf.sprintf "%sf\"{isOk((%s).fromJson(input))}\"\n" main ty);
    (fun ty -> Printf.sprintf "g(x: Array (%s)) → String ← f\"{x}\"\n%sg([])\n" ty main);
    (fun ty -> Printf.sprintf "shown(x: a) → String ← f\"{x}\"\ng(x: Array (%s)) → String ← shown(x)\n%sg([])\n" ty main);
    (fun ty -> Printf.sprintf "g(x: Array (%s)) → I64 ← length([..x, ..x])\n%sf\"{g([])}\"\n" ty main);
    (fun ty -> Printf.sprintf "g(x: Option (%s)) → I64 ← match x\n  None → 0\n  Some(_) → 1\n%sf\"{g(None)}\"\n" ty main);
    (fun ty -> Printf.sprintf "g(x: Dict (%s) I64) → I64 ← length(x)\n%sf\"{g(Dict.from([]))}\"\n" ty main);
    (fun ty -> Printf.sprintf "%s\"a\"\nproperty \"drawn\"\n  for x: %s, n: I64\n    assert [x] ≠ [] ∧ n < 9\n" main ty);
  ]

let program ?sized () =
  let all = List.map (fun i -> (List.nth names i, List.filteri (fun j _ -> j < pick [ 0; 1; 1; 2; 2; 3 ]) [ "a"; "b"; "c" ])) (some 1 4) in
  let declared = String.concat "" (List.map (declaration ?sized all) all) in
  let ty = applied all [] 2 in
  let ty = if ty.[0] = '(' then String.sub ty 1 (String.length ty - 2) else ty in
  declared ^ (pick uses) ty

(* ---- does the compiler end? ---- *)

exception Too_slow

(* A signal, so that whatever does not end is left. *)
let within seconds work =
  let before = Sys.signal Sys.sigvtalrm (Sys.Signal_handle (fun _ -> raise Too_slow)) in
  let set seconds = ignore (Unix.setitimer Unix.ITIMER_VIRTUAL { it_interval = 0.0; it_value = seconds }) in
  Fun.protect
    ~finally:(fun () -> set 0.0; Sys.set_signal Sys.sigvtalrm before)
    (fun () -> set seconds; work ())

type found = Refused | Without_a_value | Refused_by_build of string | Good | Wrong of string

(* Everything but the assembler, and what the evaluator says of its property. *)
let look seconds text =
  let step = ref "check" in
  let first = function ((pos : Syntax.pos), why) -> Printf.sprintf "%s:%d: %s" pos.file pos.line why in
  try
    within seconds (fun () ->
        match Files.program ~read:(fun _ -> Error "no file") "odd.tes" text with
        | Error ((_, why) :: _), _ when String.starts_with ~prefix:"nobody can make a value of" why -> Without_a_value
        | Error _, _ -> Refused
        | Ok program, _ -> (
            step := "build";
            match
              ignore (Clif.program (Lower.run program));
              if program.tests <> [] then ignore (Clif.program (Lower.tests program))
            with
            | () ->
                step := "the evaluator";
                if program.tests <> [] then ignore (Eval.run_tests program);
                Good
            | exception Syntax.Mistake (pos, why) -> if pos.file = "odd.tes" then Refused_by_build why else Wrong ("a message about the library: " ^ first (pos, why))))
  with
  | Too_slow -> Wrong (Printf.sprintf "%s does not end within %g s" !step seconds)
  | Stack_overflow | Out_of_memory -> Wrong (!step ^ " needs too much memory")
  | Failure why | Invalid_argument why -> Wrong (Printf.sprintf "%s fails: %s" !step why)
  | Not_found -> Wrong (!step ^ " fails: Not_found")

(* So many programs: what is said of all together, and those with which something is wrong. *)
let random ?(seconds = 2.0) ?sized seed count =
  let refused = ref 0 and good = ref 0 and by_build = Hashtbl.create 4 and wrong = ref [] in
  for i = seed to seed + count - 1 do
    Random.init i;
    (* A type without a value is refused at once, and then nothing is said about all that comes behind that: another program. *)
    let rec next left = let text = program ?sized () in match look seconds text with Without_a_value when left > 0 -> next (left - 1) | found -> (text, found) in
    let text, found = next 5 in
    match found with
    | Refused | Without_a_value -> incr refused
    | Good -> incr good
    | Refused_by_build why -> Hashtbl.replace by_build why (1 + Option.value ~default:0 (Hashtbl.find_opt by_build why))
    | Wrong why -> wrong := Printf.sprintf "%d: %s\n%s" i why text :: !wrong
  done;
  let builds = Hashtbl.fold (fun why n all -> Printf.sprintf "\n  %d refused only when they are built: %s" n why :: all) by_build [] in
  (Printf.sprintf "%d programs with odd types: %d good, %d refused%s" count !good !refused (String.concat "" (List.sort compare builds)), List.rev !wrong)
