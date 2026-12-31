(* Random programs with task.bracket, and a small model that says what each has to print. The model knows nothing of threads, stacks or handlers: in it a stop and a signal are
   exceptions. *)

open Tessera

type act =
  | Print of int
  | Stop
  | Signal (* another program sends one to this program, which waits for it *)
  | Spin (* a loop that never waits *)
  | Leave of int (* a ? in the body: Err goes back *)
  | Bracket of { name : int; body : act list; release : act list; on : bool (* its Err leaves the function around it too *) }

(* ---- the model ---- *)

exception Stopped
exception Canceled
exception Ended (* at once *)
exception Left of int

type how = Normally | By_stop | By_signal
type answer = { said : string list; stops : int; how : how }

(* `at`: a signal comes at this step, for whoever sends one from outside. The steps are all places between two things that can be seen. *)
let model ?at acts =
  let said = ref [] and stops = ref 0 and signal = ref false and releasing = ref 0 and depth = ref 0 and steps = ref 0 in
  let say text = said := text :: !said in
  let comes () = if !signal || !depth = 0 then raise Ended else (signal := true; if !releasing = 0 then raise Canceled) in
  let step () = incr steps; if at = Some !steps then comes () in
  let within n work = incr n; Fun.protect ~finally:(fun () -> decr n) work in
  let rec run acts = List.iter (fun act -> step (); one act) acts
  and one = function
    | Print n -> say (Printf.sprintf "p%d" n)
    | Stop ->
        incr stops;
        incr steps;
        (* While it says why: a signal cancels nothing any more, but ends a program without a bracket. *)
        if at = Some !steps then if !signal || !depth = 0 then raise Ended else signal := true;
        raise Stopped
    | Signal -> comes ()
    | Spin -> ()
    | Leave n -> raise (Left n)
    | Bracket { name; body; release; on } -> (
        let released outcome = within releasing (fun () -> step (); say (Printf.sprintf "r%d %s" name outcome); run release; step ()) in
        (* Nothing cancels a release, and one that stops is not begun again. *)
        let ends outcome why = (match released outcome with () -> raise why | exception Stopped -> raise Stopped) in
        let left =
          within depth @@ fun () ->
          match run body; step () with
          | () -> released (Printf.sprintf "Ok(Ok(%d))" name); None
          | exception Left n -> released (Printf.sprintf "Ok(Err(%d))" n); Some n
          | exception Stopped -> ends "Err(Failed)" Stopped
          | exception Canceled -> ends "Err(Canceled)" Canceled
        in
        if !signal && !releasing = 0 then raise Canceled;
        match left with Some n when on -> raise (Left n) | _ -> ())
  in
  let how = match run acts; step () with () | (exception Left _) -> Normally | exception Stopped -> By_stop | exception (Canceled | Ended) -> By_signal in
  ({ said = List.rev !said; stops = !stops; how }, !steps)

(* ---- the program ---- *)

let head =
  "say(text: String) → Unit\n  uses stdout\n  ← must(std.io.print(text))\n\
   told(n: I64, outcome: Result (Result I64 I64) std.task.Ending) → Unit\n  uses stdout\n  ← say(f\"r{n} {outcome}\")\n\
   boom(n: I64) → I64 ← [1][n + 1]\n\
   round(n: I64, left: I64) → I64 ← if left = 0 then n else round(modulo(n × 7 + 1, 1000), left - 1)\n\
   gone(n: I64) → Result I64 I64 ← if n < 0 then Ok(n) else Err(n)\n\
   signal(wait: String) → Unit\n  uses process\n  ←\n  _ ← std.process.run(\"sh\", [\"-c\", f\"{wait}kill -INT $PPID\"])\n  ()\n\n"

(* Inside of a release a signal can be the second one. It has to come a tenth of a second behind the first, or it is the same. *)
let rec lines ~releasing indent acts =
  let line text = String.make indent ' ' ^ text ^ "\n" in
  let one = function
    | Print n -> line (Printf.sprintf "say(\"p%d\")" n)
    | Stop -> line "_ ← boom(length(std.cli.args()))"
    | Signal -> line (if releasing then "signal(\"sleep 0.12; \")" else "signal(\"\")")
    | Spin -> line "_ ← round(length(std.cli.args()), 300)"
    | Leave n -> line (Printf.sprintf "_ ← gone(%d)?" n)
    | Bracket { name; body; release; on } ->
        line (Printf.sprintf "_ ← std.task.bracket(%d, _ ↦" name)
        ^ lines ~releasing (indent + 2) body
        ^ String.make (indent + 2) ' ' ^ Printf.sprintf "b%d ← 0\n" name
        ^ String.make (indent + 2) ' ' ^ Printf.sprintf "if b%d < 0 then gone(0) else Ok(%d), (_, outcome%d) ↦\n" name name name
        ^ String.make (indent + 2) ' ' ^ Printf.sprintf "told(%d, outcome%d)\n" name name
        ^ lines ~releasing:true (indent + 2) release
        ^ String.make (indent + 2) ' ' ^ "())" ^ (if on then "?" else "") ^ "\n"
  in
  String.concat "" (List.map one acts)

let case i acts = Printf.sprintf "case%d() → Result I64 I64\n  uses args, process, stdout\n  ←\n%s  Ok(0)\n\n" i (lines ~releasing:false 2 acts)

let program cases =
  let arm i _ = Printf.sprintf "    \"%d\" → case%d()\n" i i in
  head ^ String.concat "" (List.mapi case cases)
  ^ "main() → Unit\n  uses args, process, stdout\n  ←\n  _ ← match must(first(std.cli.args()))\n" ^ String.concat "" (List.mapi arm cases) ^ "    _ → Ok(0)\n  ()\n"

(* ---- by chance ---- *)

(* `outside`: the signal comes from outside, so the program sends none. *)
let draw ?(outside = false) () =
  let count = ref 0 in
  let next () = incr count; !count in
  let rec acts ~in_release depth =
    let rec go n = if n = 0 then [] else let one = act ~in_release depth in one :: go (n - 1) in
    go (Random.int 3 + if depth = 0 then 1 else 0)
  and act ~in_release depth =
    match Random.int 14 with
    | 0 -> Stop
    | (1 | 2) when not outside -> Signal
    | 3 -> Spin
    | 4 when not in_release -> Leave (next ())
    | n when n >= 7 && depth < 4 ->
        let name = next () in
        let body = acts ~in_release:false (depth + 1) in
        Bracket { name; body; release = acts ~in_release:true (depth + 1); on = (not in_release) && Random.bool () }
    | _ -> Print (next ())
  in
  let rec with_bracket () = match acts ~in_release:false 0 with acts when List.exists (function Bracket _ -> true | _ -> false) acts -> acts | _ -> count := 0; with_bracket () in
  with_bracket ()

let rec sends acts = List.exists (function Signal -> true | Bracket { body; release; _ } -> sends body || sends release | _ -> false) acts

(* ---- what a program said ---- *)

let is_stop line = String.starts_with ~prefix:"stopped: " line
let split text = List.filter (( <> ) "") (String.split_on_char '\n' text)
let show { said; stops; how } =
  Printf.sprintf "%s; %d stops, %s" (String.concat ", " said) stops (match how with Normally -> "ends" | By_stop -> "stopped" | By_signal -> "ended by the signal")

let answer ~code out err =
  let said = List.filter (fun line -> not (is_stop line)) (split out) and stops = List.length (List.filter is_stop (split out @ split err)) in
  match code with
  | 0 -> Some { said; stops; how = Normally }
  | 101 -> Some { said; stops; how = By_stop }
  | code when code = 1000 + abs Sys.sigint || code = 130 -> Some { said; stops; how = By_signal }
  | _ -> None

let of_outcome (o : Eval.outcome) = match answer ~code:o.code o.out o.err with Some found -> show found | None -> Printf.sprintf "code %d: %s%s" o.code o.out o.err

(* A shell ignores SIGINT for what it starts in the background, nohup SIGHUP, and a program with a bracket leaves that so. Here they have to arrive. *)
let hear_all () = List.iter (fun signal -> Sys.set_signal signal Sys.Signal_default) [ Sys.sigint; Sys.sigterm; Sys.sighup ]

(* ---- a signal at each moment ---- *)

external moment : string -> string -> string -> int -> int -> int * int = "tessera_moment"

let at_moment base i ~into at =
  let code, count = moment base (string_of_int i) into at 2 (* SIGINT *) in
  let text = Build.read_file into in
  ((match answer ~code text "" with Some found -> show found | None -> Printf.sprintf "code %d: %s" code text), count)

(* What the program may say if the signal comes at any place at all. *)
let possible acts =
  let whole, steps = model acts in
  List.sort_uniq compare (show whole :: List.init steps (fun k -> show (fst (model ~at:(k + 1) acts))))
