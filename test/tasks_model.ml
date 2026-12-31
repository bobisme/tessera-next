(* Random programs with std.task.mapConcurrent and std.task.bracket, and what has to hold whatever the times are. The evaluator calls one item after the other, so it says what
   a program without a signal has to answer: the same, or the same first stop. *)

open Tessera

type act =
  | Print of int
  | Wait of int (* for another program that takes so many milliseconds *)
  | Stop of int
  | Signal
  | Bracket of { name : int; body : act list; release : act list }
  | Group of { name : int; limit : int; items : act list list }

(* ---- the program ---- *)

let head =
  "say(text: String) → Unit\n  uses stdout\n  ← must(std.io.print(text))\n\n\
   ## Stops, and its number stands in the message.\nboom(n: I64) → I64\n  uses args\n  ← [1][n + (if isEmpty(std.cli.args()) then 0 else 1)]\n\n\
   sh(text: String) → Unit\n  uses process\n  ←\n  _ ← std.process.run(\"sh\", [\"-c\", text])\n  ()\n\n"

(* Each list of acts is a function. *)
let program cases =
  let out = Buffer.create 10000 and count = ref 0 in
  let rec define acts =
    let line act =
      match act with
      | Print n -> Printf.sprintf "say(\"p%d\")" n
      | Wait 0 -> "sh(\"true\")"
      | Wait n -> Printf.sprintf "sh(\"sleep 0.%03d\")" n
      | Stop n -> Printf.sprintf "_ ← boom(%d)" n
      | Signal -> "sh(\"kill -INT $PPID\")"
      | Bracket { name; body; release } ->
          let body = define (Print name :: body) and release = define release in
          Printf.sprintf "_ ← std.task.bracket(%d, _ ↦ f%d(), (_, outcome) ↦\n    say(f\"r%d {outcome}\")\n    _ ← f%d()\n    say(\"d%d\"))" name body name release name
      | Group { name; limit; items } ->
          let arm i acts = Printf.sprintf "\n      %d → f%d()" i (define acts) in
          let arms = String.concat "" (List.mapi arm items) in
          Printf.sprintf "g%d ← std.task.mapConcurrent(0..<%d, %d, i ↦\n    say(f\"t%d {i}\")\n    answer ← match i%s\n      _ → 0\n    say(f\"e%d {i}\")\n    answer × 100 + i)\n  say(f\"g%d {g%d}\")" name
            (List.length items) limit name arms name name name
    in
    let lines = List.map line acts in
    incr count;
    let number = !count in
    Printf.bprintf out "f%d() → I64\n  uses args, process, stdout\n  ←\n%s  %d\n\n" number (String.concat "" (List.map (fun line -> "  " ^ line ^ "\n") lines)) number;
    number
  in
  let numbers = List.map define cases in
  let arm i number = Printf.sprintf "    \"%d\" → f%d()\n" i number in
  head ^ Buffer.contents out ^ "main() → Unit\n  uses args, process, stdout\n  ←\n  _ ← match must(first(std.cli.args()))\n" ^ String.concat "" (List.mapi arm numbers) ^ "    _ → 0\n  say(\"end\")\n"

let rec show_act indent act =
  let pad = String.make indent ' ' in
  let list acts = String.concat "" (List.map (show_act (indent + 2)) acts) in
  match act with
  | Print n -> Printf.sprintf "%sprint %d\n" pad n
  | Wait n -> Printf.sprintf "%swait %d\n" pad n
  | Stop n -> Printf.sprintf "%sstop %d\n" pad n
  | Signal -> pad ^ "signal\n"
  | Bracket { name; body; release } -> Printf.sprintf "%sbracket %d\n%s%srelease %d\n%s" pad name (list body) pad name (list release)
  | Group { name; limit; items } -> Printf.sprintf "%sgroup %d, limit %d\n%s" pad name limit (String.concat "" (List.mapi (fun i acts -> Printf.sprintf "%s item %d\n%s" pad i (list acts)) items))

let show_case acts = String.concat "" (List.map (show_act 2) acts)

(* ---- by chance ---- *)

type kind = Calm (* no stop, no signal *) | Stops | Signals

let draw kind =
  let count = ref 0 in
  let next () = incr count; !count in
  let rec acts most depth = List.init (Random.int most) (fun _ -> act depth)
  and act depth =
    match Random.int 16 with
    | 0 | 1 when kind <> Calm -> Stop (next ())
    | 2 when kind = Signals -> Signal
    | 3 | 4 | 5 | 6 -> Wait (Random.int 4)
    | (7 | 8 | 9 | 10) when depth < 4 -> let name = next () in Bracket { name; body = acts 4 (depth + 1); release = acts 3 (depth + 2) }
    | (11 | 12 | 13) when depth < 3 -> group (depth + 1)
    | _ -> Print (next ())
  and group depth = let name = next () in Group { name; limit = 1 + Random.int 4; items = List.init (Random.int 5) (fun _ -> acts 4 depth) } in
  let front = acts 2 1 in
  let group = group 1 in
  let main = front @ [ group ] @ acts 2 1 in
  if Random.bool () then main else let name = next () in [ Bracket { name; body = main; release = acts 3 2 } ]

let rec exists wanted acts =
  List.exists
    (fun act ->
      wanted act || match act with Bracket { body; release; _ } -> exists wanted body || exists wanted release | Group { items; _ } -> List.exists (exists wanted) items | _ -> false)
    acts

(* As Build.execute, which only limits the CPU time: whoever waits for ever needs none. *)
let execute ~check base words =
  let o = Build.execute ~check "/usr/bin/env" ("timeout" :: "--foreground" :: "-s" :: "KILL" :: "10" :: base :: words) in
  { o with code = (if o.code = 130 then 1000 + abs Sys.sigint else o.code) }

(* ---- what has to hold ---- *)

let split text = List.filter (( <> ) "") (String.split_on_char '\n' text)

(* `alone`: what the evaluator said, for programs without a signal. `may_end`: a signal can come from outside at any time. *)
let wrong ?alone ~may_end acts ~code ~out ~err =
  let lines = Array.of_list (split out) in
  let found = ref [] in
  let say text = found := text :: !found in
  let places line = List.filter (fun i -> lines.(i) = line) (List.init (Array.length lines) Fun.id) in
  let begins prefix = List.filter (fun i -> String.starts_with ~prefix lines.(i)) (List.init (Array.length lines) Fun.id) in
  (* Every bracket is released once, the inner ones first, and what is around waits for the end of a release. *)
  let rec look around act =
    match act with
    | Bracket { name; body; release } ->
        let opened = places (Printf.sprintf "p%d" name) and released = begins (Printf.sprintf "r%d " name) and closed = places (Printf.sprintf "d%d" name) in
        let count = List.length released in
        if count > 1 || (opened <> [] && count = 0) then say (Printf.sprintf "%d is released %d times" name count);
        (match (released, around) with
        | [ own ], Some other -> (
            match begins (Printf.sprintf "r%d " other) with
            | [ outer ] ->
                if outer < own then say (Printf.sprintf "%d is released behind %d, which is around it" name other);
                if List.exists (fun i -> i > outer) closed then say (Printf.sprintf "%d is released while that of %d still goes on" other name)
            | _ -> ())
        | _ -> ());
        List.iter (look (Some name)) body;
        List.iter (look None) release
    | Group { name; limit; items } ->
        (* How many are under way at the same time. *)
        let most = ref 0 and now = ref 0 in
        Array.iter
          (fun line ->
            if String.starts_with ~prefix:(Printf.sprintf "t%d " name) line then (incr now; most := max !most !now);
            if String.starts_with ~prefix:(Printf.sprintf "e%d " name) line then decr now)
          lines;
        if !most > limit then say (Printf.sprintf "%d items of %d at the same time" !most name);
        List.iter (List.iter (look around)) items
    | _ -> ()
  in
  List.iter (look None) acts;
  let stops = split err in
  if List.exists (fun line -> not (String.starts_with ~prefix:"stopped: " line)) stops then say "says something else as an error";
  if List.exists (fun line -> Shown.contains line "mistake in the compiler") stops then say "a mistake in the compiler";
  let signaled = code = 130 || code = 1000 + abs Sys.sigint in
  (match alone with
  (* A release that the signal has begun can stop by itself. *)
  | Some (o : Eval.outcome) when not (may_end && (signaled || Shown.contains out "Err(Canceled)")) -> (
      if code <> o.code then say (Printf.sprintf "code %d, wanted %d" code o.code);
      match split o.err with
      | [] -> if List.sort compare (Array.to_list lines) <> List.sort compare (split o.out) then say "says something else"
      | first :: _ -> (
          (* Whatever would have come before that stop is there too. *)
          match stops with
          | own :: _ when own = first -> ()
          (* The signal canceled whoever would have stopped in front of it. *)
          | own :: _ when may_end && exists (function Stop n -> Shown.contains own (Printf.sprintf "index %d is" (n + 1)) | _ -> false) acts -> ()
          | own :: _ -> say (Printf.sprintf "%s, wanted %s" own first)
          | [] -> say "does not stop"))
  | Some _ -> ()
  | None ->
      if code = 101 && stops = [] then say "code 101 without a stop";
      if not (code = 0 || code = 101 || signaled) then say (Printf.sprintf "code %d" code);
      if code = 0 && exists (( = ) Signal) acts && not (exists (function Stop _ -> true | _ -> false) acts) then say "does not hear the signal");
  if !found = [] then None else Some (String.concat "; " !found)
