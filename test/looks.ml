(* What tessera fmt has to hold to, for any text: the same program, every comment at its place, twice the same as once, and the same whatever the lines
   were before. For parts/command.ml and formatted.ml. That the tree is the same fmt.ml itself looks at, and says Cannot otherwise. *)

open Tessera

let words text =
  let _, words = Fmt.words_of_file "" text in
  words

(* Tokens and comments one after another, without what fmt may leave out or write. So a comment that moved to something else shows. *)
let stream text =
  let one (word : Fmt.word) =
    let own =
      match word.lexeme.token with
      | SIGN ("," | "|" | "∈") | WORD "in" | END -> []
      | WORD "and" -> [ "∧" ]
      | WORD "or" -> [ "∨" ]
      (* not in becomes one sign. *)
      | WORD "not" | SIGN "∉" -> [ "¬" ]
      | _ -> [ word.text ]
    in
    List.map (fun (one : Fmt.comment) -> one.words) word.above @ own @ Option.to_list word.behind
  in
  List.concat_map one (Array.to_list (words text))

(* KEEP=/tmp/a: the texts of the first failures go to /tmp/a.1.before, /tmp/a.1.after and so on. *)
let keep n before after =
  match Sys.getenv_opt "KEEP" with
  | Some file when n <= 12 ->
      Build.write_file (Printf.sprintf "%s.%d.before" file n) before;
      Build.write_file (Printf.sprintf "%s.%d.after" file n) after
  | _ -> ()

let is_library path = Filename.basename path = "prelude.tes"

let with_comments text =
  let lines = String.split_on_char '\n' text in
  let n = ref 0 in
  let comment () = incr n; Printf.sprintf "# comment %d" !n in
  let often = Random.int 10 + 2 in
  let one line =
    let above = if Random.int often = 0 then [ String.make (Random.int 9) ' ' ^ comment () ] else [] in
    let blank = if Random.int (often * 2) = 0 then [ "" ] else [] in
    let line = if String.trim line <> "" && (not (String.contains line '#')) && Random.int often = 0 then line ^ " " ^ comment () else line in
    blank @ above @ blank @ [ line ]
  in
  String.concat "\n" (List.concat_map one lines)

let failed = ref 0
let cannot = ref 0
let tried = ref 0
let refused = ref 0

let wrong path what a b =
  incr failed;
  keep (!failed + !cannot) a b;
  if !failed <= 12 then (
    Printf.printf "%s: %s\n%!" path what;
    let a = String.split_on_char '\n' a and b = String.split_on_char '\n' b in
    let rec first n = function x :: a, y :: b when x = y -> first (n + 1) (a, b) | x :: _, y :: _ -> Printf.printf "  line %d: %s\n        : %s\n" n x y | x :: _, [] -> print_endline x | _, y :: _ -> print_endline y | _ -> () in
    first 1 (a, b))

let format ?most path text =
  incr tried;
  match Fmt.text ?most ~library:(is_library path) path text with
  | after -> Some after
  | exception Syntax.Mistake _ -> incr refused; None
  | exception Fmt.Cannot why ->
      incr cannot;
      if !cannot <= 12 then Printf.printf "%s: cannot: %s\n%!" path why;
      let after = try Fmt.laid_out ~most:(Option.value most ~default:Fmt.width) ~library:(is_library path) path text with Syntax.Mistake _ | Failure _ -> "" in
      keep !cannot text after;
      None

(* The text must be right already. *)
let try_one ?most path text =
  match format ?most path text with
  | None -> None
  | Some after ->
      if stream text <> stream after && not (String.length text > 0 && List.sort compare (stream text) = List.sort compare (stream after) && List.exists (fun w -> List.mem w [ "where"; "uses"; "requires"; "ensures"; "validates" ]) (stream text)) then
        wrong path "a comment moved" (String.concat "\n" (stream text)) (String.concat "\n" (stream after));
      (match format ?most path after with Some twice when twice <> after -> wrong path "twice is not once" after twice | _ -> ());
      Some after

let damaged ~count texts =
  let all = Array.of_list (List.filter (fun text -> text <> "") texts) in
  let accepted = ref 0 in
  for _ = 1 to count do
    let text = Pieces.damaged_definition Pieces.phrases all in
    match Parser.program ~placed:false "damaged.tes" text with
    | exception Syntax.Mistake _ -> ()
    | _ -> incr accepted; ignore (try_one ~most:(10 + Random.int 150) "damaged.tes" text)
  done;
  !accepted

(* One comment in any gap between two tokens of one definition: behind the first one, or on a line of its own. Many of these the parser refuses. *)
let in_gaps ~count texts =
  let definitions text =
    let rec go now all = function
      | [] -> List.rev now :: all
      | line :: rest when now <> [] && line <> "" && not (List.mem line.[0] [ ' '; ')'; ']'; '#' ]) -> go [ line ] (List.rev now :: all) rest
      | line :: rest -> go (line :: now) all rest
    in
    List.map (String.concat "\n") (go [] [] (String.split_on_char '\n' text))
  in
  let all = Array.of_list (List.concat_map definitions texts) in
  let accepted = ref 0 in
  for _ = 1 to count do
    let text = Pieces.pick all in
    let places = ref [] in
    match Lexer.read ~note:(fun ~from ~until:_ -> places := from :: !places) "" text with
    | exception Syntax.Mistake _ -> ()
    | _ -> (
        let i = Pieces.pick (Array.of_list !places) in
        let start = match String.rindex_from_opt text (max 0 (i - 1)) '\n' with Some k when i > 0 -> k + 1 | _ -> 0 in
        let front = String.sub text start (i - start) in
        (* What begins its line keeps its column. *)
        let is_first = String.trim front = "" in
        let col = if is_first then i - start else Pieces.pick [| 4; 8; 40 |] in
        let front = if is_first then String.make (Random.int 14) ' ' else front ^ if Random.bool () then " " else "\n" ^ String.make (Random.int 14) ' ' in
        let text = String.sub text 0 start ^ front ^ "# here\n" ^ String.make col ' ' ^ String.sub text i (String.length text - i) in
        match Parser.program ~placed:false "gap.tes" text with
        | exception Syntax.Mistake _ -> ()
        | _ -> incr accepted; ignore (try_one ~most:(10 + Random.int 150) "gap.tes" text))
  done;
  !accepted

(* The same program with other lines has to give the same, also with comments at random places. `wanted`: as fmt leaves it. *)
let other_lines path wanted =
  match try_one ~most:(10 + Random.int 150) path wanted with
  | None -> ()
  | Some other -> (
      (match format path other with Some again when again <> wanted -> wrong path "other lines give another look" wanted again | _ -> ());
      match try_one ~most:(10 + Random.int 150) path (with_comments other) with
      | None -> ()
      | Some other -> ignore (try_one path other))

(* ---- for the suite ---- *)

(* Not at the width of today, so that this need not change with it. The suite has no time for more; ./check all and ./land take all files. *)
let example (check : string -> got:string -> wanted:string -> unit) =
  let after = Build.read_file "look/after.tes" in
  check "tessera fmt, the look" ~got:(Fmt.text ~most:60 "before.tes" (Build.read_file "look/before.tes")) ~wanted:after;
  (* Twice as long a sum is about twice the work, not eight times as when each way to open brackets looked at all parts again. *)
  let work n =
    let long = "a ← " ^ String.concat " + " (List.init n (Printf.sprintf "f(%d)")) ^ "\n" in
    let count = Cost.count ~children:false in
    ignore (Fmt.text "long.tes" long);
    count ()
  in
  let small = work 120 in
  let is_even = match (small, work 240) with Some small, Some large -> large < 3.0 *. small | _ -> true (* nobody may count here *) in
  check "tessera fmt, a long sum" ~got:(string_of_bool is_even) ~wanted:"true";
  check "tessera fmt, twice" ~got:(Fmt.text ~most:60 "after.tes" after) ~wanted:after

let command tessera (check : string -> got:string -> wanted:string -> unit) folder =
  let file name = Filename.concat folder name in
  let one = file "look.tes" and link = file "link.tes" and wrong = file "look_wrong.tes" and good = file "look_good.tes" in
  let before = "f(x:I64)->I64<-x*2 # twice\n" and after = "f(x: I64) → I64 ← x × 2  # twice\n" in
  let refused = Printf.sprintf "%s:1:13: expected a type, found ←\n  f(x: I64) → ← 2\n  %s^\n" wrong (String.make 12 ' ') in
  Build.write_file one before;
  Unix.chmod one 0o751;
  Unix.symlink "look.tes" link;
  Build.write_file wrong "f(x: I64) → ← 2\n";
  Build.write_file good after;
  tessera [ "fmt"; "--check"; link; wrong; good ] ~wanted:(Printf.sprintf "%s\n%s(code 1)" link refused);
  check "tessera fmt --check writes nothing" ~got:(Build.read_file one) ~wanted:before;
  (* The one behind a mistake is written too. *)
  tessera [ "fmt"; wrong; link; good ] ~wanted:(Printf.sprintf "%s\n%s(code 1)" link refused);
  check "tessera fmt writes the file" ~got:(Build.read_file one) ~wanted:after;
  check "tessera fmt leaves a file with a mistake alone" ~got:(Build.read_file wrong) ~wanted:"f(x: I64) → ← 2\n";
  check "tessera fmt keeps the rights and the link" ~got:(Printf.sprintf "%o %b" (Unix.stat one).st_perm ((Unix.lstat link).st_kind = S_LNK)) ~wanted:"751 true";
  let lib = file "lib.tes" in
  Build.write_file lib "pub  Amount# of money\npub   self.amounts.total\n";
  tessera [ "fmt"; lib ] ~wanted:(lib ^ "\n(code 0)");
  check "tessera fmt knows what lib.tes offers" ~got:(Build.read_file lib) ~wanted:"pub Amount  # of money\npub self.amounts.total\n";
  Unix.chmod one 0o444;
  Build.write_file good before;
  Unix.chmod good 0o444;
  tessera [ "fmt"; one; good; "/dev/null" ]
    ~wanted:(Printf.sprintf "%s: Permission denied, so it stays as it was\n/dev/null: this is not a file with text, so it stays as it is\n(code 1)" good);
  check "tessera fmt leaves nothing beside a file" ~got:(String.concat " " (List.filter (String.starts_with ~prefix:".") (Array.to_list (Sys.readdir folder)))) ~wanted:""
