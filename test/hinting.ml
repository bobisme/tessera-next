(* What `tessera check` prints of its hints, with and without git. *)

open Tessera

type tessera = ?check:bool -> string list -> wanted:string -> unit

let head = "a good program. But check cannot tell whether these calls keep what the function requires; if not, the program stops there:\n"
let repair = "Add an if, or an ensures to the function that the value comes from.\n"

let command (tessera : tessera) (check : Keys.check) cache =
  let folder = Filename.concat (Filename.dirname cache) "hints" in
  let root = folder in
  let folder = Packages.into root in
  let file name = Filename.concat folder name in
  let main = file "main.tes" and other = file "other.tes" in
  let git words = ignore (Build.must "git" "git" ([ "-C"; root; "-c"; "user.name=a"; "-c"; "user.email=a"; "-c"; "commit.gpgsign=false" ] @ words)) in
  let hints ?(all = false) wanted = tessera ([ "check"; main ] @ if all then [ "--all" ] else []) ~wanted:(wanted ^ "(code 0)") in
  let need = "need(n: I64) → I64\n  requires n > 0\n  ← n\n" in
  let count ?(only = false) n = Printf.sprintf "%s%d older hint%s: tessera check %s --all\n" (if only then "a good program; " else "") n (if n = 1 then "" else "s") main in
  (* ---- without git ---- *)
  Build.write_file main (need ^ "f(n: I64) → I64 ← if n > 0 then need(n) else 1\n");
  hints "";
  let many = String.concat "" (List.init 8 (fun i -> Printf.sprintf "f%d(n: I64) → I64 ← need(n)\n" i)) in
  let all_places = String.concat ", " (List.init 8 (fun i -> Printf.sprintf "%d:20" (i + 4))) in
  Build.write_file main (need ^ many);
  hints (Printf.sprintf "%s  need requires n > 0: %s:4:20, 5:20, 6:20, 7:20, 8:20, 9:20 and 2 more\n%s" head main repair);
  hints ~all:true (Printf.sprintf "%s  need requires n > 0: %s:%s\n%s" head main all_places repair);
  let several = String.concat "" (List.init 12 (fun i -> Printf.sprintf "n%d(n: I64) → I64\n  requires n > %d\n  ← n\ng%d(n: I64) → I64 ← n%d(n)\n" i i i i)) in
  let line i = Printf.sprintf "  n%d requires n > %d: %s:%d:%d\n" i i main ((4 * i) + 4) (if i < 10 then 20 else 21) in
  Build.write_file main several;
  hints (head ^ String.concat "" (List.init 10 line) ^ Printf.sprintf "  and 2 more conditions: tessera check %s --all\n" main ^ repair);
  hints ~all:true (head ^ String.concat "" (List.init 12 line) ^ repair);
  Build.write_file main "g(xs: Array I64) → I64\n  requires any(xs, x ↦ x > 0)\n  ← length(xs)\nf(xs: Array I64) → I64 ← if any(xs, x ↦ x > 0) then g(xs) else 0\n";
  hints
    (Printf.sprintf "%s  g requires any(xs, x ↦ x > 0): %s:4:53\n%sAn if with the same x ↦ … does not count: written twice, they are two functions. Give it a name, and use that in both places.\n" head main
       repair);
  (* Forty lines that each use the one before twice: 2^40 ways through them. Nobody can say what comes out, but modulo(x40, 7) + 1 is above 0. *)
  let forty line = String.concat "" (List.init 40 line) in
  let flags = String.concat ", " (List.init 40 (Printf.sprintf "b%d: Bool")) in
  let row = Printf.sprintf "row(xs0: Array I64, %s) → I64\n  requires length(xs0) > 0\n  ←\n%s  need(length(xs40))\n" flags (forty (fun k -> Printf.sprintf "  xs%d ← if b%d then [..xs%d, 1] else reverse(xs%d)\n" (k + 1) k k k)) in
  let steps = Printf.sprintf "steps(x0: I64, %s) → I64\n  requires x0 > 0\n  ←\n%s  need(x40) + need(modulo(x40, 7) + 1)\n" flags (forty (fun k -> Printf.sprintf "  x%d ← if b%d then x%d + 1 else x%d × 2\n" (k + 1) k k k)) in
  let flagged = Printf.sprintf "flagged(x: I64, %s) → I64\n  ←\n  c0 ← x > 0\n%s  if c40 then need(x) + need(length([x])) else 1\n" flags (forty (fun k -> Printf.sprintf "  c%d ← (c%d ∧ b%d) ∨ (¬b%d ∧ c%d)\n" (k + 1) k k k k)) in
  (* The items of a long table do not use up the steps. With fewer of them they would not either if each were looked at again and again. *)
  let table = Printf.sprintf "table(i: I64) → I64 ←\n  xs ← [%s]\n  if xs[i] > 3 then need(xs[i]) + need(xs[i + 1]) else 1\n" (String.concat ", " (List.init 10_500 string_of_int)) in
  Build.write_file main (need ^ row ^ steps ^ flagged ^ "last(n: I64) → I64 ← need(n)\n" ^ table);
  hints (Printf.sprintf "%s  need requires n > 0, which is too much to work out: %s:47:3, 91:3, 135:15\n  need requires n > 0: %s:136:22, 139:35\n%s" head main main repair);
  let drops = "a good program. But a new state is dropped, and the old one is used after it:\n" in
  let dropped line = Printf.sprintf "  %s:%d:3: next gets state and gives back a new State, dropped with _; line %d still uses the old state\n    write new in place of _, and use new; if you mean the old one: n ← next(…).0\n" main line (line + 1) in
  let state = "type State ← ⟨at: I64⟩\nnext(state: State) → (I64, State) ← (state.at, ⟨at: state.at + 1⟩)\n" in
  let use name = name ^ "(state: State) → I64 ←\n  (n, _) ← next(state)\n  n + state.at\n" in
  Build.write_file main (state ^ use "f");
  hints (drops ^ dropped 4);
  Build.write_file main (state ^ String.concat "" (List.init 11 (fun i -> use (Printf.sprintf "f%d" i))));
  hints (Printf.sprintf "%s%s  and 1 more: tessera check %s --all\n" drops (String.concat "" (List.init 10 (fun i -> dropped ((3 * i) + 4)))) main);
  hints ~all:true (drops ^ String.concat "" (List.init 11 (fun i -> dropped ((3 * i) + 4))));
  (* Both kinds. *)
  Build.write_file main (state ^ use "f" ^ need ^ "g(n: I64) → I64 ← need(n)\n");
  let tail = String.sub head 20 (String.length head - 20) in
  hints (Printf.sprintf "%s%sAnd %s  need requires n > 0: %s:9:19\n%s" drops (dropped 4) tail main repair);
  (* A type of one's own in a table that is written, until a property asks whether its parse reads the look. The type of a library, words, and tables that are only read need none. *)
  let cents = "type Cents ← Cents(I64)\n  f\"{Cents(n)}\" ← f\"{n} ct\"\n\n  parse(text: String) → Result Cents String ← Err(text)\n\ntype Level ← Low as \"low\" | High as \"high\"\n" in
  let rows = cents ^ "type Row ← ⟨day: std.date.Date, level: Level, price: Option Cents⟩\n" in
  let property = "property \"Cents.parse reads what the look writes\"\n  for x: Cents\n    assert Cents.parse(f\"{x}\") = Ok(x)\n" in
  Build.write_file main (rows ^ "read(text: String) → Result (Array Row) std.csv.CsvError ← (Array Row).fromCsv(text)\n");
  hints "";
  Build.write_file main (rows ^ "write(rows: Array Row) → String ← toCsv(rows)\nagain(rows: Array Row) → String ← toCsv(rows)\n");
  hints
    (Printf.sprintf "a good program. But no property asks parse whether it reads what the look of these types writes into a table:\n  %s:8:35: Cents\n    %s" main
       (String.concat "\n    " (String.split_on_char '\n' (String.trim property)) ^ "\n"));
  Build.write_file main (rows ^ "write(rows: Array Row) → String ← toCsv(rows)\n" ^ property);
  hints "";
  Build.write_file main (rows ^ "write(rows: Array Row) → String ← toCsv(rows)\nproperty \"there and back\"\n  for rows: Array Row\n    assert (Array Row).fromCsv(toCsv(rows)) = Ok(rows)\n");
  hints "";
  let write = "read(text: String) → Result (Array Row) std.csv.CsvError ← (Array Row).fromCsv(text)\nwrite(rows: Array Row) → String ← toCsv(rows)\n" in
  let back body = Printf.sprintf "property \"back\"\n  for rows: Array Row, t: String\n    assert %s\n" body in
  let proposed line = Printf.sprintf "a good program. But no property asks parse whether it reads what the look of these types writes into a table:\n  %s:%d:35: Cents\n    %s\n" main line (String.concat "\n    " (String.split_on_char '\n' (String.trim property))) in
  (* Through one's own functions; but not if it only reads. *)
  Build.write_file main (rows ^ write ^ back "read(write(rows)) = Ok(rows)");
  hints "";
  Build.write_file main (rows ^ write ^ back "isOk(read(t)) ∨ rows = rows");
  hints (proposed 9);
  Build.write_file main (rows ^ write ^ back "isOk(Cents.parse(t)) ∨ rows = rows");
  hints (proposed 9);
  Build.write_file main (rows ^ "write(rows: Array Row) → String ← toCsv(rows)\nread: String → Result (Array Row) std.csv.CsvError ← (Array Row).fromCsv\n" ^ back "read(write(rows)) = Ok(rows)");
  hints "";
  (* A type whose parts are larger types without an end: a property for it would be refused. *)
  Build.write_file main (Str.global_replace (Str.regexp_string "Cents(I64)") "Cents(I64, Nest I64)" (Str.global_replace (Str.regexp_string "Cents(n)") "Cents(n, _)" rows) ^ "type Nest a ← Flat(a) | Deep(Nest (a, a))\nwrite(rows: Array Row) → String ← toCsv(rows)\n");
  hints "";
  (* A constant writes one as well. *)
  Build.write_file main (rows ^ "headers: Array Row → String     ← toCsv\n");
  hints (proposed 8);
  (* No property could draw or compare these. *)
  Build.write_file main "type Fn ← Fn(I64 → I64)\n  f\"{Fn(_)}\" ← \"f\"\n\n  parse(text: String) → Result Fn String ← Err(text)\ntype Row ← ⟨f: Fn, n: I64⟩\nwrite(rows: Array Row) → String ← toCsv(rows)\n";
  hints "";
  Build.write_file main "type Num ← Num(I64)\n  f\"{Num(n)}\" ← f\"{n}\"\n\n  parse(text: String) → Result Num (I64 → I64) ← Ok(Num(length(text)))\ntype Row ← ⟨f: Num, n: I64⟩\nwrite(rows: Array Row) → String ← toCsv(rows)\n";
  hints "";
  (* An effect that is not used: ten of them, and all. *)
  let allow = "a good program. But these signatures allow more than the function does:\n" in
  let take_out = "Take it out, unless callers should be ready for it: they have to say it too.\n" in
  let unused i = Printf.sprintf "  %s:%d:8: f%d does not use stdout\n" main ((3 * i) + 2) i in
  Build.write_file main (String.concat "" (List.init 11 (fun i -> Printf.sprintf "f%d(n: I64) → I64\n  uses stdout\n  ← n\n" i)));
  hints (Printf.sprintf "%s%s  and 1 more: tessera check %s --all\n%s" allow (String.concat "" (List.init 10 unused)) main take_out);
  hints ~all:true (allow ^ String.concat "" (List.init 11 unused) ^ take_out);
  (* ---- with git ---- *)
  git [ "init"; "-q" ];
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\n");
  let first = Printf.sprintf "%s  need requires n > 0: %s:4:19\n%s" head main repair in
  hints first (* no commit *);
  Build.write_file other "a ← 1\n";
  git [ "add"; "src/other.tes" ];
  git [ "commit"; "-qm"; "a" ];
  hints first (* a file that git does not know is no old one *);
  let start = "\n" ^ need ^ "f(n: I64) → I64 ← need(n)\n" in
  let safe body = Build.write_file other ("pub safe(n: I64) → (m: I64)\n" ^ body) in
  safe "  ensures m > 0\n  ← max(n, 1)\n";
  Build.write_file main (start ^ "g(n: I64) → I64 ← need(self.other.safe(n))\n");
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "b" ];
  hints (count ~only:true 1);
  hints ~all:true (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s" head main repair);
  if Fully.now then (
  (* Another definition above it: the old hint has other lines now. *)
  Build.write_file main (start ^ "h(n: I64) → I64 ← need(n - 1)\ng(n: I64) → I64 ← need(self.other.safe(n))\n");
  hints (Printf.sprintf "%s  need requires n > 0: %s:6:19\n%s%s" head main repair (count 1));
  Build.write_file main ("# more\n\nk ← 3\n" ^ start ^ "g(n: I64) → I64 ← need(self.other.safe(n)) + k\n");
  hints (count ~only:true 1);
  (* A type that stands alone was in another file. *)
  let row = "pub type Row ← ⟨n: I64⟩\n" and third = file "third.tes" and before = Build.read_file other in
  let rows more = Build.write_file main (need ^ more ^ "f(r: Row) → I64 ← need(r.n)\n") in
  Build.write_file third row;
  rows "";
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "rows" ];
  Sys.remove third;
  Build.write_file other (before ^ row);
  rows "# more\n\n";
  hints (count ~only:true 1);
  Build.write_file other before;
  (* A state that the last commit dropped as well, and a new one. *)
  Build.write_file main (state ^ use "f");
  git [ "commit"; "-qam"; "states" ];
  hints (count ~only:true 1);
  Build.write_file main (state ^ use "g" ^ use "f");
  hints (drops ^ dropped 4 ^ count 1);
  Build.write_file main (start ^ "g(n: I64) → I64 ← need(self.other.safe(n))\n");
  git [ "commit"; "-qam"; "back" ];
  (* An effect that the last commit had as well. *)
  Build.write_file main "f(n: I64) → I64\n  uses stdout\n  ← n\n";
  git [ "commit"; "-qam"; "effects" ];
  hints (count ~only:true 1);
  Build.write_file main (start ^ "g(n: I64) → I64 ← need(self.other.safe(n))\n");
  git [ "commit"; "-qam"; "back again" ];
  (* The definition itself has changed. *)
  Build.write_file main (Str.global_replace (Str.regexp_string "← need(n)") "← need(n) + 1" start ^ "g(n: I64) → I64 ← need(self.other.safe(n))\n");
  hints (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s" head main repair);
  (* Nothing in main.tes has changed, but what it calls promises less. *)
  Build.write_file main (start ^ "g(n: I64) → I64 ← need(self.other.safe(n))\n");
  safe "  ensures m ≥ 0\n  ← max(n, 1)\n";
  hints (Printf.sprintf "%s  need requires n > 0: %s:6:19\n%s%s" head main repair (count 1));
  (* The old program used a file that is gone. *)
  Sys.remove other;
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\ng(n: I64) → I64 ← need(n - 2)\n");
  hints (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s%s" head main repair (count 1));
  (* The old program does not compile: nobody knows what is new. *)
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\ng(n: I64) → I64 ← need(\"\")\n");
  git [ "commit"; "-qam"; "c" ];
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\n");
  hints first;
  (* A package that promises less, and nothing else is new. *)
  let rates = Filename.concat root "rates" in
  let rate least = Build.write_file (Filename.concat rates "src/lib.tes") (Printf.sprintf "pub rate(n: I64) → (r: I64)\n  ensures r ≥ %d\n  ← max(n, %d)\n" least least) in
  let is_new = Build.read_file main and manifest = Filename.concat root Manifest.file in
  let toml = Build.read_file manifest in
  Build.make_folder (Filename.concat rates "src");
  Build.write_file (Filename.concat rates Manifest.file) "[package]\nname = \"rates\"\n";
  Build.write_file manifest (toml ^ "[dependencies]\nrates = { path = \"rates\" }\n");
  Build.write_file main (need ^ "f(n: I64) → I64 ← need(n)\ng(n: I64) → I64 ← need(rates.rate(n))\n");
  rate 1;
  git [ "add"; "." ];
  git [ "commit"; "-qm"; "a package" ];
  rate 0;
  hints (Printf.sprintf "%s  need requires n > 0: %s:5:19\n%s%s" head main repair (count 1));
  (* Git does not know the package any more. *)
  git [ "rm"; "-rq"; "--cached"; "rates" ];
  git [ "commit"; "-qam"; "without" ];
  hints (Printf.sprintf "a good program; 2 older hints (if this is as it was, which git does not know: %s): tessera check %s --all\n" rates main);
  Build.write_file manifest toml;
  Build.write_file main is_new;
  (* What git says makes no sense. *)
  let path = Sys.getenv "PATH" and fake = file "fake" in
  Build.make_folder fake;
  Build.write_file (Filename.concat fake "git") "#!/bin/sh\nprintf 'a blob 500\\nx\\n'\n";
  Unix.chmod (Filename.concat fake "git") 0o755;
  Unix.putenv "PATH" (fake ^ ":" ^ path);
  hints first;
  Unix.putenv "PATH" path;
  check "the program is still there" ~got:(string_of_bool (Sys.file_exists main)) ~wanted:"true")
