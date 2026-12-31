(* tessera show: what it says of a small package, and that it names all who call something (callers_say.ml; ./check callers asks that of all our packages). *)

open Tessera
open Harness

(* Two programs, a lib.tes, a file that nobody uses, and each kind of place where a name can stand. *)
let files =
  [
    ("lib.tes", "pub self.prices.total\npub Price\n");
    ( "prices.tes",
      "pub type Price ← ⟨cents: I64, currency: String⟩\n\n  pub plus(a: Price, b: Price) → Price ← ⟨..a, cents: a.cents + b.cents⟩\n\nzero ← 0\n\n## All of them together.\n## None: 0.\npub total(prices: Array Price) → (sum: I64)\n  \
       ensures sum ≥ zero ∨ any(prices, x ↦ x.cents < 0)\n  ← fold(prices, zero, (n,one)↦n+one.cents)\n\ntest total\n  [⟨cents: 2, currency: \"EUR\"⟩] ⇒ 2\n  [] ⇒ 0\n\ntest \"plus\"\n  \
       one ← Price⟨cents: 1, currency: \"EUR\"⟩\n  assert total([one, Price.plus(one, one)]) = 3\n" );
    ( "shop.tes",
      "read(text: String) → Array Price ←\n  parts ← words(text)\n  filterMap(parts, part ↦ match I64.parse(part)\n    Ok(cents) → Some(⟨cents, currency: \"EUR\"⟩)\n    Err(_) → None)\n\n\
       main(input: String) → String ←\n  found ← read(input)\n  f\"{self.prices.total(found)} {self.prices.total([])}\"\n" );
    ("other.tes", "all ← map([[Price⟨cents: 1, currency: \"USD\"⟩]], self.prices.total)\n\nmain(input: String) → String ← f\"{input}{all}\"\n");
    ("alone.tes", "pub read(prices: Array Price) → I64 ← self.prices.total(prices)\n");
  ]

let total =
  "# src/prices.tes:7-11\n\
   ## All of them together.\n\
   ## None: 0.\n\
   pub total(prices: Array Price) → (sum: I64)\n\
  \  ensures sum ≥ zero ∨ any(prices, x ↦ x.cents < 0)\n\
  \  ← fold(prices, zero, (n, one) ↦ n + one.cents)\n\n\
   # calls\n\
   zero: I64  # :5\n\n\
   # types\n\
   pub type Price ← ⟨cents: I64, currency: String⟩  # :1\n\n\
   # called at 3 places\n\
   # src/alone.tes:1 read: pub read(prices: Array Price) → I64 ← self.prices.total(prices)\n\
   # src/other.tes:1 all: all ← map([[Price⟨cents: 1, currency: \"USD\"⟩]], self.prices.total)\n\
   # src/shop.tes:9 main: f\"{self.prices.total(found)} {self.prices.total([])}\"\n\
   # offered in src/lib.tes:1; packages that use this one are not looked at\n\n\
   # tests\n\
   # :13 test total\n\
   # :17 test \"plus\"\n"

let price =
  "# src/prices.tes:1\n\
   pub type Price ← ⟨cents: I64, currency: String⟩\n\n\
   # functions below it\n\
   Price.plus(a: Price, b: Price) → Price  # :3\n\n\
   # in the signature or declaration of 4\n\
   self.alone.read(prices: Array Price) → I64  # src/alone.tes:1\n\
   Price.plus(a: Price, b: Price) → Price  # :3\n\
   total(prices: Array Price) → (sum: I64)  # :9\n\
  \  ensures sum ≥ zero ∨ any(prices, x ↦ x.cents < 0)\n\
   self.shop.read(text: String) → Array Price  # src/shop.tes:1\n\n\
   # made at 3 places\n\
   # src/other.tes:1 all: all ← map([[Price⟨cents: 1, currency: \"USD\"⟩]], self.prices.total)\n\
   # :3 Price.plus: pub plus(a: Price, b: Price) → Price ← ⟨..a, cents: a.cents + b.cents⟩\n\
   # src/shop.tes:4 read: Ok(cents) → Some(⟨cents, currency: \"EUR\"⟩)\n\
   # offered in src/lib.tes:2; packages that use this one are not looked at\n\n\
   # tests\n\
   # :13 test total\n\
   # :17 test \"plus\"\n"

let shop =
  "# src/shop.tes:7-9\n\
   main(input: String) → String ←\n\
  \  found ← read(input)\n\
  \  f\"{self.prices.total(found)} {self.prices.total([])}\"\n\n\
   # types of names\n\
   # found: Array Price\n\n\
   # calls\n\
   read(text: String) → Array Price  # :1\n\
   self.prices.total(prices: Array Price) → (sum: I64)  # src/prices.tes:9\n\
  \  ensures sum ≥ zero ∨ any(prices, x ↦ x.cents < 0)\n\n\
   # nobody calls it\n\n\
   # no test calls it directly\n"

let two = "# read stands for 2\nread(prices: Array Price) → I64  # tessera show alone.read, src/alone.tes:1\nread(text: String) → Array Price  # tessera show shop.read, src/shop.tes:1\n"

(* other.tes has a mistake: it says so, and shows what is known without it. *)
let without_other =
  "# src/prices.tes:3\n\
  \  pub plus(a: Price, b: Price) → Price ← ⟨..a, cents: a.cents + b.cents⟩\n\n\
   # types\n\
   pub type Price ← ⟨cents: I64, currency: String⟩  # :1\n\n\
   # nobody calls it in the files that check\n\n\
   # tests\n\
   # :17 test \"plus\"\n\n\
   # missing\n\
   # 1 file does not check, so nobody knows who names it there; first mistake: src/other.tes:3:22: expected I64, got String\n\
   # the word stands there at src/other.tes:1, src/other.tes:3\n"

let dark =
  "# src/other.tes:3\n\
   use(it: I64) → I64 ← \"plus\"\n\n\
   # nobody calls it in the files that check\n\n\
   # no test calls it directly in the files that check\n\n\
   # missing\n\
   # 1 file does not check, so nobody knows who names it there; first mistake: src/other.tes:3:22: expected I64, got String\n\
   # the types of names, and calls of what stands below a type: its own file is one of those\n"

(* A type with a rule, whose makers call it; a range; a signature with an arrow in a text; one name with two types. *)
let scores =
  "type Score ← ⟨points: I64⟩\n  requires isGood(points)\n\n  from(n: I64) → Result Score BrokenRule ← Score.make(⟨points: n⟩)\n\n  twice(x: Score) → Score ← ⟨..x, points: x.points × 2⟩\n\n\
   isGood(n: I64) → Bool ← n ≥ 0\n\ntype Day ← I64[1..=7]\n\nfirst() → Day ← 1\n\narrow(x: String) → String\n  requires x ≠ \"←\"\n  requires length(x) > 0\n  ← x\n\n\
   caller() → String ← arrow(\"a\")\n\ntwice(a: Option I64, b: Option String) → String ←\n  one ← match a\n    Some(x) → f\"{x}\"\n    None → \"\"\n  match b\n    Some(x) → x\n    None → one\n\n\
   test \"make\"\n  assert isOk(Score.make(⟨points: 1⟩))\n\nbehind() → Bool ← isGood(1)\n"

let score =
  "# src/other.tes:1-2\n\
   type Score ← ⟨points: I64⟩\n\
  \  requires isGood(points)\n\n\
   # functions below it\n\
   Score.from(n: I64) → Result Score BrokenRule  # :4\n\
   Score.twice(x: Score) → Score  # :6\n\n\
   # in the signature or declaration of 2\n\
   Score.from(n: I64) → Result Score BrokenRule  # :4\n\
   Score.twice(x: Score) → Score  # :6\n\n\
   # made at 2 places\n\
   # :4 Score.from: from(n: I64) → Result Score BrokenRule ← Score.make(⟨points: n⟩)\n\
   # :6 Score.twice: twice(x: Score) → Score ← ⟨..x, points: x.points × 2⟩\n\n\
   # tests\n\
   # :29 test \"make\"\n"

let day = "# src/other.tes:10\ntype Day ← I64[1..=7]\n\n# in the signature or declaration of 1\nfirst() → Day  # :12\n\n# where a value becomes one is not known: it is a name for the type behind the ←\n"

let caller =
  "# src/other.tes:19\ncaller() → String ← arrow(\"a\")\n\n# calls\narrow(x: String) → String  # :14\n  requires x ≠ \"←\"\n  requires length(x) > 0\n\n# nobody calls it\n\n# no test calls it directly\n"

(* After each of these edits show says the same with what is kept as without. Each changes what a name in a file that stays as it is means, or where it stands. *)
let edits =
  [
    ("a line in front", "prices.tes", "\n# A line.\n" ^ List.assoc "prices.tes" files);
    ("another type of a constant that says none", "prices.tes", "zero ← 1\n\npub type Price ← ⟨cents: I64, currency: String⟩\n\npub total(prices: Array Price) → I64 ← fold(prices, zero, (n, one) ↦ n + one.cents)\n");
    ("a function below a type of another file", "kinds.tes", "pub type Kind ← ⟨n: I64⟩\n\n  pub worth(k: Kind) → I64 ← k.n\n\npub type Other ← ⟨m: I64⟩\n\n  pub worth(k: Other) → I64 ← k.m\n\npub pick(n: I64) → Kind ← ⟨n⟩\n");
    ("that is called without its name, and moves", "user.tes", "pub use(n: I64) → I64 ← self.kinds.pick(n) → worth\n\ntest \"use\"\n  assert use(1) = 1\n");
    ("the same call means another one, and only the other file has changed", "kinds.tes", "pub type Kind ← ⟨n: I64⟩\n\n  pub worth(k: Kind) → I64 ← k.n\n\npub type Other ← ⟨m: I64⟩\n\n  pub worth(k: Other) → I64 ← k.m\n\npub pick(m: I64) → Other ← ⟨m⟩\n");
    ("the type goes to another file, and a mistake", "kinds.tes", "one ← 1\n");
    ("and is there", "kinds2.tes", "pub type Kind ← ⟨n: I64⟩\n\n  pub less(k: Kind) → I64 ← k.n - 1\n\n  pub worth(k: Kind) → I64 ← less(k)\n");
  ]

let () = part __FILE__ ~side:"small ones" (fun () ->
  apart (fun check ->
      let root = Filename.temp_dir ~temp_dir:folder "show" "" in
      let inside = Packages.into root in
      List.iter (fun (name, text) -> Build.write_file (Filename.concat inside name) text) files;
      let here = Sys.getcwd () in
      Sys.chdir root;
      let answers ?json names = match Show.answers ?json ~keep:max_int ~disk:Build.disk ~file:None names with _, text -> text | exception Show.Cannot why -> why in
      let says names wanted = check ("tessera show " ^ String.concat " " names) ~got:(answers names) ~wanted in
      says [ "total" ] total;
      let cache = Sys.getenv_opt "XDG_CACHE_HOME" in
      Unix.putenv "XDG_CACHE_HOME" (Filename.concat root "cache");
      let last = ref (fun () -> []) in
      let same title = check ("tessera show with what is kept: " ^ title) ~got:(String.concat "\n" (!last ())) ~wanted:"" in
      List.iter
        (fun (title, name, text) ->
          Build.write_file (Filename.concat inside name) text;
          last := Callers_say.when_kept None;
          same title)
        edits;
      (* What is kept can be gone or damaged. *)
      let kept = Build.cache_folder "checked" in
      let each ending work = Array.iter (fun name -> if Filename.check_suffix name ending then work (Filename.concat kept name)) (Sys.readdir kept) in
      let count = ref 0 in
      each ".listed" (fun path -> incr count; Build.write_file path "damaged, and long enough for a digest");
      check "lists are kept" ~got:(string_of_bool (!count > 10)) ~wanted:"true";
      same "damaged lists";
      each ".rest" Sys.remove;
      same "the functions are gone, the lists not";
      check "they are kept again" ~got:(string_of_bool (Array.exists (fun name -> Filename.check_suffix name ".rest") (Sys.readdir kept))) ~wanted:"true";
      List.iter (fun name -> Sys.remove (Filename.concat inside name)) [ "kinds.tes"; "kinds2.tes"; "user.tes" ];
      List.iter (fun (name, text) -> Build.write_file (Filename.concat inside name) text) files;
      (* Somebody writes the file while show is at work, and takes that back. First each file is read to see whether it can be, then for the check. *)
      last := Callers_say.when_kept None;
      (* An empty one: with something missing show begins again, and reads all anew. *)
      Unix.putenv "XDG_CACHE_HOME" (Filename.concat root "cache2");
      let seen = Hashtbl.create 8 in
      let read path =
        let found = Build.disk.read path in
        Hashtbl.add seen path ();
        if List.length (Hashtbl.find_all seen path) > 2 then Result.map (fun text -> "early ← 1\n\n\n" ^ text) found else found
      in
      ignore (Show.answers ~keep:0 ~disk:{ Build.disk with read } ~file:None [ "total"; "Kind" ]);
      same "a file that is another one for a moment";
      Unix.putenv "XDG_CACHE_HOME" (Option.value ~default:"" cache);
      (* What the package has not, but the library: its own names go first. *)
      let of_library name = snd (Library.answer ~all:false ~as_json:false name) in
      says [ "std.fs.list"; "join"; "Array.first" ] (String.concat "\n" (List.map of_library [ "std.fs.list"; "join"; "Array.first" ]));
      (* A file that cannot be read may have a `map`, but no Array.map. *)
      Build.write_file "src/broken.tes" "map(x ← 1\n";
      let map = String.concat "\n" (List.map of_library [ "Array.map" ]) in
      says [ "Array.map" ] map;
      let found = snd (Show.answers ~keep:0 ~disk:Build.disk ~file:None [ "map" ]) in
      check "show map, and a file that cannot be read has the word" ~got:(String.concat "\n" (List.filter (String.starts_with ~prefix:"Array.map(") (String.split_on_char '\n' found) @ [ (if Shown.contains found "src/broken.tes:1" then "and the file" else "") ]))
        ~wanted:"Array.map(xs: Array a, f: a → b) → Array b\nand the file";
      Unix.unlink "src/broken.tes";
      says [ "String.trims" ] "# there is no String.trims in src/; the nearest in the library: String.trim\n";
      says [ "len" ] "# there is no len in src/; write length(xs) (of a String in characters, not in bytes)\n";
      says [ "Array.hea" ] "# there is no Array.hea in src/; all that the library has there: tessera show Array\n";
      says [ "self.prices.total"; "nothing" ] (total ^ "\n# there is no nothing in src/\n");
      says [ "Price" ] price;
      says [ "shop.main" ] shop;
      says [ "read" ] two;
      (* A package has types with the same names: those are others. *)
      let toml = Build.read_file "tessera.toml" in
      Build.write_file "tessera.toml" (toml ^ "[dependencies]\ngoods = { path = \"goods\" }\n");
      Build.make_folder "goods/src";
      Build.write_file "goods/tessera.toml" "[package]\nname = \"goods\"\n";
      List.iter (fun name -> Build.write_file ("goods/src/" ^ name) "pub type Price ← ⟨n: I64⟩\n") [ "lib.tes" ];
      Build.write_file "goods/src/more.tes" "pub worth(p: Price) → I64 ← p.n\n";
      says [ "goods.worth" ]
        "# goods/src/more.tes:1\npub worth(p: Price) → I64 ← p.n\n\n# types\npub type Price ← ⟨n: I64⟩  # goods/src/lib.tes:1\n\n# nobody calls it\n\n# no test calls it directly\n\n\
         # missing\n# who calls it in goods itself: ask in the folder of that package\n";
      says [ "Price" ] price;
      says [ "goods.Price" ]
        "# goods/src/lib.tes:1\npub type Price ← ⟨n: I64⟩\n\n# nobody makes one\n\n# no test makes one\n\n# missing\n# who calls it in goods itself: ask in the folder of that package\n";
      Build.write_file "tessera.toml" toml;
      check "tessera show of a file" ~got:(match Show.answers ~keep:max_int ~disk:Build.disk ~file:(Some "src/shop.tes") [ "main" ] with _, text -> text) ~wanted:shop;
      check "who calls a function breaks if it gets another name" ~got:(match Callers_say.package "." with functions, places, wrong -> String.concat "\n" (Printf.sprintf "%d %d" functions places :: wrong)) ~wanted:"4 12";
      Build.write_file "src/other.tes" "# The name plus.\n\nuse(it: I64) → I64 ← \"plus\"\n";
      says [ "plus" ] without_other;
      says [ "use" ] dark;
      (* A definition in a file that nobody can read is not one that does not exist. *)
      Build.write_file "src/other.tes" "k(n: I64) → I64 ← (n\n\nzed ← 1\n";
      says [ "zed" ] "# there is no zed in src/ in the files that can be read\n\n# missing\n# 1 file does not check, so nobody knows who names it there; first mistake: src/other.tes:3:1: expected , or ), found zed\n# the word stands there at src/other.tes:3\n";
      Build.write_file "src/other.tes" scores;
      says [ "Score" ] score;
      says [ "Day" ] day;
      (* Directly behind a test. *)
      says [ "isGood" ]
        "# src/other.tes:8\nisGood(n: I64) → Bool ← n ≥ 0\n\n# called at 2 places\n# :2 Score: requires isGood(points)\n# :32 behind: behind() → Bool ← isGood(1)\n\n# no test calls it directly\n";
      says [ "caller" ] caller;
      check "names with two types in tessera show --json" ~got:(let text = answers ~json:true [ "twice" ] in List.nth (Str.split (Str.regexp_string "\"names\": ") text) 1 |> fun text -> String.sub text 0 (String.index text ']' + 1)) ~wanted:"[{\"name\": \"one\", \"type\": \"String\"}, {\"name\": \"x\", \"type\": \"I64\"}, {\"name\": \"x\", \"type\": \"String\"}]";
      check "who makes a value of a type breaks if it gets another field" ~got:(match Callers_say.package "." with _, _, wrong -> String.concat "\n" wrong) ~wanted:"";
      Sys.chdir here;
      let wrong folder = match Callers_say.package folder with _, _, wrong -> String.concat "\n" wrong in
      check "tessera show names all callers in programs/stock" ~got:(wrong "../programs/stock") ~wanted:""))
