(* To which files does some code get? src/reach.ml, and Check.of_tests. In each program here there is one way only to the file `far`, of another kind each time: whoever forgets this
   kind does not read `far`, and then it is missing here. *)

open Tessera
open Harness

let far = "pub far(n: I64) → I64 ← n + 1\n"
let kind = "pub type Kind ← New | Old\n"
let with_look = kind ^ "  f\"{k}\" ← f\"{self.far.far(1)}\"\n"

(* A function with a promise is read each time, with all that it gets to, since `test` tries it. *)
let promises = [ "requires"; "validates"; "ensures" ]

(* What the way is, the test of the file `near`, and the files behind it. *)
let ways =
  [
    ("a call", "test \"a\"\n  assert self.far.far(1) = 2\n", []);
    ("a call in a call", "test \"a\"\n  assert self.mid.mid(1) = 2\n", [ ("mid", "pub mid(n: I64) → I64 ← self.far.far(n)\n") ]);
    ("a function as a value", "test \"a\"\n  assert map([1], self.far.far) = [2]\n", []);
    ("a constant", "test \"a\"\n  assert self.mid.limit = 2\n", [ ("mid", "pub limit: I64 ← self.far.far(1)\n") ]);
    ("requires", "test \"a\"\n  assert self.mid.mid(1) = 1\n", [ ("mid", "pub mid(n: I64) → I64\n  requires n < self.far.far(n)\n  ← n\n") ]);
    ("validates", "test \"a\"\n  assert self.mid.mid(1) = Ok(1)\n", [ ("mid", "pub mid(n: I64) → Result I64 String\n  validates n < self.far.far(n) else \"no\"\n  ← Ok(n)\n") ]);
    ("ensures", "test \"a\"\n  assert self.mid.mid(1) = 1\n", [ ("mid", "pub mid(n: I64) → (m: I64)\n  ensures m < self.far.far(n)\n  ← n\n") ]);
    ("the look of a case", "test \"a\"\n  assert f\"{Kind.New}\" = \"2\"\n", [ ("mid", with_look) ]);
    ("the look of a type inside of another one", "property \"a\"\n  for page: Page\n    assert f\"{page}\" = f\"{page}\"\n", [ ("page", "pub type Page ← ⟨kind: Kind, n: I64⟩\n"); ("mid", with_look) ]);
    ("an operator", "test \"a\"\n  assert self.mid.one + self.mid.one = self.mid.one\n",
      [ ("mid", "pub type Cents ← Cents(I64)\n  Cents(a) + Cents(b) ← Cents(a + b - self.far.far(1) + 1)\npub one: Cents ← Cents(1)\n") ]);
    ("an order that sort takes", "test \"a\"\n  assert length(sort([self.mid.one])) = 1\n", [ ("mid", "pub type Cents ← Cents(I64)\n  Cents(a) < Cents(b) ← self.far.far(a) < self.far.far(b)\npub one: Cents ← Cents(1)\n") ]);
    ("toJson", "test \"a\"\n  assert toJson([Kind.New]) = \"[2]\"\n", [ ("mid", kind ^ "  toJson(k: Kind) → String ← f\"{self.far.far(1)}\"\n") ]);
    ("a parse that reads a table", "type Row ← ⟨price: self.mid.Cents, n: I64⟩\ntest \"a\"\n  assert isOk((Array Row).fromCsv(\"price,n\\n1,2\"))\n",
      [ ("mid", "pub type Cents ← Cents(I64)\n  f\"{Cents(n)}\" ← f\"{n}\"\n  pub parse(text: String) → Result Cents String ← Ok(Cents(self.far.far(1)))\n") ]);
    ("a rule", "property \"a\"\n  for r: Range\n    assert r.low ≤ r.high\n", [ ("mid", "pub type Range ← ⟨low: I64, high: I64⟩\n  requires low ≤ high ∧ self.far.far(1) = 2\n") ]);
    ("a default", "test \"a\"\n  p: Page ← ⟨n: 1, ..⟩\n  assert p.m = 2\n", [ ("mid", "pub type Page ← ⟨n: I64, m: I64 ← self.far.far(1)⟩\n") ]);
  ]

let checked ?(wanted = Reach.Whole) files =
  let read path = Option.to_result ~none:"no such file" (List.assoc_opt path files) in
  match Files.program ~keep:0 ~wanted ~package:Manifest.somewhere ~files:(fun () -> List.map fst files) ~read "main.tes" (List.assoc "main.tes" files) with
  | Ok program, _ -> program
  | Error ((pos, message) :: _), _ | (exception Syntax.Mistake (pos, message)) -> failwith (Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message)
  | Error [], _ -> assert false

(* The keys of its tests, and the code of all that they get to. *)
let made program =
  let ({ tests; functions; _ } : Lower.tests) = Lower.all_tests program in
  let works = List.map (fun (test : Lower.test) -> test.work) tests in
  (Unchanged.keys ~setup:"" functions works, List.map Core.print (Unchanged.needed functions works))

let parted ?(passed = fun _ -> false) files =
  let part = ref None in
  let program = checked ~wanted:(Tests { setup = ""; passed = List.map passed; on_part = (fun one -> part := Some one) }) files in
  (program, (Option.get !part : Reach.part))

(* `lone` is there so that some file is never read. Its test stands behind that of `near`. *)
let program near files =
  let files = (("near", near ^ "pub nothing: I64 ← 0\n") :: files) @ [ ("far", far); ("lone", "pub lone(n: I64) → I64 ← n\ntest \"lone\"\n  assert lone(1) = 1\n") ] in
  let uses = List.map (fun (name, _) -> Printf.sprintf "self.%s.%s" name (match name with "near" -> "nothing" | "far" -> "far(1)" | "lone" -> "lone(1)" | _ -> "")) files in
  let uses = List.filter (fun one -> not (String.ends_with ~suffix:"." one)) uses in
  ("main.tes", Printf.sprintf "all: I64 ← %s\nmain(input: String) → String ← f\"{all}\"\n" (String.concat " + " uses)) :: List.map (fun (name, text) -> (name ^ ".tes", text)) files

let is_there (program : Typed.program) file = Hashtbl.fold (fun id _ found -> found || fst (Types.split_file id) = file) program.functions false

let edited name change files = List.map (fun (file, text) -> (file, if file = name ^ ".tes" then change text else text)) files
let replaced old new_ text = Str.global_replace (Str.regexp_string old) new_ text

let work () =
  Keys.with_cache @@ fun _ ->
  let check name ~got ~wanted = check ("files that a test reaches: " ^ name) ~got ~wanted in
  let one (name, near, files) =
    match
      let files = program near files in
      let whole = checked files in
      (* Now everything is kept, and only what somebody asks for is read. *)
      let some, part = parted files in
      let near_key = fst (List.hd part.looked_at) in
      let lone_only, _ = parted ~passed:(( = ) near_key) files in
      let changed = edited "far" (replaced "n + 1" "1 + n") files in
      let _, after = parted ~passed:(fun key -> List.mem_assoc key part.looked_at) changed in
      [
        (if is_there some "far" then "far is there" else "far is missing");
        (if made some = made whole then "the same code" else "other code");
        (if is_there lone_only "far" then "far is read for lone" else "far is not read for lone");
        Printf.sprintf "%d left out and %d looked at after a change in far" after.left_out (List.length after.looked_at);
      ]
    with
    | said -> check name ~got:(String.concat ", " said) ~wanted:(Printf.sprintf "far is there, the same code, far is %sread for lone, 1 left out and 1 looked at after a change in far" (if List.mem name promises then "" else "not "))
    | exception Failure why -> check name ~got:why ~wanted:"no mistake"
  in
  List.iter one ways;
  (* More files than are listed: one digest stands for all of them. *)
  let count = Check.most_reached + 8 in
  let link i = (Printf.sprintf "link%d" i, if i = count then "pub go(n: I64) → I64 ← self.far.far(n)\n" else Printf.sprintf "pub go(n: I64) → I64 ← self.link%d.go(n)\n" (i + 1)) in
  let long = program "test \"a\"\n  assert self.link1.go(1) = 2\n" (List.init count (fun i -> link (i + 1))) in
  let whole = checked long in
  let some, part = parted long in
  let passed key = List.mem_assoc key part.looked_at in
  let _, same = parted ~passed long and _, after = parted ~passed (edited "far" (replaced "n + 1" "1 + n") long) in
  check "a long way" ~got:(Printf.sprintf "%b, %d left out, %d after a change" (made some = made whole) same.left_out after.left_out) ~wanted:"true, 2 left out, 1 after a change";
  (* An opaque type that hides its text, in a file that no test gets to: Core is another one then for all that show something. *)
  let files = program "test \"a\"\n  assert f\"{self.far.far(1)}\" = \"2\"\n" [ ("other", "pub opaque type Secret ← Secret(I64)\n  f\"{s}\" ← \"a\"\npub one: Secret ← Secret(1)\n") ] in
  let files = edited "main" (fun text -> text ^ "other: String ← f\"{self.other.one}\"\n") files in
  ignore (checked files);
  let _, part = parted files in
  let hidden = edited "other" (replaced "\n  f\"{s}\" ← \"a\"" "") files in
  let whole = made (checked hidden) in
  let some, after = parted ~passed:(fun key -> List.mem_assoc key part.looked_at) hidden in
  check "a type that hides its text" ~got:(Printf.sprintf "%b, %d left out" (made some = whole) after.left_out) ~wanted:"true, 0 left out";
  (* A file that is read, and in it a function and a constant that nobody gets to: they make records with a rule, whose file is not read. *)
  let files = program "test \"a\"\n  assert self.mid.mid(1) = 1\n"
    [ ("mid", "pub mid(n: I64) → I64 ← n\npub marked(n: I64) → Mark ← ⟨n: abs(n)⟩\npub first: Mark ← ⟨n: 1⟩\n"); ("marks", "pub type Mark ← ⟨n: I64⟩\n  requires n ≥ 0\n") ] in
  let files = edited "main" (fun text -> text ^ "marks: I64 ← self.mid.marked(1).n + self.mid.first.n\n") files in
  let whole = checked files in
  let some, _ = parted files in
  check "a rule that nobody asks" ~got:(Printf.sprintf "%b %b" (made some = made whole) (is_there some "marks")) ~wanted:"true false";
  (* The way into a package goes through its lib.tes to the file that has the function, and from a type to its look. *)
  let root = Filename.concat folder "reached-package" ^ "/" in
  Packages.write_all root
    "--- app/tessera.toml\n[package]\nname = \"app\"\n[dependencies]\nnotes = { path = \"../notes\" }\n--- app/src/main.tes\nmain(input: String) → String ← self.near.near\n--- app/src/near.tes\npub near: String ← f\"{notes.Row.Row(1)}\"\ntest \"a\"\n  assert near = \"2\"\n--- app/src/lone.tes\npub lone(n: I64) → I64 ← n\n--- notes/tessera.toml\n[package]\nname = \"notes\"\n--- notes/src/lib.tes\npub self.row.Row\n--- notes/src/row.tes\npub type Row ← Row(I64)\n  f\"{Row(n)}\" ← f\"{self.far.far(n)}\"\n--- notes/src/far.tes\npub far(n: I64) → I64 ← n + 1\n";
  let main = root ^ Packages.main_file in
  let load wanted =
    match Files.program ~keep:0 ~wanted ~read:Build.try_read main (Build.read_file main) with
    | Ok program, _ -> program
    | Error ((pos, message) :: _), _ -> failwith (Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col message)
    | Error [], _ -> assert false
  in
  let tests passed = let part = ref None in let program = load (Tests { setup = ""; passed = List.map passed; on_part = (fun one -> part := Some one) }) in (program, (Option.get !part : Reach.part)) in
  let whole = load Whole in
  let some, part = tests (fun _ -> false) in
  let passed key = List.mem_assoc key part.looked_at in
  let _, same = tests passed in
  let built = fst (Lower.run (load Main)) = fst (Lower.run whole) in
  Build.write_file (root ^ "notes/src/far.tes") far;
  let _, still = tests passed in
  Build.write_file (root ^ "notes/src/far.tes") (replaced "n + 1" "1 + n" far);
  let _, after = tests passed in
  check "a package" ~got:(Printf.sprintf "%b %b, %d left out, %d with the same text, %d after a change" (made some = made whole) built same.left_out still.left_out after.left_out) ~wanted:"true true, 1 left out, 1 with the same text, 0 after a change";
  Packages.asked_of_package folder;
  Packages.offered_from_afar folder

let () = part __FILE__ work
