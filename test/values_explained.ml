(* How the value of a failed test came about: src/way.ml. ways.txt has programs, each with what stands below its first test that fails. *)

open Tessera

(* What the first test that fails shows of its way says nothing about what other tests are there for. *)
let left_out text =
  let is_of_way line =
    let line = String.trim line and is_inside = String.starts_with ~prefix:"  " line in
    is_inside && (String.equal line "…" || Str.string_match (Str.regexp "^[^ ]+\\.tes:[0-9]+ \\|^[0-9]+  ") line 0)
  in
  String.concat "\n" (List.filter (fun line -> not (is_of_way line)) (String.split_on_char '\n' text))

let at_once work = Some (work ())

let first_failed program =
  let results = Eval.test_results program in
  List.find_opt (fun (_, (_, said)) -> said <> []) (List.combine program.Typed.tests results)

let entry check text =
  let title, rest = match String.index_opt text '\n' with Some i -> (String.sub text 0 i, String.sub text (i + 1) (String.length text - i - 1)) | None -> (text, "") in
  match Str.bounded_split_delim (Str.regexp "^-- shows\n") rest 2 with
  | [ code; wanted ] -> (
      match Files.program ~read:(fun _ -> Error "no other file") "p.tes" code with
      | Error ((pos, why) :: _), _ -> check title ~got:(Printf.sprintf "%d: %s" pos.line why) ~wanted
      | Error [], _ -> assert false
      | Ok program, texts -> (
          match first_failed program with
          | None -> check title ~got:"no test fails" ~wanted
          | Some (test, (_, said)) -> check title ~got:(String.concat "\n" (Way.below_failed ~apart:at_once program ~texts ~said test) ^ "\n") ~wanted))
  | _ -> check title ~got:"no line -- shows" ~wanted:""

(* What the program said decides, and what takes too much is left to the command. *)
let limits check =
  let code = "sum(n: I64) → I64 ← if n = 0 then 0 else n + sum(n - 1)\n\ntest sum\n  30 ⇒ 1\n" in
  match Files.program ~read:(fun _ -> Error "no other file") "p.tes" code with
  | Ok program, texts ->
      let test = List.hd program.tests in
      let below ?nodes said = String.concat "\n" (Way.below_failed ?nodes program ~texts ~said:[ said ] test) in
      check "another answer than that of the program is not explained" ~got:(below "got 464, expected 1")
        ~wanted:"the evaluator says something else here, so nothing more is shown: got 465, expected 1";
      check "too many steps for this place" ~got:(below ~nodes:100 "got 465, expected 1") ~wanted:"how that came about: tessera explain values p.tes 'sum, line 4: 30'"
  | Error _, _ -> check "a program" ~got:"does not check" ~wanted:""

let entries text = (List.tl (Str.split_delim (Str.regexp "^== ") ("\n" ^ text)))

(* As an agent sees it, with two files and native code. *)
let command check folder =
  Sys.mkdir folder 0o700;
  Build.write_file (Filename.concat folder "tessera.toml") "[package]\nname = \"ways\"\n";
  let folder = Filename.concat folder "src" in
  Sys.mkdir folder 0o700;
  let path = Filename.concat folder "main.tes" in
  Build.write_file path
    "fee(cents: I64) → I64 ← if self.limits.isSmall(cents) then 0 else cents // 10\n\nshop ← self.limits.door(7)\n\nnumberOf(door: self.limits.Door) → I64 ← self.limits.numberOf(door)\n\n\
     test fee\n  500 ⇒ 0\n  90 ⇒ 0\n  2000 ⇒ 1\n\ntest \"a door\"\n  assert numberOf(shop) = 7\n";
  Build.write_file (Filename.concat folder "limits.tes")
    "pub isSmall(cents: I64) → Bool ← cents < 100\n\npub opaque type Door ← ⟨number: I64⟩\npub door(number: I64) → Door ← ⟨number⟩\npub numberOf(door: Door) → I64 ← door.number\n";
  let says name words wanted = check name ~got:(let found = Build.execute "../bin/main.exe" words in found.out ^ found.err ^ Printf.sprintf "(code %d)" found.code) ~wanted in
  says "the first test that fails says how its value came about, the next one does not" [ "test"; path ]
    "FAILED fee, line 8: 500\n  got 50, expected 0\n  main.tes:1 fee(cents: 500) = 50\n    1  fee(cents: I64) → I64 ← if self.limits.isSmall(cents) then 0…   # false\n\
    \  limits.tes:1 limits/isSmall(cents: 500) = false\n    1  pub isSmall(cents: I64) → Bool ← cents < 100\nFAILED fee, line 10: 2000\n  got 200, expected 1\n4 tests run, 2 failed\n(code 1)";
  let page name path test wanted =
    match Files.program ~read:Build.try_read path (Build.read_file path) with
    | Ok program, texts -> check name ~got:(match Way.page ~apart:at_once program ~texts test with Ok text -> text | Error why -> "no: " ^ why) ~wanted
    | Error _, _ -> check name ~got:"does not check" ~wanted
  in
  says "a function with arguments" [ "explain"; "values"; path; "fee"; "--"; "90" ]
    "main.tes:1 fee(cents: 90) = 0\n  1  fee(cents: I64) → I64 ← if self.limits.isSmall(cents) then 0…   # true\nlimits.tes:1 limits/isSmall(cents: 90) = true\n  1  pub isSmall(cents: I64) → Bool ← cents < 100\n(code 0)";
  (* What is in a type that hides it stands nowhere, also not on the lines of its own file. *)
  Build.write_file (Filename.concat folder "vault.tes")
    "pub opaque type Vault ← ⟨text: String⟩\npub make(text: String) → Vault ← ⟨text⟩\npub fits(vault: Vault, guess: String) → Bool ←\n  own ← lower(vault.text)\n  isSame(own, guess)\nisSame(a: String, b: String) → Bool ←\n  a = b\npub isDefault(guess: String) → Bool ←\n  own ← make(\"SECRET\")\n  text ← lower(own.text)\n  text = guess\n";
  let other = Filename.concat folder "other.tes" in
  Build.write_file other
    "fits(guess: String) → Bool ← self.vault.fits(self.vault.make(\"HUNTER\"), guess)\n\ntest fits\n  \"hunter\" ⇒ false\n\nhalf(n: I64) → I64 ← 10 // n\n\ntest \"twice\"\n  assert half(5) = 2\ntest \"twice\"\n  assert half(5) = 3\ntest \"nought\"\n  assert half(0) = 3\ntest \"default\"\n  assert self.vault.isDefault(\"a\")\n";
  page "what is hidden stands nowhere" other "fits"
    "got true, expected false\nvault.tes:3 vault/fits(vault: Vault(…), guess: \"hunter\") = true\n  4  own ← lower(vault.text)\nvault.tes:6 vault/isSame(…) = …\n  7  a = b\n\
     vault.tes:2 vault/make(text: \"HUNTER\") = Vault(…)\n  2  pub make(text: String) → Vault ← ⟨text⟩\n";
  page "nor in a function that makes such a value itself" other "default"
    "line 15: this does not hold\nvault.tes:8 vault/isDefault(guess: \"a\") = false\n  9  own ← make(\"SECRET\")\n  10  text ← lower(own.text)\nvault.tes:2 vault/make(…) = …\n  2  pub make(text: String) → Vault ← ⟨text⟩\n";
  page "of two tests with one name the one that fails" other "twice"
    "line 11: this does not hold: 2 = 3\nother.tes:6 half(n: 5) = 2\n  6  half(n: I64) → I64 ← 10 // n\n";
  page "a stop" other "nought" "stopped: line 6: division by zero\n";
  page "an opaque type shows no more than in messages" path "a door"
    "limits.tes:5 limits/numberOf(door: Door(…)) = 7\n  5  pub numberOf(door: Door) → I64 ← door.number\n";
  page "a test that is not there" path "nothing"
    ("no: " ^ path ^ ": there is no test with nothing in its name; for a function: tessera explain values FILE FUNCTION -- ARGUMENTS")
