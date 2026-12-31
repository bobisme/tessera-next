(* tessera show std: each name that is `pub` in the library has a line that says what it does, each function an example, and each example is right. *)

open Tessera
open Harness

(* The types that the examples of one function make, and its lines without them. *)
let parted (item : Library.item) = List.partition (String.starts_with ~prefix:"type ") item.example

(* Config of one example is not that of another. *)
let program_of (item : Library.item) =
  let types, lines = parted item in
  let arrow = " ⇒ " in
  let split line =
    let n = String.length arrow in
    let rec go i = if i < 0 then None else if String.length line >= i + n && String.sub line i n = arrow then Some (String.sub line 0 i, String.sub line (i + n) (String.length line - i - n)) else go (i - 1) in
    go (String.length line - n)
  in
  let indented = List.map (fun line -> "  " ^ line) in
  let text =
    match List.rev lines with
    | last :: before when split last <> None ->
        let left, right = Option.get (split last) in
        (`Runs, [ Printf.sprintf "test \"%s\"" item.name ] @ indented (List.rev before) @ [ Printf.sprintf "  assert (%s) = %s" left right ])
    (* It prints, asks or starts something: no test can do that. *)
    | _ ->
        (`Checks, [ "main() → Result Unit (IOError | std.cli.Exit | std.process.Error | std.http.Error | std.random.RandomError)"; "  uses args, env, stdout, process, net, time, random, fs"; "  ←" ] @ indented lines @ [ "  Ok(())" ])
  in
  (fst text, String.concat "\n" (types @ snd text) ^ "\n")

let bytes_of_token = 2.375

let () = part __FILE__ ~side:"small ones" (fun () ->
  let items = Lazy.force Library.items in
  let missing name got = check ("lib/prelude.tes, for tessera show std: " ^ name) ~got:(String.concat "\n" got) ~wanted:"" in
  let names holds = List.filter_map (fun (item : Library.item) -> if holds item then Some item.name else None) items in
  missing "without a line ## in front" (names (fun item -> item.about = ""));
  missing "a function without an example below it" (names (fun item -> (not item.is_type) && item.example = []));
  missing "names a file of the compiler" (names (fun item -> List.exists (Shown.contains item.about) [ ".ml"; "src/" ]));
  missing "in a module that src/library.ml does not name" (names (fun item -> Library.group_of item <> "" && not (List.mem_assoc (Library.group_of item) Library.groups)));
  missing "written in another way, but not there" (List.filter (fun name -> not (List.mem name (names (fun _ -> true)))) (List.map fst Library.written));
  (* One program for all that need no types of their own. *)
  let alone, together = List.partition (fun item -> fst (parted item) <> []) (List.filter (fun (item : Library.item) -> item.example <> []) items) in
  let runs, checks = List.partition (fun item -> fst (program_of item) = `Runs) together in
  let run name text =
    evaluated (fun () ->
        let said = match mistakes "p.tes" text with Error found -> found | Ok program -> let o = Eval.run_tests program in if o.code = 0 then "good" else o.out ^ o.err in
        [ { Eval.out = said; err = ""; code = 0 } ])
      (fun outcomes -> check ("the examples of lib/prelude.tes: " ^ name) ~got:(all (fun (o : Eval.outcome) -> o.out) outcomes) ~wanted:"good")
  in
  run "those with a ⇒" (String.concat "\n" (List.map (fun item -> snd (program_of item)) runs));
  List.iter (fun (item : Library.item) -> run item.name (snd (program_of item))) (checks @ alone);
  let answer name = snd (Library.answer ~all:false ~as_json:false name) in
  let size name most =
    let text = answer name in
    let tokens = int_of_float (float (String.length text) /. bytes_of_token) in
    if tokens > most then check ("tessera show " ^ name) ~got:(Printf.sprintf "about %d tokens" tokens) ~wanted:(Printf.sprintf "at most %d" most)
  in
  size "std" 1000;
  List.iter (fun (group, _) -> size group 1500) Library.groups;
  let says name wanted = check ("tessera show " ^ name) ~got:(answer name) ~wanted in
  says "std.fs.list" {|# The names in a folder, sorted, without . and ..
std.fs.list(path: String) → Result (Array String) IOError
  uses fs.read
# for example
_ ← must(std.fs.writeText("b", ""))
_ ← must(std.fs.writeText("a", ""))
std.fs.list(".") ⇒ Ok(["a", "b"])
|};
  says "Array.first" {|# The first item, None if it is empty.
Array.first(xs: Array a) → Option a
# for example
first([1, 2]) ⇒ Some(1)
|};
  says "std.fs.readFile" {|# the library has no std.fs.readFile. Write
std.fs.readText(path)?  # the whole file, at most 8 MiB; line by line: std.fs.lines(path)
|};
  says "std.fs.readTxt" {|# the library has no std.fs.readTxt; the nearest: std.fs.readText
|};
  says "leng" {|# the library has no leng; the nearest: Array.length, String.length, Bytes.length
|};
  says "lin" {|# the library has no lin; the nearest: String.lines, std.fs.lines, std.process.lines
|};
  says "len" {|# the library has no len. Write
length(xs)  # for Array, String, Dict, Set: of a String in characters, not in bytes
|};
  says "push" {|# the library has no push. Write
[..xs, item]  # for Array: a new array; xs stays as it is
f"{text}{other}"  # for String: a new text
|};
  says "Array.push" {|# the library has no Array.push. Write
[..xs, item]  # for Array: a new array; xs stays as it is
|};
  says "std.hash" {|# std.hash: checksums. One of them with an example: tessera show std.hash.sha256
std.hash.sha256(parts: Stream Bytes e) → Result String e  # The SHA-256 of all pieces together, in 64 hexadecimal digits as sha256sum prints them.
|};
  (* Programs cannot read the fields of the first one. *)
  says "std.time.Timestamp" {|# A moment, counted from the start of 1970 in UTC. Two numbers, so that every time of a file fits.
type std.time.Timestamp
|};
  says "std.csv.CsvError" {|# What is wrong with a table, and in which line.
type std.csv.CsvError ← ⟨line: I64[1..], message: String⟩
|};
  (* What an effect is called, stays as it is; a type from another module is written as in a program. *)
  says "std.fs.remove" {|# Removes a file, a link or an empty folder. Of a link it removes the link itself.
std.fs.remove(path: String) → Result Unit IOError
  uses fs.remove
# for example
_ ← must(std.fs.writeText("a", ""))
_ ← must(std.fs.remove("a"))
std.fs.info("a") ⇒ Ok(None)
|};
  says "std.env" {|# std.env: variables of the environment. One of them with an example: tessera show std.env.get
std.env.get(name: String) → Option String  uses env  # What the variable holds.
|};
  (* The compiler hands over two more arguments, and what it does stays the same. *)
  says "std.io.printAll" {|# Prints each line as soon as it is there, until the first error.
std.io.printAll(lines: Stream String e) → Result Unit (IOError | e)
  uses stdout
# for example
std.io.printAll(std.fs.lines("a.txt"))?
|};
  says "Array.sortBy" {|# The smallest key first; equal keys stay in their order. A key may be a tuple, or an array: there the first item that is different decides, and [1] comes before [1, 2].
Array.sortBy(xs: Array a, key: a → k) → Array a
  where Ord k
# for example
sortBy([("b", 2), ("a", 1)], .1) ⇒ [("a", 1), ("b", 2)]
|};
  says "string" (answer "String");
  says "std.fs.exist" "# the library has no std.fs.exist; all of it: tessera show std.fs\n";
  says "std.fs.exists" "# the library has no std.fs.exists. Write\nstd.fs.info(path)? is Some(_)  # in an if; info also says whether it is a folder\n";
  says "zzzzzz" {|# the library has no zzzzzz; all of it: tessera show std
|})
