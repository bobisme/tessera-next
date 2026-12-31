(* The words of other languages: each answer is a program that check accepts, those without effects give what stands in test/other_words.txt, and check and show say them. *)

open Tessera
open Harness

(* What the names in the answers are. *)
let values =
  [
    ("xs", "Array I64", "[30, 10, 25]");
    ("ys", "Array I64", "[7]");
    ("parts", "Array (Array I64)", "[[1], [2, 3]]");
    ("pieces", "Array String", "[\"a\", \"b\"]");
    ("item", "I64", "10");
    ("n", "I64", "2");
    ("i", "I64", "1");
    ("start", "I64", "1");
    ("end", "I64", "3");
    ("ratio", "F64", "2.345");
    ("text", "String", "\" new, owl \"");
    ("other", "String", "\"!\"");
    ("part", "String", "\"owl\"");
    ("input", "String", "\"a\\nb\\n\"");
    ("rune", "Rune", "'A'");
    ("dict", "Dict String I64", "Dict.from([(\"a\", 1), (\"b\", 2)])");
    ("key", "String", "\"b\"");
    ("value", "I64", "9");
    ("set", "Set I64", "Set.from([10, 20])");
    ("option", "Option I64", "Some(3)");
    ("result", "Result I64 String", "Err(\"none\")");
    ("path", "String", "\"a.txt\"");
  ]

let is_effect (one : Other_words.t) = List.exists (Shown.contains one.write) [ "?"; "std.env"; "std.cli"; "std.fs"; "std.time"; "debug(" ]
let in_names (one : Other_words.t) (name, typ, _) = if Shown.contains one.write "std.random" && name = "key" then "key: std.random.Key" else Printf.sprintf "%s: %s" name typ

let outside name =
  let here = Sys.getcwd () in
  Sys.chdir "/";
  Fun.protect ~finally:(fun () -> Sys.chdir here) (fun () -> snd (Show.answers ~keep:0 ~disk:Build.disk ~file:None [ name ]))

let () = part __FILE__ ~side:"small ones" (fun () ->
  let list = Lazy.force Other_words.all in
  let missing name got = check ("src/other_words.ml: " ^ name) ~got:(String.concat "\n" got) ~wanted:"" in
  (* Only the names that stand in it: a program with all of them for each takes much longer. *)
  let used (one : Other_words.t) = List.filter (fun (name, _, _) -> Shown.contains one.write name) values in
  let params one = String.concat ", " (List.map (in_names one) (used one)) in
  let checked i (one : Other_words.t) =
    let below = if String.starts_with ~prefix:"for " one.write then one.write ^ "\n    std.io.print(f\"{x}\")?" else "_ ← " ^ one.write in
    let types = "Result Unit (IOError | std.cli.Exit | std.process.Error | std.http.Error | std.random.RandomError)" in
    Printf.sprintf "answer%d(%s) → %s\n  uses args, env, stdout, process, net, time, random, fs\n  ←\n  %s\n  Ok(())\n" i (params one) types below
  in
  (* All in one program, and only if that is wrong each alone, so that the message says which one it is. *)
  let wrong = match mistakes "p.tes" (String.concat "\n" (List.mapi checked list)) with Ok _ -> [] | Error _ -> List.concat (List.mapi (fun i (one : Other_words.t) -> match mistakes "p.tes" (checked i one) with Ok _ -> [] | Error why -> [ one.write ^ ": " ^ why ]) list) @ [ "all of them together" ] in
  missing "an answer that check refuses" wrong;
  missing "two answers for one word" (List.concat_map (fun (one : Other_words.t) -> List.filter (fun word -> List.length (List.filter (fun (o : Other_words.t) -> List.mem word o.words && (o.first = one.first || List.exists (fun one_type -> List.mem one_type o.first) one.first)) list) > 1) one.words) list);
  let shown = List.filter (fun one -> not (is_effect one || String.starts_with ~prefix:"for " one.Other_words.write || Shown.contains one.write "impossible" || Shown.contains one.write "std.random" || one.write = "None")) list in
  let lines = List.mapi (fun i (one : Other_words.t) -> Printf.sprintf "answer%d(%s) → String ←\n  got ← %s\n  f\"{got}\"\n" i (params one) one.write) shown in
  let calls = List.mapi (fun i one -> Printf.sprintf "answer%d(%s)" i (String.concat ", " (List.map (fun (_, _, value) -> value) (used one)))) shown in
  let text = String.concat "" lines ^ "main(input: String) → String ← join([" ^ String.concat ", " calls ^ "], \"\\n\")\n" in
  (match mistakes "p.tes" text with
  | Error why -> check "the answers of src/other_words.ml, run" ~got:why ~wanted:"good"
  | Ok program ->
      evaluated (fun () -> [ Eval.run_main program "" ]) (fun outcomes ->
          let results = String.split_on_char '\n' (all (fun (o : Eval.outcome) -> o.out ^ o.err) outcomes) in
          let got = List.mapi (fun i (one : Other_words.t) -> Printf.sprintf "%s ⇒ %s" one.write (Option.value ~default:"nothing" (List.nth_opt results i))) shown in
          check "test/other_words.txt: what the answers give" ~got:(String.concat "\n" got ^ "\n") ~wanted:(Build.read_file "other_words.txt")));
  let says line wanted =
    let text = Printf.sprintf "f(xs: Array I64, text: String) → I64 ←\n  _ ← %s\n  1\n" line in
    check ("a word of another language: " ^ line) ~got:(match mistakes "p.tes" text with Ok _ -> "good" | Error why -> why) ~wanted
  in
  says {|push(xs, 1)|} {|2:7: there is no function push; write [..xs, item] (a new array; xs stays as it is)|};
  says {|append(text, 1)|} {|2:7: there is no function append; write f"{text}{other}" (a new text)|};
  says {|xs.push(1)|} {|2:9: Array I64 has no fields, and there is no function push for it; write [..xs, item] (a new array; xs stays as it is)|};
  says {|xs.length|} {|2:9: Array I64 has no fields; a function is called as length(value)|};
  says {|size(xs)|} {|2:7: size gives the rows and columns of a grid, and this is Array I64; write length(…) for the number of items|};
  says {|size(xs, 1)|} {|2:7: size takes 1 arguments, not 2|};
  says {|len(3)|} {|2:7: there is no function len|};
  says {|slice(xs, 1)|} {|2:7: slice takes 3 arguments, not 2; write drop(xs, start) (empty behind the end; slice(xs, start, end) without the item at end)|};
  says {|replace(text, 1)|} {|2:7: replace takes 3 arguments, not 2|};
  says {|indexOf(text, "a")|} {|2:7: there is no indexOf for String, only for Array; write map(cut(text, part), ((before, _)) ↦ length(before)) (an Option, from 0, in characters)|};
  says {|String.toUpperCase(text)|} {|2:7: there is no String.toUpperCase; write upper(text)|};
  says {|to_upper(text)|} {|2:7: there is no function to_upper; write upper(text)|};
  says {|std.string.trim(text)|} {|2:7: there is no module std.string; write trim(text)|};
  says {|std.regex.find(text)|} {|2:7: there is no module std.regex, or it is not built yet|};
  says {|std.io.println(text)|} {|2:7: there is no std.io.println; write std.io.print(text)? (one text and the end of the line; numbers as f"{n}")|};
  says {|std.fs.nope(text)|} {|2:7: there is no std.fs.nope, or it is not built yet|};
  says {|Array.zork(xs)|} {|2:7: there is no Array.zork, or it is not built yet|};
  says {|map(xs, str)|} {|2:15: there is no value str; write f"{n}" (as a function: x ↦ f"{x}")|};
  says {|is_empty(xs)|} {|2:7: there is no function is_empty; write isEmpty(xs)|};
  says {|text.is_empty()|} {|2:11: String has no fields, and there is no function is_empty for it; write isEmpty(text)|};
  says {|text.first|} {|2:11: String has no fields, and there is no function first for it; write first(toRunes(text)) (an Option)|};
  says {|os.remove(text)|} {|2:7: there is no os.remove; write std.fs.remove(path)?|};
  says {|Object.entries(xs)|} {|2:7: there is no Object.entries; write entries(dict) (an array of (key, value))|};
  says {|String.push(text)|} {|2:7: there is no String.push; write f"{text}{other}" (a new text)|};
  says {|strings.Count(text, "a")|} {|2:7: there is no strings.Count; write length(split(text, part)) - 1 (how often part stands there; all characters: length(text))|};
  says {|sys.stdin.read()|} {|2:7: there is no sys.stdin.read; write lines(input) (input is the parameter of main(input: String) → String, all of stdin)|};
  says {|report.total.size|} {|2:7: there is no value report; for a file of your own write self.report.total|};
  says {|json.insert(text)|} {|2:7: there is no value json; for a file of your own write self.json.insert|};
  says {|time.time()|} {|2:7: there is no time.time; write std.time.now()|};
  says {|time.sleep(1)|} {|2:7: there is no time.sleep; its full name is std.time.sleep|};
  says {|map(rest, abs)|} {|2:11: there is no value rest|};
  says {|null|} {|2:7: there is no value null; write None (the type of what can be missing is Option)|};
  says {|Math.max(1, 2)|} {|2:7: there is no Math.max; write max(a, b) or max(xs)|};
  says {|console.log(text)|} {|2:7: there is no console.log; write std.io.print(text)? (one text and the end of the line; numbers as f"{n}")|};
  says {|report.items(text)|} {|2:7: there is no value report; for a file of your own write self.report.items|};
  says {|strings.Split(text, ",")|} {|2:7: there is no strings.Split; write split(text, separator)|};
  says {|os.path.exists(text)|} {|2:7: there is no os.path.exists; write std.fs.info(path)? is Some(_) (in an if; info also says whether it is a folder)|};
  says {|json.loads(text)|} {|2:7: there is no json.loads; write (Array I64).fromJson(text) (a Result; the type in front says what to read, as in Config.fromJson(text))|};
  (* Outside of a package the hint about the file comes last. *)
  check "tessera show push where no package is" ~got:(outside "push")
    ~wanted:"# the library has no push. Write\n[..xs, item]  # for Array: a new array; xs stays as it is\nf\"{text}{other}\"  # for String: a new text\n# there is no tessera.toml here or above; for a name of your own say in which file: tessera show push FILE\n";
  check "tessera show prnt where no package is" ~got:(outside "prnt")
    ~wanted:"# the library has no prnt; the nearest: std.io.print\n# there is no tessera.toml here or above; for a name of your own say in which file: tessera show prnt FILE\n")
