# planted in Tessera, on paper

Written on 2026-12-30 (`bn-250q`). It does not run. `entries` and `judge` pass their tests today. `main` passes `tessera check` with stand-ins for `task.bracket`,
`task.mapConcurrent` and `time.now`; nobody has run it. Left out: `--changed`, `--again`, entries for the Rust parts, and the digest of the tools.

## What is missing

1. **`task.bracket`**: the guide has it (a value, a body, a release that always runs). Not built.
2. **`task.mapConcurrent(items, limit, f)`**: the answers in the order of the items. Settled: one thread, and the first failure in order wins. The guide has no line about it yet.
3. **Where a task gives way**: `notes/tasks.md` names sleeps, channels and sockets. Here all waiting is for other programs, so `process.run` and `process.lines` have to be on that list. **To decide.** Files need not be.
4. **Ctrl-C, SIGTERM, SIGHUP**: settled, the first cancels and releases, the second ends at once. New: a canceled `process.run` or `process.lines` ends its program.
5. **An `Err` of one task**: do the others go on? Proposal: yes, an `Err` is a value, and only a stop of the program cancels. **To decide.**
6. **`time.now`**: the guide lists it as if it were there, and its table of what is not built does not name it.
7. **Not needed: time-outs.** `systemd-run` limits time and memory, and only it reaches what a program has started. **Nor `process.command`** (`env -C FOLDER NAME=VALUE` does it), **nor digests** (`sha256sum`).
8. **Not needed: a shared queue, or a limit by GB.** Each copy gets its share at the start, and complete runs are a second round with six copies. The price: at the end of a round some copies have nothing to do. Not measured.
9. **A lock for the kept file**: without one, two runs can lose what the other has kept. That costs time, never a wrong answer.

**The smallest first piece:** `task.bracket` with the signals, and `time.now`, without any second task. It needs no scheduler and no second stack: a signal ends the wait in
`process.*`, and the release runs. The program then works with `map` in place of `task.mapConcurrent`, one copy after the other, and leaves nothing behind. `mapConcurrent` is the second piece.

## src/main.tes

```tessera
use std.cli
use std.env
use std.fs
use std.io
use std.process
use self.entries (Entry, Finder)
use self.judge (Verdict)
use self.task

## What found a mistake the last time, and the digest of all files with which it did.
type Kept ← ⟨first: Option String, found: Option String, at: I64⟩

## `known`: what earlier runs kept. `folder`: all copies stand in there. `files`: the digest of the copy without a mistake.
type Run ← ⟨root: String, folder: String, name: String, files: String, known: Dict String Kept⟩

copies ← 16
## Six complete runs with 8 GB each take what 16 runs of a part with 2 GB may take, and more.
wholeRuns ← 6
seconds ← 90
day ← 86_400
suite ← "ulimit -v 2097152 && ulimit -t 5 && exec ./suite.exe"
others ← "ulimit -v 2097152 && ulimit -t 5 && exec ./"

## A command in this folder with these variables. env does both; std.process has no words for it yet.
inFolder(folder: String, variables: Array String, command: Array String) → Array String ←
  ["-C", folder, ..variables, ..command]

run(program: String, args: Array String) → Result String String
  uses process
  ← process.run(program, args) → mapErr(why ↦ f"{why}")

## Every program of a complete run, or the one that has to find it: its name, its command, and which part of it.
programs(part: Option String, finder: Finder) → Array (String, String, String) ←
  match (finder, part)
    (Finder.Made, _) → [("made", f"{others}made_same.exe", "all")]
    (Finder.Values, _) → [("values", f"{others}one_value_says.exe --examples", "all")]
    (Finder.Explained, _) → [("explained", f"{others}explained.exe --loops explained", "all")]
    (Finder.Measured, _) → [("measured", f"{others}measured.exe", "all")]
    (Finder.Tests, None) → [
      ("suite", suite, "all"),
      ("random", f"{others}random_programs.exe 1 60", "all"),
      ("kept", f"{others}kept_same.exe 1 60", "all"),
    ]
    (Finder.Tests, Some("kept")) → [("kept", f"{others}kept_same.exe 1 60", "all")]
    (Finder.Tests, Some(one)) → match stripPrefix(one, "random ")
      Some(seed) → [("random", f"{others}random_programs.exe {seed} 1", "all")]
      None → [("suite", suite, one)]

## Runs the tests of a copy up to the first failure. The group ends them after 90 seconds, or if they need too much memory.
tests(run_: Run, copy: String, part: Option String, finder: Finder) → Verdict
  uses process, fs.write, fs.remove
  ←
  group ← f"{run_.name}-{replace(copy, "/", "-")}.scope"
  wanted ← programs(part, finder)
  script ← wanted
    → map(((name, command, only)) ↦
      f"{{ (export TESSERA_PLANTED='{only}'; {command}); echo \"EXIT {name} $?\"; }} &")
    → join("\n")
  memory ← if part = None then "8G" else "2G"
  own ← f"{run_.folder}/{copy}"
  must(fs.removeAll(f"{own}/tmp"))
  must(fs.createDir(f"{own}/tmp"))
  command ← [
    "systemd-run",
    "--user",
    "--scope",
    "--quiet",
    "--collect",
    f"--unit={group}",
    "-p",
    f"MemoryMax={memory}",
    "-p",
    "MemorySwapMax=0",
    "-p",
    f"RuntimeMaxSec={seconds}",
    "sh",
    "-c",
    f"exec 2>&1\n{script}\nwait",
  ]
  heard ←
    process.lines(
      "env",
      inFolder(
        f"{own}/tessera/_build/default/test",
        [f"XDG_CACHE_HOME={own}/cache", f"TMPDIR={own}/tmp"],
        command,
      ),
    )
      → mapErr(why ↦ self.judge.Stop.Broken(f"{why}"))
      → tryFold(self.judge.nothing, self.judge.hear)
  # The first failure ended the reading, but not what the group has started. It is an error if nothing is left of it.
  _ ← process.run("systemctl", ["--user", "kill", "-s", "KILL", group])
  self.judge.judge(heard, map(wanted, ((name, _, _)) ↦ name))

build(run_: Run, copy: String) → Result Unit String
  uses process
  ←
  folder ← f"{run_.folder}/{copy}/tessera"
  _ ← run(
    "env",
    inFolder(
      folder,
      ["TESSERA_PLANTED=files"],
      ["dune", "build", "--root", ".", "-j", "8", "@default", "@runtest"],
    ),
  )?
  Ok(())

## Plants a mistake into this copy, runs the tests, and puts the file back.
attempt(run_: Run, copy: String, entry: Entry, part: Option String) → Verdict
  uses process, fs.read, fs.write, fs.remove
  ←
  path ← f"{run_.folder}/{copy}/tessera/{entry.path}"
  text ← must(fs.readText(path))
  match self.entries.plant(entry, text)
    Err(why) → Verdict.OutOfDate(why)
    Ok(changed) →
      must(fs.writeText(path, changed))
      found ← match build(run_, copy)
        Err(why) → Verdict.NotBuilt(why)
        Ok(_) → tests(run_, copy, part, entry.finder)
      must(fs.writeText(path, text))
      found

id(entry: Entry) → String ← f"{entry.path}: {entry.name}"

## The part of the tests that found it the last time.
firstOf(known: Dict String Kept, entry: Entry) → Option String ← get(known, id(entry))?.first

isKnown(run_: Run, entry: Entry, now: I64) → Bool ←
  match get(run_.known, id(entry))
    Some(kept) → kept.found = Some(run_.files) ∧ 0 ≤ now - kept.at < day
    None → false

## Gives each copy its share of the entries, and tries them there one after the other. The copies work at the same time.
round(run_: Run, entries: Array Entry, most: I64[1..], known: Bool) → Array (Entry, Verdict)
  uses process, fs.read, fs.write, fs.remove, stdout
  ←
  shares ← map(0..<most, k ↦
    (
      k,
      enumerate(entries)
        → filterMap(((i, entry)) ↦ if modulo(i, most) = k then Some(entry) else None),
    ))
  task.mapConcurrent(shares, most, ((k, share)) ↦
    map(share, entry ↦
      part ← if known then firstOf(run_.known, entry) else None
      verdict ← attempt(run_, f"{k}", entry, part)
      must(io.print(shown(entry, verdict)))
      (entry, verdict)))
    → flatten

shown(entry: Entry, verdict: Verdict) → String ←
  match verdict
    Found(line, _) → f"found        {entry.name} | {line}"
    Missed → f"MISSED       {entry.name}"
    Ended(why) → f"ENDED        {entry.name} | {why}"
    Unclear(why) → f"UNCLEAR      {entry.name} | {why}"
    OutOfDate(why) → f"OUT OF DATE  {entry.name} | {why}"
    NotBuilt(why) → f"BROKEN       {entry.name} | {why}"

## One digest of all files of a folder, and of their names.
digestOf(folder: String) → Result String String
  uses process
  ←
  run(
    "sh",
    [
      "-c",
      "cd \"$1\" && find . -type f ! -path './_build/*' -print0 | sort -z | xargs -0 sha256sum | sha256sum",
      "sh",
      folder,
    ],
  )

cache() → String
  uses env
  ← f"{getOr(env.get("HOME"), "")}/.cache/tessera/planted.json"

## For the next time. It decides about the order there, never about a result, unless all files are the same.
keep(run_: Run, done: Array (Entry, Verdict), now: I64) → Unit
  uses env, fs.write
  ←
  news ← map(done, ((entry, verdict)) ↦ match verdict
    Found(_, part) → (id(entry), Kept⟨first: Some(part), found: Some(run_.files), at: now⟩)
    _ → (id(entry), Kept⟨first: None, found: None, at: now⟩))
  must(fs.writeText(cache(), toJson(merge(run_.known, Dict.from(news)))))

## All copies, their tests, and what they found.
plantAll(
  root: String,
  folder: String,
  known: Dict String Kept,
  wanted: Array Entry,
) → Result (Array (Entry, Verdict)) String
  uses env, process, fs.read, fs.write, fs.remove, stdout
  ←
  base ← f"{folder}/base/tessera"
  must(fs.createDir(base))
  _ ← run(
    "sh",
    ["-c", "cd \"$1\" && git ls-files -z | xargs -0 cp --parents -at \"$2\"", "sh", root, base],
  )?
  run_ ← Run⟨
    root,
    folder,
    name: getOr(last(split(folder, "/")), "planted"),
    files: digestOf(base)?,
    known,
  ⟩
  build(run_, "base")?
  guard tests(run_, "base", None, Finder.Tests) is Missed
    else Err("without a mistake the tests should run and pass")
  # Links would disturb the tests of others while a copy is made, so these are copies.
  _ ← tryMap(0..<copies, k ↦ run("cp", ["-a", f"{folder}/base", f"{folder}/{k}"]))?
  now ← task.now()
  (_, open) ← partition(wanted, entry ↦ isKnown(run_, entry, now))
  (quick, slow) ← partition(open, entry ↦ firstOf(known, entry) ≠ None)
  first ← round(run_, quick, copies, true)
  (found, rest) ← partition(first, ((_, verdict)) ↦ verdict is Found(_, _))
  # Whatever the part that found it the last time did not find now needs all tests, and more memory.
  done ← [..found, ..round(run_, [..map(rest, ((entry, _)) ↦ entry), ..slow], wholeRuns, false)]
  keep(run_, done, now)
  Ok(done)

## Nothing stays behind: neither what the tests started nor the copies, whose folders may have lost their permissions.
cleanUp(folder: String) → Unit
  uses process
  ←
  name ← getOr(last(split(folder, "/")), "planted")
  _ ← process.run("systemctl", ["--user", "kill", "-s", "KILL", f"{name}-*.scope"])
  _ ← process.run("chmod", ["-R", "u+rwx", folder])
  _ ← process.run("rm", ["-rf", folder])
  ()

main() → Result Unit (cli.Exit | IOError)
  uses args, env, process, fs.read, fs.write, fs.remove, stdout
  ←
  words ← join(cli.args(), " ")
  # systemd-run needs it, and a program that we start sees only what we have asked for.
  _ ← env.get("XDG_RUNTIME_DIR")
  # A file that is damaged or not there only means that everything runs.
  known ← getOr((Dict String Kept).fromJson(getOr(fs.readText(cache()), "")), Dict.from([]))
  files ← fs.list("test/planted")? → filter(name ↦ endsWith(name, ".txt"))
  all ←
    tryMap(files, name ↦
      self.entries.read(name, fs.readText(f"test/planted/{name}") → mapErr(why ↦ f"{why}")?))
      → mapErr(why ↦ cli.exit(1, why))?
  wanted ← flatten(all) → filter(entry ↦ contains(entry.name, words) ∨ contains(entry.path, words))
  guard ¬isEmpty(wanted)
    else Err(cli.exit(1, f"no planted mistake has '{words}' in its name or file"))
  folder ←
    trim(run("mktemp", ["-d", "/tmp/tessera-planted-XXXXXX"]) → mapErr(why ↦ cli.exit(1, why))?)
  done ← task.bracket(folder, _ ↦ plantAll(".", folder, known, wanted), (old, _) ↦ cleanUp(old))
    → mapErr(why ↦ cli.exit(1, why))?
  missed ← count(done, ((_, verdict)) ↦ ¬(verdict is Found(_, _)))
  io.print(f"{length(wanted) - missed} of {length(wanted)} found")?
  if missed = 0 then Ok(()) else Err(cli.exit(1, ""))
```

## src/entries.tes

```tessera
## Which program has to find a mistake: all tests, or one of its own.
pub type Finder ←
  | Tests as "tests"
  | Made as "made"
  | Values as "values"
  | Explained as "explained"
  | Measured as "measured"

## A mistake to plant: in the file at `path`, `old` becomes `new`.
pub type Entry ← ⟨name: String, path: String, old: String, new: String, finder: Finder⟩

finders ← Dict.from([
  ("made.txt", Finder.Made),
  ("one_value.txt", Finder.Values),
  ("explained.txt", Finder.Explained),
  ("measured.txt", Finder.Measured),
])

## The entries of one of the files in planted/, which has this name.
pub read(file: String, text: String) → Result (Array Entry) String ←
  finder ← getOr(get(finders, file), Finder.Tests)
  tryMap(split(f"\n{trim(text)}", "\n== ") → drop(1), block ↦ entry(finder, block) → context(file))

entry(finder: Finder, block: String) → Result Entry String ←
  match lines(block)
    [name, path, ..rest] →
      old ← side(rest, "--")
      if old = "" then Err(f"{name}: no line begins with --")
      else Ok(⟨name, path, old, new: side(rest, "++"), finder⟩)
    _ → Err(f"{block}: no file")

side(rows: Array String, sign: String) → String ←
  rows → filterMap(row ↦ if row = sign then Some("") else stripPrefix(row, f"{sign} ")) → join("\n")

## The text with the mistake in it. The lines have to stand there exactly once.
pub plant(entry: Entry, text: String) → Result String String ←
  match length(split(text, entry.old)) - 1
    1 → Ok(replace(text, entry.old, entry.new))
    n → Err(f"these lines stand {n} times in {entry.path}")

test "two entries"
  text ← "== a\nx.ml\n-- one\n--   two\n++ three\n\n== b\ny.ml\n-- c\n"
  assert read("made.txt", text) = Ok([
    ⟨name: "a", path: "x.ml", old: "one\n  two", new: "three", finder: Finder.Made⟩,
    ⟨name: "b", path: "y.ml", old: "c", new: "", finder: Finder.Made⟩,
  ])

test "lines that stand there twice"
  entry ← Entry⟨name: "a", path: "x.ml", old: "one", new: "two", finder: Finder.Tests⟩
  assert plant(entry, "one, three") = Ok("two, three")
  assert plant(entry, "one, one") = Err("these lines stand 2 times in x.ml")
```

## src/judge.tes

```tessera
## What a run of tests has said so far, up to its first failure. `part`: the part of the suite that speaks. `codes`: how each program ended.
pub type Said ← ⟨part: String, codes: Dict String I64, last: String⟩

## The first failure ends the reading, and that ends the run: Failure(part, line).
pub type Stop ← Failure(String, String) | Broken(String)

pub nothing: Said ← ⟨part: "kept", codes: Dict.from([]), last: ""⟩

pub type Verdict ←
  | Found(String, String)
  | Missed
  | Ended(String)
  | Unclear(String)
  | OutOfDate(String)
  | NotBuilt(String)

pub hear(said: Said, line: String) → Result Said Stop ←
  match words(line)
    ["PART", ..part] → Ok(⟨..said, part: join(part, " ")⟩)
    ["seed", number, ..] → Err(Failure(f"random {trim(number)}", line))
    ["EXIT", name, code] → match I64.parse(code)
      Ok(n) → Ok(⟨..said, codes: insert(said.codes, name, n)⟩)
      Err(_) → Err(Broken(line))
    _ if startsWith(line, "FAILED") ∨ startsWith(line, "Fatal error") →
      Err(Failure(said.part, line))
    _ → Ok(⟨..said, last: line⟩)

## `wanted`: the programs that have to come to their end. If the machine ended one, nobody knows whether it would have found the mistake.
pub judge(heard: Result Said Stop, wanted: Array String) → Verdict ←
  match heard
    Err(Failure(_, line)) if any(
      ["ENOSPC", "EAGAIN", "EMFILE", "ENFILE", "EDQUOT"],
      word ↦ contains(line, word),
    ) → Ended(f"the machine and not a test: {line}")
    Err(Failure(part, line)) → Found(line, part)
    Err(Broken(line)) → Unclear(line)
    Ok(said) →
      codes ← values(said.codes)
      if any(codes, code ↦ code ≥ 128) ∨ any(wanted, name ↦ get(said.codes, name) = None) then
        Ended("too much memory or time")
      else if any(codes, code ↦ code ≠ 0) then Unclear(f"no test failed, but: {said.last}")
      else Missed

test "the first failure counts, with its part"
  lines ← ["PART stock", "suite: x", "FAILED one", "FAILED two"]
  assert judge(tryFold(lines, nothing, hear), ["suite"]) = Found("FAILED one", "stock")
test judge
  "all came to the end": Ok(⟨..nothing, codes: Dict.from([("suite", 0)])⟩), ["suite"] ⇒ Missed
  "one is not there": Ok(nothing), ["suite"] ⇒ Ended("too much memory or time")
  "one was killed": Ok(⟨
    ..nothing,
    codes: Dict.from([("suite", 137)]),
  ⟩), ["suite"] ⇒ Ended("too much memory or time")
```
