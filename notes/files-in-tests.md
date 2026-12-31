# Files in tests: a disk in memory

**Built (bn-1lrk):** tests and properties may use `fs.read`, `fs.write` and `fs.remove`. **Not built, waits for Bob:** `everyFault`, below.
Written on 2026-12-30.

## What there is

```tessera
use std.fs

addLine(path: String, line: String) → Result Unit IOError
  uses fs.read, fs.write
  ←
  old ← if fs.info(path)? = None then "" else fs.readText(path)?
  fs.writeText(path, f"{old}{line}\n")

test "a line is added behind the others"
  assert isOk(addLine("log", "first"))
  assert isOk(addLine("log", "second"))
  assert fs.readText("log") = Ok("first\nsecond\n")
```

- Each test, each row and each round of a property starts with an empty disk of its own. So no order of tests matters, and nothing has to be
  cleaned up.
- `/` is the folder in which the test runs, and `..` does not lead out of it.
- A test never reaches the real disk. All that `std.fs` asks the system goes through `backend/runtime/src/disk.rs`, and in the evaluator through
  `src/disk.ml`. The suite looks whether `files.rs`, `changes.rs` or `outside.ml` go past them. A file function in another place, such as
  `lib.rs`, would not be noticed: so write it in one of these.
- Each change takes one second, from 1970 on: what was written later is newer, and a test that passed passes again.
- Tests that use files are left out like others when nothing has changed that they reach.
- The other effects stay refused in a test, and the message says what is possible.

**The same answers as the real disk.** `test/outside.tes` has a fixed list of calls and random steps, which run on the real disk and in tests,
native and in the evaluator. The suite does two runs. `./check disks SEED COUNT` does as many as you like; it found that the system refuses to
rename `b/c` to `b/` because `b` is not empty, and not because `b/c` is a file.

**One known difference** (bn-1j8v): `removeAll` of a folder deeper than a path may be long works in native programs and tests. The evaluator says
"File name too long", on both disks.

**What the disk in memory does not have:** links, owners, permissions, names that are no text, and an end of its space. So a test cannot show
what a program does there. Trying it on real files is the only way for now.

## Proposed: every fault in turn

What a program does when a write fails is what nobody tries. With the disk in memory each fault can be tried in turn:

```text
test "the old text or the new one"
  assert isOk(fs.writeText("a", "old"))
  everyFault(() ↦ save("a", "new"), result ↦
    assert fs.readText("a") = Ok("old") ∨ fs.readText("a") = Ok("new"))
```

- `everyFault(work, look)` runs `work` once without a fault and counts the calls to the disk. Then it runs it again for each call, from the same
  disk: once so that this call fails, and once so that the program ends there. After each run `look` sees the disk as it is then.
- `look` gets `Some(result)`, or `None` if the program has ended in the middle.
- Up to 1,000 runs it tries all faults. Beyond that it takes 1,000 by chance, and a failed test says the seed.
- Left out: links, permissions, a loss of power (what the system has not written yet), and several tasks at once.

**Bob decides:**

1. Is `everyFault` the right form? Recommended: yes.
2. Shall a test be able to read real example files, such as a `big.csv` beside the program? Recommended: no. A test would then depend on something that is
   not in its code, and could not be left out. Short examples stand in the test as a text.

What the first Tessera had for this: `~/src/tessera/notes/misc/2026-12-21-model-checking.md` and `~/src/tessera/notes/language/systems.md`.
