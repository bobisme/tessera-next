# Files in tests: a disk in memory

**Built (bn-1lrk):** tests and properties may use `fs.read`, `fs.write` and `fs.remove`. **Not built, waits for Bob:** `everyFault`, below.
Written on 2026-12-30.

## What there is

```tessera
addLine(path: String, line: String) → Result Unit IOError
  uses fs.read, fs.write
  ←
  old ← if std.fs.info(path)? = None then "" else std.fs.readText(path)?
  std.fs.writeText(path, f"{old}{line}\n")

test "a line is added behind the others"
  assert isOk(addLine("log", "first"))
  assert isOk(addLine("log", "second"))
  assert std.fs.readText("log") = Ok("first\nsecond\n")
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

What a program does when a write fails, or when it is killed halfway, is what nobody tries. With the disk in memory each fault can be tried in turn:

```text
test "the old text or the new one"
  assert isOk(std.fs.writeText("a", "old"))
  for result in std.fs.everyFault(() ↦ save("a", "new"))
    assert std.fs.readText("a") ∈ [Ok("old"), Ok("new")]
    assert result ≠ Some(Ok(())) ∨ std.fs.readText("a") = Ok("new")
```

`everyFault(work: () → a) → Stream (Option a) e` runs `work` once for each fault, from the same disk each time. The lines below the `for` see the disk as that run has left it. `result` is `Some(value)`, what `work`
gave, or `None` where it was killed. The first form of this page had a function `look` with an `assert` in it. That cannot be written: an `assert` stands only in a test, not in a lambda.

**The one change in the language:** a `for` in a test takes a stream, too, and a stream that fails fails the test. It is of use for each function that gives a stream. Without it the same is possible today with
`map` and `toArray`, tried with a function written by hand, but then the message says only that one of many was false.

### Which faults

First `work` runs once without a fault, and the disk writes down each call that reaches it. This run is the first round. Then:

| Fault | Rounds | How |
|---|---|---|
| A call fails | one for each call | To make or write says `DiskFull`; to open, read or list says `Failed("Input/output error")`; to remove or rename says `Denied`. Of a `write`, half of the bytes are there. |
| Killed behind a call that changes something | one for each such call | `None`, and the disk as it was then. |
| Killed in a `write` | one for each `write` of two bytes or more | `None`, and half of the bytes are there. |

- **Killed needs no kill.** `work` can do the same things only in the same way: it has no clock, no chance and no other task in a test. So the disk after a kill at call 5 is that of the run without a fault, after
  5 calls. The round runs `work` to its end, but the disk keeps what it was at call 5. Nothing has to be left in the middle of a function, natively or in the evaluator.
- One fault for each round. A disk that stays full, a kill after a failure and a loss of power (what the system had not written yet) are left out.
- Calls are those of `backend/runtime/src/disk.rs`, not of `std.fs`: `writeText` makes a file beside the old one, writes, and gives it the name. Each of these can fail, and that is what one wants to know.

### What a failed test says

```text
FAILED "the old text or the new one"
  in the round 6 of 11: killed in a write to a.new, with 1 of its 3 bytes
  line 4: this does not hold: Err(NotFound) ∈ [Ok("old"), Ok("new")]
```

It ends at the first bad round, and the rounds go from the first call to the last, so that is the earliest fault. There is nothing to make smaller.

### Limits, and what is refused

- **At most 1,000 rounds.** With more, the test fails and says how many there are and that `work` should do less. Taking 1,000 by chance, as this page said before, would let a test pass that should not.
- `work` without a call to the disk fails the test, or it would hold for nothing.
- A round in which `work` stops the program (`must`, for example) fails the test, with the round in front. A program that shall end that way says so with a `Result`.
- If the second run makes other calls than the first, the test fails and says so. That would be a mistake of ours.
- `everyFault` inside of another one, and outside of a test or a property, is refused by `check`. In a property each round of it goes through all faults; the 1,000 count for each round.

### How it is built

| Part | Where | Lines, my estimate |
|---|---|---|
| A copy of the disk, back to it, the list of calls, a fault at call n | `backend/runtime/src/disk.rs` and `src/disk.ml`, both the same | 120 and 60 |
| `everyFault` on `Stream.unfold` and four functions of the runtime | `lib/prelude.tes` | 25 |
| `for` over a stream in a test | the type checker, `src/lower.ml`, `src/eval.ml` | 60 |
| The round in the message | `start_reason` in `backend/runtime/src/lib.rs`, the same in the evaluator | 20 |
| Refused outside of tests | `src/effects.ml` | 10 |

A copy takes the whole disk for each round. For tests that is a few files; a test with 1,000 rounds and 1 MiB copies 1 GB, so the page of the guide says to take small files.

**Tests of it:** native and evaluator name the same rounds, for the fixed list of calls in `test/outside.tes` and random steps; planted: a call that is not counted, half of a write that is whole, a disk that is not put
back, a fault that is never reached. And one real check from outside: a program killed with `strace --inject` at each call on the real disk leaves the same files.

**Two pieces:** first the `for` over a stream, which is good without the rest; then `everyFault`.

**What it would find today** (written before bn-pcq7: since then the hidden file stays only where the system has no files without a name, and in memory): `writeText` killed in the middle leaves its hidden file `.tessera-…` (bn-pcq7), and `site` takes its new folder for that of somebody else then. Each test of `site` with this `for` should show it at
once, so bn-pcq7 has to be decided first or together with this.

**Bob decides:**

1. A `for` in a test takes a stream. Recommended: yes.
2. `std.fs.everyFault` in this form. Recommended: yes, after the first.
3. Shall a test be able to read real example files, such as a `big.csv` beside the program? Recommended: no. A test would then depend on something that is not in its code, and could not be left out. Short
   examples stand in the test as a text.

What the first Tessera had for this: `~/src/tessera/notes/misc/2026-12-21-model-checking.md` and `~/src/tessera/notes/language/systems.md`.
