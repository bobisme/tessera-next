# Kept results by the names that a file uses (bn-c9vj)

Piece 1 is built since 2026-12-31, piece 2 only on paper; written on 2026-12-30, after bn-2lvh and kept effects. Measured on 3.6 M lines in 12,081 generated files; seconds of CPU.

**Where the time goes now**

| | nothing changed | one body in the middle | a signature that all files see and none uses |
|---|---|---|---|
| read all files, keys | 0.3 | 0.3 | 0.3 |
| read what is known of each file | 0.4 | 0.4 to 0.5 | 0 |
| names of all files below the changed ones | 0 | **1.3** (6,041 files, of which it uses 4) | 8.1 |
| all else | 0 | 0.2 | **13** (all 12,081 files checked anew) |
| together, with the system | 0.8 | 1.8 to 2.0 | 21.7 |

**1. The names of a file are made when somebody asks for them.** Today a changed file needs the outlines of all files below it, since names can come through others (`pub use`), and `use` decides which functions below types count. Without
`use` (bn-2rhm) neither is left: `self.report.total` says its file, the type of a value says where its functions stand, and types that stand alone need one list of all `pub` types, which comes from the headers that are read anyway.
So a name leads straight to one file. Expected: one body 0.6 to 0.7 instead of 1.8 to 2.0. `Below` and `reaches` go. With `use` the same would need copies of imported names that are thrown away in a few days.

**Built like this:** `Kept.index` has the types and the functions below types of each file, and that is all that a file which is the same as before puts into the tables at first (`declare_later` in
`src/check.ml`). `world.others`, `files`, `alone` and the signatures in `below` are lazy: the first question for a name of such a file runs `Declarations.declare` over its outline, a package's too.
That can happen while somebody tries something out, so it stays when the trial is taken back (`Types.apart`). Whoever adds a table to `world` that `declare` fills has to say what of it stands in
the index. `reaches` stays: which files count for functions below types comes from `uses` alone. `./check kept` and the list `asked` in `test/kept_same.ml` compare with a fresh check.

| 10⁹ instructions, main of 2026-12-31 without and with it | nothing changed | one body in the middle |
|---|---|---|
| 1.0 M lines, 3,402 files | 3.3 → 3.5 | 8.3 → 4.2 |
| 3.6 M lines, 12,245 files | 12.5 → 13.6 | 31.2 → 16.2 |

**2. The key of a file is its own text. Beside the result stands what it has asked for:** each name of another file, with the digest of its signature or type. This is how the bodies that count for an answer are kept today, only for names.
A result holds if all of them are the same. Expected for the signature that nobody uses: 0.8 instead of 21.7; for one that 120 files use: 0.2 more, since a file of 300 lines costs 1.6 ms.
In real programs a `pub` name of the compiler has 26 files above it, and 5 of them mention it; in the ferry program 12 and 3.

- **Noted where the compiler asks, not read off the text.** There has to be one door to the names of other files; today about 220 lines in `src/` read these tables directly. Without `use` most of them go.
- **Also what was not there.** Someone writes `price → toText`, and only later a file gets such a function. So "asked, and there was none" is noted too: functions below a type, operators, `toJson`, the look in a text, rules, a `pub` type
  with the same name. This is the dangerous part. The rule of bn-2rhm helps: a new definition changes nothing or is refused.
- **The judge:** `./check kept`, an edit in `one_change` for each kind of question, and a planted mistake for each that forgets to note it.

**3. No key for each definition.** A definition alone would save 1.6 ms for each file that is checked anew, and cost 100 times as many entries. Lists of names bring the same for signatures. Only a file with very many lines would gain.

**4. One file for all that is kept: no.** Reading 24,161 files takes 0.07 s, one file of the same size 0.01. What costs is what is done with them: digest 0.17 and Marshal 0.16, for things that nobody asks for. So read less rather
than from one place. It would also need its own locks, compaction and repair, where a lost small file only costs time today.

What would bring more is **one small list for each program**: path, size, time and digest of each file, and the digest of its signatures. Then a check reads only what has changed and what is asked for. Expected: 0.1 to 0.2 with nothing
changed, 0.2 to 0.3 for one body. It has to trust the time of a file as git does. I would wait with it: at 350,000 lines nothing changed takes 0.08 s today, and one body 0.20.

**Order:** pieces 5 and 6 of bn-2rhm (the move, `use` goes), then 1, then 2. Each has a number to show by itself. Until then nothing: no program of ours has more than 9,000 lines, and one body costs well below 0.1 s there.

## `test` and `build` read only the files that they get to (built 2026-12-30)

Before, both read the functions of all files back and `test` made Core and a key of all tests, though nothing had changed. Now a walk (`src/reach.ml`) goes from `main`, or from
the tests, over what stands in the code, and reads a file when it gets there: from an expression to functions, constants and all types in it, from a type to what is in it and to
**everything below it**, since operators, texts, JSON, rules and random values are chosen by the type. So it reads too much rather than too little. No other part of the compiler had to change:
what it looks up by a name is there, and what is not there does not exist.

**A file whose tests have all passed is not read at all.** With its facts stands to which files its tests get, if they are at most 32 (`Check.most_reached`); else one digest of
all files below it counts, so that what is kept does not grow with the square. The key of its tests is a digest of these files (functions, types, constants, as checked), its own, the
compiler, runtime and settings. It says "changed" more often than the keys of the single tests, which decide then. It lasts as long as the oldest of these tests.
If a test that passed fails with the same code, as `--all` can find when memory is short, no key of a file counts any more (`Unchanged.fallen_back`), and the next run asks for each test.
What is kept of a file that nobody gets to is renewed with its facts; if it is gone all the same, the whole program is checked anew.

- **Functions with promises** are tried with what tests hand to them, so tests that get to such a file are always looked at, and all that stands beside an opaque type is read.
- **Places** (`tessera test` behind the tests) read the whole program only if something new can be missing somewhere: a case, a field, a `requires`.
- **A test that gets to the whole program** costs as much as before: one body in the middle, then all has to be read for it. The others gain nothing by it, and lose nothing.

**How it is checked:** `./check kept` makes Core and all keys of each good version with and without the files that were left out, and no key of a file may come back with other keys of its tests.
`test/parts/reached.ml` has a program for each kind of way with only that one way to a file; `test/parts/same_tests.ml` has the command with promises, places and settings. Whoever lets
`Lower` look up something new by a name of its own making adds a way there.

**What this does not cover:** programs with many lengths and limits, where more than half of a first check is proofs; these hang on signatures already.
