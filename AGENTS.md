# Tessera

An array programming language for AI agents, and only for them. This is its second compiler: OCaml, with Cranelift for the machine
code. The first one (`~/src/tessera`, Rust) had grown to 300,000 lines in ten days and was too slow to change. It stays as it is,
as a source of test programs and expected results.

**The goal: this compiler is written in Tessera itself.** Everyday programs work along the way; [programs/README.md](programs/README.md)
has the order.

**Stay quick.** Change a line, run every test, in about a second. If that gets slow, repairing it comes before everything else.

## What a good language for agents is

Bob, 2026-12-28. When two designs compete, the first of these that tells them apart decides:

1. **Correct results.** Above all no silent wrong ones: an agent notices a program that stops, but not a wrong number.
2. **Clarity.** An agent that has only the guide understands a program that another one wrote, sees a mistake in it, and changes it without
   breaking it.
3. **Few attempts.** Programs compile the first time. If not, the messages name all mistakes at once, and how to repair them.
4. **Tokens.** A cost and not a goal: a line that makes a program clearer is worth its tokens.

What looks nice or familiar to people does not count. What is clear to people need not be clear to agents, so measure it with fresh agents
where it matters (`bn-38j`).

## What gets built

1. **The next program in [programs/README.md](programs/README.md), and only what it needs.** No program needs it: it is not built.
   Tests do not count as a program. Only the library may be ahead: what the guide describes completely can be built.
2. **[guide/WRITING.md](guide/WRITING.md) is the language.** If it disagrees with the compiler on something that is built, one of them has a mistake. If it
   does not answer a question, ask Bob; do not decide it in the code. A change to the language starts there.
3. What is missing is refused with "not built yet", never done halfway or wrong.
4. The library is written in Tessera (`lib/prelude.tes`). The runtime has only what Tessera cannot do itself.
5. Nothing in the compiler or the runtime is there for one application.
6. The OCaml is plain: records, cases, `match`, functions. No functors, objects or GADTs. It is to be translated into Tessera, so write nothing
   that Tessera could not express.

## What the tests hold you to

- `./check` compiles everything and runs all tests, right where you are. (`dune test` in a workspace would test the main checkout.)
- A test program whose code for Cranelift, runtime, linker flags and inputs are the same as when it passed, within a day, does not run
  again (`test/results.ml`). Nor does the evaluator, if the checked program, the library and its own files (`src/eval.ml` and what that uses) are the
  same. After a failure of a native program all of them run again. `./check all` always runs
  everything: use it before a merge, and when you measure tests. Most files of `good/` and `programs/compiler` become machine code only there and where mistakes are planted
  (`natively` in `test/parts/good.ml`), so if one of them fails natively, only `./check all` shows it again.
- The suite and the random programs each have a limit of CPU time (`Cost.within_limit`): the suite 4 s after an edit, 8 s with
  `./check all` and where every program has to run again: the first run of all, or the first with another compiler; less if only a part has to (`Results.limit`; its last
  line says which limit counted and why). They count instructions, 10 G for a second, so a busy PC makes no difference. Only Bob raises one. If you hit it, make something
  cheaper: `TESSERA_TEST_ALL=1 TESSERA_TEST_PARTS=1` or only the latter, in front of `./check`, shows what each part of the suite costs, and
  `TESSERA_TEST_PARTS=files` what each file does.
- `test/costs/` says what each part of the suite costs after an edit: a file for each part, with millions of instructions for its own work, the evaluator and making native programs. A part that
  needs 300 M more than one of these lines says fails the tests, with its name; so do 28 G after an edit and 60 G for `./check all` (`test/cost.ml`; only Bob raises these two). What one landing may add to `./check all`: "What the suite may cost" in `notes/for-agents.md`. First look
  whether the compiler itself has become slow: `perf record -e instructions:u -c 1000003`. If the tests are worth it, `./check costs` writes the numbers that
  have changed, and the reviewer sees them in the diff. If two branches changed the same number, run it again after the merge.
- Each file in `test/parts/` is a part of the suite, for one program or one area, and says so itself in its last line (`part` in `test/harness.ml`, which has
  what they share). There is no list of them: for a new program or area add a file. Those with the same `~side` share a process; the longest process
  decides how long an edit takes, and `TESSERA_TEST_PARTS=1` shows the seconds of each.
  One more program in `refused/` costs 0.5 M, one in `stops/` 4 M, a file in `good/` 30 M, and 45 M more in `./check all` (2026-12-31: after an edit 23 G in all; 53 G for `./check all`, about 65 G on a PC that has no machine code yet).
- **Never run a program of a compiler that you are changing without limits.** `./check` sets them for memory and time, also in
  `./check tessera run FILE` and `./check random SEED COUNT`. Outside of it: `(ulimit -v 2097152 -t 10 && ./program)`. A mistake in the compiler once took 81 GB and Bob's desktop down with it.
- Everything that runs, runs natively, natively with checked memory, and in the evaluator (`src/eval.ml`), with the same result: all of it in `./check all`, but of the 100 rounds
  of a property the evaluator takes 25 there too.
- Every new part gets two to five entries in `test/planted/`: mistakes that somebody could make there. `./check planted --changed main` has to find
  those of the changed files before a merge; all of them run twice a day on main (Bob, 2026-12-30). A test that never fails proves nothing.
- Expected results come from the guide or from working them out, not from what the compiler printed.

## How we work

- Up to six agents (Bob, 2026-12-28). At most three of them change the compiler, each in files that are its own for that time; two never work
  on how expressions are checked. Tasks are bones (`bn --help`), and only for the next two or three programs.
- Work in a maw workspace (`maw ws create NAME --from main`), never in the main checkout.
- **Nobody approves their own work.** Another agent reads the change against the guide, tries to break it, and writes on the bone what
  it tried and found. A fresh subagent will do. Then merge, **from the main checkout**, where the lock is:
  `./finish NAME "..."` in the main checkout runs all tests, waits for its turn, merges main, tests again only if that brought more than notes, and calls `./land`: it merges, compares main with what was tested in the workspace, and pushes only if both are the same.
  Then it removes the workspace (Bob, 2026-12-29). For more work make a new one from main. A workspace that is given up is removed too:
  `maw ws destroy NAME`. `maw ws list` shows only what somebody is working on.
- **Nobody waits for a review** (Bob, 2026-12-28). The next step starts at once, on top of the work that is being reviewed. What is not
  reviewed is not merged, except notes, bones and new tests.
- **Each agent has a list of three to five tasks,** starts its reviews itself and lands its own work ([notes/for-agents.md](notes/for-agents.md)). Rare cases come last (Bob, 2026-12-30).
- **One review for each step.** It takes about 15 minutes and starts where a mistake would do the most harm. If the reviewer names the
  repair, add a test and merge. A second round is only for large repairs.
- When a program of the list runs, a fresh agent attacks the compiler, as in `notes/attack-1`. The next program does not wait for it. The first
  attack found 26 mistakes that the tests had missed.
- Measure before you claim, and say what a measurement does not show. `bench/` has the two that matter.
- American spelling. Short sentences. Comments say why, not what.

## Where things are

| | |
|---|---|
| `src/lexer.ml`, `parser.ml`, `syntax.ml` | text to a syntax tree |
| `files.ml` | finds the files of a program, from `self.report.total` and types that stand alone |
| `manifest.ml` | reads `tessera.toml`, and says which package a file belongs to |
| `types.ml`, `typed.ml` | what a type is, `unify`, trials that can be undone; the checked program |
| `scope.ml` | what a place can see: names of the library, of other files, locals |
| `type_names.ml` | types as they are written; may something with `pub` show this type |
| `fit.ml` | does a value fit the wanted type, how to repair it if not, several kinds of errors |
| `patterns.ml`, `cover.ml` | patterns and their names; does a `match` cover everything |
| `calls.ml` | which function a name means, arguments, constants |
| `operators.ml`, `records.ml` | arithmetic, comparisons, `∈`; records and their fields |
| `expressions.ml` | all other expressions. The files in front of it call it through `expr` in `scope.ml` |
| `effects.ml` | does `uses` say what a function does |
| `promises.ml` | calls that are certain to break a `requires`. The promises themselves are checked in `definitions.ml` |
| `proven.ml` | the hints of `tessera check`: calls whose `requires` it cannot prove, see [notes/hints.md](notes/hints.md). A built program checks every `requires` and `ensures`, proven or not; only lengths and limits in types have to be proven, and are not checked again |
| `small.ml` | the small form of an expression that `proven.ml` goes through: operations, names, branches and exits. No kind of expression is forgotten there |
| `sizes.ml`, `rules.ml` | lengths and limits in types as conditions: those of a signature, and the rule that every value of a type keeps, from its fields and cases. `check.ml` asks `proven.ml` about both |
| `drawn.ml`, `fitting.ml` | random values: what programs draw themselves, and what `compare.ml`, `tried.ml` and `smaller.ml` make up. Both keep the rules of types |
| `dropped.ml` | the other hint: a new state is dropped with `_` and the old one used |
| `hints.ml` | what `tessera check` prints of both: only those that are new since the last commit |
| `definitions.ml`, `declarations.ml` | signatures, bodies, tests; types, all names of a file |
| `not_in_tessera.ml` | a form that the checker in Tessera does not have. Not needed for new ones now: that checker learns nothing new until the language has settled (Bob, 2026-12-30) |
| `check.ml` | the library and the files of a program, one after the other; all mistakes |
| `reach.ml` | to which files a test or `main` gets: `test` and `build` read no others of a large program, see [notes/kept-by-name.md](notes/kept-by-name.md) |
| `kept_program.ml`, `backend/object/src/kept.rs`, `passed_plans.ml` | what the next build uses again: the finished program of `tessera run`, the machine code of each function, and which functions passed the checks of the memory plan. `TESSERA_KEEP_CODE=0` in front of `tessera` or `./check` works without both, see [notes/kept-code.md](notes/kept-code.md) |
| `lower.ml`, `core.ml` | to a small language without generic types; see it with `tessera core FILE` |
| `unchanged.ml` | which tests `tessera test` leaves out: a key over all code that a test reaches, and the cache of what passed |
| `first_step.ml` | the first step at which the old and the new function differ, for `tessera compare`; it runs them as `way.ml` does |
| `way.ml` | how the wrong value of the first failed test came about, in at most 12 lines, and `tessera explain values` |
| `tried.ml` | what functions promise, tried on random values in `tessera test`: see [notes/promises.md](notes/promises.md). It makes them with `compare.ml` |
| `places.ml` | what compiles, but takes no notice of a new case or field since the last commit: see [notes/places.md](notes/places.md) |
| `memory.ml` | who holds what, when it is freed or used again |
| `clif.ml`, `build.ml` | to Cranelift's text form, object file, linking |
| `eval.ml` | the second answer, for tests only |
| `backend/object`, `backend/runtime` | the two Rust parts: Cranelift, and what a program needs while it runs. `backend/build` builds both; `./check` does that itself |
| `test/` | `suite.ml` runs `parts/`: all files of `good/`, `refused/`, `stops/`, and the programs of several files in `files/`; `random_programs.ml`; `planted/`; `against_python.py` for numbers and letters, by hand. A new part of the language gets files of its own there |
| `notes/` | how the start and the memory were decided and measured. [notes/tasks.md](notes/tasks.md): where to start when a program needs tasks, cancellation or a server |

The compiler is `main.exe`, which dune builds in `_build/default/bin`: `check`, `run`, `build`, `test`, `core`, `clif`.
