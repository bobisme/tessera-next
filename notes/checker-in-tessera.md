# The rest of the type checker, in Tessera

What stands in OCaml in `type_names, scope, declarations, operators, calls, expressions, records, patterns, definitions, cover, impossible, promises, check` (about
3,000 lines), beside `types.tes` and `fit.tes`. In stages; each is compared with OCaml, reviewed and merged alone.

## The stages

1. **Names, declarations, plain expressions:** types, cases, signatures, constants and what stands below a type; literals, names, operators, `if`, bindings, records,
   cases, calls whose arguments say their own type. For one file.
2. **Patterns and `match`:** patterns.ml, cover.ml, impossible.ml; `match`, `is`. They need nothing but stage 1.
3. **Functions as values:** lambdas, functions handed on by name, arguments that wait for others, one's own function with a name that the library has
   (`own_or_library`: the hardest 60 lines, with attempts inside of attempts), `Array.repeat` and `Ticket.fromJson`.
4. **Ways out of a function:** `?`, `guard`, `for`, and an error as one of several kinds.
5. **Promises and tests:** `requires`, `validates`, `ensures`, names of results, the JSON of a type, rows, properties; then the library itself is checked as a file.
6. **Whole programs:** several files (these before stage 5, so that the checker can check itself), unused names, effects, calls that are certain to break a `requires`, all mistakes at once and not only the first.

Order after the review: 2, 4, 3, several files, 5, the rest of 6.

## Stage 1, 2026-12-29 (bn-22d)

Built by one agent in half an hour, reviewed on the same day. 14 new files of 26 to 264 lines in `programs/compiler/src`; `check.tes` puts them together,
`checker LIBRARY FILE ...` shows the result. Whatever is missing says "not built here yet: ..." at its place, and the definitions behind it are still checked.

**Compared with OCaml** definition by definition: types, cases, signatures, the typed tree with its final types, or the first message with its place.

| | Handled completely | Definitions the same | of them with a mistake | Not built yet | Different |
|---|---|---|---|---|---|
| 254 `.tes` files of the repository | 64 | 1,069 | 43 | 981 | 0 |
| 486 programs of `test/refused` and `files/checked.tes` | 315 | 617 | 395 | 281 | 0 |
| 120,000 damaged programs, seeds 3, 11, 12, 13 | 74,522 | 236,999 | 84,590 | 166,992 | 0 |

What the table does not say (from the review): 303 of the 1,069 are only a `type` or a `use`, compared by their header. And 11 of the 315 are good for this checker
but refused by the compiler, for effects, unused names or promises: neither side of the comparison looks at those before stage 6.

What is missing most often in the files and refused programs: `match`, promises, lambdas, `Array.repeat` and the like, `?`.

- The comparison found one mistake in OCaml: in `Missing → Absent` it named the right type first. Repaired in `type_names.ml`, with a test.
- Of two parameters with one name the first one counts, in OCaml too. Neither says anything about it. That is as it was; a bone asks for a message.
- Several kinds of errors now stand in the type itself, `Con("(A | B)", [A, B])`. In OCaml they stand in the table of types, which is changed on the way. The recorded files
  of steps got the parts.

### What it costs

Thousand instructions for each, parser included, Tessera / OCaml. The library, 124 M / 116 M, is taken off.

| | small | middle | large |
|---|---|---|---|
| large program, one definition of 3 lines | | 446 / 373 (2,000) | 447 / 359 (4,000) |
| one block of lines `n1 ← n0 + 1` | 73 / 129 (500) | 92 / 205 (1,000) | 110 / 361 (2,000) |
| the same name again and again | 58 / 53 | 58 / 57 | 58 / 53 |
| `[Some(n), Some(n), ...]` | 57 / 40 | 60 / 33 | 67 / 37 |
| `if n = 0 then 0 else if ...` | 70 / 72 (200) | 70 / 50 (400) | 71 / 46 (800) |

So 1.2 times OCaml for a whole program, up to 2.2 times in single forms. These are programs made for this measurement; time was not measured.

**Measured by the reviewer**, large made programs, everything included, Tessera / OCaml: 175,000 lines 18.1 / 14.6 G instructions (1.24 times), 1.16 / 0.86 s of CPU
(1.35 times), the checker alone 1.14 times. Growth is linear in functions and types; it goes with the square in one long function (OCaml's four times worse at 6,400 lines)
and in nested brackets (parser). The library costs 122 M at each start, since there is no snapshot of it.

**Copies:** no step copies the store, with one exception. An item of a list behind an `Option` or a `Result` keeps the state from before it, since a message may need
it (`after` in `calls.tes`). A list of 16,000 such items costs 159 thousand instructions for each item instead of 57; one of 2,000 costs 67.

**The suite:** compiler and checker together have twice the machine code, 1,071 KB instead of 526. To build both after an edit took 2.9 G more, `./check all` 9 G more. So the
checker is a command of its own for now, `checker.tes`: the suite only checks its types (0.4 G), `./check checker SEED COUNT` builds and compares it in ten seconds, and
`./check planted` does both for each planted mistake. `./check all` does not notice when the two
checkers begin to differ, so `./land` compares them if `src/`, `programs/compiler/` or `lib/` has changed (`checker 1 1000`, `types 1 1000`). A new form in OCaml says so
with one line (`src/not_in_tessera.ml`); then differences there are counted as not built yet. Without the line they stop the merge.

### Old states

What Bob wants to decide from: should the use of an old state be a mistake, a hint, or nothing?

**Used by mistake: none that gave a wrong result**, and the reviewer found none either. One was expensive: after a wrong definition the state from before it went on,
without the constants that had been worked out, so 800 wrong functions cost 6.9 G instead of 0.25 (repaired in `check.tes`). The comparison would show one in a tree or a message, but not one that changes nothing there. What stood closest to it:

| What the code looked like | What found it | After |
|---|---|---|
| `doNotMix(...)`, a local function that reads `state.store` for a message, and below it the state goes on. The result was right, but the function held the old state, and each write copied the store: 367 instead of 45 thousand instructions for a sum in a list of 16,000 | measuring | a few minutes after the first run; the place with gdb |
| Two old states planted for a test: `after(scope, before, ...)` in place of `now`, and one that turned out to be the same state | the compiler refused the first: a new `now` has to be made from the old one | at once |

Why so few: with `state ← ...` the old state has no name any more. It keeps one only where a pattern or a lambda needs another name (`before`, `after`, `now`, `behind`, `done`).
About 50 lines give such a name, and only there can it happen.

**Right code that was refused:** at least 5 times "state already has a value here", for `Ok((value, state)) if ...` in a `match`, for a parameter of a lambda, and for a `world` that is no
new version of the old one. Each time another name was enough, which is just what gives the old state its name. Nothing else that was right was refused.

**Messages that led wrong:** none. About 20 mistakes before the first run, all mine: names that were not imported, `is` as the name of a function, a type
behind the pattern of a lambda. A message for a function held by a closure does not exist; `tessera check` could say "this keeps the old state alive".

My advice: nothing for old states as such. A hint is worth trying where a local function holds a value of which a newer one is written to below.
