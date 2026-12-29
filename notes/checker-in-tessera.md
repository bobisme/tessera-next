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

## Stage 2, 2026-12-29 (bn-1ha)

New: `cover.tes` (what is missing) and `impossible.tes` (which cases can be named), `patterns.tes` anew; `match` and `is` in `expressions.tes`. What can only be asked when all types
are known is a list of `Later` in the state (`Meets`, `Covers`, `MayBeImpossible`), in the order in which OCaml asks.

| | Handled completely | Definitions the same | of them with a mistake | Not built yet | Different |
|---|---|---|---|---|---|
| 259 `.tes` files | 73 | 1,316 | 55 | 825 | 0 |
| 546 refused programs | 394 | 834 | 534 | 216 | 0 |
| 25,000 damaged programs, seeds 1 and 21, after the merge with main | 16,838 | 59,922 | 20,930 | 27,044 | 0 |

Before the merge also 60,000 damaged ones, seeds 3, 4, 5, without a difference. One was found on the way, in a damaged program of seed 3: for a pattern in a parameter Tessera
advised `okOr(…, error)?`, where there is nothing to return yet.

**Test programs from the rules, before looking at an answer:** `test/files/checked_match.tes` and `test/refused/match_rules.txt`. Of what I had expected wrongly, nothing was a mistake in
one of the two checkers: columns that I had counted wrongly, `..=4`, which does not exist, letters below a space, and one rule of `impossible` that I had read too strictly.

**Planted mistakes, 33 of my own.** One changed nothing. Of the other 32 the programs found 22 at first and missed 10; now they find all. The five that say the most stay in `test/planted/`.
What was missed: what one alternative teaches about a type, alternatives in alternatives, the order of cover and `impossible`, an old value in a guard, the order of texts, the last number,
longer arrays beside an `impossible`, the same advice twice, letters among kinds of errors, a name that stands for cases in one part only.

**Asked for by the review:** `fill` says `ensures length(found) = length(params)`; defaults in `Names`, `World` and `Found` took out `noNames`, `noWorld` and about 10 lines of empty fields;
`keyOf(world, name)`. A type `Key` was not built: `Con("Result", ...)` and the like stand 75 times as patterns and values, so it does not stay small (bn-14u).

**For the language:** `Rune.fromCodePoint` was missing, so nobody could make a letter from its number (a commit of its own).

### What it costs

Million instructions, everything but the library, Tessera / OCaml. OCaml's collector adds about 10 at some point, so its small numbers say little.

| | small | middle | large |
|---|---|---|---|
| functions with a `match` of five lines (500, 1,000, 2,000) | 327 / 228 | 654 / 476 | 1,307 / 936 |
| one `match`, a line for each case (125, 250, 500) | 10 / 14 | 26 / 22 | 76 / 51 |
| the same with numbers | 4 / 11 | 8 / 11 | 17 / 16 |
| a type with so many cases, 20 times `K → 1`, `_ → 0` (75, 150, 300) | 5 / 12 | 6 / 12 | 9 / 12 |
| `A or B or C ... → impossible(...)` (75, 150, 300) | 11 / 15 | 33 / 27 | 115 / 74 |
| a line for each depth, `More(More(End))` (10, 20, 40) | 2 / 1 | 8 / 12 | 28 / 18 |
| a line for each length of an array (20, 40, 80) | 4 / 11 | 14 / 14 | 52 / 31 |
| a `match` in a `match` (25, 50, 100) | 4 / 11 | 8 / 13 | 17 / 17 |
| lines with a `match` in one function (200, 400, 800) | 65 / 58 | 134 / 140 | 285 / 382 |

So 1.4 times OCaml in whole programs, up to 1.7 in forms that grow with the square in both. Where cover explodes, both give up after 3,000,000 steps: 10.7 G instructions and 0.55 s, OCaml
3.0 G and 0.15 s. It is not the row of types, which is copied at each step: as a list like `Row` it costs the same. About 60% are `narrowed`, asked for each kind and each line, and
giving its results back. No program comes near: 37 steps is the most for a `match` of the compiler, 7,070 for 1,728 lines of three types, 1.3 million for five places with 8 of 16 cases each.

`shapeOf` built the cases of a type anew at each question, also without parameters. One line in `types.tes`: 115 instead of 205 for the 300 cases of `impossible`.

**Copies:** none that grows with the program. Where a local function reads `state` (`one` in `patterns.tes`) I expected one like in stage 1, measured, and there is none.
Time in a function of 12,800 lines goes into looking for names in the list of locals, as in stage 1.

### Old states in stage 2

**Used by mistake: none**, not in a result and not in the costs. **But one that was planted passed everything:** in `bindName`, `Ok(_) → Ok((..., state))` in place of
`Ok(store) → Ok((..., ⟨..state, store⟩))`. What was learned is thrown away with a `_`; it compiles, and no test program and no refused one saw it. It took a program written for it,
`match (None, None)` with `(Some(a), _) | (_, Some(a))`. That is the form worth a hint: a new value of the type of something that went in, taken as `_` (bn-2d3).

**Right code that was refused:** 4 times "already has a value here". Once for a state (`(None, steps) → ...` in a `match` on what a function gave back, now `after`), three times for other
names (`row`, `e`, `kind`).

**Messages that led wrong:** none. All mistakes before the first run (about 15) were names: cases without `typed.` in front, two records with the same fields, `impossible` behind a `_`.
The last one was right to refuse: two functions looked at the same pattern one after the other, and one `match` with all cases was the better form.

## Stage 4, 2026-12-29 (bn-1tj)

New: `ways.tes` (`?`, the else of a guard, `for`); the guard itself stands in `expressions.tes`, `leave` in `fit.tes`. The language has no `break` and no `continue`: a guard in a `for` ends
the function around it. For that `Scope` knows what a way out has to give (`ends`), whether it stands in the lines of a `for` with a guard (`rounds`), and the names in front of that `for`
(`outside`). Whether a `for` needs a `Result` is known behind its lines, so that goes along in the state (`tried`). The parser counts guards, as in OCaml.

| | Handled completely | Definitions the same | of them with a mistake | Not built yet | Different |
|---|---|---|---|---|---|
| 263 `.tes` files | 80 | 1,458 | 57 | 773 | 0 |
| 574 refused programs | 443 | 948 | 617 | 207 | 0 |
| 45,000 damaged programs, seeds 1, 41, 42 | 31,775 | 112,983 | 39,987 | 43,303 | 0 |

**Found by the comparison:** one thing that I had forgotten: in the last place of a function a `return` is only its value (`bodyOf` in `typed.tes`).

**Is OCaml right?** `test/files/checked_ways.tes` has tests of its own from the rules of the guide, and they pass (`tessera test`). No wrong result and no wrong refusal. One message leads
wrong in both: `f(n) → Result I64 A ← g(n)?` says "expected Result (Result I64 A) _, got Result I64 A", and what helps is to leave out the `?` (bn-t7i).

**Planted mistakes, 37 of my own.** Six were missed at first: a `for` in a `for` whose only `?` is in the inner one, a name of the round that is bound again, a function without a `Result` and an
error of type `Unit`, a constant with a `?` that a function asks for, an error with the name of one of the library, `?` in a function that gives an `Array`. Now all are found; five stay in
`test/planted/`. On the way a file of test programs had a mistake in its form, both checkers said the same about it, and the suite was content. Now it asks that these files can be read.

### What it costs

Million instructions, everything but the library, Tessera / OCaml.

| | | | | |
|---|---|---|---|---|
| functions with a guard and two `?` (500, 1,000, 2,000) | 253 / 220 | 505 / 408 | 1,011 / 861 | |
| one function, lines `x1 ← g(x0)?` (250, 500, 1,000, 2,000) | 26 / 48 | 59 / 162 | 143 / 558 | 352 / 2,053 |
| the same, into one of two kinds (250, 500, 1,000) | 32 / 54 | 70 / 176 | 166 / 582 | |
| `guard x > 1 else Err(Aa)` (250, 500, 1,000) | 27 / 14 | 55 / 27 | 109 / 77 | |
| `for` in `for`, each with a `?` (10, 20, 40, 80 deep) | 2 / 1 | 4 / 5 | 8 / 9 | 16 / 19 |
| the same with a guard | 3 / 1 | 5 / 5 | 9 / 6 | 19 / 10 |
| one `for` behind the other, each binds a name again (125, 250, 500) | 119 / 81 | 382 / 232 | 1,351 / 785 | |
| so many kinds of errors, a `?` for each (10, 20, 40, 80) | 5 / 6 | 11 / 10 | 23 / 22 | 54 / 50 |
| n kinds become n + 1, ten times (10, 20, 40, 80) | 8 / 7 | 16 / 11 | 35 / 23 | 92 / 50 |

So 1.2 times OCaml in whole programs, up to 2 in single forms, and far less in long functions. Two were made cheaper: the search for old values built an array at each step and went on after
it had found one (4,020 for the 500 `for`), and each kind of error was compared with the text of all, made anew (148 for 80 kinds).

**Copies of the store: one.** `guard ... else g(x)` in a function with a `Result`: if `g(x)` does not fit, a second look asks whether only the `Err` is missing, and for that the old state is kept.
2,000 such lines behind 2,000 with a `?` cost 636 instead of 601. The same as `after` in `calls.tes` (bn-14u). `else Err(...)` copies nothing.

**Why `guard ... else Err(...)` costs twice:** it is the lexer and the parser, 70 thousand instructions for such a line and 29 in OCaml. The check itself takes 39, and 49 in OCaml.

### Old states in stage 4

**Used by mistake: none.** One planted: what a `?` learns about the error of a function is thrown away (`Ok(handOn(scope, state, ...))` in place of `⟨..state, store⟩`). It compiled, and the test
programs found it.

**Right code that was refused:** 2 times "already has a value here", both for other names than states: a second `open` for an unknown type, and `own` as a parameter of a local function.

**Messages that led wrong:** one. `Err(⟨at, message⟩)` where `Mistake` was not imported said "no record type has just these fields"; the missing `use` was the mistake.
