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

Order: 2, 4, several files, 3, and of 5 promises, names of results and properties are done, and of 6 unused names and effects. Calls that are certain to break a `requires` are done, the library as a file, the words of cases and JSON. Arithmetic with whole arrays, `@` and `²` came last. What is left: lengths and limits in types.

## Stage 1, 2026-12-29 (bn-22d)

Built by one agent in half an hour, reviewed on the same day. 14 new files of 26 to 264 lines in `programs/compiler/src`; `check.tes` puts them together,
`checker LIBRARY FILE ...` shows the result. Whatever is missing says "not built here yet: ..." at its place, and the definitions behind it are still checked.

**Compared with OCaml** definition by definition: types, cases, signatures, the typed tree with its final types, or the first message with its place.

| | Handled completely | Definitions the same | of them with a mistake | Not built yet | Different |
|---|---|---|---|---|---|
| 254 `.tes` files of the repository | 64 | 1,069 | 43 | 981 | 0 |
| 486 programs of `test/refused` and `test/files/checked.tes` | 315 | 617 | 395 | 281 | 0 |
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

## Several files, 2026-12-29 (bn-hwv)

New: `files.tes` (from the first file to all others, circles, files that are not there). `World` in `scope.tes` is now what one file sees; `File` is what others need of it. `checker` shows all
files of a program, each behind those that it uses.

**It checks itself:** 24 files, 782 definitions: 527 the same as in OCaml, 255 not built here yet, none different (after the merge with main, ranges and gaps included). Before it, 254, of them 155 are for lambdas, 45 for functions handed on by name, 23 for
`Array.repeat` and the like, 17 for a function of one's own with a name of the library. So nearly all that is left is stage 3.

| | Files handled completely | Definitions the same | of them with a mistake | Not built yet | Different |
|---|---|---|---|---|---|
| 267 `.tes` files, each with those that it uses | 87 | 2,158 | 57 | 1,025 | 0 |
| 586 refused programs | 530 | 1,273 | 643 | 259 | 0 |
| 42,000 damaged programs, seeds 7 and 31 | 34,893 | 135,584 | 39,143 | 42,727 | 0 |

A damaged program can have several files now, with the damage in one of them. The numbers are not those of stage 4 plus something: definitions of files that others use count with each program.

**Is OCaml right?** 46 small programs and `test/files/checked/src/checked_files.tes`, written from the rules before looking at an answer: no wrong result, no wrong refusal, no message that leads wrong. In
size it was not right, see below.

**Planted mistakes, 24 of my own.** One changes nothing: `impossible.tes` asked whether a record is opaque, where no pattern can look into one; the question is gone. Of the other 23 the programs
found 20. Missed: a hint with a case that has no `pub`, a function without `pub` below the type of another file beside one of the same name here, and `fs.readText` where `fs` is a function of the file.
Five refused programs more, and all are found; four mistakes stay in `test/planted/`.

### Large programs

Giga-instructions without the library (0.11 / 0.13), Tessera / OCaml. `./check growth` measures this in ten seconds and fails if four times as many files cost much more than four times as much.

| | 75 files | 300 files |
|---|---|---|
| 200 lines each, each uses the three before it (57,558 lines) | 1.85 / 1.00 | 7.55 / 4.18 |
| the same, one file that 299 others use | 1.84 / 1.00 | 7.39 / 4.00 |
| the same, one behind the other | 1.84 / 0.99 | 7.44 / 4.13 |
| one function name below each type | 0.28 / 0.19 | 1.27 / 0.87 |
| 299 records without a type, among 2,691 types | 0.15 / 0.09 | 1.59 / 0.88 |
| the same, and none fits | 0.19 / 0.21 | 2.32 / 2.82 |
| 100 names imported from the first file | 0.44 / 0.35 | 1.72 / 1.39 |
| constants of constants | 0.20 / 0.12 | 0.84 / 0.53 |

So 1.8 times OCaml, half a second and 112 MB for 57,558 lines. The text that `checker` prints is part of that, 1.5 of the 7.55; OCaml prints nothing here.

**Two forms were bad, in OCaml too**, and are repaired in both: 300 files, each with a function `weight` and nine types with a `weight` below them, cost 124 G in Tessera and 87 G in OCaml (now 1.3 and 0.9),
since each call sorted all types with that name to ask whether there is one. 299 records that fit no type cost 92 and 338 G (now 2.3 and 2.8).

**One is left (bn-2m9):** each file knows all files that it reaches. A chain of 4,000 files of two lines costs 640 MB, in OCaml 380 MB. 1,000 files: 47 MB.

**Copies:** 16 arrays for each line, with 75 files as with 300, so none grows with the program. Two places could have copied the table of all types for each file: a file writes its types into a
small table of its own (`Table.new`), and `include` puts them to the others, one by one.

### What is kept of a file

`File`: its names (functions with their signatures, constants, types, second names, cases, what has no `pub`), the entries of its types, the functions below them, which files and modules it
uses and reaches, and the source of its constants and defaults. No bodies of functions, no tests. Of other files it has only names such as `report/Row`. Beside it stand the values of its constants,
in the state, under the same kind of name.

Where the instructions go for the 300 files: reading 3.2 G, names 0.8, bodies 2.1, printing 1.5. So a file of 200 lines costs 11 M to read, 3 M for its names and 7 M for its bodies.

**How that fits to `kept.ml`:**

| `kept.ml` | here |
|---|---|
| `header.uses`, by the text alone | `SourceFile.uses` in `files.tes` |
| `header.outline`: definitions without bodies, declared again whenever a file that uses this one has changed | `File`: declared already, so it could be kept as it is |
| `header.offers`: a digest of all that others can see | a digest of `File`. It has names without `pub` too, for messages; those must not count. And it has places (lines), in `Source.at` |
| `facts.types`, `facts.constants` | `File.types`, and `state.constants` under the names of this file |
| `rest`: the bodies | `typed.Definition`, only for `test` and `build` |

A `File` depends on its text and on the `File`s of those that it uses, so its key is the same as that of `facts` today. If one of 300 files changes inside, there is one to read and to check, 21 M, and
299 to put into the tables. If it offers something else, those that use it are read and checked again, here three files of 300, and all of them if it is the one that 299 use: 6 G. `unchanged.ml` (which tests need not run again) looks at finished
code and not at files, so nothing changes there. Two things are in the way: the state hands on the count of local names, which has to start anew in each file as in `check.ml`, and `reaches` (bn-2m9).

### Old states with several files

**Used by mistake: none**, and none in the costs.

**Right code that was refused:** 3 times "already has a value here", for `name`, `written` and `names`, all inner names in a pattern, none a state.

**Messages that led wrong:** none. "The value files hides the module files here" was new to me and right.

**The one real mistake of mine that a run found** was no old state: "this type belongs to this file" was taken for "it has this function". `must` stopped the program, with the line.

## Lambdas and local functions, 2026-12-29 (bn-2lw)

The first part of stage 3. `x ↦ …`, `(a, (b, _)) ↦ …`, `(x: I64) ↦ …`, `() ↦ …`, `go(k: I64) → I64 ← …` in a function, arguments that wait for the others, and `?`, `guard` and `for` in a
lambda whose result nobody knows yet. Everything is in `lambda` and `bind` in `expressions.tes`; the calls, the `for` and the constants had been written for it.

Of the 785 definitions of the checker's own 24 files **646 are checked, all the same as in OCaml** (527 of 782 before). The other 139: 62 a function handed on by its name, 29 a function with its type in
front (`Array.repeat`), 20 a function of one's own with a name of the library, 12 `items[].price`, 10 a gap in a call, 6 others.

### How it is compared

`test/files/checked_lambdas.tes` and 32 refused programs in `test/refused/lambda_rules.txt`, written from the guide before looking at an answer. No answer of OCaml was wrong.

**`./check checker` was too kind until now:** where OCaml had met a form marked as new, any answer of Tessera counted as "not built". Now a mistake in Tessera's words is a difference if OCaml finds none.
That found `price × prices`, with "expected F64, got Array F64" in place of "not built here yet" (bn-3pk). A form that OCaml refuses in other words is still not seen.

Of 21 mistakes that I planted 20 are found, the four of the review of stage 4 that only a lambda can reach among them; six are kept in `test/planted/checker_in_tessera.txt`. Two were missed at first and got a program each. The one that
is left changes no answer: a constant that fails while another one asks for it is worked out again by itself.

### What it costs

Giga-instructions, Tessera / OCaml:

| | |
|---|---|
| the checker's own 24 files | 1.17 / 0.80 |
| 75 files with lambdas, 9,069 lines | 1.77 / 0.95 |
| 300 files, 36,294 lines | 7.20 / 3.88 |

4.0 times the lines, 4.1 times the cost. The shape is in `./check growth`; the other shapes cost what they did before. 80 lambdas inside of each other, 800 in one list, 400 calls behind each other and 400 local functions
where each calls the last grow with their number, too. Copies: 25 arrays for each line with 75 files, 23 with 300.

### Old states with lambdas

**Used by mistake: none. Right code that was refused: none.**

**Messages that led wrong:** none, but one did not help: "there is no function mapError" does not say that there is `mapErr`.

## Functions as values, the rest of stage 3, 2026-12-29 (bn-2lw)

Functions handed on by their name, with a type or a module in front (`Array.length`, `State.parse`, `fs.readText`), cases as functions, one's own function with a name that the library has too,
`.price`, `items[].price`, and a gap in a call. Of the checker's own 873 definitions **869 are checked, all the same as in OCaml**. The other four: three with `ensures`, one property.

New files: `functions.tes` (which function does a name mean), `arguments.tes` (a function that is known, and its arguments; from `calls.tes`), `own_first.tes` (`looks.tes` since bn-2sew), `short_functions.tes`.

### One's own function beside the library's

**Since 2026-12-30 (bn-2sew) the outer type of the first argument decides, and it is looked at once.** Bob: a definition means the same whatever else stands in the file. Before, an own `abs(x: I64)` changed every
`abs` of the file. Now a function of one's own that takes what the library's takes is refused where it stands, in both checkers: `clash` in `functions.tes` and `calls.ml`.

- Refused: the same outer type (`Array Row` counts as `Array`), any type (`length(x: a)`), and a type of the library or a tuple beside one for any type (`min(a: Bool, …)`). Also an `F64` beside a function for `I64` only, as
  `gcd`: `gcd(4, 6)` could mean both. The same for functions inside of functions, once their type is known, and for constants that hold one. Parameters are free.
- Types of the program are free, also beside `min` and `compare`, which take any type. **That is the one place where a new function changes what a call means:** `min(p, q)` of two `P` is one's own as soon as
  there is a `min(a: P, b: P)`.
- At a call: what is written out shows its type (`[1, 2]`, `Some(3)`, `1 + 2`, also in the lines of an `if`), and one's own function gives it a hint. All else is looked at without one. If nobody knows the type yet, one's own
  is meant. A wrong guess cannot change the meaning, since the types never overlap: it does not fit, and that is said. `test/own_functions.ml` holds this against files with tests and against random programs.
- A record without a name in front is one for one's own function. Of the lines of an `if` or a `match` one that shows its type is enough; `1` beside a line that shows nothing is not.
- The names in a pattern in front of ← count as definitions too: `(abs, k) ← …`. Those in a `match` are free, as parameters are.
- So `trim(same(3))` with a `trim(x: F64)` of one's own is refused, while `shorten(same(3))` is not. Of 684 programs of agents none does this; 6 of them have a function that is refused for its name.

Looks with a hint, counted up to 5,000, are left only on the right side of an operator: `looks.tes`, and `looks_in` in `calls.ml`.

### How it is compared

`test/files/checked/src/checked_functions.tes` and `checked_short.tes`, and 36 refused programs in `test/refused/function_rules.txt`, beside the 51 for `items[].price` and gaps that were there. 60,000 damaged programs, seeds 1 and 93: no difference.

**OCaml was wrong once:** `map(xs, Some)` was refused if a value was called `part0`. The parameters that the checker makes up have names now that no program can write.

**Planted mistakes, 49 of my own:** 45 are found, 17 of them only after programs were added for them. The other four change what a look costs, or need 5,000 looks in one file, but no answer. Seven are kept. The one about `continue` from the review of stage 4 is gone from the list: functions by their name are built now, so it changes no answer any more.

### What it costs

Giga-instructions, Tessera / OCaml: the checker's own files 1.47 / 0.86, with nearly all of them checked now. 75 files with lambdas, gaps, `rows[].count` and functions by name 2.74 / 1.41, 300 files 11.07 / 5.68:
4.0 times the lines, 4.0 times the cost. Copies: 23 arrays for each line with 75 files, 21 with 300.

`./check growth` measured programs with a mistake twice, which cost little since most of them is not looked at. It says so now and stops. The numbers for 75 and 300 files in the section above are of a smaller program.

### Old states in this part

**Used by mistake: none.** The nearest to it: what the count of a failed look was, see above.

**Right code that was refused:** 3 times "already has a value here", for `f` and twice for `open`, which is an unknown type and no state.

**Messages that led wrong:** one. "There is no case Cases; write syntax.Cases": what was missing was `Shape` in a `use` of `types.tes`.

## Promises and names of results, 2026-12-29 (stage 5, first part)

`requires`, `validates`, `ensures` also with a line for each case, and names in the type of a result: `promises.tes`, and `isReached` in `cover.tes`. The values that a message shows are found, too.
Of the checker's own 938 definitions **937 are checked, all the same as in OCaml**; the other one is a property.

**Compared:** `test/files/checked_promises.tes` and 11 refused programs in `test/refused/promise_rules.txt`, beside the 33 for promises that were there; the text that is compared has the promises in it now.
65,000 damaged programs, seeds 1, 7 and 93: no difference.

**Changed in OCaml:** whether two patterns can fit one result is asked by the function that `impossible` uses. The one for promises knew less: it took `Ok(None) | Err(_)` for something that `at` of
`Ok(Some(at))` could fit, so a line that would never be checked was accepted. A result is also compared with fewer lines above, 1 and 2 never both fit.

**Planted mistakes, 22 of my own:** all are found, 3 of them only after programs were added for them. Three are kept.

**What it costs:** `./check growth` compares the same work now. `checker mistakes` prints no checked program, as OCaml never did there. Tessera / OCaml for 300 files: 4.40 / 4.19 where each uses three
others, 6.89 / 5.68 with lambdas, 5.46 / 4.53 with promises; at most 1.2 times as much in any shape. Four times the lines cost 4.0 to 4.1 times as much.
The numbers in the sections above are with the printing.

**Not asked yet:** whether a call certainly breaks a promise. For the library as a file there are left the advice of `zip`, and the words `@` and "arithmetic item by item" for what a sign requires.

**Old states used by mistake:** none. **Right code that was refused:** once, "already has a value here" for `first`. **Messages that led wrong:** none.

## Properties, 2026-12-29 (stage 5, second part)

`properties.tes`: the values that a property draws, and whether one of them has an opaque type of another file inside. **The checker checks all of its own 949 definitions now**, all the same as in OCaml.

**Compared:** `test/files/checked_properties.tes` and 4 refused programs with 19 mistakes in `test/refused/property_rules.txt`. 35,000 damaged programs, seeds 1 and 93: no difference.

**OCaml was wrong once, and slow in the same place:** the look for opaque types put the arguments of a type into its fields. For `type T a ← E | N(a, T (a, a))` that never ended, and a record with two
fields of the next type, 24 of them inside of each other, took 12 seconds. Both checkers look at each declaration once now, as it stands there, and at the arguments where they are written.

**Planted mistakes, 15 of my own:** all are found, 2 of them only after a program was changed for them. Two are kept.

**What it costs:** `./check growth` has a shape for it, and looks at the large program for mistakes too: more than 100 types inside of each other are refused, so my first shape measured refusals.

**Old states used by mistake:** none. **Right code that was refused:** none. **Messages that led wrong:** none.

## Names that nobody uses, 2026-12-29 (stage 6, first part)

`unused.tes`. Patterns note each name with its place and what to write instead; behind a definition one walk through its tree finds the names that are used. For a constant the names stand beside its
value, since another definition may have worked it out. The message is made only if there is one. The checker checks all of its own 965 definitions, all the same as in OCaml.

**Compared:** 12 refused programs in `test/refused/unused_rules.txt`, beside those in `unused.txt`; in front of the tree of a definition stand its unused names now.
65,000 damaged programs, seeds 1, 7 and 93: no difference.

**OCaml was wrong once:** an unused name in a definition that has another mistake too was said only if a definition stood behind it. Now nothing is said about the names of such a definition: most of it is
not looked at. The comparison itself was wrong as well: `checked.ml` forgot the names of a constant that another definition uses first, which the compiler does not.

**Planted mistakes, 19 of my own:** all are found, one of them only after a program was added for it. Three are kept, and one for OCaml.

**What it costs:** 3 to 4 parts in 100 for whole programs. Tessera / OCaml for 300 files: 4.54 / 4.19 where each uses three others, 7.09 / 5.68 with lambdas, 5.67 / 4.53 with promises. Four times the
lines cost 4.0 to 4.1 times as much.

**Old states used by mistake:** none. **Right code that was refused:** none. **Messages that led wrong:** none.

## Effects, 2026-12-29 (stage 6, second part)

`effects.tes`, asked in `check.tes` once all files are checked and none has a mistake. Who mentions a function has its effects. From each function of the library that has one the effect goes to all that mention it, then to
those that mention these, each once. What only all files together show stands at the end of each file now, as `== together`. If the checker does not know a form somewhere in a program, it says that there instead.

**Compared:** 9 refused programs in `test/refused/effect_rules.txt`, beside those in `effects.txt`. 65,000 damaged programs, seeds 1, 7 and 93: no difference, from the first run on. The checker's own 991 definitions are the same.

**OCaml led wrong once:** operators, the look in a text and `toJson` can have no effects, and their signature cannot say any. But whoever used an operator that prints was told to add `uses stdout`, which was refused
once the operator was right; and the message for `toJson` asked for a `uses` that is refused there. Now only the function itself gets a message, with the reason.

**Planted mistakes, 19 of my own:** all are found, one only after a program was changed for it. Two are kept, and one for OCaml.

**What it costs:** `./check growth` has a shape for it: a chain through all files, a circle in each, and one function that all use. Tessera / OCaml for 300 files: 1.92 / 1.79, four times the lines cost 4.1 times as much.

**Old states used by mistake:** none. **Right code that was refused:** none. **Messages that led wrong:** the two above.

## Calls that are certain to break a promise, 2026-12-29 (stage 6, third part)

`known.tes` works out the value of an expression as far as it says it itself, in the order and with the 1,000 steps of OCaml, and `broken.tes` asks that for each call of a function with a `requires`, and for each place in an
array. No prover is needed. **Not asked until the library is checked too:** calls such as `take(xs, -1)`, and conditions that need a function of the library, as in `¬isEmpty(xs)`. Then the place says
`not built here yet: what Array.take requires`, but only if an argument says something: nobody can judge `take(xs, n)`. In all programs of the comparison that is about 700 times.

**All at once:** a name that nobody uses no longer hides broken promises and effects, in both checkers. A file with one is not kept, so the next check says it again.

**Compared:** 9 refused programs in `test/refused/call_rules.txt`. 65,000 damaged programs, seeds 1, 7 and 93: no difference, from the first run on. The checker's own 1,035 definitions are the same.

**Planted mistakes, 21 of my own:** all are found, 5 of them only after a program was added or changed. A 22nd showed code that could never run, which is gone. Two are kept, and two for OCaml; one of these needed a test of its own: a check that is asked twice.

**What it costs:** 1 to 3 parts in 100 for whole programs. Four times the lines cost 4.0 to 4.1 times as much.

**Old states used by mistake:** none. **Right code that was refused:** none. **Messages that led wrong:** none.

## The library as a file, 2026-12-29 (stage 5, last part)

`checker LIBRARY` checks all of the library: 446 of its 459 definitions are the same as in OCaml, from the first run on, and 13 wait for JSON. `./check checker` compares them each time.

For a program, `library.tes` checks a function of the library only when a question about a call needs it, such as `take` for `take(xs, -1)`, and keeps it for all programs of the same run. If nothing is known of any argument,
nothing can be known of what comes out, so nobody asks; OCaml has the same rule now. No call waits for the library any more, and the comparison fails if Tessera calls a function not built although it knows all forms in it.

**What it costs,** million instructions: 129.5 for a start with a program of one line, nearly all of it to read the library and its names; 1.7 more for a program of six lines that needs five functions of the library, and as much for each further program.
All of the library would be 165 more. OCaml needs 7 for the same program, since the checked library is part of the compiler. Tessera cannot write files yet, so it cannot keep that (bn-14u).

**Compared:** 5 refused programs in `test/refused/library_calls.txt`; 65,000 damaged programs, seeds 1, 7 and 93: no difference.

**A mistake of the part before this one:** defaults of types with parameters are functions in the tree, and `broken.tes` did not know them. It said `not built here yet: what Page.items= gives`, so the comparison let it pass.

**Planted mistakes, 15 of my own:** all are found, 4 of them only after the comparison looked at the library itself and at what Tessera calls not built. Three are kept.

**Old states used by mistake:** none. **Right code that was refused:** none. **Messages that led wrong:** none.

## Words of cases and the JSON of a type, 2026-12-29 (stage 5, the rest)

`words.tes` makes `State.parse`, `json.tes` says which types have JSON and what an own `toJson` or `fromJson` has to keep. How values are written and read is not part of the checker: OCaml makes that when a program
is compiled. All 459 definitions of the library are the same as in OCaml now, from the first run on, and none waits any more.

**A mistake in OCaml, now gone:** it asked for the JSON of a type again wherever the type stands. With each type twice in the next one, 24 of them took 28 seconds, and a type that has itself inside with larger and larger parameters did not end
in 20 seconds. Now each type is asked once for each call, in both. **The first repair was wrong**, and the review found it: types with more than 1,000 parts or more than 100 deep were
no longer looked at, so a wrong program passed the check and stopped with "memory was used in a wrong way". Now only a type of the program with parameters counts toward the depth. `=` and drawing still have the old limits, which refuse
right programs (bn-fpx9, bn-36s1).

**Compared:** 8 refused programs in `test/refused/json_rules.txt` and `json.txt`; 65,000 damaged programs, seeds 1, 7 and 93: no difference. The shape "JSON and words" of `./check growth`: 4.1 times the cost for 4 times the lines, in both.

**The library asked about itself:** calls inside of the library that surely break a promise are looked for too, in the suite with OCaml and by `checker LIBRARY`. There are none.

**Planted mistakes, 18 of my own:** 17 are found, 2 of them only after a program was added. The other one changes nothing that anybody can see: the wanted type goes to `fromJson` early or late, and its only argument is a text either way. Four are kept.

**Old states used by mistake:** none. **Right code that was refused:** none. **Messages that led wrong:** none.

## What the start of the checker consists of, 2026-12-29

A start with a program of one line costs 131 million instructions, before anything is said about the program. The library has 2,443 lines and 115 KB.

| Part | Million instructions | Share |
|---|---|---|
| read the file, and start | 3 | 2 % |
| lexer: tokens | 58 | 44 % |
| parser: the tree | 54 | 41 % |
| names, types and signatures | 15 | 12 % |
| the program of one line | under 1 | |

Measured with commands that stop behind each part. Two more measurements with a changed library:

- Without its comments (359 lines): 3 less. Comments cost next to nothing.
- With `?` in place of every body, so with names and signatures only: 47 in place of 130. So 83 of the 130 are spent on the tokens and trees of bodies, of which most programs need a few or none.

For the decision later:

- **Keeping results** could save nearly all of it, up to 127 of 131, less what it costs to read what was kept. It needs a way to write files, or to have a value in the program from its build on (bn-14u).
- **Reading bodies only when somebody asks** could save up to 83, less what it costs to find where each body ends. It needs nothing new.
- **A faster lexer and parser** help every program, not only the start: the lexer spends about 500 instructions on each byte, the parser about as many.

## Arithmetic with whole arrays, 2026-12-29

`sides.tes` finds out what the two sides of a sign are, `arithmetic.tes` makes numbers, calls of a line below a type or loops of them, `whole_arrays.tes` is `src/items.ml`: one loop for `2 × xs + ys - 1`, and a
sum without an array. `operators.tes` keeps the comparisons and `∈`. Also built: what stands in place of `okIf`, and what is said about `log`, `pi`, `math.sin` and `xs < 2`. **Only lengths and limits in types are
not built now.**

**Mistakes in OCaml, now gone:**

- Beside a type with a line for a whole array, as in `P(a) × (k: Array F64)`, calls inside of each other were looked at twice at each step: `id(p × id(p × grid))` with 12 steps cost 11 G instructions if it was wrong, and a
  right program doubled with each step too. Now the side is looked at without a hint first, and with one only if that could change something, as for one's own functions with a name of the library.
- `grid @ [1, 2]` with a grid of `F64` was refused, while `grid × [1, 2]` was not. `grid @ 2` advised `F64.from(2)`, which does not help.
- `do not have the same shape` wrote `row ÷÷ xs` for `row // xs`. `÷÷` is only the name of the sign inside of the compiler; programs have always written `//`.
- The review found the doubling again: `id(p × id(p × … missing))` with 25 steps did not end, in both, and `p × (if … then p × …)` not even as a right program. Looks with a hint are counted
  there now (`looks.tes`). When there were too many, the look without a hint decides, so the message is still the mistake itself. 40 steps cost 0.1 G in OCaml and 0.3 G here.
- `[1, 2] + [1, 2] + …` still costs 11 to 13 times as much for 4 times the signs: each step takes the lines in front of the loop out and puts them back (bn-2rpx).

**Sharper comparison:** names that only the compiler has made have a `?` in front, and calls that surely break a promise are looked for behind them. The comparison took that sign away before; now both have to agree on it. Three places were wrong.

**Compared:** 18 programs in `test/refused/whole_arrays.txt`, and the shape "whole arrays" of `./check growth`: 4.0 times the cost for 4 times the lines, in both; Tessera needs 1.36 times what OCaml needs there.

**Planted mistakes, 22 of my own:** 15 were found at once, 21 with more programs. The last one changes nothing that anybody can see: an Option beside an array gets the same message one step later. Four are kept.

**Old states used by mistake:** none. **Right code that was refused:** none by Tessera alone; by both `grid @ [1, 2]`, see above. **Messages that led wrong:** three in both (bn-qpb2).

## What is missing before a program can use this checker in place of OCaml's, 2026-12-29

Nothing of this is built. The sizes are lines of the files that do it in OCaml.

| What | Size | Why, and what it hangs on |
|---|---|---|
| Lengths and limits in types | 1,400 lines: `proven.ml` 1,263, `sizes.ml` 136, and parts of the parser | Without them wrong programs pass. The prover is a part of its own here, later |
| Messages as `tessera check` prints them | **built** 2026-12-29, 60 lines | `checker check LIBRARY FILE`, `programs/compiler/src/messages.tes` |
| Hints | 334 lines and the prover: `hints.ml` 120, `dropped.ml` 214 | Calls that are not proven come from the prover. What is new since the last commit needs git, and Tessera cannot start other programs yet |
| The checked program for the other parts of the compiler | about 200 lines in OCaml that read a text | Only for `run`, `build` and `test`; `check` needs none. The text for the checker itself has 3.6 MB for 7,800 lines and costs 0.45 G to write; it lacks the table of types |
| A start without reading the library | small if a program can have a value from its build on, else as kept results | 0.13 G at each start, see above; OCaml has 0.007 G with its snapshot |
| Kept results | about 350 lines: `kept.ml` 177, the rest in `check.ml` | Needs to write and delete files, a digest, and a value as bytes. The library has none of the three yet |

**Speed**, instructions in G and time of one core. OCaml also looks for hints here, and Tessera does not, so they do not do the same work:

| Program | OCaml, all | OCaml, nothing changed | Tessera |
|---|---|---|---|
| 1 line | 0.007 G, 2 ms | the same | 0.13 G, 9 ms |
| 120 lines, whole arrays | 0.05 G, 10 ms | the same | 0.20 G, 33 ms |
| the checker itself, 7,800 lines | 0.90 G, 231 ms | 0.16 G, 39 ms | 1.17 G, 229 ms |

Without the library and hints, `./check growth` shows how the two compare for each line: Tessera needs 0.4 to 1.4 times what OCaml needs. So the start decides for small programs, and kept results for large ones; a faster checker
would change little.

**The order I would take:** lengths and limits; messages; a start without reading the library; then a check of small programs could use it. Kept results and hints after that, and the checked program for the rest of the
compiler last.

## Messages from outside, 2026-12-29

The first run found no difference in the order, the lines or the codes. What else came out:

- The compiler looked through the whole file for each mistake, and through all mistakes before each new one: 8,000 of them in one file cost 56 G instructions, now 0.8 G. `./check growth` has that shape now.
- For a folder the compiler said only `Is a directory`, without the path. Now it says which.
- My own test for `./check planted` found nothing at first: 10 of 12 planted mistakes went by, since its answer stood in a variable of another process. Without the planted ones nobody would have noticed.
