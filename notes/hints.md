# Hints for a `requires` that may not hold (bn-3tz)

`tessera check` names each call for which it cannot prove what the called function requires (`src/proven.ml`). One line for each condition with all its
places, ten lines at most, and at the end one usual repair (`src/hints.ml`). The program compiles all the same, and **every condition is still checked when it runs**: no check is left out because of a proof. Measured on 2026-12-29.

## Which ones it shows
Those that are new since the last commit; of the others the number, and `--all` shows them. A hint is an older one if the program of the last commit has
the same hint at the same place of a definition with the same text. That program is checked for it, since a call also loses its proof when
another function promises less. Without git, without a commit, or if that program does not compile, all are shown. git is only asked if there are
hints: 5 ms more for 80 lines.

## What it can prove
It goes through each function from top to bottom with what is known: its own `requires` and `validates`, `if`, guards, patterns and the arms before,
what called functions `ensures`, and what an earlier call has checked. Whole numbers and lengths are sums of unknown ones, and a
condition has to follow from up to six known comparisons added up. It knows `//`, `modulo`, `min`, `max`, `abs`, the length after `map`, `take`, `drop`, …,
the index of `enumerate`, groups of `groupBy`, and `insert` into a `Dict`. Everything else counts only in the same words: `isSorted(xs)`.

What it does not see: something about every item (`all(parts, …)`, `value ≤ max(values)`), products of two unknown numbers beyond their sign, squares of an `F64`,
what a `fold` keeps, and what the body of another function does without saying it in `ensures`.

Not there, since the language is not there yet: `assert` in the middle of a function, rules on record types, lengths in types. For each of
them `proven.ml` needs a few lines when it is built.

## Is it true?
`./check proven SEED COUNT` makes random programs and runs them in the evaluator: a call that is said to be proven must not stop there. 8 programs run
with each `./check`, and 200 with each `./land` that changes `src/`, `programs/compiler/` or `lib/`.

**The first version was wrong**, and this note said "none wrong" after 10,000 programs: they never had the form that matters. If `half` requires `n ≥ 1`
and ensures `h < n`, then behind `if n > 0 ∧ half(n) > 3 then … else needs(n)` nobody knows whether `half` was called, but what it ensures counted all the
same, and `needs(n)` was said to be proven. The review found that. Two more of this kind came out when its repair was read:

- the same, one step later: in `remainder(k, half(n))` it follows by arithmetic that the result is at least 0, and with that `half(n)` counted as called;
- an `ensures` about an `Err` that a `?` had handed on, looked at as if the end of the body had been reached.

Now the random programs have all three forms. In 4,000 of them the first version makes 793 false statements, with the repair of the review 575, and today
none; nor in 30,000 others with 856,000 conditions, 418,000 proven. Another generator, by the reviewer, finds none in 148,000 calls. That is no proof: a form that
neither makes can still be wrong. So no check may be left out of a built program because of this.

## What it costs
1 ms for the compiler in Tessera (120 kB), since functions that call nothing with a `requires` are skipped; 1.6 ms for 80 lines full of promises. A function
with 400 bindings that each call one: 2.8 G instructions, before the review 31 G.

## How many hints
`./check calls [--list] FILES`. Calls in tests are not counted: the test runs them.

| | conditions at calls | proven | hints |
|---|---|---|---|
| `programs/` with the compiler in Tessera | 2 | 2 | 0 |
| `notes/attack-*` | 0 | 0 | 0 |
| `test/` | 25 | 10 | 15, many of them made to stop |
| ten new programs, 818 lines, own functions | 162 | 109 | 53 |
| the same, functions of the library | 12 | 11 | 1 |
| the ten after 12 more lines of `ensures` and `requires` | 175 | 135 | 40 |

The ten stand in `hints/programs/`, the changed ones in `hints/repaired/`. The agent that built this wrote them, before it had looked at what the compiler could prove; ranges as
values had to be replaced by a helper. The prover was then improved with them in view (from 112 to 120 of 174), so for other programs it may find a little less.

Changed later on 2026-12-29, after these numbers were measured (bn-41k, bn-2oa): `isSorted` in `04_search.tes` uses `pairs(xs)` in place
of `zip(xs, drop(xs, 1))`, since `zip` requires equal lengths now, and `mean` in `08_histogram.tes` says `F64.from(length(xs))`.

## The 54 hints
None is a mistake: 600 random inputs for each program never stopped at one. How to get rid of them:

| | | does the code get clearer? |
|---|---|---|
| 14 | one line of `ensures` or `requires` at another function | yes |
| 5 | ranges as values: `map(1..=12, …)` | yes; done in `hints/repaired/` since they are built (bn-2wn) |
| 11 | a rule on a type: marks that are not empty, minutes above 0 | yes, once they are built |
| 3 | lengths in the type of a grid | yes, once they are built |
| 21 | only a check that never fails, or a type of its own | mostly no: `sqrt` of a sum of squares, a value and its maximum, a sorted list in a `fold` |

## What a hint finds
Measured with the first version; the counts above are the same for both.
125 small changes to the ten programs (a comparison, a 1, a check left out), each with `tessera test --all`:

| | |
|---|---|
| 49 | `tessera test` fails |
| 12 | give a new hint: 3 fail in `tessera test`, too, 6 are a note there, and **3 only the hint tells** |

These three stop the program for bad input: `from > length(grid)` instead of `≥`, twice, and a missing `guard 0 ≤ percent ≤ 100 else …`. All three guard against input.
