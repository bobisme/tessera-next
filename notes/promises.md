# What functions promise, tried on random values (bn-42b)

`tessera test` tries each function with a `requires`, `validates` or `ensures`, 200 inputs each, in the evaluator (`src/tried.ml`). All three were
built already as checks while a program runs; only the trying was missing. Measured on 2026-12-29.

## Where the values come from
As for `tessera compare`: numbers and texts of the code, small and bordering numbers, and changes to inputs that reach something new. In addition:

- An input that a `requires` refuses is repaired and tried again: a parameter becomes what a condition compares it with (`total = sum(parts)`),
  arrays get the same length or are sorted, numbers become places in an array, an item is taken from the array that is handed over.
  With this, eight functions with strict conditions needed about half as many attempts, and the hardest search went from 56 to 115 good inputs.
- What the author's own tests hand over, and changes to it. Before that, 7 of 58 functions were told to give only `None` or `Err`, all
  of them parsers for which random text is never right; now 0 of 59.
- Values of opaque types only from functions and constants with `pub` in their file. They have no parts here.

A function has at most 2 million steps of the evaluator, about 0.1 s; 148 functions of our small programs took 3 s, one after the other.

## How long an edit takes
Eight functions at once, and after 0.8 s no new one starts. The rest waits for the next `tessera test`, and the output says so. First come those whose
own code has changed or that broke a promise, last those that were tried as they are and never had enough inputs. `--all` has no end. For a chain in which
each function calls the one before it, with the innermost changed, on 2026-12-29:

| | before | now |
|---|---|---|
| 60 functions, 300 tests | 3.7 s | 0.5 s |
| the same, nothing changed | 0.57 s | 0.03 s |
| 300 functions, no tests | not measured | 0.85 s, 8 left for the next run, which takes 0.05 s |

## Does it find mistakes?
Twelve functions with promises, written for this by the same agent that built it, and 19 changes: 16 fail. The other three: `position` that always gives `None` (a note), `average`
without its `requires` (a note, `average([])`), and `<` for `≤` where nothing was promised about it. The twelve themselves fail nowhere. None of our
programs with promises compiles yet (clock, dice, sales and money each need something else that is not built), so there is no number for real ones.

## The two notes
Counted on all functions without effects, as if each had promises, since so few have them:

| | small programs (tickets, birds, scores, stock, amounts, `notes/attack-2`) | the compiler in Tessera |
|---|---|---|
| tried | 148 | 218 |
| gave only `None` or `Err` | 0 of 59 that could | 31 of 108: the parser, whose tests are not in Tessera |
| stop for an input, without numbers that get too large | 22 | 143, mostly a place in an array |

**A stop was no failure until 2026-12-30** (then bn-2u9z). In these programs the examples are inputs that no caller seems to hand over: a place behind the end,
an empty list. As a failure it hits one function in seven of those without promises. Numbers that get too large are left out: with them it was 36 of 135.

**Now it is a failure** (Bob), but only a function with promises is tried at all: whoever writes one says what it needs. Counted that day, with `requires`, `validates`, `ensures` or
limits in types:

| | functions tried | stop |
|---|---|---|
| `programs/` and those of `test/written/` that compile | 101 | 0 |
| 162 kept programs of agents (many are versions of the same) and the refused ones of `test/written/` | 418 | 39 |

All 39 lack something in the signature: rows of equal length, two arrays of equal length, a place in an array. For 6 of them it is the form of a text (`"2026-03"`) that the reader has
checked before; there a type of its own is better than a `requires`. The message shows a small input, and `src/lacking.ml` looks for simple conditions that would refuse exactly
the inputs that stopped: it finds them for 9 of the 39. With conditions that refuse other inputs as well it was 14, and those five were nonsense, so it says nothing there. For 14 of the other 30 the message shows the `requires`
of the function below that was broken.
If a function below breaks its own promise, that one is named, unless it takes a function, which can be the mistake. `main` and `toJson` get no proposal, since a `requires` is refused there. An `ensures` that stops inside of a function that it calls is not
traced to its owner: the caller is told what it needs, and the owner is reported beside it. Numbers that get too large are one line for all functions, and no failure.

## What it does not do
- A function that calls itself with what its own `requires` forbids fails; one that breaks the `requires` of another fails as any other stop.
- An `ensures` that gets too large itself is left out for that input.
- `validates` gives its error by the way it is compiled, so that is not tried separately; what is seen is a result that breaks an `ensures`.
- It runs the evaluator, so a mistake only in native code is not seen here.
- A function that takes a function is not tried. Type parameters are `I64`.
- A note is shown when a function is tried, so not again until something changes. A broken promise, and a function with hardly any input, come again each time.
- What is kept hangs on the code that the function reaches, on what makes its values, and on the tests that reach it, since their inputs are used.

## A line for each case (bn-1xs, Bob on 2026-12-29)
`ensures`, and below it `Some(i) → items[i] = wanted` and `None → wanted ∉ items`. Each line is a promise of its own (`Typed.promise`): `fits` has its pattern,
`unless` those of the lines above it that can fit the same result. The evaluator, native code and `src/proven.ml` all go by these two.

- The reviewer's 24 planted mistakes, in 12 functions: 21 were found with names in the signature, 23 with lines for `None` and `Err` in the four functions
  that have such results. New are the two in the binary search that gives `None` too often. Missed: `power` with a wrong product, about which nothing is promised.
- Not every case needs a line. `tessera test` says how many results had none, with an example, but only for a function that has such lines. For the form with a
  name in the signature it would have been a note for 4 functions of all programs here: three times about an `Err` that needs none, once about the `None` of `position`.
- `ensures Some(i) → …` on one line is refused, with a message. There a `→` can also hand a value on: `ensures short → isShort`.
- `tessera places` names a line `_ → …` that takes a new case. If the lines name all old cases and have no `_`, it says nothing; `tessera test` does then.
