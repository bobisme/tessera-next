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

**A stop is no failure.** The guide does not say what it means. In these programs the examples are inputs that no caller seems to hand over: a place behind the end,
an empty list. As a failure it would hit one function in seven. As a note it names a `requires` that is missing. Numbers that get too large are left out: with them it
was 36 of 135.

## What it does not do
- A function that calls itself with what its own `requires` forbids fails; one that breaks the `requires` of another is a note (Bob is deciding).
- An `ensures` that gets too large itself is left out for that input.
- `validates` gives its error by the way it is compiled, so that is not tried separately; what is seen is a result that breaks an `ensures`.
- It runs the evaluator, so a mistake only in native code is not seen here.
- A function that takes a function is not tried. Type parameters are `I64`.
- A note is shown when a function is tried, so not again until something changes. A broken promise, and a function with hardly any input, come again each time.
- What is kept hangs on the code that the function reaches, on what makes its values, and on the tests that reach it, since their inputs are used.
- `ensures` for each case would only need more entries in `Typed.func.ensures`: each has patterns already, and counts only if they fit.
