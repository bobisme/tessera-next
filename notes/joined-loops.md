# No arrays in between

2026-12-29, bn-3as.

**The rule.** An array made by a range, `map`, `[]`, `filter`, `filterMap`, `enumerate`, `zip` or arithmetic, and handed straight to a function of the library that goes
through all of it once from its beginning and reads each item once, is not made: each item goes on at once. If nothing can stop while its items are made (a range, `enumerate`, `zip`, fields),
the function may also end early, as `any` and `find` do.

Made all the same if an item can stop, since they read it twice: `partition`, `distinct`, `product`, `minBy`, `max`. And always, since they cut the array: `take`, `takeWhile`.

"Straight" means as an argument or with `→`. An array with a name is made. That is what `allocates none` can promise later.

## What programs do

Objects, texts and arrays made in the functions for arrays, in % of all that a program makes (`./check made`):

| | all, in thousands | tuples of `enumerate` | arrays of `map` | `any` in `contains`, its function |
|---|---:|---:|---:|---:|
| checker, the programs here | 35,459 | 2.5 | 6.1 | 1.4 |
| checker, 5,000 functions | 13,439 | 1.8 | 6.1 | 1.1 |
| `main.tes tree` | 7,394 | 2.8 | 5.6 | 1.5 |
| birds | 14,996 | 6.7 | 0 | 6.7 |
| tickets | 460 | 0 | 0 | 0 |

Chains in the text of our programs, the library and the attacks: `join(map(…))` 31, `map(enumerate(…))` 15, `tryMap(enumerate(…))` 6, `first(filterMap(…))` 6, `sum(map(…))` 4,
others with `enumerate` 14. So in real programs it is `enumerate` that counts, and most arrays of `map` are kept or go to `join`, which reads its pieces twice and still gets an array.

Instructions for each item, 200,000 items: before, now, and a loop by hand with `fold` or `map` now. The loops by hand took 50 to 79 before.

| | before | now | by hand | | before | now | by hand |
|---|---:|---:|---:|---|---:|---:|---:|
| `sum(all[].price)` | 127 | 19 | 34 | `fold(enumerate(all), …)` | 203 | 28 | 34 |
| `sum(all[].price × all[].count)` | 205 | 26 | 41 | `fold(zip(all, all), …)` | 207 | 18 | 29 |
| `sum(map(all, …))` | 73 | 33 | 24 | `map(enumerate(all), …)` | 212 | 41 | 46 |
| `sum(map(filter(all, …), …))` | 126 | 33 | 23 | `map(map(all, …), …)` | 134 | 45 | 47 |
| `count(map(all, …), …)` | 146 | 20 | 24 | `filter(map(all, …), …)` | 157 | 33 | 38 |

`map` alone 67 → 44, `fold` alone 48 → 18. The same output everywhere:

| | size, KB | to build, M instructions | instructions, M |
|---|---:|---:|---:|
| checker, the programs here | 1,458 → 1,399 | 8,800 → 8,100 | 7,724 → 7,115 (−7.9 %) |
| checker, 5,000 functions | | | 2,719 → 2,511 (−7.6 %) |
| `main.tes tree` | 752 → 731 | 4,149 → 4,000 | 1,485 → 1,374 (−7.5 %) |
| birds | 81 → 78 | 170 → 156 | 3,710 → 3,358 (−9.5 %) |
| tickets | 130 → 126 | 601 → 581 | 174 → 172 |

A second reader measured the same way and got 7.2 % fewer instructions for the checker and 4.0 % less size, but only 2.7 % less work to build it, not 8 %. A function of 500 lines
written in a `map` takes 1,102 instead of 695 M instructions to build.

The two of bn-1b5 keep most of their cost. Histogram, with `update` written as `set`: 121 → 94 for each item, since `set` makes an `Option`. Stencil, as `map(windows(…), …)`:
381 → 331, since an array for each window stays, and that is no array in between: it is an item. `join(map(…))` still makes its array of texts.

## How

`src/joined.ml` says where, `src/lower.ml` makes the loop, by generalizing what ranges have. A function of the library gets a copy for this call, in which its first parameter is
no array but a source: how many items there are at most, and how to make one from its index. **A function written at the call stands in the loop**, also if the array is a real one:
no object for it, no call for each item, and the tuple of `enumerate` is taken apart before it is made. That is about three quarters of the gain in the checker, and most of why programs get smaller.
One that is called in two places (`minBy`) stays a value, or nested ones would double the code; one with a `?` gets a function of its own.

Which functions may read a source is found from their bodies, not from a list:

- **may read it:** asks only for its length and for single items (`Ranges.goes_through`).
- **goes through all of it once:** a loop `if i = length(xs) then … else …` that reads `xs[i]` and calls itself with `i + 1` on every way; or a function that hands `xs` to such a one.

Of the functions of bn-1b5, `mapFold`, `table` and `cells` fit by themselves, the last one through `enumerate(grid)`: an array that is not made may be handed on inside of the
library. Not `update` (one item), `splitWhen`, `allPairs`, `partitionPoint`, `stencil` and `gridStencil` (they read an item more than once), `zipWith` (it has a `requires`).

Sources are a short list: the names in the rule. `filter` and `filterMap` leave an item out by going on with `i + 1`, so they need a function that uses `i` for nothing else.
A `?` in a later argument, or a function that has come as an argument (it might print), keeps the array if its items can stop.

## What changes, and how tests compare it

- **Not the results**, and not whether a program stops. Only for lack of memory it stops less often: `first(enumerate(0..<5000000000000))` has an answer now, and none in the evaluator. If two mistakes are in one chain, the one that comes first item by item is named (decided by Bob).
- **What is printed stays.** A chain with a function that has effects, or one that might have, is joined only if nothing can stop while the items are made.
- **The evaluator** keeps making every array. Where a random program names another mistake, the tests build it once more without joining (`TESSERA_JOINS=0`): that has to say the same as
  the evaluator, to the letter. The joined one has to have printed the same and to stop too. In `test/stops`, a line `-- joined: …` has the message of the program; all three run there.
