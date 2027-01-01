# No arrays in between

2026-12-29, bn-3as.

**The rule.** An array made by a range, `map`, `[]`, `filter`, `filterMap`, `enumerate`, `zip` or arithmetic, and handed straight to a function of the library that goes
through all of it once from its beginning and reads each item once, is not made: each item goes on at once. If nothing can stop while its items are made (a range, `enumerate`, `zip`, fields),
the function may also end early, as `any` and `find` do. An item that such a source leaves out is skipped by a loop that ends early too (`filter` with a function that only reads).

Made all the same if an item can stop, since they read it twice: `partition`, `distinct`, `product`, `minBy`, `max`. And always, since they cut the array: `take`, `takeWhile`; but what they give is a view, and that need not be an object.

**The same for items** (2026-12-31, bn-ihc0). `windows`, `chunks`, `pairs`, `stencil` and `gridStencil` are written in the library as what they are, a `map` over places:

    windows(xs, width) ← map(0..<length(xs) - width + 1, start ↦ slice(xs, start, start + width))
    stencil(xs, offsets, edge, f) ← map(enumerate(xs), ((i, x)) ↦ f(x, filterMap(offsets, offset ↦ Array.near(xs, edge, i, offset))))

So they need no names in the compiler, but two rules:

- **A function of the library whose body is such an expression counts as that expression** (`Joined.gives`), if its items cannot stop. What it requires is asked in front of the first one.
- **An item that is an array is not made if the function at the call only reads it** (`Joined.passes`): its length, `near[i]`, or straight into one that goes through it. Once on each way
  through that function, or more often if the items lie in an array already, as those of a window do. In the same way a tuple in a tuple is taken apart before it is made.

Both only where nothing can stop while the items are made, so each stop comes in the same order as with arrays, with the same words. That `slice` in `windows` cannot stop, the library
says itself, in a line above the function: `# Never stops.`, `# Never stops if 0 ≤ i < size.` or `# Its items never stop.` The compiler believes it (`src/never_stops.awk`), and in such a function it
does not ask whether a slice is in its array. So a wrong line would change when a program stops, or read beyond an array, without a word. `test/parts/items_not_made.ml` holds the library to
it: it makes a program of these functions and of the stencils that call them, with what stands behind `if` as a `requires`, and looks for an input that stops them; `Edge.place`, where the
arithmetic is, gets all small numbers and the largest ones. That is no proof, and nobody asks the 26 other functions that call `Array.at` whether their places are good. In a program, `map(0..<n, i ↦ slice(xs, i, i + 8))` still makes its slices, and `sum(slice(xs, a, b))` makes none.

**What is not made keeps what it is read from**, until the last item. `fold(take(all, 3), all, (out, p) ↦ update(out, 5, x ↦ x + p))` changes `all` in place if the three items are an array of
their own. Read out of `all`, they keep it, and each such loop copied all of it (found in the review of bn-ihc0). So a slice is made if a later argument names an object, whatever its type
(`Joined.keeps_from`): `b ← all`, a record with the array in it and a row of it all hold the same one, and a slice for a loop costs little. Nothing else is made because of that. The review
found that out too: without `map(0..<1000000, i ↦ i × state.step)` as a chain, a loop over a state needed 8 MB for its numbers. A function that reads from the array itself, as in
`map([0, 1, 2], i ↦ all[i])`, keeps it too. Then the items are made first if they are few, and that stands at the call: a written array, or a range between two written numbers that are at most 64 apart, also
below `filterMap`, `enumerate` and `zip` (bn-ixi0, `holds_what_changes` in `src/lower.ml`). And only if what the function takes along and a later argument have arrays of one type in them: a table of
numbers beside a state `(I64, I64)` is none that the loop could change, and with an array in each round that loop took two to four times as long (found in the review).
With an array of the same type in the state it does take twice as long, also if that is another one: nobody knows that here. A function that is a value may hold anything, so there the items are made too.
Still one copy for each loop: more items, `0..<n`, and few ones that the compiler does not see as such, behind a name (`near ← [0, 1, 2]`), a constant, or `take`, `sort` and `pairs` of a written
array; a written array that holds the other one itself, `map([all, b], xs ↦ xs[0])`; and a function that calls another one that it takes along, `i ↦ read(i)`. To get rid of it: give what `map` makes a name.

And what costs something to make (an array, a tuple from a function of the library) is not worked out twice: functions that look at an item more than once, such as `partition`, get a chain only if
its functions read and no more (`is_quick`).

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

`join(map(…))` still makes its array of texts.

Items that are arrays or tuples (bn-ihc0), M cycles of the programs in `test/cycles/wide`, before, now, and Rust: `average` 2,181 → 557 (32), `distance` 465 → 274 (45), `life` 581 → 349 (94).
Programs here with none of these functions keep their speed and the work of their builds; that of `life` and `distance` needs 22 and 10 % more, for the loops that are written out.

## How

`src/joined.ml` says where, `src/lower.ml` makes the loop, by generalizing what ranges have. A function of the library gets a copy for this call, in which its first parameter is
no array but a source: how many items there are at most, and how to make one from its index. **A function written at the call stands in the loop**, also if the array is a real one:
no object for it, no call for each item, and the tuple of `enumerate` is taken apart before it is made. That is about three quarters of the gain in the checker, and most of why programs get smaller.
One that is called in two places (`minBy`) stays a value, or nested ones would double the code; one with a `?` gets a function of its own.

Which functions may read a source is found from their bodies, not from a list:

- **may read it:** asks only for its length and for single items (`Ranges.goes_through`).
- **goes through all of it once:** a loop `if i = length(xs) then … else …` that reads `xs[i]` and calls itself with `i + 1` on every way; or a function that hands `xs` to such a one.

Of the functions of bn-1b5, `mapFold`, `table` and `cells` fit by themselves, the last one through `enumerate(grid)`: an array that is not made may be handed on inside of the
library. Not `update` (one item), `splitWhen`, `allPairs`, `partitionPoint`, and the array of `stencil` and `gridStencil` (they read an item more than once).

Sources are a short list: the names in the rule. `filter` and `filterMap` leave an item out by going on with `i + 1`, so they need a function that uses `i` for nothing else.
A `?` in a later argument, or a function that has come as an argument (it might print), keeps the array if its items can stop.

## What changes, and how tests compare it

- **Not the results**, and not whether a program stops. Only for lack of memory it stops less often: `first(enumerate(0..<5000000000000))` has an answer now, and none in the evaluator. If two mistakes are in one chain, the one that comes first item by item is named (decided by Bob).
- **What is printed stays.** A chain with a function that has effects, or one that might have, is joined only if nothing can stop while the items are made.
- **The evaluator** keeps making every array. Where a random program names another mistake, the tests build it once more without joining (`TESSERA_JOINS=0`): that has to say the same as
  the evaluator, to the letter. The joined one has to have printed the same and to stop too. In `test/stops`, a line `-- joined: …` has the message of the program; all three run there.
