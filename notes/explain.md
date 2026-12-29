# What a program does with memory: explain it first, promise it later

Design from 2026-12-29 (bn-2vc), out of a discussion between Bob, another agent and the builder. Nothing of it is built. What stands under
"Proposed" has not been decided by Bob.

**The rule behind it:** the compiler has to be able to explain a decision about speed before the language gets syntax to overrule it. Agents get control over
what memory is used, and do not manage it by hand. And a promise about memory limits the built program; it does not say how the compiler gets there.

## Order

1. Counting inside the compiler and the runtime (bn-3nx): what is allocated, by kind and line, and how often references are counted. The numbers stay as benchmarks.
2. Tuples, records, `Option` and `Result` off the heap where that pays (bn-39s), `Ok((value, state))` as one case. No new syntax: programs are to put small values together
   freely, and the compiler makes that cheap.
3. `tessera explain memory FUNCTION`, with `--json` from the first day.
4. `tessera compare --memory`: did a change make it worse, and which line did it?
5. `allocates none` and `allocates output` in signatures.
6. Research, no syntax: regions that the compiler finds by itself.

Not planned: `arena` blocks, limits in bytes, own allocators, `unique` in types. Each may come back if `explain` shows a need that occurs again and again.

## What explain tells apart

| | Meaning |
|---|---|
| Allocation | new memory: the result, or something in between (scratch) |
| Copy | existing items are written again |
| Reuse | a value that nobody else holds is changed in place |
| Retention | a result keeps something larger alive |
| Traversal | the items are visited |

Each with its line and its reason. And each says how it is known: **always**, **depends on the caller**, **depends on the function handed in**, **unknown**, or
**measured** in a run. These are never mixed: a measurement is not a guarantee.

    $ tessera explain memory update
    update(xs, i)
      line 4  set(xs, i, 5)
        nobody else holds xs    changed in place
        somebody else does      copies xs
      called from
        simulate:42   nobody else holds it
        snapshot:18   copies: the old value is used again in line 21
        process:73    unknown

(An example of the form, made up.) What a function does counts with everything it calls. For `map(xs, f)` the part of `f` stays open until a caller says which `f`.

**Where from:** `src/memory.ml` already places the counting and so knows the last use of each value. The summaries belong behind that step, one for each function, kept
like other results of the check, so that a change far below is found without reading everything again.

**Passed if:** in all programs and in random ones, `explain` never says "no copy" or "no allocation" where the runtime counts one. `TESSERA_CHECK=copies` counts copies
of arrays today; allocations need the same. That number has to be zero. Two more are
watched: how often it can say something useful at all (a tool that always says "unknown" would never be wrong), and how close it comes to what is measured. The random
programs for this mix what is likely to break it: several holders, slices, functions that hold values, branches, functions handed in, recursion, early errors.

## Proposed: what the two promises mean

- **Memory means the heap of the built program.** Registers and the stack are free, so a tuple or a record counts only if the compiler really puts it on the heap.
  How much stack is used is a question of its own, for later.
- **Everything called counts**, also a function that is handed in: it has to keep the promise itself, or the call is refused.
- **It holds for every caller.** `set(xs, i, 5)` therefore breaks `allocates none`: somebody else may hold `xs`.
- **`allocates output`:** everything that is allocated has to be part of what is returned. `map(users, .name)` keeps it, `sum(map(users, .age))` only if no array is made in between. A copy that becomes the result is allowed, so this promise says nothing about time; `explain` shows the copy.
- **Room that is left over** at the end of a result belongs to it. If an array has to move while it grows, the old one counts as scratch. So the size has to be known at the start.
- **Errors:** an `Err` that is returned counts like any result. The message of a program that stops does not count.
- **There is one way to build**, so a promise cannot hold with one level of optimization and not with another. It is about the built program, not the evaluator.
- **How the compiler keeps a promise is its own business**, joined loops or anything else; if it cannot, it refuses the function. So that a later compiler does not refuse
  what an earlier one took, functions with promises stay in the tests for good. (An earlier version of this note wanted to write down when loops are joined. That was wrong.)

## What has to come before the promises: tuples and records without the heap

Today each tuple and each record is an object on the heap, also `(c, d) ← (b, a)`, which is taken apart at once. `swap(a, b) → (b, a)` would break `allocates none`.
A loop that does nothing but this costs 99 instructions and about 26 cycles for each round; with the two names swapped directly in the call it is 10 and about 3 (100 million rounds, busy machine).
So values that are taken apart right away should never be made, and a function should give back a small tuple or record in registers. This matters beyond the promises:
the type checker in Tessera hands its state along as `(value, state) ← f(…)?` in 125 lines, which makes two objects each time.

## Retention today

A slice shows the items of the array it comes from. If that array has room for more than 16 items and more than four times as many as the slice, the slice is copied instead
(`tes_Array_slice`). So ten items never keep a million alive. What counts is the
first array, not the slice before: a slice of 20,000 of a slice of 70,000 of one of 260,000 of a million items does not keep the million (50 such chains: 35 MB; with the first
slice alone 383 MB). The price: such a slice allocates, and whether it does depends on lengths.

## Regions: what was measured

The runtime with freeing switched off, counting still on, against the normal one. Same output, medians of 11 runs in turns, on a busy machine.

| | Instructions | Cycles | Highest memory |
|---|---|---|---|
| Type checker in Tessera, 140 files | -15% | -17% | 13 to 210 MB |
| Tokens of 4,224 lines | -12% | -6% | 13 to 43 MB |
| Birds, a million lines | -13% | -1% | 229 to 713 MB |

This is roughly what freeing costs, **no upper limit** for regions: without counting, with cheaper allocation and with values closer together they could save more. It is no
lower limit either: a region has to be freed as well, and somebody has to prove that nothing leaves it. 17% in the type checker is worth another experiment, once more of the
compiler is written in Tessera.
