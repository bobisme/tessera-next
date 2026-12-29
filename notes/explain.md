# What a program does with memory: explain it first, promise it later

Design from 2026-12-29 (bn-2vc), out of a discussion between Bob, another agent and the builder. Nothing of it is built. What stands under
"Proposed" has not been decided by Bob.

**The rule behind it:** the compiler has to be able to explain a decision about speed before the language gets syntax to overrule it. Agents get control over
what memory is used, and do not manage it by hand.

## Order

1. `tessera explain memory FUNCTION`, with `--json` from the first day.
2. `tessera compare --memory`: did a change make it worse, and which line did it?
3. `allocates none` and `allocates output` in signatures.
4. Research, no syntax: regions that the compiler finds by itself.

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
of arrays today; allocations need the same. How often it says "unknown" is reported beside that: a tool that always says "unknown" would pass, too.

## Proposed: what the two promises mean

- **Memory means the heap.** Records, `Some(…)`, texts and functions that hold values are objects there as well, unless the compiler has removed them. So `allocates none` is
  strict, and it is for inner loops, not for ordinary functions.
- **Everything called counts**, also a function that is handed in: it has to keep the promise itself, or the call is refused.
- **It holds for every caller.** `set(xs, i, 5)` therefore breaks `allocates none`: somebody else may hold `xs`.
- **`allocates output`:** only the result and what it holds. A copy that becomes the result is allowed, so this promise says nothing about time; `explain` shows the copy.
- **Room that is left over** at the end of a result belongs to it. If an array has to move while it grows, the old one counts as scratch. So the size has to be known at the start.
- **Errors:** an `Err` that is returned counts like any result. The message of a program that stops does not count.
- **There is one way to build**, so a promise cannot hold with one level of optimization and not with another. It is about the built program, not the evaluator.
  Whether loops are joined becomes part of what the language promises, wherever such a promise depends on it. That has to be written down before it is built.

## Retention today

A slice shows the items of the array it comes from. If that array has room for more than 16 items and more than four times as many as the slice, the slice is copied instead
(`tes_Array_slice`). So ten items never keep a million alive. The price: such a slice allocates, and whether it does depends on lengths.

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
