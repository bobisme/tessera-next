# Memory

Bob on 2026-12-28: this is the new Tessera if memory works out. The marks below were fixed before any of the code.

## Passed if

1. **Memory:** the bird program of the guide (`examples/birds.tes`, unchanged) needs no more memory on a million lines than today's
   Tessera, with 200 and with 100,000 birds. Highest use of the process, both on the same input, one after the other.
2. **Speed:** it is at least as fast as today's there. Median of at least 11 runs each, taken in turns.
3. **Nothing leaks, nothing is used after it was freed:** checked in every native run of every test and of the random programs,
   by a checking mode of the runtime. Mistakes planted on purpose have to be found by it.
4. **Still quick:** one changed line and all tests in less than 2 seconds (median, as in `TRIAL.md`).

Today's Tessera is the build of 2026-12-27, 23:33 (`next-form`, 9b6717b07). It takes its input as JSON, which costs it some time; that is
said beside the numbers.

If 1 to 3 cannot be reached, that goes to Bob before anything else is built.

## Design

- **Counts.** Each object has a count of who holds it. Nobody left: it is freed at once, and what it held is counted down. Values never
  change, so there are no circles and no other collector is needed.
- **The compiler places the counting** (`src/memory.ml`), on the core language. A value that is used for the last time is handed on without
  counting. A function that only looks at a value borrows it.
- **In place.** If nobody else holds an object, its memory is used again for the next one of the same size, so `⟨..state, n: 1⟩` changes a
  record where it stands, though nobody can see that.
- **Arrays** are a view (length, first item) of a buffer with room behind it. An append goes in place whenever the room behind the
  view is free, also if others hold the array: `insert(groups, k, [..old, x])` must not copy `old`.
- **One word in front of each object:** 32 bits for the count, 32 for the layout (what kind, which words are references). So one function
  can free everything.
- One thread only. Tasks will need an answer of their own.
