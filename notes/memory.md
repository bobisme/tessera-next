# Memory

Bob on 2026-12-28: this is the new Tessera if memory works out. The marks below were fixed before any of the code.

## Passed if

1. **Memory:** the bird program of the guide (`programs/birds/program.tes`, unchanged) needs no more memory on a million lines than today's
   Tessera, with 200 and with 100,000 birds. Highest use of the process, both on the same input, one after the other.
2. **Speed:** it is at least as fast as today's there. Median of at least 11 runs each, taken in turns.
3. **Nothing leaks, nothing is used after it was freed:** checked in every native run of every test and of the random programs,
   by a checking mode of the runtime. Mistakes planted on purpose have to be found by it.
4. **Still quick:** one changed line and all tests in less than 2 seconds (median, as in `trial.md`).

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
  view is free, also if others hold the array: `insert(d, k, [..getOr(get(d, k), []), x])` does not copy the old list. One exception: if
  an item could hold the very array it is put into, that would be a circle, which is never freed. That needs an item whose type
  reaches an array of its own type, or a function. There an append copies unless nobody else holds the array.
- **One word in front of each object:** 32 bits for the count, 32 for the layout (what kind, which words are references). So one function
  can free everything.
- One thread only. What tasks need: `memory-between-tasks.md`, a proposal.

# Result, 2026-12-28

All four marks are passed. Built by the agent that also set the marks (tessera-6rf); nobody else has reviewed it.

| Mark | Today's Tessera | This one |
|---|---|---|
| Memory, 200 birds | 322 MB | **205 MB** |
| Memory, 100,000 birds | 352 MB | **228 MB** |
| Speed, 200 birds | 0.379 s | **0.219 s** |
| Speed, 100,000 birds | 0.584 s | **0.516 s** |
| Leaks, use after freeing | | none in 60 + 4,000 random programs with 40 functions each, 107 checks |
| One line changed, all tests | | **1.19 s** (45 edits, slowest 1.25 s) |

A million lines, medians of 21 runs each in turns, same output, one core, `python3 bench/birds.py 21`. Reading the input as JSON costs today's Tessera
about 0.04 s of its time. Without that the second input is nearly a draw.

Of 22 mistakes planted into the counting, the machine code and the runtime, all are found. At first it was 18, three of them only by a warning of
the OCaml compiler; four tests in `test/good/memory.tes` and pairs in the random programs came from that.

## What came out differently

- **`Dict` is a flat table** and no tree any more. The tree took 0.76 s on the second input. The price: whoever keeps an old `Dict` and goes on with
  a new one pays for a copy of the whole at each insert, not only for a few branches. Roc and Lean chose the same.
- An array with more than 1,024 items that are references is freed by a function of its own (`free_large`), which asks for the memory of what it frees
  64 objects later, if that lies far apart. birds needs 8 % fewer cycles, 12 % with shuffled lines, rows at random places 23 %. Each other line in
  `tes_free` itself cost programs with small objects 1 to 3 %, so that has only the question for the number of items. Freeing from the end in blocks
  was worse: up to 73 % for texts, since the memory is then used again in another order (`bn-1yoj`).
- Large memory pages and a shorter way to free small objects together took a sixth off. The pages cost up to 8 MB more than needed once a program uses more than 256 KB.

## A record does not keep an array that somebody writes to (bn-2ya, 2026-12-29)

`match put(state.store) …  Ok(store) → ⟨..state, store⟩  Err(store) → …` copied the array at each step, if `put` writes to an item of it. The second arm is
code behind a label, and whatever is used behind a label had to stay whole until the jump. So `state` was not taken apart in front of the call and still
held its store. An append did not show it: it goes into free room behind the array, also with two holders.

Now a jump says which parts are used behind it, and a record is taken apart in front of the piece that gets one of its parts, if behind that only other
parts are needed. That holds for `store ← state.store`, records in records, tuples, `?`, lambdas and `fold`. A function takes a record over if it writes
to an array in it. If the old record is needed whole on a way behind the call, as in `Err(_) → state`, the copy stays.

`test/holders.tes` has the forms; the suite counts the copies with `TESSERA_CHECK=copies`, which works for any program.

**A place that does not exist** (bn-23x): `match set(t.cells, i, x)  Some(cells) → …  None → t`, `getOr(set(xs, i, x), xs)` and
`okOr(set(…), …)?` write in place. The arms go to where the case is made, behind the test for the place (`src/cases.ml`), so nobody needs the old array
behind the write. This holds for every small function that writes and gives a case, also for one's own, and for a `found ← set(…)` that is looked at
further below. No case is made then either. Not done if the code would grow by much, as with a long guard on `Some`, or if the function that writes is long or
calls itself: then it has to give the old one back in `Err`.

**What only one branch needs** (bn-owx5): `context(x, f"line {n}")`, `getOr(x, [])`, `why ← f"…"` in front of an `if`. The text is made in the branch, not for each `Ok`
(`src/late.ml`); a small function that needs it only on some ways comes into the place of its call for that. Only if making it cannot stop and has no effect: of `f"line {n + 1}"`
the sum stays in front. A value that both sides need stays, and one that is an `if` or `match` itself. What a function gives does not move behind a call or a write: what it is made of
would be held for longer. It holds for texts, records, cases, arrays, functions and calls of functions that end and cannot stop. The function comes into the place of its call
only if each object that it gets was made in the function around it, with all that it holds, and is used for nothing else: so not in `getOr(x, f"…")` with a parameter `x`.
A value that is made later is made beside what was made in the meantime. While that lasts, the program may need as much more memory as the value is large: 91 → 111 MB with a
text of 20 MB in front of an array of 40.

**A number of the old record behind the call** (bn-19s): `vars ← write(s.vars, …)`, then `if vars.used > s.vars.used`. It is read in front of the call, if
only numbers of the old record are needed behind it (`early` in `src/memory.ml`). To read a field cannot stop and has no effect. Not if the call stands in a
condition or an arm and the number is read behind that.

**A function that reads the state** (bn-1wnv): `⟨..s, items: update(s.items, i, x ↦ x + s.more[0])⟩` copied `items` at each step, since the function took all of
`s` along. Now a function takes along only the fields that it reads (`taken_along` in `src/lower.ml`), also below, and behind `⟨..s, items⟩`. A record of which it reads
more than eight goes along whole, unless it holds an array that the function does not read. Three smaller causes had the same effect: a record below another
one that was taken apart early was not taken apart itself; a field that was only read for a record that is never made counted as used; and a function that gives
a small state back in words only borrowed the old one, so its caller held both.
`./check loops SEED COUNT` draws such loops, in which no way through a step needs an array twice: 9 in 100 copied before, of 30,000 none does now.

**Still copied**, all of them natural to write (`tessera explain memory FILE FUNCTION` names the line and who holds the array):

- A guard that changes an array which an arm below still reads: `_ if sum(update(s.items, …)) < 0 → …` in front of `_ → ⟨..s, items: [..s.items, x]⟩`. There have to be
  two arrays, the changed one for the guard and the old one. The same for `⟨..s, items: put(s.items), more: s.items⟩`, for `if new = s.items` and for a `fold` over the
  array that it changes. A guard that only reads, as `sum(map(s.items, …))`, copies nothing.
- A row that has a name while it is changed: `row ← s.rows[0]`, then `set(s.rows, 0, put(row, k))`. `update(s.rows, 0, row ↦ put(row, k))` does not copy, unless its function
  reads another row of `s.rows`: that could stop, so it cannot be read earlier.

- `Err(why) → report(s, why)` or `⟨..s, errors: …⟩`, if `Err` does not give the array back: the old state is really needed then. An `Err(store)` that hands
  it back helps. The same for a `match` on two calls at once, if an arm needs the old state.
- An array in an array: `set(s.scopes, 0, …set(scope, i, x)…)`. The outer array holds `scope` while it is written.
- A part that only gets its name from a branch: `xs ← if a then s.left else s.right`, if `s.right` is needed again.

`TESSERA_CHECK=copies` does not count an array with one holder that moves because it has no room left for one item more. That is a copy too, but each
time the room doubles, so all of them together cost no more than the items.

## What is made of constants only (bn-27ck, 2026-12-30)

`[1, 2]`, `⟨name: "add", run: n ↦ n + 1⟩`, `Some("a")` and what consists of them stand in the program (`Core.Fixed`): nobody makes or frees them. Their
count begins at `FOREVER`, so whoever writes makes a copy first, as with anything that somebody else holds. Where the compiler sees that a literal is
written to, as in `pushed([7, 8], n)`, it is made there as before: a copy would be the same work and one object more. An object of more than 23 words is
always made, since its marks stand in front of its count.

`x ∈ ['a', 'b']` with at most 32 literals compares with one after the other, as `match` does. 1,000,000 questions with nine runes: 349 M instructions
before, 186 with the array in the program, 38 with comparisons.

## What it does not show

- One program, one machine. Programs with many small functions or deep recursion were not measured.
- Small functions are still called and not written in place, and every array is two objects. Both cost time that can be won back.
- An array that shows a small part of a large one copies it, a larger part keeps the whole alive.
- One thread only. Tasks need an answer: counts that several cores may change at once are slower.
- A count has 32 bits: more than four billion holders of one object would be a mistake that nobody notices. That takes 32 GB of memory.
