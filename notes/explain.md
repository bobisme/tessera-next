# What a program does with memory: explain it first, promise it later

Design from 2026-12-29 (bn-2vc), out of a discussion between Bob, another agent and the builder. Copies and new memory are built, see the next part; the
rest is not. What stands under "Proposed" has not been decided by Bob.

## Built: `tessera explain memory FILE FUNCTION [--all] [--json]`

    $ tessera explain memory program.tes main
    main(input)  program.tes:44
      copies
        line 47  round(steps(failing(row(gu…  always in round, line 42: s.items still holds it
        line 47  failing(row(guard(s, n), 5…  always in write, line 21: s.items is used again in line 24
        line 48  fromStart(1)                 always in fromStart, line 28: it stands in the program

Copies of arrays first, then new memory. Each row has the line in the function that was asked about, and if it happens in one that is called, its name and line. For a
copy the reason names who else holds the array, since that is what has to change. `test/explained/forms.tes` has the usual forms, `forms.txt` what it says about them.

| | |
|---|---|
| always | each time that line runs. A line in a branch or a loop runs as often as it runs; explain does not count |
| depends on the caller | only if somebody outside of the function holds it too. Also: a constant is made when it is needed for the first time |
| depends on the length | there is no room behind the last item, or a slice is small and its array large |
| depends on the function handed in | what a parameter does that is called there |
| unknown | explain cannot tell. How often it says that is a number to watch |

- A constant of the program counts as held by somebody else.
- The first item of an array without items takes new memory, but copies nothing: neither explain nor `TESSERA_CHECK=copies` counts it. Explain names these lines below the copies, as left out.
- **Who calls it** is said if a copy depends on the caller: `called from`, one line for each line that calls, ten at most, those that copy first. `simulate:42  nobody else holds it`;
  `snapshot:18  copies: old is used again in line 21`; or it depends on *its* caller. For this the function is looked at once more with what it gets from there. All callers
  together may take about a second; for the rest it says "too large to look at from here", and to ask for them by themselves. With `--json`: `calledFrom`.
  Where the call stands in a lambda that is handed out, or in a `requires`, it says "unknown", since that runs elsewhere. Not in the list: tests and properties, and the
  library, which calls an operator or a look of the program: `sum(all)` calls its `+`.
- With type parameters it is looked at for `String`, or for `I64` if it needs a number; the
  first line says so.
- **All items written again, whoever holds them** is a list of its own, shown if it is not empty (`writtenAgain` with `--json`): `[x, ..all]`, `[..empty, ..big]`, `reverse`, `sort`, `filter`,
  `flatten`, `keys`, `Set.union`, `enumerate` and other functions of the library that write the items of an array, or parts of them, into another one. Not: what a function handed in makes of them
  (`map` with `x + 1`, `filterMap`, `tryMap`): that stands under new memory. In a loop over a growing array that is the square of its length. `TESSERA_CHECK=copies` counts none of it,
  so its number belongs to the first list alone. The runtime of `./check explained` counts the `..`, so the judge knows them. What the library does item by item it cannot
  count: for that `test/library_answers.ml` says what each public function of the library writes, a new one has to be entered there, and `./check all` compares it with what explain says. A `push(out, xs[i])` in the program itself has no row, since it says so. Texts are not looked at.
- If explain cannot tell for more than ten rows of a list, it does not show them, but says how many there are and which functions have most of them, to ask for by themselves. `--all` and `--json` have them all.
- A copy needs new memory; for a write to an item that is not said twice.
- Exit code 0 if it could explain, also with copies; 1 if there is no such function, with the nearest name, or where the library has one: `map` is `Array.map`.

**How** (`src/explain.ml`): it follows who holds what through the finished code, behind `src/memory.ml`, in which every hold and every release already stands. Each function is
looked at once for each way in which its arguments are held. Names, places of reading and the lines of calls are written down only while explain runs, so `build`
pays nothing: the same machine code, at most 0.14 % more instructions.

**Is it true?** `./check explained [COUNT]` compares each place in the machine code with what the runtime counts there (`test/explained.ml`), once for `main` and once for each function on its own.
It is wrong if something was copied or made at a place without a row, and also if a row says always and it was not each time. `test/shared_programs.py` draws programs for this in which
many hold the same arrays. Seven small programs in `test/explained/` run in `./check all`; `test/planted/explained.txt` has the mistakes that they have to find.

**What it cannot do yet**

- In large programs that hand a state through many functions it loses track: for `main` of the checker in Tessera about nine copies in ten are "unknown", nearly always
  "too many values share it to tell" (more than ten that perhaps hold it). Longer lists do not help, they only cost time. Asked for a single function it says more.
- That `main` takes 10 seconds, that of the compiler one and a half, most functions less than half a second.
- A function that gets its arguments in more than twelve ways (three in a large program) is looked at with some of them put together. If it is handed several lambdas, nobody
  can tell which line calls which. All that happens in them and below is then `unknown: called in too many ways to tell apart: ask for NAME`: the function that
  copies, which says who calls it. For `main` of the checker in Tessera (2026-12-30) 158 of 564 copies became "unknown" by
  this (513 instead of 355), and of 8,673 places with new memory 3,426 (4,436 instead of 1,010).

**It does not grow any further** (Bob, 2026-12-30) without a program that needs it. For large programs the analysis is the wrong tool: nobody gets from "it is slow" to the line that
copies. The counts of a real run lead there in one step, so those come next: "measured", below.

## Built: `tessera explain memory FILE [--all] [--json] [-o REPORT] -- [WORDS]`

Runs the program and says in which lines it copied and allocated how much: from "it is slow" to the line in one step. The other form then says why that line copies.

    $ tessera explain memory slow.tes -- words for the program < input
    slow.tes: copied 2.2 KB, allocated 11 KB; copied is 20.7 % of allocated
      counts of this run with this input; they say nothing about time
      copied, with its share of all that is allocated
        slow.tes:5  21 times  2.2 KB  20.7 %  ys ← must(set(xs, 0, n))
      allocated, with its share of all that is allocated
        ...
      why slow.tes:5 copies: tessera explain memory slow.tes grown

- stdin, stdout, stderr, the words and the exit code are those of the program. The report comes behind it on stderr, or with `-o` into a file; with `--json` that is the better way,
  since the program may print to stderr too.
- The last line names the function to ask for: of the line that copies most, or if copies are less than a tenth of what is allocated, of the line that allocates most. `[x, ..all]` and
  `sort(all)` in a loop are no copies here, but as slow. If REPORT cannot be written, the counts go to stderr.
- **Also if it does not come to its end:** counts are written if it stops with an error, and if it or `tessera` gets INT or TERM. Then `tessera` ends in the same way. A program without an
  end is the main case, so there is no limit of time. After KILL there are none.
- **What the library does stands at the line of the program that called it**; with `--json` the lines of the library too (`inLibrary`). A line of the program that calls another function of the program has
  only what it does itself. Reading the input stands at `main`. What belongs to no line would be a row `not told apart`; `./check explained` found none.
- Ten lines at most, and none below 1 % of all that is allocated: `--all` shows them.
- **Copied:** the items of arrays that were written again since somebody else held them or there was no room. An array that grows is no copy, but what it gets more is allocated.
- Beside a program the numbers are exact and the same each time, as far as the program is.
- **How** (`src/counted.ml`): the program is built with calls that count and linked with another runtime, which `backend/build` makes from the same sources. `of` beside both says from
  which sources they are, so that an old one is refused. Nothing of this is in what `run` and `build` make.
- Such a run takes about five times the instructions, and 32 bytes more for each object: the checker in Tessera on `lexer.tes` 0.80 G instead of 0.16 (2026-12-30), and with the build
  1.1 seconds instead of 0.7.

**The rule behind it:** the compiler has to be able to explain a decision about speed before the language gets syntax to overrule it. Agents get control over
what memory is used, and do not manage it by hand. And a promise about memory limits the built program; it does not say how the compiler gets there.

## Order

1. Counting inside the compiler and the runtime (bn-3nx): what is allocated, by kind and line, and how often references are counted. The numbers stay as benchmarks.
2. Tuples, records, `Option` and `Result` off the heap where that pays (bn-39s), `Ok((value, state))` as one case. No new syntax: programs are to put small values together
   freely, and the compiler makes that cheap.
3. `tessera explain memory FILE FUNCTION`, with `--json` from the first day. Built for copies and new memory.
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
