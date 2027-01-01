# What our programs allocate

2026-12-29, bn-3nx, before tuples and records leave the heap. The counts are exact and the same in each run. A second reader has checked them and found one mistake:
functions that hold values counted as passed. It is repaired, and all tables are counted anew with main of that day, by `python3 bench/allocations.py`.

```text
./check made FILE [--json] [--rows N] [-- WORDS] < INPUT     by kind and by place (file:line)
./check made                                                 do three fixed programs make no more than test/made/costs.txt says?
```

## The checker in Tessera

`checker.tes` with the library and a made file of 5,000 functions, 2,856 M instructions. In thousands:

| | new | in place | could be saved: here | returned | of these, parts | allocations fewer | passed, but taken apart at once |
|---|---:|---:|---:|---:|---:|---:|---:|
| tuple | 2,188 | 586 | 688 | 1,433 | 1,073 | 1,563 | 3 |
| Result | 1,518 | 142 | 0 | 1,365 | 0 | 1,246 | 36 |
| function that holds values | 1,765 | 0 | 739 | 0 | 0 | 739 | 64 |
| Option | 998 | 699 | 7 | 227 | 8 | 182 | 1,347 |
| record | 1,160 | 1,265 | 0 | 177 | 34 | −178 | 243 |
| other cases | 669 | 250 | 0 | 29 | 29 | −169 | 14 |
| Dict, Set, pairs by the runtime | 10 | 43 | 0 | 0 | 0 | 0 | 5 |
| text | 1,950 | | | | | | |
| array: the view / the items | 2,136 / 1,345 | | | | | | |
| **all** | **13,739** | **2,985** | **1,434** | **3,232** | **1,144** | **3,383** | **1,713** |

dup 22.8 M and drop 17.2 M, of which 5.1 M free; 12.2 M objects taken apart, 6.1 M of them by the only holder; 332,000 arrays copied, 129,000 moved to grow.

The other programs, in thousands (`main.tes` reads the same 5,000 functions):

| | instructions | new | in place | here | returned | parts | allocations fewer | passed, but taken apart at once |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| checker, library only | 113 M | 470 | 130 | 40 | 189 | 77 | 152 | 22 |
| checker, library and the programs here | 1,227 M | 5,384 | 1,505 | 545 | 1,652 | 655 | 1,509 | 923 |
| `main.tes tokens` | 894 M | 3,797 | 703 | 110 | 598 | 230 | 286 | 185 |
| `main.tes tree` | 1,759 M | 8,383 | 2,039 | 646 | 2,129 | 896 | 1,936 | 1,496 |
| birds, a million lines | 4,109 M | 14,996 | 3,969 | 989 | 3,000 | 0 | 2,000 | 990 |
| tickets, 10,000 | 179 M | 460 | 25 | 0 | 205 | 0 | 180 | 5 |
| arrays of numbers | 305 M | 10 | 0 | 0 | 0 | 0 | 0 | 0 |

## What the words mean, and where they can be wrong

- **How it is found:** by watching. Each object remembers whether it was given to a function, given back, came through a function value, had a second holder, or was
  put into an array, a function or a constant. When an object is taken apart, its parts inherit all of that.
- **here:** made and taken apart in one call, and nowhere else in between. **returned:** the same, but given back by known functions on the way.
  Whatever was also kept, shared, passed as an argument or came through a function value does not count, even if that happened only once in its life.
- **parts:** objects inside another one that is taken apart along with them. `Ok((value, state))` is one opportunity with one part: here + returned − parts.
- **allocations fewer:** what could be saved, without the memory that others use again today. If a tuple goes whose memory a record takes over, the record needs its own.
  So a row can be below zero, and only the sum says what is gained.
- **Too low:** an object with a second holder for a moment only counts as shared, and one that a callee takes apart has its own column.
- **Too high:** it holds for these inputs. A place whose object is kept on some ways and not on others still has to make it there.
- **passed, but taken apart at once:** given to one call only, which neither hands it on, keeps it nor gives it back. Not in "allocations fewer": to save it, its parts would
  have to be the arguments, or the function put in the place of the call. In the large table 1.27 M of 1.71 M were one thing, `get(…) → map(…) → getOr(…)`: gone with bn-22z.
- **new** has the texts and arrays that the runtime makes too. What stands in the program as a constant is not made, so it is not counted.

Checked against: 16 small programs worked out by hand (`test/made/hand.txt`), and callgrind on the ordinary programs: objects, all allocations and copied arrays
are the same to the last one in five programs. Counting changes nothing in ordinary builds: the text for Cranelift is the same in 43 programs, the machine code of the runtime too.

## What it can bring

One object made, taken apart and freed, instructions per round, minus the same loop without it:

| tuple, here | tuple, returned | `Ok(n)`, returned | `Ok((a, b))` | function that holds two values, not called |
|---:|---:|---:|---:|---:|
| 89 | 95 | 98 | 195 | 92 |

With 98 for each allocation less, that is **about 11 to 13 %** for the checker: 332 M of 2,856 M (large), 148 M of 1,227 M (programs), 15 M of 113 M (library). By what is done:

| large | allocations fewer | about |
|---|---:|---:|
| tuples taken apart where they are made | 0.69 M | 2.4 % |
| functions that hold values and never leave | 0.74 M | 2.5 % |
| results in registers | 1.96 M | 6.7 % |

**An estimate, and no upper limit.** Things are missing on both sides. It is too low where dup and drop go with the object, where larger objects cost more, and by all cache misses.
It is too high where a place still has to make its object on some ways, and where values in registers have to be saved around calls. Measured by the second reader, by
rewriting the checker by hand, each object less saved 100 instructions (a `match` on four values), 205 (`get`, `map`, `getOr`, with the calls) and 400 (local functions in the lexer, with their dups).

## Recommendation

In the order of the second reader, and I agree: the first two change only the core, each can land by itself, and the third is the one that changes how functions are called.

1. **Tuples taken apart where they are made**, `match (look(a), look(b))` first, then `(c, d) ← (b, a)`. Step 3 needs it anyway: the caller of a function with several
   results puts them together and takes them apart at once.
2. **Local functions that never leave their function** (`types.tes:104`, `types.tes:68`): hand their values as arguments instead. No more objects than in step 1, but dups and
   calls through a function value go with them, so more for each.
3. **Results in registers** for known functions: Result, Option, tuples and records, and `Ok((value, state))` flat, as tag, value and state. The largest part. Do it in
   one step with the inner tuple, since 1.07 M of the 1.43 M returned tuples sit in another object.

**Steps 1 and 3 are done** (`bn-39s`, `not_made` in `src/memory.ml` and `src/flat.ml`; the tables above are from before). Step 3 takes 5.1 to 5.8 % of the checker's instructions,
10.7 % of those of birds and 3.5 % of those of tickets. Not reached: functions that are handed over as values.

**A case in a case** travels in words too since 2026-12-31 (`bn-3ay4`), as does one in a tuple or a record. `Ok(Some((row, state)))` was three objects.

- **Form:** each case keeps its own number. `Result (Option (row, state)) String` is ⟨0, 1, row, state⟩, ⟨0, 0, nothing, nothing⟩ or ⟨1, 0, text, nothing⟩.
- **Who may look into a word:** after the test of the outer case nobody knows yet what the words of the inner one are. In the example the third is a row, nothing, or a text.
  So `Sure` names only what is there in every inner case (`certain` in `src/flat.ml`). `./check random nested` looks for mistakes there.
- **At most 8 words**, since a ninth has no register. Then one part becomes an object, then the next one, until 8 are enough: first cases and what stands in
  them, the largest first, which were objects before too. A tuple beside them may be the state of a loop, and then each round would make a new one.
- **At most 3 words for a value that is only handed on**, as before, and by the same rule: `(Option (I64, I64), I64)` keeps its Option in words and makes the pair in it.
  If all of it became an object, a program that hands it on 1,000 times would need 26 % more instructions than without cases in cases.
- **More copies of arrays, rarely:** 2 of 27,200 random functions, against 203 with fewer (`bn-ncb5`).
- **A function that only the run chooses** gives one word, as before, so there all of it is made.
- **What it brings:** 5 of 15 objects a row in `tstat`, and 5 of 33 a row and pass in `query`. Cycles: 13 % and 3 % fewer. Builds of ten programs: -1.4 to +0.4 %.

**One caller mostly costs the others nothing** since 2026-12-31 (`bn-2pzn`). Before, all that flows through a call was one group: one place in `query` that stores an `Option String` made
it an object for every `get(row, i)`. Now caller and function are one group only if both are in words:

- **A parameter in words, and an object:** the caller takes it apart for the call, behind the test of its case, so a call stands there up to 4 times (`most_copies`). Only for a case: a
  record that is there already is cheaper as one word (0.5 % more instructions for `tstat` otherwise). Not if the function reads the parameter and makes an object of the same size,
  whatever stands in it: that can use the memory. Then it takes objects from all callers, and those that have only the words make one for the call. (Asking whether it really uses it cost `query` 3 % of a build and brought nothing.)
- **A result in words, and somebody who stores it:** the function makes it, unless it makes a new one each time anyway. Then the caller does, and all others get the words.
- **It begins again** when it finds out late that a value has to be an object: 2 to 10 rounds for the programs here. After 40 both sides of each call are one group, as before, so that no
  program takes the square of its size.
- **What it brings:** six objects a row in `query`, 2.3 % fewer instructions; `site` 11.6 % fewer; `tstat` the same. Builds of seven programs: -0.5 to +0.9 %.

Records on their own bring nothing: more than half are made in place already, and most of the rest is kept.

30 places are 82 % of what can be saved in the large file, and 94 % in the programs here, so a first version that knows only the plain cases gets most of it.

**Not touched by any of this:** 40 % of what the checker makes are texts and arrays. And 5.9 M of the 22.8 M dups are in `raw`, `place` and `peek`
of the parser, which take one token out of the array to look at it.

**For clear code:** `map(get(tokens, i), .token) → getOr(End)` passes an Option along through three small functions of the library. Since 2026-12-31 (bn-22z) `src/cases.ml` puts such
functions in the place of their calls, and a `match` on a case that is just being made picks its arm at once: no object, no call, no test (the last column of the tables). Only functions with at most 2 calls and 60 parts,
and only if the code grows by at most 30 parts at that place. With 3 calls `planted` took 4 % more to build, for nothing. What
looks at the case is looked for behind at most 100 other names: without that limit, 800 cases that are made first and looked at later took 51 s.
Before that, `usedModules` in the parser asked that for three tokens behind every token. Since it looks for the lines with `use` first (workspace `use-lines`), after these tables, the checker needs
8.1 % fewer instructions on the large file and 11.0 % fewer on the programs here. That was the wrong order of work, not clear code that is slow.

## Cranelift: several results with `tail`

From the source of the version we use, cranelift-codegen 0.139.1, and tried with our `tessera-object`:

- x86-64 gives back up to **8 whole numbers in registers** (`rax rcx rdx rsi rdi r8 r9 r10`, `get_intreg_for_retval` in its `abi.rs` for x64), and 8 floating point numbers besides. `system_v` has 2.
- A ninth is an error, "Too many return values to fit in registers", not a slower way. So more than 8 have to stay an object. Of 4.67 M objects that could be saved, 31,000 have more than 8 words.
- `return_call` hands several results on; tried with 8. The caller has to have the convention `tail` too, and the same results. All functions of a program have that one.
- What a call keeps for its caller is the same as with `system_v`: `rbx rbp r12 r13 r14` (`get_regs_clobbered_by_call`, `is_callee_save_systemv`). The eight above are not among them.
- The runtime (`system_v`) keeps its one result: the pairs it makes stay as they are.

## So that it does not come back

`test/made/costs.txt` has what three fixed programs make, by kind and function: a small checker with `Ok((value, state))`, birds, tickets. One more than written there fails and names kind and
function; `./check made write` writes it down anew. It runs in `./check all` and takes less than a second, not in the usual `./check`, since it needs the other runtime.
