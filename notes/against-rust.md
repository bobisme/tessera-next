# Small programs of 18 kinds against Rust

2026-12-31, on main at 44cad898. The programs stand in `test/cycles/wide`, those in Rust in `test/cycles/wide/rust`. Each was written once, the one as the guide would have it, the
other with the standard library only and no `unsafe`, and neither was tuned afterwards. Both say the same.

`python3 test/cycles/wide.py` makes the table, and `./check cycles A B wide` compares two compilers with these programs, about 20 s for each.

User cycles in millions, the fastest run of three series with 31 runs of each, by turns on one core. "Checked" is against Rust with overflow checks, as Tessera always has them.

| | Tessera | Rust | times | checked | MB, both | what it spends them on |
|---|---:|---:|---:|---:|---:|---|
| `average`, `windows` of 8 | 2,163 | 32 | **67** | 66 | 150, 17 | an array for each window, all of them before the first is used |
| `matrix`, `@`, 400 × 400 | 770 | 43 | **18** | 18 | 6, 6 | one sum after the other, which moves between float and integer registers for each item; Rust adds rows, two numbers at once |
| `distance`, edit distance | 462 | 45 | **10** | 10 | 2, 2 | a tuple in memory for each item of `pairs`; `min` is a call |
| `flood`, flood fill | 331 | 44 | 7.5 | 7.6 | 63, 6 | a tuple in memory for each place, and a view of the array for each `[..rest, last]` |
| `life`, `gridStencil` | 574 | 94 | 6.1 | 7.4 | 3, 2 | an array of neighbors for each cell, and a call for each neighbor |
| `cipher`, each letter moved | 605 | 136 | 4.5 | 4.5 | 105, 18 | two arrays with 8 bytes for each letter, between text and text |
| `split`, a table taken apart | 236 | 66 | 3.6 | 3.6 | 46, 10 | seven texts copied for each line, the comma looked for byte by byte |
| `histogram`, `update` | 469 | 158 | 3.0 | 3.0 | 32, 17 | four calls for each item: `//`, the promise of `update`, `update`, and the write |
| `search`, `partitionPoint` | 1,308 | 457 | 2.9 | 2.9 | 40, 31 | 11 wrong guesses at a branch for each search; Rust chooses without one, in a fixed number of steps |
| `words`, `frequencies` | 209 | 91 | 2.3 | 2.3 | 49, 14 | a call for each byte, and a text for each word |
| `collatz`, loops over I64 | 1,005 | 420 | 2.4 | 1.5 | 2, 2 | `modulo` and `//` ask for the sign; a branch that nobody can guess |
| `fib` | 219 | 124 | 1.8 | 1.0 | 2, 2 | |
| `join`, a table put together | 101 | 56 | 1.8 | 1.8 | 25, 10 | |
| `interpreter` | 444 | 311 | 1.4 | 1.4 | 2, 2 | |
| `sort`, by two keys | 274 | 193 | 1.4 | 1.5 | 43, 32 | |
| `dict`, a million keys | 352 | 264 | 1.3 | 1.2 | 80, 44 | |
| `search_tree`, numbers put in | 182 | 166 | 1.1 | 1.1 | 13, 8 | |
| `tree`, built and folded | 108 | 390 | 0.3 | 0.3 | 14, 18 | Rust spends its time in `malloc` |

- **Nothing grows with the square.** With two and four times as much to do, Tessera needs as many times more as Rust, in all 18.
- **`average` depends on the size:** 115 cycles for a window while all fits into the cache, 250 behind that, and 3 in Rust. So about 30 times with 10,000 numbers.
- **`dict` and `words` are against the hash of Rust's standard library**, which is slow and hard to attack. With a short one, written after the crate `rustc-hash`, `dict` is 2.9 and `words` 2.4.
- `dict`, `search` and `sort` need up to twice the cycles, in both languages, when others on this PC use the shared cache. In such a series `dict` was at 0.7 to 0.9.
- One layout of each program only. Another order of the functions changes some by a few per cent, so a difference of 0.2 in "times" says nothing.

## What would help, and how much

Tried without a change to the compiler: written by hand in Tessera, or in the text for Cranelift. M cycles, and times Rust.

**1. No array or tuple that is only read again.** `windows`, `pairs`, the neighbors of `gridStencil` and `toRunes` as sources in `src/joined.ml`, as `enumerate` and `zip` are since bn-3as.

| | now | without |
|---|---:|---:|
| `average` | 2,335 (67) | 557 (17) |
| `life`, the eight neighbors written out | 598 (6.1) | 90 (1.0) |
| `distance` | 471 (10) | 285 (6.3) |
| `flood`, places as numbers | 370 (7.5) | 267 (5.9) |

`life` by hand also has no calls, so joining alone will not get all of that. `flood` is not part of it: its tuples lie in an array, and would need arrays that hold tuples without an
object for each. `cipher` was not tried. When `enumerate` and `zip` came, builds got cheaper by up to 8 %, so this should cost nothing.

**2. Small functions in place of their calls, in loops**, also if they give no case: `//` with its check, `min`, `update`, a step through a text. `src/cases.ml` does it for those that give
a case (bn-22z) and can copy them already. Here the text for Cranelift was copied, up to so many lines without those for a stop; change of the cycles, and of the work for a whole build:

| | 30 lines | 60 lines | | 30 lines | 60 lines |
|---|---:|---:|---|---:|---:|
| `histogram` | -27 % | -33 % | `interpreter` | -4 % | -4 % |
| `life` | -2 % | -29 % | `flood` | -2 % | -4 % |
| `cipher` | 0 | -19 % | `query` | -5 % | -9 % |
| `dict` | -13 % | -17 % | `tstat` | +10 % | -7 % |
| `distance` | -12 % | -13 % | build of `query`, `tstat`, `compiler` | +2 to +3 % | +10 to +17 % |
| `words` | -1 % | -10 % | build of `site` | +6 % | +16 % |

The other programs: -3 to +3 %. With 30 lines `tstat` was at -1 % in one try and at +10 % in another, so that is the order of its functions and not the rule. Everywhere and not only in loops, 60 lines
cost +46 to +75 % of a build. So it needs a rule that chooses, and copies that share what stops the program; then 60 lines may fit into 5 %. That is a guess.

**3. F64 stay in float registers in a loop.** What a function or a loop hands on is always an integer register now, so each sum goes there and back: 12 cycles for an item of `matrix`, and 4 without that.
`matrix` 770 → 251 (18 → 5.9), `average` without windows 558 → 342 (17 → 10). Two of these 18, but all that adds up F64. `kind` in `src/core.ml` has to say which words are F64, and
`src/clif.ml` to declare them so. It leaves out two instructions for each step, so builds should cost no more.

**Smaller:**

- **A choice in place of a branch** (`select`), if both arms are only numbers, and no question about the sign in `modulo(n, 2) = 0`: `collatz` 1,029 → 769 (1.8).
  `search` needs it and another way of halving, in a fixed number of steps: 1,326 → 770 (1.7). One of the two alone brings 3 to 14 %.
- **`@` row by row in the runtime** would bring `matrix` near Rust, with the same sums in the same order. Only for that one function.

**Not worth it:** `push` without a call. 15 % for `cipher`, 13 % for `search_tree`, 9 % for `distance`, 0 to 3 % elsewhere, though up to a quarter of the cycles are booked on it.
