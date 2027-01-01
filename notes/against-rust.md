# Small programs of 18 kinds against Rust

2026-12-31, first on main at 44cad898, and again when items that are only read were not made any more (bn-ihc0) and F64 stayed in registers for floats (bn-3kki). The programs stand in `test/cycles/wide`, those in Rust in `test/cycles/wide/rust`. Each was written once, the one as the guide would have it, the
other with the standard library only and no `unsafe`, and neither was tuned afterwards. Both say the same.

`python3 test/cycles/wide.py` makes the table, and `./check cycles A B wide` compares two compilers with these programs, about 20 s for each.

User cycles in millions, the fastest run of three series with 31 runs of each, by turns on one core. "Checked" is against Rust with overflow checks, as Tessera always has them.

| | Tessera | Rust | times | checked | times, before | MB, both | what it spends them on |
|---|---:|---:|---:|---:|---:|---:|---|
| `average`, `windows` of 8 | 302 | 35 | **8.5** | 8.5 | 67 | 17, 17 | a call for the sum of each window, and a look after each of its additions whether it is finite |
| `flood`, flood fill | 339 | 44 | **7.7** | 7.8 | 7.5 | 61, 5 | a tuple in memory for each place, and a view of the array for each `[..rest, last]` |
| `distance`, edit distance | 274 | 45 | **6.0** | 6.0 | 10 | 2, 2 | `min` is a call |
| `cipher`, each letter moved | 622 | 134 | 4.7 | 4.7 | 4.5 | 105, 17 | two arrays with 8 bytes for each letter, between text and text |
| `life`, `gridStencil` | 347 | 94 | 3.7 | 4.5 | 6.1 | 3, 2 | a call for each neighbor |
| `split`, a table taken apart | 247 | 66 | 3.7 | 3.8 | 3.6 | 45, 9 | seven texts copied for each line, the comma looked for byte by byte |
| `histogram`, `update` | 470 | 159 | 3.0 | 3.0 | 3.0 | 32, 17 | four calls for each item: `//`, the promise of `update`, `update`, and the write |
| `search`, `partitionPoint` | 1,340 | 483 | 2.8 | 2.7 | 2.9 | 39, 29 | 11 wrong guesses at a branch for each search; Rust chooses without one, in a fixed number of steps |
| `words`, `frequencies` | 224 | 91 | 2.5 | 2.5 | 2.3 | 48, 13 | a call for each byte, and a text for each word |
| `collatz`, loops over I64 | 995 | 420 | 2.4 | 1.5 | 2.4 | 2, 2 | `modulo` and `//` ask for the sign; a branch that nobody can guess |
| `join`, a table put together | 108 | 56 | 1.9 | 1.9 | 1.8 | 24, 9 |  |
| `fib` | 219 | 124 | 1.8 | 1.0 | 1.8 | 2, 2 |  |
| `sort`, by two keys | 296 | 188 | 1.6 | 1.6 | 1.4 | 42, 28 |  |
| `interpreter` | 445 | 311 | 1.4 | 1.4 | 1.4 | 2, 2 |  |
| `dict`, a million keys | 450 | 318 | 1.4 | 1.3 | 1.3 | 77, 44 |  |
| `search_tree`, numbers put in | 204 | 168 | 1.2 | 1.2 | 1.1 | 12, 8 |  |
| `matrix`, `@`, 400 × 400 | 48 | 43 | 1.1 | 1.1 | 18 | 5, 5 |  |
| `tree`, built and folded | 114 | 373 | 0.3 | 0.3 | 0.3 | 14, 18 | Rust spends its time in `malloc` |

- **Nothing grows with the square.** With two and four times as much to do, Tessera needs as many times more as Rust, in all 18.
- **`dict` and `words` are against the hash of Rust's standard library**, which is slow and hard to attack. With a short one, written after the crate `rustc-hash`, `dict` is 2.9 and `words` 2.4.
- `dict`, `search` and `sort` need up to twice the cycles, in both languages, when others on this PC use the shared cache. In such a series `dict` was at 0.7 to 0.9.
- One layout of each program only. Another order of the functions changes some by a few per cent, so a difference of 0.2 in "times" says nothing.

## What would help, and how much

Tried without a change to the compiler: written by hand in Tessera, or in the text for Cranelift. M cycles, and times Rust.

**1. No array or tuple that is only read again: done**, [joined-loops.md](joined-loops.md). `average` 2,342 → 558 M cycles, `life` 575 → 348, `distance` 465 → 274, and the others as before. By hand,
with the eight neighbors written out and no calls, `life` was at 90 (1.0), so the rest of it is calls. `flood` is not part of it: its tuples lie in an array, and would need arrays that hold tuples
without an object for each; with places as numbers it was at 267 and not 370. `cipher` was not tried.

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

**3. F64 stay in float registers in a loop, and `@` takes a row at once: done**, [floats.md](floats.md). `matrix` 771 → 48, and 241 with the registers alone; `average` 558 → 301.

**Smaller:**

- **A choice in place of a branch** (`select`), if both arms are only numbers, and no question about the sign in `modulo(n, 2) = 0`: `collatz` 1,029 → 769 (1.8).
  `search` needs it and another way of halving, in a fixed number of steps: 1,326 → 770 (1.7). One of the two alone brings 3 to 14 %.

**Not worth it:** `push` without a call. 15 % for `cipher`, 13 % for `search_tree`, 9 % for `distance`, 0 to 3 % elsewhere, though up to a quarter of the cycles are booked on it.
