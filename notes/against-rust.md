# Small programs of 18 kinds against Rust

2026-12-31, first on main at 44cad898, and again after three changes: items that are only read are not made (bn-ihc0), F64 stay in registers for floats (bn-3kki), and small functions
stand in inner loops in the place of their calls (bn-sbl2). The programs stand in `test/cycles/wide`, those in Rust in `test/cycles/wide/rust`. Each was written once, the one as the guide would have it, the
other with the standard library only and no `unsafe`, and neither was tuned afterwards. Both say the same.

`python3 test/cycles/wide.py` makes the table, and `./check cycles A B wide` compares two compilers with these programs, about 20 s for each.

User cycles in millions, the fastest run of three series with 31 runs of each, by turns on one core. "Checked" is against Rust with overflow checks, as Tessera always has them.

| | Tessera | Rust | times | checked | times, before | MB, both | what it spends them on |
|---|---:|---:|---:|---:|---:|---:|---|
| `average`, `windows` of 8 | 320 | 34 | **9.5** | 9.2 | 67 | 17, 17 | a call for the sum of each window, and a look after each of its additions whether it is finite |
| `flood`, flood fill | 310 | 44 | **7.1** | 7.0 | 7.5 | 61, 6 | a tuple in memory for each place, and a view of the array for each `[..rest, last]` |
| `distance`, edit distance | 202 | 45 | 4.5 | 4.5 | 10 | 2, 2 | `min` is no call any more; a third of the time is `push`, a call for each item |
| `cipher`, each letter moved | 576 | 133 | 4.3 | 4.3 | 4.5 | 104, 17 | two arrays with 8 bytes for each letter, between text and text |
| `split`, a table taken apart | 235 | 65 | 3.6 | 3.6 | 3.6 | 46, 9 | seven texts copied for each line, the comma looked for byte by byte |
| `search`, `partitionPoint` | 1,294 | 460 | 2.8 | 2.8 | 2.9 | 40, 30 | 11 wrong guesses at a branch for each search; Rust chooses without one, in a fixed number of steps |
| `life`, `gridStencil` | 239 | 94 | 2.5 | 3.1 | 6.1 | 3, 2 | for each neighbor again: its row, how long that is, and whether the neighbor is in it |
| `collatz`, loops over I64 | 1,000 | 420 | 2.4 | 1.5 | 2.4 | 2, 2 | `modulo` and `//` ask for the sign; a branch that nobody can guess |
| `words`, `frequencies` | 202 | 90 | 2.2 | 2.2 | 2.3 | 49, 13 | a call for each byte, and a text for each word |
| `join`, a table put together | 102 | 56 | 1.8 | 1.8 | 1.8 | 25, 10 |  |
| `fib` | 219 | 124 | 1.8 | 1.0 | 1.8 | 2, 2 |  |
| `sort`, by two keys | 272 | 186 | 1.5 | 1.5 | 1.4 | 43, 28 |  |
| `dict`, a million keys | 371 | 254 | 1.5 | 1.4 | 1.3 | 78, 43 |  |
| `interpreter` | 430 | 311 | 1.4 | 1.4 | 1.4 | 2, 2 |  |
| `histogram`, `update` | 187 | 158 | 1.2 | 1.2 | 3.0 | 31, 17 |  |
| `search_tree`, numbers put in | 179 | 165 | 1.1 | 1.0 | 1.1 | 13, 8 |  |
| `matrix`, `@`, 400 × 400 | 48 | 43 | 1.1 | 1.1 | 18 | 5, 6 |  |
| `tree`, built and folded | 105 | 374 | 0.3 | 0.3 | 0.3 | 14, 18 | Rust spends its time in `malloc` |

- **Nothing grows with the square.** With two and four times as much to do, Tessera needs as many times more as Rust, in all 18.
- **`dict` and `words` are against the hash of Rust's standard library**, which is slow and hard to attack. With a short one, written after the crate `rustc-hash`, `dict` is 2.9 and `words` 2.4.
- `dict`, `search` and `sort` need up to twice the cycles, in both languages, when others on this PC use the shared cache. In such a series `dict` was at 0.7 to 0.9.
- One layout of each program only. Another order of the functions changes some by a few per cent, so a difference of 0.2 in "times" says nothing,
  and for `average` one of 1: it was at 302 before functions in loops and is at 320 now, but over 20 orders of the functions that is +1.1 % ±2.4.

## What would help, and how much

Tried without a change to the compiler: written by hand in Tessera, or in the text for Cranelift. M cycles, and times Rust.

**1. No array or tuple that is only read again: done**, [joined-loops.md](joined-loops.md). `average` 2,342 → 558 M cycles, `life` 575 → 348, `distance` 465 → 274, and the others as before. By hand,
with the eight neighbors written out and no calls, `life` was at 90 (1.0), so the rest of it is calls. `flood` is not part of it: its tuples lie in an array, and would need arrays that hold tuples
without an object for each; with places as numbers it was at 267 and not 370. `cipher` was not tried.

**2. Small functions in place of their calls, in inner loops: done**, [in-loops.md](in-loops.md). Against the same compiler without it, mean of six orders of the functions: `histogram` -60 %,
`life` -31 %, `distance` -25 %, `dict` -14 %, `words` and `cipher` -7 %, `flood` and `interpreter` -4 %, `birds` -10 %, `tickets` -5 %, and the others too little to tell. `tstat`, `query` and `site`
too: 0.4 % fewer instructions, and -1.6 to +1.1 % cycles with an uncertainty of 1 to 3 %. The build of a real program costs 1 to 2 % more.

Tried before, in the text for Cranelift and everywhere, not only in loops: functions of up to 60 lines brought `query` -9 % and `tstat` -7 %, and cost +46 to +75 % of a build; in loops of any kind +10 to
+17 %. In another order of the functions `tstat` was at +10 % with the same rule, so these numbers, of one order each, say little.

**3. F64 stay in float registers in a loop, and `@` takes a row at once: done**, [floats.md](floats.md). `matrix` 771 → 48, and 241 with the registers alone; `average` 558 → 301.

**Smaller:**

- **A choice in place of a branch** (`select`), if both arms are only numbers, and no question about the sign in `modulo(n, 2) = 0`: `collatz` 1,029 → 769 (1.8).
  `search` needs it and another way of halving, in a fixed number of steps: 1,326 → 770 (1.7). One of the two alone brings 3 to 14 %.

**Not worth it:** `push` without a call. 15 % for `cipher`, 13 % for `search_tree`, 9 % for `distance`, 0 to 3 % elsewhere, though up to a quarter of the cycles are booked on it.
