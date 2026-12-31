# Where a program with texts spends its time

2026-12-30, `programs/tstat`, `tstat summary` over a table of 72.5 million rows, 1.07 GB, 100 groups, one core. Nothing is built yet: three changes are proposed at the end.

| | time | memory | instructions a row | cycles a row |
|---|---:|---:|---:|---:|
| Tessera | 27.3 s | 0.59 GB | 7,622 | 1,836 |
| Rust: crate `csv`, `HashMap`, `parse`, `sort_unstable` | 4.6 s | 0.57 GB | 1,358 | 289 |
| polars, one core | 4.8 s | 5.3 GB | 735 | 279 |
| polars, 64 threads | 1.8 s | 5.8 GB | | |

Tessera and Rust say the same, byte for byte; polars differs by 3e-14 at most, since it adds in another order. Times from one run each, the counts of Tessera and Rust the least of two.

## By step

Small programs that each do one step more, cycles a row on the large table: lines 202, rows of the table 561, the number and the text for its error 868, into groups 1,095, sorted 1,930.
Measured again later the same evening, the last two were 1,023 and 2,021, so take a tenth as the uncertainty of any single figure here.

## By cause

- **Sort:** 813 of 1,836 cycles, against about 100 in Rust with the sums behind it. 20 comparisons an item, each a call through a function value and a call of `tes_Array_push`; halves of one item, each an array.
- **Objects:** 12 new ones a row. To make, free and grow them takes about a fifth of all cycles. `tes_free` needs about 73 instructions a call, 11 calls a row.
- **Streams:** 7 calls through function values a row, and most of the objects above: each step hands over `Result (Option (item, state))`. A known function would give that back in words (`flat.ml`).
- **Error texts:** `context(numberOf(cell), f"{path}: line {row.line}, …")` makes its text in every row.
- **Hardly anything:** the check of UTF-8 (1 %), counting references outside of freeing (about 2 % of the instructions).

## What each change would bring

Written by hand as the compiler would have to make it (large table, cycles a row, without the sums at the end):

| | before | after |
|---|---:|---:|
| the stream as one loop | 1,023 | 815 |
| and the error text only for an error | 815 | 693 |
| sort built for its order, still in Tessera | 2,021 | 1,730 |
| sort in the runtime, the sort alone | about 810 | 72 (order built in), 155 (order through a pointer) |

A million texts of 11 bytes: 1,280 cycles an item for our sort, 793 with the sort of Rust and its order built in, 671 through a pointer; 3,875 instructions against 801 and 1,083.

**`sortWith` cannot take the sort of Rust:** that may panic if the order contradicts itself, and a program can write such an order. `sort` and `sortBy` only have orders of the library.

The scripts, the version in Rust and the maker of the table (72,500,000 rows, 100 groups) lie outside of the project, in `~/.cache/tstat-speed`.
