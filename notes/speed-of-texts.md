# Where a program with texts spends its time

2026-12-30, `programs/tstat`, `tstat summary` over a table of 72.5 million rows, 1.07 GB, 100 groups, one core. This is what it was then; the state of 2026-12-31 stands at the end.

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

## 2026-12-31

`main` at 3eb02e67, the same table, ten runs of each in turns, the best of each, on a machine with other work (load 12 to 31):

| | time | memory | instructions a row | cycles a row |
|---|---:|---:|---:|---:|
| Tessera | 12.4 s | 0.61 GB | 4,139 | 881 |
| Rust | 3.9 s | 0.58 GB | 1,357 | 274 |

So 3.2 times as long as Rust instead of 5.9. In between came the sort in the runtime, error texts only for an error, copies for known functions (`notes/known-functions.md`, 9 % of the cycles in this version) and the hash of a text (6 %).

Cycles a row by purpose, from samples of a table of 4 million rows, three runs of each. The figures for Rust differ by up to a third from run to run:

| | Tessera | Rust | difference |
|---|---:|---:|---:|
| make, free and grow objects, count holders | 251 | 0 | 251 |
| put items behind arrays | 62 | 0 | 62 |
| cut the rows | 176 | 81 | 95 |
| texts to numbers | 121 | 31 | 90 |
| find the group | 83 | 42 | 41 |
| read lines, check UTF-8 | 70 | 37 | 33 |
| sort, sum, median | 70 | 69 | 1 |
| other | 43 | 14 | 29 |

Next, calculated from the counted instructions, none of it tried:

- **A case in a case in words** (bn-3ay4): `Ok(Some((row, state)))` is three objects. 4 of the 12 a row would go: about 65 cycles, and more in `programs/query`, where 40 of 65 are of this kind. **Done on 2026-12-31**, see at the end.
- **Numbers in one pass** (bn-w3oq): `F64.parse` checks the form in Tessera, and Rust reads it once more: about 75 cycles. **Done on 2026-12-31**, see below.
- **One array for the places of the cells** (bn-3ber) instead of a new one for each row, which grows once: about 70 cycles. **Done on 2026-12-31**, see below.

All three together: about 670 cycles, 2.4 times Rust.

## Numbers in one pass (2026-12-31, bn-w3oq)

`F64.read` of the runtime (`backend/runtime/src/numbers.rs`) checks the form and adds up the digits in the same pass. Up to 19 digits that are at most 2⁵³ without their
point are divided by a power of ten: both are exact, so it rounds once and correctly. All others go on to Rust's `parse`, as before. It reads in place, so JSON no longer
makes a text for each number.

- **`tstat`:** 892 → 837 cycles a row, 4,100 → 3,839 instructions. **`query`:** 3,924 → 3,805 and 16,752 → 16,269.
- **`F64.parse`, cycles for one number:** `123.45` 62 → 25, 17 digits 109 → 90, with an exponent 120 → 90, a date (which is none) 34 → 26.
- **JSON:** numbers with 2 to 7 places 11 to 20 % fewer cycles, `random()` from Python 3 %.
- **The same value for every text:** 2 billion random texts against Rust's `parse`, bit by bit, many of them round about 2⁵³, halfway between two neighbors, at the ends
  of the range or with many zeros; and by the reviewer all texts of up to 7 of `019+-.eE`.
- **Rare, and as it was:** `1`, 655,360 zeros and `e-655360` is too large for Rust's `parse`, which stops counting there. Right would be 1.0.

## One array for the places of the cells (2026-12-31, bn-3ber)

Each row writes the places of its cells over those of the row before (`csv.row` in `lib/prelude.tes`), and `csv.Reader` changes in place, where a new one of 88 bytes was made
for each row.

- **`tstat`:** 865 → 761 cycles a row, 3,839 → 3,580 instructions, against main with numbers in one pass.
- **Which cells count:** `width` in `csv.Found`. Behind them old places can stand, so nobody may ask for the length of `marks`.
- **Slower:** rows with 1,000 and more columns, 10 % more instructions, since each place is written with a check of its own. The same at 100 columns, 14 to 22 % fewer at 3 to 10.
- **Checked:** the reviewer read 1.4 million random tables, right and wrong ones, in 28 ways each, before and after: no difference.

## All three together (2026-12-31, with cases in cases in words, bn-3ay4)

Ten runs of each in turns, the best of each, on a machine with much other work (load 54 to 84, so Rust too took 323 cycles instead of 274). "Before" is `main` at 2a9071b3.
All three gave the same output, byte for byte.

| `tstat`, 72.5 million rows | time | memory | instructions a row | cycles a row |
|---|---:|---:|---:|---:|
| before | 15.9 s | 0.62 GB | 4,139 | 1,031 |
| after | 10.5 s | 0.60 GB | 3,282 | 697 |
| Rust | 5.0 s | 0.60 GB | 1,357 | 323 |

| `query`, 500,000 rows in 500 groups | time | memory | instructions a row | cycles a row |
|---|---:|---:|---:|---:|
| before | 0.42 s | 3.9 MB | 16,758 | 4,138 |
| after | 0.36 s | 3.9 MB | 14,682 | 3,548 |
| Rust | 0.06 s | 2.2 MB | 2,809 | 525 |

The question was `select city, count(*), avg(price), sum(sold) from sales group by city`. The version in Rust (in `~/.cache/tstat-speed`, beside the scripts) can answer only this
one: it reads the file twice and finds the kinds by the same rules, but has neither a plan nor an interpreter. So it is a lower bound.

**What is largest now**, in per cent of the cycles, from three samples of each on that busy machine:

- **`tstat`:** cut the rows 24 to 34, objects 14 to 17, read lines and check UTF-8 11 to 13, find the group 10 to 13, texts to numbers 10 to 11.
- **`query`:** objects about 30, `tes_free` alone 15. It makes about 47 a row, and 6 of them are the Option of `get(row, i)` (`notes/allocations.md`).
