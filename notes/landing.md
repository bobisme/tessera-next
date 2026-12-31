# Where the time of a landing goes

Measured on the 32 landings of 2026-12-31 between 4:33 and 9:16, from the files that `./finish` and `./land` leave behind, with 5 to 60 processes waiting for a core. In seconds:

| | median | worst | all together |
|---|---|---|---|
| from the first `./finish` to pushed | 265 | 2948 | 21,553 |
| of that before the last round of tests: earlier rounds that failed or were overtaken, repairs, the turn | 101 | 2612 | 14,298 |
| `./check all` | 31 | 90 | 1,117 |
| planted mistakes, waiting for their lock included | 10 | 1048 | 4,470 |
| the comparisons in `./land` (`random held`, `proven`, `fmt`, `values`) and `./check land` | 26 | 342 | 1,234 |
| merge, tests in main, push | 11 | 22 | 412 |

A landing that changed the compiler: 371, at worst 2948. One with only programs: 476, at worst 1474.

What was for nothing:

- `./check web` ran in each landing, 24 of the 41 seconds of `./check all`. Only the compiler, the runtime, the library, two programs and its own files can change what it says.
- The two longest waits for planted mistakes, 17 and 15 minutes, were for the run of all 1,998 on main, for which nobody waits.
- `./land` asked for its four comparisons one after the other, in its turn, while others waited.

So since then:

- `test/once.py` remembers for a day for which files a piece passed, and does not run it again for the same ones. It says how it knows what a piece can see.
- The pieces run beside the suite and before the turn. The `./check` that `./land` asks for in the workspace runs beside the planted mistakes, before the turn too.
- `./check web` takes 10 seconds and not 24: the one test that waits 10 seconds for a silent server waits beside the others, and the servers do not hold back small answers.
- Only one dune at a time works in a folder (`one_dune` in `check`). The second one failed.
- The suite itself (12 seconds) and the planted mistakes run for each landing. If only programs changed, the suite takes what the others said from what is kept (6 seconds):
  `test/results.ml` has the keys, and `./check` has long used them. With only notes, neither runs.
- All planted mistakes together have a lock of their own and half the copies.
- A second long run of planted mistakes goes beside the first, with 10 copies and not 16 (`beside` in `programs/planted/src/main.tes`). Before, 58 of 167 runs waited. With 90 entries, and 58 more
  that start 8 seconds later, the second one took 124 and 132 seconds behind the first, and 68 beside it; the first one took as long as before. Where a third run came in between, the second still
  waited: 141 seconds.
- The memory of all planted mistakes together stays below 62 GB, and that of all other `./check` below 40: the kernel keeps these limits, and `test/room.py` sets them. Before, the limits of all kinds
  of runs added up to 128 GB and more, on a PC with 125 of which `/tmp` can take 63. Measured: a complete run in a copy takes up to 2.6 GB (its limit is 5 and was 8), the one without a mistake 3.1,
  a part of the suite 0.1 and seldom 2; all together, building included, below 9. A run begins only if its share is free, else with fewer copies, else it waits. The time stayed the same: 325
  entries 200 and 196 seconds against 226 and 211 before, 91 entries 67 and 77 against 69 and 66. `./check links` runs the tests with made-up sizes.
- In a small run (at most 12 entries, 6 GB) a complete run waits until the one without a mistake has passed; only known parts go beside it (bn-2k2l). Before, 4 of 4 runs with 8 and 11 entries that need
  all tests ran out of memory before anything was planted. Now 4 of 4 pass, with at most 3.8 GB, in 59 to 68 seconds.
- `./check` still runs in main each time, a few seconds, though main is byte for byte what was tested: a workspace can hold something that Git does not know, and only in main
  it shows that a test needs it. A review found that when it was left out.
- `./finish` says at its end how long each part took.
