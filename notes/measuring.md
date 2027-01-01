# Measuring

**Instructions first.** `perf stat -e instructions:u` gives the same number on a busy PC, to about 0.1 %. Good for every change to the code that is
made. They do not see where memory lies: since `flat`, birds needs 11 % fewer instructions, and yet not less time, since it frees its records in
another order (`bn-1yoj`). So count cycles as well if a change alters what is held, what is freed, or in which order.

**Cycles only over several layouts.** One program with its functions in another order needs up to 15 % more or fewer cycles, with the same instructions.
Each edit moves functions, so one build against another one mixes both. Fastest to slowest of ten orders, 2026-12-30, before functions were aligned:

| checker | numbers | tree | tickets | birds | loops |
|---:|---:|---:|---:|---:|---:|
| 1.6 % | 2.3 % | 6.3 % | 7.7 % | 11.2 % | 15.4 % |

A single build against another one says nothing below about 1.5 % for the checker, and 3 to 9 % for most small programs.

**One command:** `./check cycles A B`, with commits or folders: `./check cycles main .`, or `./check cycles main . birds tree` for a few programs.

- It builds both compilers, links each program in ten layouts from each, checks that both say the same, and runs them by turns on one core.
- It works on a busy PC: a run counts only if the other thread of its core took less than 0.4 % away. That makes it slow, 10 to 20 minutes for
  all at a load of 70. A program that does not get enough such runs gets no numbers but "too busy".
- `±` is the range in which the true change of the mean lies with 95 % certainty. A smaller change "says nothing": neither that B is better, nor that
  both are the same. `LAYOUTS=20` makes the range narrower.
- With 19 programs, about one line of 19 lies outside its range by chance. Measure a single surprise again before you believe it.
- Other programs also take memory bandwidth and the shared cache away. Programs with much memory (birds, "rows scattered") vary most from that.
- Compilers and programs are built in `~/.cache/tessera-measure`, on the disk, and deleted at the end; what a killed run left, at the next start.
  A commit is measured as it is, a folder with what is changed in it when the run begins.
- `./check cycles A B wide` takes the 18 small programs of `test/cycles/wide`, which are not among the others without that word; `"wide fib"` is one of them. Each is there in Rust too:
  [against-rust.md](against-rust.md).
- A against itself is the test of the command: every line has to say "says nothing".
