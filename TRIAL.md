# Trial: Tessera from scratch, in OCaml

Fixed on 2026-12-28, before the first line of code.

**Question:** can a new compiler in OCaml be quick to work on, and does Cranelift work from it?

**Task:** the first complete program of the stable guide (`WRITING.md`, "A complete program", with its test and its property),
unchanged, all the way to a finished native program.

## Passed if

1. **Right:** the native program prints exactly what the guide says for the four lines of the guide, and its test and its property pass.
2. **Cranelift works from OCaml:** the program is machine code made by Cranelift. Nothing is interpreted.
3. **Quick:** changing a line of the compiler and running all of its tests takes less than 2 seconds. Median of several edits in
   different files, wall time, with the load of the machine noted.

## Also measured, no mark

- Size of the compiler, build from nothing, time to compile the program, size of the program.
- The same program in today's Tessera on the same large input.

## Rules

- Nothing goes in that the program or the tests of the trial do not need.
- The library is written in Tessera wherever that is possible. It moves along when the compiler does.
- A small evaluator is there for tests only: two independent answers find mistakes.
- OCaml stays plain: records, cases, `match`, functions. No functors, objects or GADTs, since it is to be translated one day.
- What is left out is listed, and refused with a message rather than done wrong.

# Result, 2026-12-28

All three marks are passed. Written from 0:12 to 0:42 by one agent (tessera-6rf), who also set the marks; nobody else has reviewed it.

| Mark | Result |
|---|---|
| Right | same output as in the guide, byte for byte; its test and its property pass (`examples/birds.tes` is the program, unchanged) |
| Cranelift from OCaml | works, version 0.139.1. OCaml writes Cranelift's text form, a Rust program of 97 lines makes the object file, mold links |
| Quick | one changed line and all tests: **0.95 s** in the middle, 1.06 s at most (33 edits in 11 files, load about 10, dune's cache off), 6 s of CPU |

"All tests" are 105 checks and 60 random programs with 40 functions each. Whatever runs, runs as a native program and in the
evaluator, and both have to say the same.

## Numbers

- Compiler 3,788 lines of OCaml, library 322 lines of Tessera, object writer and runtime 600 lines of Rust, tests 1,068 lines.
- Everything in OCaml from nothing: 0.44 s. The Rust part from nothing, with Cranelift: 29 s; it is seldom changed. An edit there: 0.2 to 0.4 s.
- From source to finished program: 21 ms, today's compiler 39 ms. Size 66 KB, today 742 KB, which has much more in it.
- The same program on the same input, one core, same output:

| Input | Today (JSON in and out) | Trial |
|---|---|---|
| 1,000,000 lines, 200 birds | 0.35 s, 327 MB | 0.40 s, 941 MB |
| 1,000,000 lines, 100,000 birds | 0.56 s, 356 MB | 1.19 s, 1,329 MB |

## What the tests found

- Random programs: `a > b` worked out `b` first in native programs. 1,800 more programs agreed after the repair.
- The evaluator wrote `0.00001` instead of `1e-5`.
- Of 11 mistakes planted on purpose, 11 were found.

## What it does not show

- **Memory is never freed.** That is the largest gap, and the next decision: it shapes the core language and the runtime.
- The compiler is small. Whether edits stay this quick at ten times the size is not shown; the measurement in `~/src/ocaml-playground` with
  36,600 lines says so for building, not for tests.
- Left out, and refused with a message: effects and files, packages, contracts, `is`, helpers without types, ranges, operators and rules on types,
  streams, tasks, `Dict` with `remove`, arithmetic on arrays. In all about nine tenths of the guide.
- `Dict` is a plain tree written in Tessera, about half as fast as today's.
- Random values of a type that contains itself several times may not come to an end.
- Only x86-64 Linux, and the C compiler has to be there as a linker.
