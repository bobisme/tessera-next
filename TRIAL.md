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
