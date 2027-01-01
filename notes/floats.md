# F64 in registers for floats, and the product of two matrices

2026-12-31, bn-3kki. Cycles of the programs in `test/cycles/wide`, and what was wrong: [against-rust.md](against-rust.md).

## Loops

In Core an F64 is a word like an I64, its bits, and its variable has the kind `Raw`. So a loop took its sum out of a register for whole numbers in each round and put it back, which takes
longer than the addition. Now `src/floats.ml` looks at each function once: which variables are read as an F64 (`+`, `<`, the look whether it is finite), and which values go into one of these, out
of an `if` or as an argument for the next round. `src/clif.ml` gives these a register for floats: as a parameter of a block, and when they are read from an array or an object.

**Core knows nothing of it.** The other way was a kind `F64` beside `Raw`. Then each pass and the plan checker had to keep it right, and a mistake would be a wrong program. As it is, the two
registers hold the same 64 bits, clif.ml can turn one into the other anywhere, and a mistake in floats.ml costs time only. Cranelift leaves out what nobody asks for, so clif.ml writes both.

What one function gives to another one, and what it gives back, is still in a register for whole numbers: once for a call and not once for a round. If that counts, the function should stand in the
place of its call.

## `a @ b`

Each cell of `a @ b` is defined as `sum(row × column)`, from 0.0 on. One such sum waits for each addition, 4 cycles. For two matrices of F64 the library now takes a row at once (`F64.timesLines`):
for each item `x` of the row it adds `x × line` to all cells, `line` being the one of `b` with the same number. Each cell adds the same parts in the same order, so it is the same to the last bit,
and two cells are added at once. That loop is in the runtime (`tes_F64_sumsOfLines`), since Cranelift makes no such loops out of ours.

Where a product or a sum gets too large, the program has to stop. Infinite plus a number stays infinite or becomes no number, and so on to the end: so one look at the finished row is enough. If
it finds one, the row is done once more, one sum after the other, and that stops at the first mistake as before.

`test/good/products.tes` compares both ways with numbers from 2⁻⁴⁰ to 2⁴⁰, by their bits. Of 4,000 such products by hand all were the same; with the parts the other way round 3,604 were not.
I64, types of a program and `a @ xs` are done as before.
