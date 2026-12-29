# exp, ln, sin and the like

Built on 2026-12-29 (`bn-2le`), beside `sqrt` in `lib/prelude.tes`, without a module (Bob).

**One implementation, in Tessera.** It uses only `+ - × ÷` and `sqrt`, which IEEE 754 fixes to the last bit. So the evaluator, the compiled program and every
machine give the same bits. Not taken:

- The libm of the system: its last digits differ between versions of glibc.
- The Rust crate `libm` in the runtime: the evaluator, in OCaml, would have to call it or have a second version. It is also less exact, see below.

The method is that of FreeBSD's msun, as in the crate. Three things differ:

- `exp` and `pow` keep what the last addition loses. So `exp(1.0)` is 2.718281828459045; in e_exp.c it is one unit more.
- `pow` for an exponent above 2³¹ and a number right beside 1: one product in e_pow.c is not exact, and the result is wrong by up to 500 units there.
- Angles above 1,647,099 are reduced with whole numbers of 24 bits, in 40 lines.

**How exact.** Against mpmath, random and hard inputs, 20,000 for each function and seed. In units of the last place; 0.5 is the best possible.

| | largest error | not the nearest F64 | largest, crate `libm` 0.2.16 |
|---|---|---|---|
| exp | 0.68 | 1.8% | 0.84 |
| ln, log2, log10 | 0.79 | 1.6% | 0.73 |
| sin, cos, tan | 0.82 | 3.8% | 0.77 |
| asin, acos, atan | 0.83 | 5.9% | 0.83 |
| atan2 | 1.27 | 6.8% | 1.15 |
| pow | 0.61 | 0.6% | 480 |

The columns of the crate are from one seed, ours from three. This is a sample and no proof.

**How fast.** Nanoseconds for a call in a loop, without the loop, on a busy PC:

| | exp | ln | sin | tan | atan | pow |
|---|---|---|---|---|---|---|
| Tessera | 11 | 12 | 12 | 26 | 10 | 75 |
| crate `libm` | 3 | 2 | 2 | 5 | 2 | 20 |

It was four times as slow at first. The reason was not here: each result of an `F64` went from a register for floats to one for integers and back (`float` in
`src/clif.ml`). Without that all programs with `F64` gain. What is left are mostly the constants, the checks for infinite results and the calls.

**The borders.** `requires` where the caller can know it; a stop with the line of the caller where the result is too large, as for `×`. A result that is too
small becomes 0.0, as for `×`. `atan2` takes `-0.0` for `0.0`, unlike C: equal arguments give equal results. `pow(x, 0.0)` is 1.0 for every `x`, also 0.0.
