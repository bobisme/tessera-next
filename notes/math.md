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

**How fast.** Nanoseconds for a call in a loop, without the loop, on a busy PC, before the checks on the way were left out (below):

| | exp | ln | sin | tan | atan | pow |
|---|---|---|---|---|---|---|
| Tessera | 11 | 12 | 12 | 26 | 10 | 75 |
| crate `libm` | 3 | 2 | 2 | 5 | 2 | 20 |

It was four times as slow at first. The reason was not here: each result of an `F64` went from a register for floats to one for integers and back (`float` in
`src/clif.ml`). Without that all programs with `F64` gain. What is left are mostly the constants and the calls.

**No checks for infinite results on the way.** `+ - ×` in these functions do not look whether the result is infinite (`Typed.stays_finite`); the evaluator still
does, and `÷` always does. `exp` and `pow` look at their result. It is a list in the compiler: no program can say this of its own functions, and none can define or call
`F64.scaled` and the others. Cycles for a call, before and after, with the same results: exp 61 → 42, ln 57 → 35, sin 31 → 18, tan 65 → 41, asin 64 → 46, atan 56 → 29,
atan2 90 → 63, pow 333 → 243.

Why nothing infinite and no NaN gets out. No program has an infinite number or NaN, so every `x` is finite. NaN comes only from an infinite number, `0 ÷ 0` or a root of a
number below zero. In brackets the largest value on the way, in the evaluator with the inputs from above.

- `abs`: `0.0 - x` is as large as `x`.
- `exponential`: `x` lies between -745.2 and 709.8, so `n` is at most 1075 and `r` at most 0.35 (1,075.5). Only the last product, in `scaled`, can be too large.
- `scaled`: each product but the last is below 2¹⁰⁰¹, so only the result can be infinite. Only `exponential` and `twoTo` call it, and `exp` and `pow` look at what they give.
- `logarithm`, `sumOfThree`: `x` is above 0. `k` is at most 1,075, `f` lies between -0.3 and 0.42 (1,074). The product with 2⁵⁴ is for an `x` below 10⁻³⁰⁷.
- `power`: `x × x` only where it fits. Where it says infinite, `pow` stops, also after the `-` for an `x` below 0.
- `positivePower`: `a` lies between 0.8 and 1.8, `n` is at most 1,075 (1,031). With an exponent above 2³¹, `t` is below 10⁻⁶.
- `twoTo`: `high × y` is at most 1,075 × 2³¹, or 1.4 × 10⁻⁶ × 2⁶⁴ for an `x` beside 1 (2.4 × 10¹² seen, below 3 × 10¹³). After the two borders `n` is at most 1,075, `t` and `e` below 1.
- `wave`: a product with an `x` is only made if `x` is below 1,647,099 (1.6 × 10⁶). `farWave`, `sumOfPlaces`, `lostBySum`: whole numbers of 24 bits times 2⁻²⁴ and less, so at most 1.
- `nearSin`, `nearCos`, `nearTan`: `x` lies between -π÷4 and π÷4. `-1.0 ÷ value` in `nearTan` is for odd quarters only. There `value` is not 0, as no F64 is a multiple of π÷2, and none
  lies nearer to one than about 10⁻¹⁹ (2.1 × 10¹⁸).
- `asinOf`, `acos`, `arcRatio`: `x` lies between -1 and 1, which `requires` says; `z` is at most 0.25, so `q` lies between 0.5 and 1, `s + f` is above 0 (3.2).
- `atanOf`, `nearAtan`: what goes into `nearAtan` is at most 0.4375 (4.7). `angle`: the quotient is below 2¹¹⁷. The exponents are at most 64 apart, but
  below 2.2 × 10⁻³⁰⁸ all numbers have the exponent 0, down to 5 × 10⁻³²⁴ (8.3 × 10³⁴).

If you change one of these functions, the test "no step is too large, whatever comes in" tries the largest numbers in the evaluator. It is no proof: correct the lines above too.

**The borders.** `requires` where the caller can know it; a stop with the line of the caller where the result is too large, as for `×`. A result that is too
small becomes 0.0, as for `×`. `atan2` takes `-0.0` for `0.0`, unlike C: equal arguments give equal results. `pow(x, 0.0)` is 1.0 for every `x`, also 0.0.
