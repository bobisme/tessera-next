# The programs that decide what is built

One after the other, from the top. Each brings only what it needs. Bob agreed to the order on 2026-12-28.

| Program | Brings | State |
|---|---|---|
| [birds](birds/program.tes) | the start: records, arrays, texts, `Dict`, `match`, tests | **runs** |
| [scores](scores/program.tes) | reading a file, several kinds of errors, `uses`, exit codes | next |
| [clock](clock/task.md), [dice](dice/task.md) | parts of `I64` such as `1..=7`, ranges, `for`, `is`, random numbers | |
| [tickets](tickets/task.md) | JSON, cases with an order and with words | |
| [sales](sales/task.md) | dates, money, CSV | |
| [money](money/task.md) | several files, packages, `replaced` | |
| `tstat` | the first large real program; it stands in the first Tessera, `examples/packages/tstat` | |
| the compiler | written in Tessera | |

**`birds` and `scores`** stand in the guide word by word, and a test holds them to it.

**The others were written on paper**, by agents who had the guide and no compiler. `task.md` is what they were asked. So a program can be wrong, or
older than the guide. When its turn comes:

1. Bring it up to the guide of today. Note where it was wrong: that may be a hint that the guide is unclear.
2. Work through the examples in its task by hand, and make them tests of the suite.
3. Build what it needs. If it wants something that the guide does not have, that is a question for Bob.
4. It is done when it runs natively and in the evaluator, its tests pass, and somebody else has tried to break it.
