# The programs that decide what is built

One after the other, from the top. Each brings only what it needs. **The goal behind them: the compiler is written in Tessera** (Bob,
2026-12-28), and everyday programs work along the way.

**Tools for large projects come first now** (Bob, 2026-12-28), before `clock` and everything below it. Agents already read and change programs of 500 lines
almost without mistakes; they fail in projects of hundreds of files. 102 such mistakes are sorted in `~/src/agent-tasks/large/failures.md`: the right
existing tests and tests from promises would have caught the most, a language alone little. So, behind the parser and `tickets`:

1. `tessera test` runs only the tests whose result could have changed (`bn-ms7`).
2. After a change: a list of the places that may have to change too.
3. `check` looks only at what changed, so that this stays quick with a million lines.
4. Old and new code are compared, with inputs that reach the change.

| Program | Brings | For the compiler in Tessera |
|---|---|---|
| [birds](birds/program.tes) | **runs**: records, arrays, texts, `Dict`, `match`, tests | the base |
| [scores](scores/program.tes) | **runs**: reading a file, several kinds of errors, `uses`, exit codes | reads source files, reports mistakes |
| [stock](stock/task.md), in four files | **runs**: `self.report.total`, `pub`, types that stand alone | it has 14 files |
| [the lexer of the compiler](compiler/task.md) | **runs**: local functions that call themselves, names in alternatives | the first piece; [what it showed](../notes/lexer-in-tessera.md) |
| [the parser of the compiler](compiler/task.md) | **runs**: names that are bound again, guards that try each alternative | the second piece; [what it showed](../notes/parser-in-tessera.md) |
| [the types of the compiler](compiler/task.md) | **runs**: state that is handed along, attempts that are dropped, functions below an opaque type | the third piece; [what it showed](../notes/types-in-tessera.md) |
| [tickets](tickets/task.md) | JSON, cases with an order and with words | |
| [clock](clock/task.md) | **runs**: parts of `I64` such as `1..=7`, ranges, `for`; written again from the guide alone, [what it showed](clock/showed.md) | |
| [dice](dice/task.md) | **runs**: random numbers that can be repeated, `for` in a test | |
| [sales](sales/task.md) | **runs**: dates, amounts as a type of their own, a table read by `std.csv` | |
| [money](money/task.md), a package in four files and a program that uses it | **runs**: an opaque type with a rule and promises, names of an old version that stay, a function handed in instead of a permission; [what it showed](money/showed.md) | |
| [tstat](tstat/task.md), in five files | **runs**: options, statistics, a table read by `std.csv` whose columns the user names, a table written | |
| markdown, a package in six files that `linkcheck` and `site` use | **runs**: `path` in `tessera.toml`, `lib.tes`, tests of its own | |
| [linkcheck](linkcheck/task.md), in three files | **runs**: folders and files, tests on a disk in memory, `?` for an `Option`; with `--web` hundreds of servers at the same time, by `std.http` and `std.task`; [what it showed](linkcheck/showed.md) | |
| [site](site/task.md), in seven files | **runs**: Markdown to web pages, all names in full without `use`, JSON read and written, a folder kept up to date; [what it showed](site/showed.md) | |
| [hotspots](hotspots/task.md), in five files | **runs**: another program, whose answer is read line by line and never kept; `Dict` | |
| [foldiff](foldiff/task.md), in three files | **runs**: files that are no text, read in pieces; `std.hash.sha256`; [what it showed](foldiff/showed.md) | |
| [planted](planted/task.md), in four files | **runs**: several other programs at the same time, `std.task.mapConcurrent`, `std.task.bracket` that cleans up after Ctrl-C too; [what it showed](planted/showed.md) | it starts other programs |
| [query](query/design.md), SQL over CSV files, two packages in it and a program | **runs**: 46 files that three agents wrote at the same time, judged by `sqlite3`; [what it showed](query/showed.md) | a lexer, a parser and types of its own |
| **the rest of the compiler** | writing files, starting other programs | complete |

**The first piece** shows early whether Tessera is good enough for a compiler. The OCaml version checks it: both have to give the same
syntax tree and the same messages for every program there is. It also has to answer how long Tessera takes to compile it, and whether
values that never change make such code clumsy. It does not replace the OCaml part yet.

**The compiler moves over as a whole** when the language has settled and one changed line with all tests still takes less than 2 seconds,
compiled by itself. Until then OCaml stays. Whoever builds something new asks: could this part of the compiler be written in Tessera today, and if not,
what is missing?

**`birds` and `scores`** stand in the guide word by word, and a test holds them to it.

**The others were written on paper**, by agents who had the guide and no compiler. `task.md` is what they were asked. So a program can be wrong, or
older than the guide. When its turn comes:

1. Bring it up to the guide of today. Note where it was wrong: that may be a hint that the guide is unclear.
2. Work through the examples in its task by hand, and make them tests of the suite.
3. Build what it needs. If it wants something that the guide does not have, that is a question for Bob.
4. It is done when it runs natively and in the evaluator, its tests pass, and somebody else has tried to break it.
