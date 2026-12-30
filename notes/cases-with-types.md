# A case is made with its type in front

Bob, 2026-12-29. Built in both checkers, with all `.tes` files, tests and the guide rewritten.

**Made:** `Edge.Skip`, `Node.Constant(0)`, `map(xs, Edge.Constant)`; `syntax.Shape.Call(…)` for another file, `Shape.Call(…)` after `use self.syntax (Shape)`. Without a type:
`Some None Ok Err`, and the only case of a type with the same name, `UserId(7)` or `ids.UserId(7)`.

**In a pattern:** `Skip → …`, `Constant(n) → …`, also for a type of another file. What makes the case is accepted too: `Edge.Skip → …`. If two errors of
`Result a (A | B)` have a case of the same name, the type is needed: `Err(A.Bad) → …`.

**What follows**

- Two types of a file can have cases of the same name. `Token.Name` and `Node.Name` need no `TextIs` or `FunctionOf` any more.
- `use` brings a type and no cases. `IOError.NotFound` needs no `use std.fs`; the cases of `IOError` have lost their `fs.` and `io.`.
- A type of one's own with the name of one in the library hides that one with its cases: beside `type Edge ← Near | Far` there is no `Edge.Skip`. Who needs both
  renames one, or gives the library's another name in a file of its own: `pub type Border a ← Edge a`, and then `Border.Skip`.

**A pattern for a value whose type is not known yet**, as in `x ↦ match x`. Before: the name alone decided, one's own before the library's. Now: the same if only one type that
the file can name has this case, one's own before the library's; else `the type of this value is not known here; write Node.End or Token.End`. None of our
programs and tests has such a pattern: the first argument of `map` and the like tells the type.

**Messages**

- `write Edge.Skip or Side.Skip: a case is made with its type in front`; only the one that fits if the wanted type is known.
- `Side has no case Far; its cases are Skip and Other`, for a pattern and for `Side.Far`; at most twelve.
- `write Call: the type of this value is known here`, for `syntax.Call` in a pattern.
- `Shape.Circle holds something; write it behind that in brackets: Shape.Circle(…)`. `Token is a type; its cases are Name and End`. `Open is a case: write 'use self.money (Door)' and then Door.Open`.

**What changes.** OCaml: `scope.ml` (`find_case`, `find_case_in_pattern`; the table of cases is gone), `patterns.ml`, and `use` in `declarations.ml`. Tessera: `cases.tes`,
`patterns.tes`, `declarations.tes`. Both parsers stay.

**The script**, `bench/with_types.ml`: reads names from the parsed program and looks them up in the compiler's tables of types. It does not use the checked bodies, so it also
rewrites the programs with mistakes in `test/refused/`, and moves the columns of their messages. By hand: programs inside of `test/*.ml`, 18 blocks of the guide that did not compile
by themselves, its text. Running it again after a merge does only what is new.

**What it costs**

| | gets a type | `Some None Ok Err` | file taken out of a pattern | size |
|---|---|---|---|---|
| compiler in Tessera | 555 | 868 | 374 | +0.6% |
| birds, scores, tickets, stock, money | 40 | 101 | 1 | |

Checking takes as long as before (0.4% fewer instructions). Six programs, the compiler in Tessera among them, build to the same bytes as before.

**What speaks against it**

1. It repeats what stands beside it: `⟨priority: Priority.High, state: State.OnHold⟩`, `ticket.state ≠ State.Closed`. Tickets has most of these.
2. `type Money ← Cents(I64)` writes `Money.Cents` in each line of arithmetic, though it has only one case. The guide shows `type Cents ← Cents(I64)`.
3. A second case for `UserId` changes every line that makes one. Each gets its message.
4. What a program prints of a value is not what one writes, see below.

**What is printed.** `f"{level}"`, `show` and JSON are `Skip`, or the word of `Open as "open"`: they are the output of a program. What Tessera says about a value has the type and
no word, `State.Open`, since people copy it into a test: `got …, expected …`, `with k = …`, `but why = …`, `tessera compare`, and the comparisons that `tessera places` quotes. A look of
one's own stays as it is, `2.50`. The type stands there without its file. A commit of its own: Bob may want it otherwise.

**A dot in patterns** (`.Skip`): open, Bob decides. Nothing here depends on it. A capital letter already tells a case from a new name.
