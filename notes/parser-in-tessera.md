# The parser of the compiler, in Tessera (2026-12-28)

`src/parser.ml` as `programs/compiler/src/parser.tes`, with the tree in `syntax.tes` and its text form in `tree.tes` (bn-124). By one agent, not reviewed.
It knew the compiler, had written the lexer before and had just read the OCaml parser. **This was a translation, not a design.** So "right at the first run"
says little about an agent that has only the guide.

**Judgment: a parser can be written in Tessera today, as fast as in OCaml and about as clear, with 13% more lines. The danger that we expected is
real, and the new rule for names removes only half of it:** if a new state is bound to another name and the old one is used on, the compiler says nothing.
And the time to compile the whole compiler will be close to the limit of 2 seconds.

## Numbers

Best of 9 rounds in turn, on a busy machine. Instructions do not depend on that. 4 MB are all our correct `.tes` files, repeated.

| | OCaml | Tessera |
|---|---|---|
| Lines of the parser, all / without empty ones and comments | 840 / 743 | 947 / 784 |
| Characters | 32,900 | 38,900 |
| 4 MB to tokens and a tree | 548 ms, 10.5 G instructions | 475 ms, 9.0 G instructions |
| of it for the tree alone | 255 ms, 4.7 G | 258 ms, 4.5 G |
| Memory | 253 MB | 253 MB |

OCaml is the usual compiler, without flambda.

**Compiling** the program (5 files, 1,480 lines), on one core: `check` 37 ms, up to the text for Cranelift 94 ms, `build` 228 ms. For the lexer alone, 302 lines,
it was 14, 22 and 52 ms. That is about 0.15 ms for each line, so the 7,100 lines of the compiler would take about 1.1 s to build, if it stays in proportion.
More than half of it is Cranelift and linking. Files are compiled one after the other and nothing is kept from the last time. Before the compiler moves over, one
of these has to change.

**The comparison:** `./check tree SEED COUNT`, and `./check library SEED COUNT` for the rules of library files. All 185 `.tes` files, the 270 programs of
`test/refused` and, over several seeds, 54,000 damaged pieces for `tree` and 9,000 for `library` gave the same tree or message. My first pieces were bad: 99% had a mistake,
mostly in the first line. Now most are whole definitions with zero to two changes, and about 30% are correct. `TESSERA_MESSAGES=1` lists which messages
and nodes came up. Three messages that never did are now in the suite, with a file that has every kind of node.

## My mistakes, noted when they happened

**Refused before the first run: three times.**

| Message | Times | Whose fault |
|---|---|---|
| `type Read a ← Result (a, Parser) Mistake`: "expected the end of the line" | 1 | the compiler: it took this for a case. Repaired |
| "Expr and Pattern and Type have these fields; say which one is meant" | 3 | the language, see below |
| a function that I made up: `mapIndexed` twice, `any` of an `Option`, `drop` of a text | 4 | mine; the guide lists what there is |
| "there is no function panic" | 1 | the guide has nothing for "this cannot happen" |
| "there is no case One": an import forgotten | 1 | mine. The message could name `syntax.tes`, which this file uses |

**Found only by the comparison: no mistake of the parser in Tessera.** It found one of the evaluator: 999999999999990.25 lies exactly between two shortest
texts, where native code writes `.3` and the evaluator wrote `.2`. Repaired.

**In small test programs beside it:** `[first, ..]` instead of `[first, .._]` (the second time, I had the same in the lexer's tests), `%`, `1..=n` as a value (not built),
`result` in an `ensures` without naming it, a `for` as the last thing of a function that gives `Unit`.

## An old state, used by mistake

It did not happen to me. That is due to the new rule, `(value, p) ← expr(p)?`: it stands there 148 times, and only 1 place still has two parsers side by side
(`piece`, where the code in a text has a parser of its own).

How bad would it be? I gave the new state another name at each of the 148 places, one at a time, `(value, unused) ← expr(p)?`, so that the old `p` is used on:

- **The compiler accepts all 148.** A new value for an old name has to be used, but a name that is new may stand there for nothing.
- Four files as input show all 148: a wrong message, another tree, or a program that does not end.

So **a name that nobody uses should be refused**, unless it is `_`. Bob said yes the same day (bn-n1g). The same trial again: all 148 are refused, and the 8
places with a plain `p ← …` too, each with the name and its place.

The other gap: in a local function the parser cannot be called `p` again, since that name is taken. It is `q` there, and `p` is still visible, with the old state. 7 lines
have such a `q`.

## What was clumsy

- **State that is no parser.** OCaml reads the fields of a record with a function that changes `base` outside of itself. Here that function has to get
  what was found so far. So there is a second form of `brackets`, a type of its own (`FieldPart`), and the result is sorted apart behind it. The same for the
  sign between cases and the names in a result. Three places in 840 lines, but they took the most thought.
- **`Ok((⟨shape: Or(left, right), at⟩, p))`** stands there about 60 times, where OCaml has `make at (Or (left, right))`. A function for it would need another
  one for each of the three types.
- **`if accept p "," then`** becomes two lines, `(more, p) ← accept(p, ",")` and the `if`.
- **An early end.** A check in the middle, `if bad then error …;` in OCaml, puts the rest of the function into an `else`. `okIf(good, mistake)?` avoids that, but
  makes the text of the message each time, also when all is well. In code that runs for each token I did not use it.
- `⟨shape: In(left, all), at⟩` needs `found: Expr ←`, although only `Expr` can hold an `In`: the compiler looks at the names of the fields, not at what is in them.
- Tokens and expressions both want `Int`, `Text`, `Format`. The tree has `Whole`, `Quote`, `Filled` instead, which nobody would choose.

What was better than in OCaml: patterns with alternatives and guards, `match` on three tokens at once, f-texts for messages, and no `raise` that comes from
anywhere: each function says that it can fail.

## What the guide did not say

1. What to write where something cannot happen. I gave a message that nobody will ever see. Since bn-19l there is `impossible("why")`.
2. That `..` in a pattern needs a name or `_`. The message, "expected a pattern, found ]", does not say it either.
3. That a name bound again inside of a block has its old value behind it. The compiler refuses to use it there since bn-2kj; the guide does not say so.
4. That the values handed to `okIf` and `okOr` are worked out in any case.
