# Hints of `tessera check`

There are four: a call may break what a function requires (most of this note), a new state is dropped (the last part), a signature allows an effect that the
function does not use, and nothing tries whether a type's `parse` reads what its look writes, though a table with it is written (bn-1l3a). That one only stands where `toCsv` is called: a
program that only reads tables may throw away what it likes. The hint has the whole property, to be copied (`untried` in `src/csv.ml`).

The third (bn-2nic, Bob, 2026-12-30) was a mistake until then. `uses` is an upper bound: a function that needs less must not force all its callers to change, so callers
go by the signature. A caller that has the effect only because the called function says it gets no hint; functions that call each other do, if none of them needs it (`is_unused` in `src/effects.ml`).

# A `requires` that may not hold (bn-3tz)

`tessera check` names each call for which it cannot prove what the called function requires (`src/proven.ml`). One line for each condition with all its
places, ten lines at most, and at the end one usual repair (`src/hints.ml`). The program compiles all the same, and **every `requires` and `ensures` is still checked when it runs**: no check of these is left out because of a proof. (Lengths and limits in types are refused if they are not proven, and not checked again.) Measured on 2026-12-29.

## Which ones it shows
Those that are new since the last commit; of the others the number, and `--all` shows them. A hint is an older one if the program of the last commit has
the same hint at the same place of a definition with the same text. That program is checked for it, since a call also loses its proof when
another function promises less. Without git, without a commit, or if that program does not compile, all are shown. git is only asked if there are
hints: 5 ms more for 80 lines.

## What it can prove
It goes through each function from top to bottom with what is known: its own `requires` and `validates`, `if`, guards, patterns and the arms before,
what called functions `ensures`, and what an earlier call has checked. Whole numbers and lengths are sums of unknown ones, and a
condition has to follow from up to six known comparisons added up; a limit of one number, as in `length(a) ≥ 0`, does not count among the six. One that holds only if something else is false counts if that can be shown, too. It knows `//`, `modulo`, `min`, `max`, `abs`, the length after `map`, `take`, `drop`, …,
the index of `enumerate`, groups of `groupBy`, and `insert` into a `Dict`. Everything else counts only in the same words: `isSorted(xs)`.

**Lines about something else change nothing** (bn-221). Until 2026-12-29 every fact cost steps of one common supply, so a proof could get lost behind
40 lines that had nothing to do with it. Now a proof starts at the question and looks only at facts that share a number with what is left of it, short
proofs first, and each question has its own 20,000 steps for each of four tries. If they are used up, the hint says so: `need requires n > 0, which is too much to work out`.
`./check steady SEED COUNT` puts other lines and definitions into random programs, changes names and the order of the definitions, and wants the same answers: none of
73,000 differed. The twenty examples of `lengths-design.md` keep theirs behind 320 other lines each.

What it does not see: something about every item (`all(parts, …)`, `value ≤ max(values)`), products of two unknown numbers beyond their sign, squares of an `F64`,
what a `fold` keeps, and what the body of another function does without saying it in `ensures`.

Not there, since the language is not there yet: `assert` in the middle of a function and `requires` below a record type. For each of them `proven.ml` needs a few lines when it is built.

**Lengths and limits in types** (bn-221) go the same way: `src/sizes.ml` makes a `requires` or an `ensures` of each, marked with `limit`. They give no hint: what is not
proven is refused, for every command and not only for `check` (`Proven.calls ~on_limit`). So the same condition is a hint behind `requires` and a mistake in a type.
Those of fields and cases (`src/rules.ml`, bn-98bo) are asked where a value is made, and known of every value that is there: with
`type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩`, `zip(t.names, t.ages)` gives no hint any more.

## Is it true?
`./check proven SEED COUNT` makes random programs and runs them in the evaluator: a call that is said to be proven must not stop there. 8 programs run
with each `./check`, and 200 with each `./land` that changes `src/`, `programs/compiler/` or `lib/`.

**The first version was wrong**, and this note said "none wrong" after 10,000 programs: they never had the form that matters. If `half` requires `n ≥ 1`
and ensures `h < n`, then behind `if n > 0 ∧ half(n) > 3 then … else needs(n)` nobody knows whether `half` was called, but what it ensures counted all the
same, and `needs(n)` was said to be proven. The review found that. Two more of this kind came out when its repair was read:

- the same, one step later: in `remainder(k, half(n))` it follows by arithmetic that the result is at least 0, and with that `half(n)` counted as called;
- an `ensures` about an `Err` that a `?` had handed on, looked at as if the end of the body had been reached.

Now the random programs have all three forms. In 4,000 of them the first version makes 793 false statements, with the repair of the review 575, and today
none; nor in 30,000 others with 856,000 conditions, 418,000 proven. Another generator, by the reviewer, finds none in 148,000 calls. That is no proof: a form that
neither makes can still be wrong. Since bn-221 they also have lengths that were promised (`requires length(xs) = length(ys)`) with what went wrong in the first
compiler: two branches of different lengths, a loop whose state is filtered, a function that calls itself. And a third of them has large numbers: the first version of bn-221, and the one before it, multiplied sums until they did not fit
into 64 bits, and "proved" `0 ≤ ms - 5400000000000` that way. The review found that; none of 28,000 programs without such numbers had shown it. Today none is wrong in
24,000 programs with 588,000 proven conditions, nor in 62,000 proven ones of the reviewer's generator with numbers around 2²⁰, 2⁴⁰ and 2⁶⁰. So no check may be left out of a built program because of this.

## What it costs
4 ms for the compiler in Tessera (39 M instructions of 928 M), since functions that call nothing with a `requires` are skipped; 15 ms if something were asked in every
function. 20,000 lines with 8,000 questions: 0.18 s. A function of 800 lines that each ask one: 0.4 G instructions, before bn-221 9.7 G with 9 of the 800 proven.
The most expensive question in 3,000 random programs took 2 ms. The worst known, all made up: 5 ms each for 400 questions about the length of 400 arrays put together, 4 ms
each for questions about a table of 6,000 calculated items. Of an array with more than 100 items nothing is learned from the items, unless one stands in a question.

## How many hints
`./check calls [--list] FILES`. Calls in tests are not counted: the test runs them.

| | conditions at calls | proven | hints |
|---|---|---|---|
| `programs/` with the compiler in Tessera | 2 | 2 | 0 |
| `notes/attack-*` | 0 | 0 | 0 |
| `test/` | 25 | 10 | 15, many of them made to stop |
| ten new programs, 818 lines, own functions | 162 | 109 | 53 |
| the same, functions of the library | 12 | 11 | 1 |
| the ten after 12 more lines of `ensures` and `requires` | 175 | 135 | 40 |

The ten stand in `hints/programs/`, the changed ones in `hints/repaired/`. The agent that built this wrote them, before it had looked at what the compiler could prove; ranges as
values had to be replaced by a helper. The prover was then improved with them in view (from 112 to 120 of 174), so for other programs it may find a little less.

Changed later on 2026-12-29, after these numbers were measured (bn-41k, bn-2oa): `isSorted` in `04_search.tes` uses `pairs(xs)` in place
of `zip(xs, drop(xs, 1))`, since `zip` requires equal lengths now, and `mean` in `08_histogram.tes` says `F64.from(length(xs))`.

## The 54 hints
None is a mistake: 600 random inputs for each program never stopped at one. How to get rid of them:

| | | does the code get clearer? |
|---|---|---|
| 14 | one line of `ensures` or `requires` at another function | yes |
| 5 | ranges as values: `map(1..=12, …)` | yes; done in `hints/repaired/` since they are built (bn-2wn) |
| 11 | a rule on a type: marks that are not empty, minutes above 0 | yes; it can be written now: `Array Mark [1..]`, `I64[1..]` (bn-98bo) |
| 3 | lengths in the type of a grid | yes, once they are built |
| 21 | only a check that never fails, or a type of its own | mostly no: `sqrt` of a sum of squares, a value and its maximum, a sorted list in a `fold` |

## What a hint finds
Measured with the first version; the counts above are the same for both.
125 small changes to the ten programs (a comparison, a 1, a check left out), each with `tessera test --all`:

| | |
|---|---|
| 49 | `tessera test` fails |
| 12 | give a new hint: 3 fail in `tessera test`, too, 6 are a note there, and **3 only the hint tells** |

These three stop the program for bad input: `from > length(grid)` instead of `≥`, twice, and a missing `guard 0 ≤ percent ≤ 100 else …`. All three guard against input.

## Places in an array

`xs[i]` gives no hint, so `update(xs, i, f)` and `swap(xs, i, j)` give none either (bn-1b5): `Proven.is_place` sees that a condition of a function **of the
library** is just `0 ≤ i < length(xs)` of two parameters. The form decides, there is no list of names; the next such function needs only this line. The
condition is still checked when the program runs, with the line of the caller, a call that is certain to break it is refused, and behind the call it is known.
The same line in a function of a program gives hints as before, since somebody wrote it there on purpose. A place that is surely none, `update(xs, length(xs), f)`,
does give one.

**Equally long rows** are treated the same way: a condition of the library that is an `all(…)`. The prover can carry it from an `ensures` or a `requires` in the
same words. But a grid is a parameter or comes out of a `fold`, where nothing is known of it, so nearly every call of `gridStencil` had a hint. Lengths in types will cover it (bn-221).

# A new state is dropped, and the old one is used (bn-2d3)

```
(token, _) ← next(state)
parse(state)

main.tes:10:3: next gets state and gives back a new State, dropped with _; line 11 still uses the old state
  write new in place of _, and use new; if you mean the old one: token ← next(…).0
```

The program compiles, and both states have the same type, so nothing else says it. `src/dropped.ml` finds it, in bindings, `Ok(_)`, `Some((x, _))`, `_ ← f(state)`
and behind `is`: a part of the result of a call is `_`, a value of the same type went into this call, and that value, a part of it or the record around it stands
further on. It is a hint and no error (decided by Bob), and like the others it shows only if it is new since the last commit.

**Which types count:** only those that the program declares, records and cases. With `I64`, `String` or an array it would be noise: `(first, _) ← split(text)`.
So a state that is a plain `I64`, an `Array Token` or a `Dict` is not seen.

**What it advises** depends on the type of the result, so that it compiles: `test/advised.txt` has 24 programs, and the test does what the hint says to each and checks
the program again. "I mean the old one" needs nothing new in the language: `token ← next(state).0` for a tuple, `.token` for a record, `Some(found) → …` with `found.0`
for what is in an `Option` or `Result`. A bare `Ok(_)` has no such advice: `Ok(new) → new.item` is better anyway, since that is the one that was checked. Nor has a pattern
that asks for a certain value, `Some((Comma, _))`. After a commit the hint is only counted.

**What gives no hint:** another part of the same type has a name (that may be the new state); `Err(_)`, which gives the old state back; `Some(_)`, which only asks whether
there is one; a call whose argument is worked out of the state and is something else (`add(users, nameOf(user))`); a part of a tree (`look(ty) is List(_)`); two calls side by
side (`match (look(a), look(b))`); tests; a result that got a name first (`found ← put(state)`, then `match found`).

## False alarms that are known
The review wrote 24 short programs in which the old state is meant, 22 of them compile. 18 had a hint at first, now 8 have one. To look at again when agents write programs:

| | |
|---|---|
| a parser looks which token is next, and another function reads it from the old state | `Some((Word(_), _)) → match item(state)` |
| the better one of two moves, both from the same game | `(one, _) ← takeFirst(game)`, `(two, _) ← takeLast(game)` |
| a dice thrown twice from the same seed, to see that it gives the same | `(a, _) ← roll(dice)`, `(b, _) ← roll(dice)` |
| an order is checked, and then the one that came is used | `Ok(_) → … order.item` |
| a field that `next` never changes | `(n, _) ← next(state)`, then `state.text` |
| a message says in which line the parser was | `Some((_, _)) → Err(f"line {state.line}: …")` |
| is there enough on the account? | `Ok(_) → f"{a.owner} can pay"` |
| has a step changed anything? then something about the old one | `(changed, _) ← step(grid)`, then `grid.cells` |

## Measured on 2026-12-29

| | |
|---|---|
| all `.tes` files here and in `agent-tasks` without `arrays`: 217 that compile | 0 hints |
| the new state replaced by `_` in 380 places of them that still compile | 367 give a hint |
| the compiler in Tessera, 294 kB: `check` for the first time | 826 → 832 M instructions |
| the same with what is kept | 158 M, as before |

`agent-tasks/large` has no programs in Tessera, only a list of failures. Nearly all planted places are in the compiler in Tessera, which hands on its state in
one style, so they say little about other styles. `./check dropped FILES` counts again.

The other half of the idea, a part that was copied out (`store ← state.store`) and is used after its whole is new, was left out: 1 place, a false alarm.
