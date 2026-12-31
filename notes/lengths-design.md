# Lengths in types and numbers with limits (bn-2c6)

A proposal of 2026-12-29. Steps 1 and 2 are built (bn-221, bn-98bo); what turned out otherwise stands in points 10 to 12. "Run" means tried with a prototype: `proven.ml`, asking also at every `xs[i]`.

**The core.** A length or limit in a type is a short way to write a promise that `requires` and `ensures` can state already:

| in the signature | means |
|---|---|
| `dot(a: Array F64 [n], b: Array F64 [n])` | `requires length(b) = length(a)` |
| `→ Array F64 [n + 1]` | `ensures length(result) = length(a) + 1` |
| `i: I64[0..<n]` | `requires 0 ≤ i < n` |

The type checker stays as it is and sees only `Array F64` and `I64`. A second pass goes to each place where a value meets a written type (argument, result, field, binding)
and asks `proven.ml` whether length and limit fit. An unknown length needs no variable: values never change, so the length of `x` is always called `length(x)`.
An `I64[0..<n]` is also an `I64[0..<n + 1]`; `I64[0..<0]` has no value. `type Index [n] ← I64[0..<n]` is a plain definition in the library.
**Equal lengths do not mean the same things:** `revenue(sales, discounts)` with `[100, 100]` and `[100]` passes.

## 1. If something cannot be proven

Counted in 20 programs: the compiler in Tessera (5,286 lines), the ten of `hints/programs/`, nine others. Five do not compile yet and were read by hand.

| | places | proven today (run) | with lengths and limits written down |
|---|---|---|---|
| `xs[i]` | 71, and 9 by hand | 26 of 71 | about 60 of 80 (by reading) |
| `zip` | 13 | 7 | 8 (run); the others are equal only by custom |
| `take`, `sqrt`, … | 33 | 30 | 30 |
| own `requires` | 169 | 116 | in the ten programs 21 of 54 hints stay (`hints.md`) |
| `xs + ys` | 0 | – | – |

Promises move work to the callers: nine better signatures in the compiler proved 7 more `xs[i]` and asked 43 new questions, 11 of them open (run). So not everything can be strict.

| my recommendation | cannot be told | surely wrong |
|---|---|---|
| length or limit in a type | **refused**, with the comparison to write | refused |
| `requires`, also of `zip` and `xs + ys` | hint, checked when it runs (as decided) | refused |
| `xs[i]` | nothing said, checked when it runs | refused |

Types are stricter because they also stand inside: checking an `Array Day` costs a loop, and a `Day → Day` cannot be checked at all. An agent chooses the strength by the word it writes.
The price where limits are used everywhere: about two `guard … else impossible("…")` for 80 lines.

## 2. What is proven

Sums `c + c₁·t₁ + c₂·t₂ …` of whole numbers, where `c` is written out and `t` is a name, a field, a `length(…)` or a call of a pure function, compared with `=`, `<`, `≤`. Known are the signature,
`if`, `guard`, `match`, what a call that surely ran promises, and a table for the library. `//`, `modulo`, `min` and `max` give two comparisons each. Up to six known comparisons are added up.
No products of unknown numbers, nothing about all items, no predicates of one's own, no solver. Twenty examples, all run; `same(a, b)` requires equal lengths:

| known | proven | | not proven | why, and what to write |
|---|---|---|---|---|
| `0 ≤ i < length(xs)` | `xs[i]` | | `same(xs, drop(xs, 1))` | wrong, unless empty |
| `¬isEmpty(xs)` | `xs[0]` | | `cells[r × columns + c]` | a product; `grid[r][c]` |
| `1 ≤ i < length(xs)` | `xs[i - 1]` | | `same(a, b)` behind `length(a) = length(b) ∨ force` | `∨` tells nothing |
| `0 ≤ low ≤ high < length(xs)` | `xs[(low + high) // 2]` | | `ys[i]` in `fold(xs, 0, (i, x) ↦ …)` | what a loop keeps; `enumerate` |
| `length(xs) ≥ 1` | `xs[modulo(k, length(xs))]` | | `xs[i]` behind `i × i < length(xs)` | a square; compare `i` |
| `length(xs) = 3 × k`, `0 ≤ i < k` | `xs[3 × i + 2]` | | | |
| `length(ys) = length(xs) + 1`, `0 ≤ i < length(xs)` | `ys[i]` | | | |
| `0 ≤ i ≤ length(xs)` | `if i = length(xs) then 0 else xs[i] + again(xs, i + 1)` | | | |
| `xs`, `ys` equally long | `map(enumerate(xs), ((i, x)) ↦ x × ys[i])` | | | |
| `a` as long as `b`, `b` as `c` | `same(a, c)` | | | |
| `0 ≤ n ≤ length(xs)` | `same([..take(xs, n), ..drop(xs, n)], xs)` | | | |
| nothing | `same(xs, map(xs, f))`, `same([..xs, 1], [1, ..xs])`, `same(if big then map(xs, f) else xs, xs)`, and `same(some, sort(some))` with `some ← filter(xs, f)` | | | |

**One core for both.** `proven.ml` has the arithmetic; it lacks facts and questions from types, and facts about each item.
**A mistake in it, found here:** 40 lines such as `a ← need(max(j, 7))` used up all its steps. Then not even the function's own `requires` counted: 15 false hints. As refusals that would be a disaster;
the old compiler had verdicts that depended on the size of a program (bn-21ifr). Repair attached: ten lines and a test, `./check` passes on main. The rule for refusals: each question has its own steps,
and lines about something else change no verdict. All examples above should be tested behind 320 such lines.

**Kept true** as today by random programs against the evaluator, which has to check every written length and limit, inside arrays too. They need the forms that went wrong in the old compiler: an `if` whose
branches differ in length (bn-143g0), a loop that filters its state (bn-1xn3u), a function that calls itself (bn-3jq2a). **Built programs do not check lengths and limits in types again** (bn-u44u, see point 10); every `xs[i]` is still checked, so a wrong proof never costs memory.

## 3. Overflow

No limit is needed. Proofs count without bounds, and arithmetic that does not fit stops, so a number that exists is exact. "Below 2³²" is also no longer true: a range is an array that is not stored, and
`length(0..<9000000000000)` is 9000000000000 (run). Behind `i < length(xs)`, `i + 1` always fits; the sum of two lengths may stop, like any sum. An `[m + n]` in a type is never calculated.

## 4. Lengths of results

```tessera
type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩
read(text: String) → Result (Table [_]) Mistake          # some length, the same in both columns
older(t: Table [n]) → Table [n] ← ⟨names: t.names, ages: t.ages + 1⟩
adults(t: Table [_]) → Table [_] ←
  keep ← filter(0..<length(t.names), i ↦ t.ages[i] ≥ 18)
  ⟨names: map(keep, i ↦ t.names[i]), ages: map(keep, i ↦ t.ages[i])⟩    # both length(keep)
```

- `_` is some length, a new one at each place, but the same everywhere within one `Table [_]`. `Array a` means `Array a [_]`, and so `filter → Array a`.
- Nobody names or unpacks it: behind `t ← read(text)?` both columns have `length(t.names)`. Futhark writes `?[k].[k]a` and refused pairs with a length inside; Dex packs the length beside the table, and its
  own prelude goes around that with `unsafe_from_ordinal`.
- A name comes from a parameter: an array's length, a number handed over (`zeros(n: I64)`), or the `[n]` of a type. One that stands only in the result is refused: a slip, `[m]` for `[n]`, would quietly mean "some length".
- Two branches, or two places of one type variable, keep a length only if both have it. The state of a `fold` starts with the length of its first value; if the function does not keep it, it becomes `_` and the function is looked at once more, never a third time.

It gets ugly where a length would stand inside a type that is everywhere, as in point 5.

## 5. Arrays that grow

One writes nothing, as today: the state of `fold(xs, [], (all, x) ↦ [..all, x])` is an `Array a [_]`. A `Table [_]` can grow by `⟨names: [..t.names, a], ages: [..t.ages, b]⟩` (run). The compiler's table could say
`fresh(store: Store [n]) → (I64[0..<n + 1], Store [n + 1])`, and older numbers would stay good. But then `Unknown(u)`, every `Type` and most signatures would carry `[n]`. Advice: do not; its three `slots[u]` stay checked.

## 6. Checking time

| with prototype and repair | instructions |
|---|---|
| compiler in Tessera: without proofs / with / asking in every function | 758 M / 827 M / 1,014 M |
| made up, 20,000 lines, 12,000 questions: without / with | 2,685 M / 4,710 M |
| one function of 100 / 800 lines, two questions a line: only the proofs | 456 M / 6,597 M |

48,000 to 101,000 instructions a line, evenly from 2,500 to 20,000 lines. **100,000 lines: 5 to 10 G, 0.5 to 1 s on one core here**, beside about 14 G for the rest of the check. Looking into items and function types is not in it; twice as much is a guess.
A caller needs only signatures. Today it is proven again when the text of a used file changed; that should be when its signatures did.

## 7. Messages

```
dot wants two arrays of the same length; nothing says that prices (line 3) and amounts (line 4) are equally long
  → guard length(prices) = length(amounts) else Err(...)
Table wants names and ages of the same length; each filter keeps a length of its own
  → keep ← filter(0..<length(names), i ↦ ...), then map(keep, i ↦ names[i]) for each column
nextDay wants a Day, 1 to 7; day + 1 is 2 to 8
  → modulo(day, 7) + 1, or Day.from(day + 1) for an Option Day
```

`(accounts[].address)[i]` is the address of account `i`; `accounts[].address[i]` is item `i` of every address. If `address` is a `String`, the second is refused today; the message should propose `accounts[i].address`.
If it is an `Array String`, **both are an `Array String`, and no length tells them apart**. A hint could: `i` is known to be good for `accounts`, but not for each address.

## 8. Steps

| | useful for | lines, a guess: OCaml / tests |
|---|---|---|
| 0. Repair of `proven.ml` | hints today | done: 10 / 50 |
| **1. First:** `[n]`, `[n + 1]`, `[3]`, `[_]`, `I64[1..=9]`, `type Day` directly at parameters and results; deeper inside "not built yet". `[1, 2] + [1, 2, 3]` is refused (a hint today) | 4 `xs[i]` in `sales`; 14 hints that want an `ensures` | 350 / 250 |
| 2. Fields, `type Table [n]`, `type Index [n]`; JSON checks limits when it reads | 11 hints that want a rule on a type | done (bn-98bo): 1,000 / 900 |
| 3. Inside `Array`, `Option`, `Result`, `Dict`, `Set` and tuples | `Array Day`, `Option (Index [n])` | done at parameters and results: point 15. Grids only when a real program asks; function types and type variables never |
| 4. Leave out checks in built programs | done for lengths and limits in types (bn-u44u). For `requires` and `xs[i]` only if a profile asks for it, with its own review | – |

The compiler in Tessera has no prover and needs one to refuse the same programs: about 700 lines.
**In the guide:** `+ - × ÷` want lengths "known to the compiler" → a hint if it cannot tell. "`n + 1` is an `I64` again" → it fits where it is known to be within the limits. New: the three strengths of point 1, `_` in a `Table [_]`, names only in results, `revenue`.

## 9. Questions for Bob

1. **Types refuse, `requires` hints, `xs[i]` is silent?** `dot(prices, amounts)` with two columns of a file is refused until a `guard` compares them. My answer: yes.
2. **May a length have a limit, `Either(Array Pattern [1..])` for "never empty"?** 10 of the compiler's 42 open `xs[i]` are `parts[0]` of such an array. My answer: yes, it is the same question to the core.
3. **May a name stand only in the result, `split(xs: Array a) → (Array a [k], Array a [k])`?** My answer: no. A record type or `ensures` says it, and allowing it later breaks nothing.
4. **Does the compiler in Tessera get the prover at once?** My answer: after step 2, when the rules have settled. Until then it accepts more than the one in OCaml.

## 10. What step 1 became (bn-221)

Built: `[n]`, `[n + 1]`, `[2 × n]`, `[m + n]`, `[3]`, `[_]`, `[1..]`, `[1..=3]`, `I64[1..=9]`, `I64[0..<n]`, `I64[0..]` and `type Day ← I64[1..=7]`, directly at parameters and results.
"Not built yet", each with a message: `[m, n]`, `type Table [n]`, sizes in a field, a case, a tuple, an `Option`, an `Array`, a function type, at a binding, at a local function and
behind the `for` of a property, and `Day.from`. The compiler in Tessera says it for all of them.

What the note did not say:

- **A number that is the length of the result is `0..` by that.** `zeros(n: I64) → Array F64 [n]` stands in the guide, but for -1 there is no such array. So the caller has to prove `0 ≤ n`.
  Only for `[n]` alone: in `rest(total: I64, used: I64) → Array I64 [total - used]` neither of the two is a length.
- **"Surely wrong" means what the call itself shows** (`src/promises.ml`): `[1, 2] + [1, 2, 3]`, `[1, 2][5]`, `xs[-1]`, `xs[length(xs)]`, grids that are written out. `xs[i]` behind `i < 0` is not
  refused, and `need(n)` there is a hint as before: every command would have to prove all calls then, also in programs without lengths.
- **Nothing is asked in code that cannot be reached**, as behind `a > a`: everything is true there.
- **A proof hangs on the signatures of other files**, also of functions without `pub`, and not on their bodies. Else a body in a file that all use asks for everything again: 2,799 M instead of
  193 M in 20 files with 1,000 lines each.
- **A built program does not check what is proven** (bn-u44u, 2026-12-29). At first it did, and `step(xs: Array I64 [n]) → Array I64 [n]` cost more than time: to compare the lengths at the end,
  the old array had to stay, so a loop with `update` made 1,000 copies instead of none. No check of a length or limit remains anywhere: a call, a function handed on as a value and each end of a
  function are all proven or refused; `main`, whose callers nobody sees, may have none. A function that calls itself takes its own promise for true, but only behind a call that has come back.
  With and without lengths in its types a program is the same code. The evaluator goes on checking all of them, for the random programs; there `2 × n` counts as good if it is no I64
  while a program runs. `tessera test` does not try such inputs.
- A test and a property are functions as well: what an `assert` says is known behind it. In a property the advice is an `if`, since an `assert` that is wrong there is a failure.
- What `if xs = ys then` says about lengths is not known. Compare the lengths.
- Two numbers from 10¹² on say nothing about each other: `if n > 3000000000000 then next(n - 1000000000000)` is refused if `next` wants `I64[0..]`.

| instructions, 2026-12-29 | without | with |
|---|---|---|
| `check` of a program without lengths, compiler before and with this: the smallest / birds / the compiler in Tessera | 2.25 / 9.64 / 744.8 M | 2.29 / 9.71 / 737.6 M |
| 20,000 lines, 12,000 questions; the note had 2,685 M and 4,710 M | 1,889 M | 3,940 M |
| the same in 20 files, one function edited | 334 M | 402 M |

The first line is 1.8 %, 0.7 % and -1 %. For the smallest program that is the start of a larger command, not the check. The last one is cheaper since the value of a whole body is worked out
only for an `ensures` now. A question costs about 170,000 instructions, 12,000 of them 0.2 s.

## 11. What step 2 became (bn-98bo)

Built: all sizes of step 1 in a field and in a part of a case; `type Table [n]` with one length; `Table [n]`, `Table [2 × n]` and `Table [_]` at parameters, results, fields and
parts; second names with a length, `type Row [n] ← Array I64 [n]`; `Index [n]` in the library. `Table` alone means `Table [_]`, and `[_]` may stand anywhere, since it says nothing
that has to be proven: `Result (Table [_]) Mistake`, `Array (Table [_])`.
"Not built yet", each with a message: two lengths, `type Grid [m, n]`; a length of a type with cases; `Array Day`, `Option Day`, `Array (Table [3])`; `Day.from`. An
`Array Person` works, because the rule belongs to `Person`.

- **The rule is part of the type, not of a place.** `src/rules.ml` makes conditions of it. `proven.ml` asks them where a record or a case is written out, also in a constant, a default
  and a test, and knows them of every other value of the type that really is there: a parameter, a field, an item, what a call gave back. So nothing else had to be taught
  about loops, `Option`, `Dict` or lambdas, and what `fold` and `map` give back keeps its rule by itself.
- **"Really is there" matters.** `type Never ← ⟨x: I64[5..=2]⟩` has no value. If its rule counted for `e` in `if e is Some(never) ∧ …`, everything would be proven behind the `else`.
- **What looks the same is not always the same value.** `proven.ml` takes two expressions for one value if they do the same with the same. The review found that types were missing
  there: `map([text], Small.fromJson)` and `map([text], Free.fromJson)` counted as one, and a value that breaks its rule got into a built program. The whole class was larger: the
  text of `97` and of `'a'`, a type with a text, an order or a `0` of its own behind a generic function, types of two files with the same name, and `ensures` of a generic
  function, where its `a` stood for one type at all calls: 11 of 22 such pairs were accepted. Now the types stand in the key itself, in one place (`types_of` and `same`), and a new
  form has them without anybody thinking of it. `test/refused/alike.txt` has the pairs. The random programs make such pairs too: without the types, 31 of 400 programs find it.
- **A field that is a number may stand in the brackets of the others:** `type Span ← ⟨low: I64, high: I64[low..]⟩`. In `type Counted [n] ← ⟨n: I64, items: Array I64 [n]⟩` it is
  the length of the type. In a case the parts have no names, so only numbers stand there.
- JSON compares before it makes the value, and names the field, the type and what the names in it are: `ages: expected Array I64 [n], found the length 1, and n is 2`. `2 × k` for a `k` that
  is too large is an `Err` as well and no stop. Nothing else in a built program looks at a rule: with and without the brackets it is the same code (`test/files/proven_lengths.tes`).
- Random values are drawn so that they fit: the length of the type first, then what the other fields need. Of the first properties written for it, one passed because a case with
  `Array I64 [2..=3]` was never drawn at all. So the tests ask for each case by a property that fails.
- **What comes from something with an effect is equal to nothing but itself.** That too is decided in one place, `same`: a call of a function with `uses`, and one that gets a function
  which is not surely quiet, is another value each time that it stands somewhere. A function that comes from outside, as a parameter or in a field, a case or an array of one, is
  never quiet. The function itself is a value like any other, so `r.size` beside `r.read` is one number. A second review found two such pairs, trying it with parameters, fields and
  cases nine more: `test/refused/effects_twice.txt`. `0.0` and `-0.0` are equal, but two values, since their texts differ.
  The look of a type, its operators and its `toJson` may call no function that the value holds (bn-2yvy, `given` in `src/effects.ml`), so `f"{r}"` twice is one text, also in a
  generic function that knows nothing of the type of `r`. If `where size(a) → I64` is built one day, it has to say as well that `size` has no effects.
- Values that fail together get smaller together: the same item goes from all columns.
- Trees that say how many branches they have, `type Tree [n] ← ⟨kids: Array Tree [n], …⟩`, are drawn as short as their type allows once their size is used up. Before, drawing did not
  end. A type whose every value surely holds another one, also by `[n + 1]`, has no value, and the property says so.

| instructions, 2026-12-29 | before | with this |
|---|---|---|
| `check` of a program without such types: the smallest / birds / the compiler in Tessera, with nothing kept | 8.42 / 9.81 / 445.8 M | 8.50 / 9.91 / 449.8 M |
| 16,000 lines, in which every function makes a value of a `Table [n]` with a limit in it: without the brackets / with them | – | 3,430 / 6,963 M |
| `./check` after an edit | 23.3 G | 25.0 G |

## 12. What an item is, and what a loop keeps (bn-1vxh)

Point 2 left out everything about items and loops. Of 47 small functions that a reviewer wrote with true lengths and limits, 16 were refused for that reason, now 4 (6 more have
mistakes of another kind). Of 12 programs of the kind that people write it was four, now none. `proven.ml` has two more questions, and neither knows a special case:

- **`any_item`: what is an item of this array?** For `map(ys, f)` it is `f` of an item of `ys`, worked out from the body of `f`; `zip` takes both from the same place;
  `filter` and `takeWhile` add that `f` is true for it, and `all(xs, f)` behind an `if` says that for `xs`. Two items are only the same if they are from the same place of the same array.
- **`about_loop`: what does it keep?** Worked out as by hand: if the state has the length of the start before a round, has it that behind it? If it is at least 0, is it still?
  Then it is true of the result too, also for one part of a tuple or a record. A `sum` of what is at least 0 is at least 0.
  Only what the function itself requires is known there, and not the `if` around the loop: the same loop can stand somewhere else.
- **A lambda equals only itself** (Bob, 2026-12-30): the same place in the program, with the same values and types from outside. What it does is not compared, so nothing can be forgotten
  there. Before, its value was the last line of its body, and four of the seven wrong proofs that a review found came from that: `x ↦ …` with `guard x > 7 else 1` in the middle and
  a `5` at its end counted as `_ ↦ 5`, and in `y ↦ map(ys, _ ↦ y)` the inner one counted as a `z ↦ z` from outside. A column has no place: `items[].stock`,
  `rows[][0]` and `orders[].items[].price` twice are one array each, since what is read is all that there is to say about them. What is lost, by all that two reviews found:
  - `same(filter(xs, x ↦ x > 0), filter(xs, x ↦ x > 0))`, `e12` in `test/files/examples.tes`: refused or a hint now. With a name for the array or for the function it is proven.
  - `if sum(map(xs, x ↦ x × 2)) > 0 then half(sum(map(xs, y ↦ y × 2)))` in `test/hinted.txt`, the same thing.
  - **A `requires` with a lambda in `any`, `count`, `find` or `sum(map(…))`, of which the caller writes the same condition in front of the call.** That is the usual way to write it, and stays a
    hint. `check` says now what helps: one function with a name in both places. A caller who writes the lambda of an `ensures` again has the same.
  - A gap twice, `count(xs, over(_, 2))`, and a case that is handed on twice, `map(xs, Some)`: the compiler makes a lambda of each.
  - An `all` with some 30 alternatives in its lambda, written twice: too much to work out.

  Of the 354 programs here only `examples.tes` is hit.

  `if all(xs, p ↦ p > 0) then least(xs)`, where `least` requires `all(xs, x ↦ x > 0)`, would have been lost as well. Now `all(xs, f)` is shown for any item, whatever has asked before:
  `p > 5`, a `filter` or a `map` with `max(x, 1)` is enough too.
- Each has its own steps, so other questions in the function still have theirs.

Not proven: products, and `a × 100 // b` behind `a ≤ b`; that a loop stays below something; that `x` in `find(xs, f) is Some(x)` or `filter(xs, f) is [x, ..]` is one of those; what a function of one's own keeps if its signature does not say so. The signature
`cut(xs: Array a, keep: Array I64 [n]) → Array a [n]` says it.
`test/good/obvious.tes` has 29 places that were refused before, `test/refused/obvious.txt` 70 that only look like them. The random programs make such arrays and loops too.
The message names the value and the condition: `nothing says that 2 ≤ n. Give it a name and compare first: n ← …, then guard 2 ≤ n else …`.
It costs 1 % of `check` for the 16,000 lines of point 11, and nothing where no length and no limit is written.

## 13. A test for the whole class: one number, one value (bn-e5i0)

All wrong proofs so far had one cause: `proven.ml` took two expressions for the same value, and they were two. `./check proven` finds that only if a program asks for a limit at just
that pair; a reviewer needed 14,000 accepted functions for 72 finds. `test/one_value.ml` asks for the class itself. The prover hands out what it takes each expression for, the evaluator
writes down its value beside it, for each call of a function or a lambda, and two values for one number are a mistake. Behind the run the prover is asked for the opposite of
what was seen: if `n` was 7 somewhere, `n < 7` must not follow there. That finds wrong facts about a right value, as the limit of another type.

- `./check values`: all programs here, 4,200,000 values compared, in 12 seconds. `./check proven` does it for its random programs, 3,500 values each. `./land` runs both if
  `src/`, `lib/` or the compiler in Tessera has changed. If no limit of a program was refused, one that stops it in the run is a mistake too.
- `./check` runs one_value.txt, which has each kind of wrong proof that there was, and one random program: 0.8 G.
- `./check planted values`: 24 mistakes in `test/planted/one_value.txt`, all wrong proofs of 2026-12-28 to 30 among them, each found by this test alone. A reviewer planted 88 of other kinds. 70 were found as it was, 8 only by
  programs of their own, which are `test/files/rules_of_values.tes` now, and one by nothing at all: the test did not walk behind a `for` with a guard as the compiler does. Now it does.

It found no wrong proof that was not known. It sees only what a test of a program comes to. What stands in `requires` and `ensures` counts as a call of its own, so it is compared
neither with the body nor with the caller. And the rules of types come from the same code for the prover and the evaluator, so a mistake there is none here.

## 14. A small form for the prover (bn-ri4l)

A checked program has thirty kinds of expressions, and `proven.ml` had rules for each of them in two places: what is its value, and what is known behind it. Each wrong proof came from a rule
that forgot something, or from a `_ ->` that nobody had thought about. `src/small.ml` now translates the body of a function first, and `proven.ml` knows only the small form:

- **Operations.** `Does (op, parts)`, with a list of 21 that work out a value from their parts and nothing else. Two values are the same only if operation, types and parts are; what counts
  is written down once, in `types_of` and `same`. All that nobody knows is a new value each time.
- **Branches.** `match`, `and`, a guard and `?` are all `Branch`, so there is one rule for them and not four. It still stands in two places: for the value alone (`value_of`), and with what is
  known behind it (`walk`).
- **Exits.** `Ends` stands at each place where a function can end: its last ones, behind the else of a guard, at a `?`. What a function promises is asked for at each, and nobody has to
  remember which kinds there are.
- **Behind a branch that comes back from both sides** nothing is known of what stood in its arms, but for one thing: what an exit in an arm has asked, together with the test of that arm.
  So `seed ← match choice … Drawn → draw()?` keeps what `draw` promises of an `Ok`: `Chosen ∨ isOk(draw())` is true behind it, also if the other arm was taken. It is handed on through four
  branches, as many as a proof splits (bn-12po). A part of an `if`, or what a case in it holds, is an `if` of the parts, whatever stands on its sides (bn-1vky).
- **No `_ ->` in the translation**, and none where it is decided what counts for a value. A new kind of expression does not compile before somebody has said what it is.

The verdicts on all 354 programs here are the same to the letter, places and messages included. Of 1100 random ones two have one proof more each, both right: before, nobody knew the value of
a `match` where a promise asks about it, and now it is that of one of its arms, as for an `if`. Where a value with a name is an `if`, `check` now says `guard 0 ≤ x else …` and not "make it so
that it is true for every input".

**What the review found, and random programs after it.** All four are repaired, with programs in `test/refused/lengths.txt` and planted mistakes:

- *New:* an `Err(x)?` in a last place was forgotten in `ensures`, since the body was translated once more as an expression, where nothing is a last place. `Small.expression` now refuses
  whatever can end a function, so this cannot come back without a crash in the tests.
- *New:* `a: E ← Err(x)?` took the `Err` of the function for a value of type `E`, and `check` crashed.
- *Old, also before point 14:* `[..a, _]` and `[_, ..b]` were the same array. The term said how many items are missing, but not where.
- *Old:* the length of `take(xs, y)` was `min(y, length(xs))`, which is below zero for `y = -3`. That call stops, but its term also stands for places that are never reached, and
  `0 ≤ count(…) ≤ length(…)` counts there too. So `a ← if y > 5 then count(take(xs, y), f) else 0` and `a ≥ 0` proved `0 ≤ y`. No length is below zero any more, whatever stands there.
  The comparison of point 13 found it, with one of 6,000 random programs.
  In a second round the reviewer put random values where they never run: main proves 126 of 74,067 such functions wrongly, this one none of 370,090.
  The price: of random functions with `take` that were proven before, about 0.5 % are refused, mostly with several counts that are an `if`. Of the programs here none.
`check` costs the same: 333 instead of 332 M for the compiler, 6865 instead of 6872 M for the 16,000 lines of point 11.

It is not less code: 1900 lines instead of 1630. What is gained is that forgetting something is refused: by the compiler if it is a kind of expression, by a new value if it is one that nobody knows.
What can still be wrong are the rules themselves: what is known behind a branch, when an operation is pure, and what `length`, `payload` and the functions of the library mean. Point 13 looks at those.

## 15. Lengths and limits inside of other types (bn-bg0w)

`week(days: Array Day)`, `→ Option (Index [n])`, `Dict Day (Array Sale [1..])`, `(Array a [k], Array a [n - k])`: a type keeps its limits (`own`) and those of its parts (`inside`,
`src/syntax.ml`). `Rules.tests_inside` makes ordinary conditions of them, `all(days, item ↦ 1 ≤ item ≤ 7)` or `if m is Some(value) then 1 ≤ value ≤ 7 else true`. So neither the evaluator nor
the prover got a new kind of question, and `requires all(days, d ↦ …)` written by hand is proven just as well.

What the prover had to learn is `Proven.ways`: everything that an item of an array can be, with what is known of it then. One that is written there, one of `ys` in `[..ys, 9]`, an item of
either side of an `if`, what `map` makes of an item. It is asked from two sides. *What is known of an item?* `days[0]`, `Some(d)` of `first`, `find`, `get`, `max`, the `d` that `map` or `fold`
hands over. And *is each item good?* Then it goes through all ways. A loop, `fold(xs, [], (all, x) ↦ …)`, is good if its start is and one step keeps it. Where nothing is known of an
array, an item is a new value, so forgetting a function of the library leads to a refusal.

**When are two items the same one?** In `zip(xs[].stock, xs[].price)` they are, and that is needed. `Proven.Place` says which item is meant. An array that is made of another one asks for the item
that it comes from (`inside`), which is a new place that depends on both arrays. Only what leaves each item where it is, such as `map` or `update`, says so (`same`). The first version had it the
other way round: whoever moved items had to say so. `filterMap`, `[..a, 0]`, `flatten` and `Set.remove` forgot it, so `map(zip([..a, 0], [10, ..a]), ((x, y)) ↦ x - y)` counted as all 0.
**What an `if` has asked counts only on its side.** All ways of an array are kept in a table, since else 20 lines of `a ← update(a, 0, f)` would have a million. All that the answer depends on has to
be in its key, also what is known there.

- **Not there:** in a field or a part of a case (bn-3nqw), in the type of a function. At a binding, a constant and behind the `for` of a property since point 17. A loop that hands its state to a function that asks for the limit itself is refused, since nothing is known
  of the state there: `fold(xs, [], (ds, d) ↦ add(ds, d))` with `add(ds: Array Day, d: Day)` (bn-28wn).
- **The message says which item it is about:** `but one item is 9`, or `nothing says that 1 ≤ item ≤ 7 for each item`, with the `if all(…)` that would do.
- **Values that promises are tried with** are moved into the limits inside (`Tried.kept_inside`); else 8 of 183 would have had an `Option Day`.
- **Is it right?** `test/random_items.ml` makes programs with such types all over the library, for `./check proven`. In 3,000 of them it saw nothing wrong with the first version, but the reviewer found
  four kinds of wrong proofs by hand, and one more was in the repair: the programs hardly compared two items. Now `compared` there takes two arrays made of one and claims that `x - y` is 0, or asks
  something on one side of an `if` and claims it on the other. In 1,000 such programs the first version has 240 wrong proofs, this one none in 12,000.
  A second reviewer, for what had been written anew, found no wrong proof with 45,000 accepted functions of two generators of their own, but that 7 of 20 planted mistakes were seen by no test. `apart`
  in `test/random_items.ml` and 17 more refused functions see them now.
- **Too much work:** 500 ways are kept of one array (`most_ways`); behind that nothing is known of its items, and the message says so. A term whose parts are shared must never be gone through like a
  tree: with 25 lines that each use the one before twice, that took all of 8 GB in three places.
- `check` costs 1 % more for the 16,000 lines of point 11, the same for the compiler, and 10 % more for 16,000 lines that all read items of a `map`.

## 16. A number that may be a day, and one more than n (bn-oa4a)

- **`Day.from(n)`** for each second name of numbers with limits, `type Day ← I64[1..=7]`: an `Option Day`. The checker writes `if 1 ≤ n ≤ 7 then Some(n) else None` in its place (`Calls.from_number`),
  so evaluator, builds and prover have nothing new to learn. Not for `Index [n]`, since nothing there says what `n` is, and not for a type with fields: what would `from` take?
- **`[n + 1]` alone at a parameter** says what `n` is, as `[n]` does: one less than the length, and `1 ≤ length(xs)` is asked of the caller. An `[n]` anywhere in the signature goes before it. `[2 × n]` and
  `[m + n]` say nothing: the length may be odd, and there are many ways to cut it in two.
- **No group of `groupBy` is empty.** Most of it came with point 15, as in `Dict.mapValues(groupBy(sales, .shop), group ↦ mean(group[].price))`. Now also `must(get(groups, shop))`
  for a `groupBy`, also with `remove` behind it. Nothing is known behind `insert`, `merge`, an `if`, or `mapValues(groups, rows ↦ map(rows, …))`.
- **`at((day, minute): (Day, I64))`**: each name of the pattern has the limits of its part, and the caller is asked for them. `[n]` in a pattern still names nothing.
- **Review by somebody else:** 315 programs by hand and 14,000 random ones, no wrong proof. Repaired: `./check values` took a valid program with `[n]` inside of an `Array` for a wrong one, since `n` was the
  same expression in a lambda and outside of it; two messages; four mistakes that no test found.

## 17. At a binding, at a constant and behind `for` (bn-10z9)

- **`days: Array Day ← …`** is a value with conditions around it (`Typed.Keeps`, made by `Sizes.at_binding`). They have to be proven there and are known below, as behind a call. In the brackets stand
  numbers and names that have a value above; a name that nobody knows is refused, since a binding cannot say what `n` is.
- **A constant** is known by its type wherever its value is not plain to see: `if_it_ran` in `proven.ml` tells its limits, as it tells what a function promises. A file that uses it is checked anew if the type changes.
- **A property** is read as a function with these parameters. What stands behind `for` is true in its body, and the values are drawn until all of it is true together (`Drawn.together`), at most 1,000 times;
  the longer nothing fits, the further from 0 they may be, and in the end the test names the limit that did not fit. A number that something is as long as stays near its lower end, else `n: I64[0..]` makes
  arrays of 1,000 items. An array is drawn before what is measured with it, and twice if that is its own items: `next: Array (Index [n]) [n]`. A failing example gets smaller with all its lengths at once: one item less in the `xs` of `[n]` is two less in those of `[2 × n]`.
- **A built program knows nothing of it:** `Typed.built_program` takes the conditions out where `Lower` begins. The test that compares the code with and without lengths has bindings and constants now.
- **Found on the way:** the items of an array that a function gives back, `map(weekend(), d ↦ name(d))`, keep their limits now. The list of what is not built had it as a form of its own.
- **Is it right?** 12,000 random programs of ours have no wrong proof. The reviewer found none either (80 programs by hand, 723 of a generator of their own), but that the array above stopped all tests of
  its file, and that 19 of 28 planted mistakes were seen by no test. The most important of those are found now.
  A second look found the same crash for `[n + 1]`, and circles that found no values; since then the order is worked out once for all (`Drawn.in_order`), and 1,300 random properties of the reviewer's
  generator run without a crash, natively as in the evaluator.
- Of the 68 programs of `test/written/`, 43 are refused instead of 65, as was estimated. 31 of these wait for a form that is not built, 12 only for a proof.

## 18. The rule of a record type: `requires` below it (bn-1zy)

- **It is a function.** For `type Score ← ⟨points: I64, most: I64⟩` with `requires 0 ≤ points ≤ most` below it, `Definitions.define_rule` makes `Score.(rule)`, which no program can write: it takes the fields, requires
  the lengths, the limits and the rule, and gives the record. So whatever looks at the `requires` of a function (the checker, hints, a stop with its values, `compare`) looks at this without knowing of rules.
- **Below the type** a plain record is a call of that function: proven, or checked when it runs. **Elsewhere** `Proven.made_here` refuses it if the rule is not proven. If all fields are written
  out there, the evaluator works the rule out, with at most 200,000 steps (`Fitting.works_out`), so `⟨month: 2, day: 28⟩` works with a rule that calls `daysIn`.
- **`Score.make`** is the second function that is made. It asks for the limits first, then the lines of the rule in their order, and gives the first one that is broken. It takes only a record that is written out, since every
  other `Score` keeps its rule already. A type with a length or a limit and no rule has it too, unless there is a `make` of one's own; with a rule that is refused. JSON calls it, so a broken rule is an `Err` there.
- **What is proven is asked all the same**, if the rule calls a function or can stop (`Typed.is_quiet`, `Typed.built_program`). Behind `place(names, now) < length(names)` stands the promise of `place`, `0 ≤ i < length(names)`,
  and that is true only if the call has come back: for an empty array it stops, and without the call `⟨names, now⟩` would be a value whose names are not empty, though they are. That counts for a record in a condition and in the rule of another type as well. A rule that only compares costs nothing.
  So a rule with `sum(parts)` goes through the list for each new value also where it is proven, even if the change is about another field. No program here does that often enough to matter.
- **The rule cannot make a value of its own type.** Everything proven of a `Score` says that the rule is true, so a rule that hands on a `Score` would prove itself. Through a function or a constant it can: then it
  asks itself without end, and the program stops ("calls are nested too deeply"). A value of another type in a rule is proven as anywhere else.
- **The order** of dates, texts, tuples, cases and records is one: behind the `else` of `from ≤ until` stands `until < from`. Not if somebody has written a `<` below one of these types, which could say anything (`Proven.is_ordered`).
  In a function for any `a`, `x ≤ y` in a `requires` is about the type that the call hands over (`Proven.real_type`), so behind an `if` it is proven for whole numbers, F64 and dates alike.
- **Random values** are drawn from small numbers, and one that breaks a line of the rule becomes what that line compares it with: `points ≤ most`, `total = sum(parts)`. 40 tries, then the test says that no value was
  found and that the fields can be drawn instead. For `isName(text)` nobody finds one. The evaluator does the same to change a value or to make one smaller (`Fitting.keeping_own_rule`).
- **Not built:** `Date.make`, since a type of the library has no rule yet; and that `check` names the rules that go through a whole list. It does not do that for a `requires` either.
  A rule that stops itself (`items[0] > 0`, a sum that does not fit) stops `make` and JSON as well, and there is no `Err`; the guide says so. Random numbers are not mended for a type with
  parameters, so for `type Sum a` with `count = length(items)` none is found. Five types inside each other, each with a rule about the next one, are "too much to work out".
- Of the 68 programs of `test/written/`, 36 are refused instead of 39.

## 19. `shrinks`: the number that gets smaller (bn-2ttt)

- **Two conditions, both like a `requires`.** `shrinks n` asks `0 ≤ n` of whoever calls the function, among its other `requires`. Where it calls itself, a function that no program can write, `f.smaller than before`, stands in front of
  the call: it takes what is handed on and the number of now, does nothing, and requires that the number is smaller (`Definitions.shrinking`). So the prover, hints, stops with both numbers, `tessera test` and the evaluator needed
  almost nothing new, and a call in the last place stays a loop.
- **`check` refuses** only a call where the prover shows that the number is not smaller. What is only not proven is a hint, as for `requires`, and is looked at when the program runs. What is proven is looked at as well (bn-ksb1):
  200 million calls of a function that does nothing else take 0.9 s instead of 0.08 s, and 0.9 s instead of 0.5 s if each has one `remainder` to work out.
- **What is handed on is worked out once**, and the number of now once for each call of the function, in front of everything else. If it stood at the call of itself, `ys ← update(xs, i, f)` and `filled(ys, i + 1)` with
  `shrinks length(xs) - i` would copy the array in each round, and `map(t.below, total)` with `shrinks size(t)` would work out `size(t)` for each child. So a function whose number takes long gets slower by one more of it, and
  a tree with `shrinks size(t)` by the depth of the tree.
- **Taken here, since the guide leaves it open:** the number has to fit into 64 bits, also `high - low`; a function that never calls itself cannot have `shrinks`; one that counts up needs none, since it can always be left out.
- **Not built:** functions that call each other, each with its own number, and any other way back that is no call by its name in the body: a constant that holds the function, an operator, the look or the JSON of a type, the
  signature of another function or its own. Nothing would ask there, so `check` refuses it (`Check.shrinks_nowhere`, `Places.way_back`). Local functions have no `requires` either. `loopDecreasing`.
- **Two ways back that nobody sees:** through a type parameter, where `f(x: a, n)` calls `toJson(x)` or compares, and the `toJson` or the `<` of the type calls `f`; and through a function that is handed in, `again(n) ← f(n, again)`. Such a
  function can go on without an end, or until the calls are nested too deeply, as it could without `shrinks`.
- **Known:** the number of the next call is worked out before what the function requires of that call. With `requires n > 0` and `shrinks 100 // n` a call with 0 says `division by zero` and not that `n > 0` is required.
- Of the 68 programs of `test/written/`, 34 are refused instead of 36.
