# What clock showed

There was a program on paper since before the compiler, and on 2026-12-31 it ran without a change. So [the request](task.md) was answered anew by an agent that knew only the guide of that day and neither that program nor
others: [program.tes](program.tes). `check` refused it once. All examples of the request give what stands there. What got in the way, worst first:

1. **A limit gets lost in a tuple that a lambda makes.** `f() → Minute ← must(first(map(0..<96, i ↦ i × 15)))` is accepted. With `(start, names)` in place of the number it is refused at the last line of the function, though the limit
   was lost a line above, and the message proposes a guard, which would need an `else` for what cannot happen. A type for the binding helps: `options: Array (Minute, Array String) ← map(…)`. The message should say that.
   *Since 2026-12-31 the limit is kept, and where one is lost all the same the message says to give the name its type.*
2. **A `Day` is taken where a `Minute` is wanted:** `shift(day, day, offset)` passes, since both are numbers with limits. `type Day ← Day(I64[1..=7])` keeps them apart, but then each calculation has to take it apart.
   *It stays so, and the guide says it.*
3. **"bestStart is not tested by this: it takes too long for 20 of 20 inputs that its requires allows"**: it has no `requires`, only types with limits, and a start of the program takes less than a millisecond. The message does not say
   how long is too long, or what to do.
   *Now it says: more than 20,000 steps or too much memory, and nothing of a `requires` that is not there.*
4. **A constant cannot be the limit of a named type:** `type Minute ← I64[0..<minutesPerDay]` is refused, so 1440 stands there twice. The message says "there is no minutesPerDay here", though it is in the same file.
5. **Reading `02:15`** takes seven lines and a helper. `p"{hours}:{minutes}"` is for that, and not built. `I64.parse` accepts `+07`, so the digits need a look of their own.
6. **What the guide says about limits** stands in three places, and it has no example of a `main` with `Result Unit (String | IOError)`; that was guessed, and worked.

What helped: what `shift`, `parseTime` and `parseLength` promise by their types was proved without a word about it. `shift(0, 5, 60)` gets `shift wants day: Day, but day = 0`, and an unknown number the guard that fits.
