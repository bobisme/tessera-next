# What money showed

[The request](task.md) was answered on paper in 2026-12, before there was a compiler. On 2026-12-30 it runs: the package in four files, [a program that uses it](example/src/main.tes), and
[one that still has only the calls of 2.3.0](example/src/before.tes). What got in the way:

1. **`replaced` and `deprecated` are not built**, and the guide says so. The old functions are plain ones with a comment, so `check` tells nobody that `read` has a new name; only [the letter](letter.md) does.
2. **`std.http` was not built.** The package was to take a `std.http.Site`. It takes a function `get: String → Result String String` in its place, and the program says how the server is reached: on 2026-12-30 with `curl`,
   since 2026-12-31 with `std.http`. The package did not change for that, and needs no permission, since what a handed function does counts for whoever wrote it. The program lost the list of options for `curl`, its 10 seconds
   are `std.http.within(site, 10)`, and its tests now go through everything but the network: a server that is late, one that says 404, and one that leads elsewhere.
3. **A function that is handed in can only give one kind of error**, here a text: `Result Rates (e | String)` with an open `e` is refused (bn-2kzf).
4. **`F64` ÷ 0.0 stops the program.** So a rate needs limits on both sides, or its way back could stop: a rule `1e-9 ≤ factor ≤ 1e9`. `check` cannot prove the rule for `1.0 ÷ rate.factor`, so `must` stands there and a test tries both ends.
5. **`there is no type Amount`** does not say `money.Amount` in a file that has no other name of the package yet (bn-1d70).

6. **A new function below a type can break a program that never heard of it.** At first `toText` stood below `Amount`, as the guide does it with its types. A reviewer wrote a team that has only the calls of 2.3.0 and a
   `toText(amount: money.Amount)` of its own: refused, since a call `toText(a)` could mean both. So all functions here that take a value of the package first are plain ones, `money.toText(amount)`, and
   [the old program](example/src/before.tes) has such names now. The guide for packages had promised the opposite. Whether a package may do this to its users is a question for Bob.

What helped:

- The opaque `Rate`: from outside there is no way to make a wrong one, to change one, or to get at its number but as a text. Each try got a message that says so. `Amount` has to stay open, since six teams write
  `⟨cents: …⟩`.
- What `exchange` and `inverse` promise about the currencies is tried on 200 random values each time, with a `Rate` that the tests make through `between` by themselves.
- Names in full: the package could get its new names without a clash, except for point 6.
