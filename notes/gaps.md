# `_` leaves a gap in a call

bn-1ah. The guide says: "`_` leaves a gap: `double ← Array.map(_, x ↦ x × 2)` is a function that waits for its array", and `sales → fs.writeLines("report.txt", _)?`.
Bob agreed on 2026-12-29, also to 4 below: once and right away, though Scala and Elixir do it for each call.
Built in `with_gap` of `src/expressions.ml` and `stage` of `src/parser.ml`. What the guide leaves open, decided the strict way:

1. **The law.** `f(a, _)` is `x ↦ f(a, x)`. A gap belongs to the call whose argument it is, and has to be the whole argument: `f(g(_, 1))` hands `f` a function, and `_ × 2`,
   `xs[_]`, `[_, 1]` are refused.
2. **In a pipeline** the value goes into the gap of the function right behind the `→`: `x → f(a, _)` is `f(a, x)` and no function. A gap further in is as in 1:
   `rows → map(join(_, ", "))`. `_ → f` is refused.
3. **One gap.** `clamp(_, 0, _)` could be one value twice or two values. It is refused, and `x → f(_, _)` too, which worked `x` out twice before.
4. **The other arguments are worked out once**, when the function is made. So a `?` in there belongs to the function around it, and `map([], modulo(_, 1 // 0))` stops
   although there is no item. With `x ↦ …` both would happen for each item.
5. **If the first argument is the gap**, its type comes from the place: `map(rows, join(_, ", "))` knows what a row is. If the place says nothing, as in `g ← join(_, ", ")`, it is
   refused and the full name is asked for: `Array.join(_, ", ")`.
6. **`f(_)` is refused**, since it is `f`. In a pipeline `x → f(_)` stays.
7. **Cases have no gap.** `Some(_)` in an expression mostly means `is Some(_)`; the message says so. In patterns `_` is what it was.
8. **`.price` or a gap?** `.price` reads from the value, a gap hands it on. They do not mix: `f(_.price, 1)` is refused.

The typed tree holds a lambda, with a `Let` around it for each argument that has to be worked out. So `compare`, the evaluator and the proofs needed nothing new.
The checker in Tessera says "not built here yet: a gap in a call".
