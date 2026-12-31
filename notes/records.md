# Records: what Bob decided

- **A name in front (bn-2bxs):** the known type of the place decides what `⟨…⟩` is, otherwise the name stands in front: `Point⟨x: 1, y: 2⟩`. Never a search among
  types, except for the words of a message: a definition must not change its meaning, or stop compiling, because something unrelated is added.
- **A field of a field (bn-31v8):** `⟨..run, now.state.n: 1⟩` works like the long form and becomes the same code. Only the order differs, which shows if something stops: all new values are
  worked out first, as written from left to right, then the records are made from the inside out, each with its rule. (`test/stops/nested_updates.txt`)
- **A case in a pattern (bn-5dj3):** the same rule: the known type decides, otherwise the full name stands there, as where a case is made: `Color.Green(n)`, and `Leaf(n)` for the
  only case of `Leaf`, also if another type has a `Leaf`. One function answers whether the type is known: `is_unknown` in `src/scope.ml`, `isUnknown` in `types.tes`.
