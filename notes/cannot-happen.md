# `impossible("why")`: what was decided, and why

The guide says how to use it, `src/impossible.ml` has the rules. Bob decided on 2026-12-28 (bn-19l) that it has any type, needs a reason, and is refused under a
`_` where the cases can be named.

- **Rust** has `unreachable!("why")`, where the text may be left out. **OCaml** has `assert false`, without a reason. **Go** has only `panic`, the same word as for
  every other stop. None of them says anything about a `_`: a case that is added later ends there unseen.
- **What has names:** the cases of the program's own types, `Bool`, `Option`, `Result`. Not numbers, texts, characters and lengths of arrays, and not the types of
  the library that may get cases, such as `IOError`.
- **Inside of a pattern** a `_` counts only if another line tells the cases apart at the same place: `Some(_) → impossible(...)` is fine beside `None`, but not beside
  `Some(Open)`.
- **The same as directly behind the arrow:** below bindings, in a lambda, as an argument, and in an `if` or `match` if every way leads there.
- **Not seen:** `if state is Open then 1 else impossible("...")`, and a function of one's own that only calls `impossible`.
- It ends with code 101, like every other stop.
