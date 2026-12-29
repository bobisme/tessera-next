# What to write where something cannot happen (a proposal, not built)

`[] → impossible("a block has at least one line")`. It has any type, so it fits in every arm. If it is reached after all, the program stops with
`line 12: this cannot happen: a block has at least one line` and code 1, as for a broken `requires`. The text is required: it is the reason why.
- **Rust** has `unreachable!("why")`: any type, stops with the place; the text may be left out.
- **OCaml** has `assert false`: any type, raises an exception with the place, but gives no reason.
- **Go** has only `panic("unreachable")`, which it knows to end a function. It is the same word as for every other stop.
- It is not for wrong input: that is an `Err`. Where the caller owes something, `requires 1 ≤ length(lines)` says it, but `match` still wants the arm `[]`.
- `tessera check` could list all such places one day, and a proof could remove them. Neither is needed to begin with.
