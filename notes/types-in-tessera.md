# Types that are made equal, in Tessera (2026-12-29)

`src/types.ml` and `src/fit.ml` as `types.tes` and `fit.tes` in `programs/compiler/src` (bn-124). By one agent, not reviewed. It had just read the OCaml code, so
this is a translation again.

**Judgment: yes, work that lives by changing state is clear in Tessera. Trying something out is clearer than in OCaml. Small types cost three to five
times as many instructions, nearly half of them for freeing memory. An old state used by mistake is refused in fewer than half of the cases.**

## The form of the state

1. `Store ← ⟨slots: Array Slot⟩`, `Slot ← Open(I64) | Known(Type)`: an unknown is a number, and its place in the array says what is known of it.
2. An array and no `Dict`: the numbers are 0, 1, 2 …, so a `Dict` would only add a hash.
3. `unify(store, a, b)` gives `Ok(store)` or `Err(store)`. The one in `Err` has what was learned before the mistake; the messages show it.
4. To try something, keep the old store. The first write then copies all slots; after that writes are in place. In our largest program (220 definitions) 37 of
   103 attempts write, and copy 588 slots in all. That is nothing, as long as each definition starts with an empty store.
5. `look` cannot shorten the way behind it, since it gives no new store. So the smaller group is joined to the larger one, and no way gets long.

## Next to OCaml

| | OCaml | Tessera |
|---|---|---|
| Lines without empty ones, comments and tests | 187 + 158 | 163 + 120 |
| Characters of these | 16,600 | 17,400 |

OCaml has about 80 lines that are not here: 35 for undoing, the rest is left out (below). For the same work both are about equally long.

```ocaml
| Unknown u, other | other, Unknown u -> (not (contains u other)) && (learn u other; true)
| Fun (xs, x), Fun (ys, y) -> List.length xs = List.length ys && List.for_all2 unify xs ys && unify x y
```
```tessera
(Unknown(u), other) | (other, Unknown(u)) → if holds(store, u, other) then Err(store) else Ok(learn(store, u, other))
(Fun(xs, x), Fun(ys, y)) if length(xs) = length(ys) → unify(unifyAll(store, xs, ys, 0)?, x, y)
```
An attempt: `trying`, `undo`, `swap_with`, `attempt`, `again` and `not_again` in OCaml, and whoever adds state has to think of `on_undo`. Here it is nothing:

```tessera
match unify(store, want, got)
  Ok(after) → …      # go on with after
  Err(_) → …         # or with store, as if nothing had been done
```
**Left out:** `demand` for JSON (needs json.ml), `after`, `waits` and `is_outcome` (need the checker of expressions), `in_function` (`returns` is a field of `Scope`).

## An old store, used by mistake

At 20 places I used the old state on. The compiler refused 8, because the new name was then unused. It accepted 12; 3 of them change no result, **9 are wrong**.
42 files of steps show 8 of these, and the last one shows in 2 of 3,000 files. The gaps: `(name, _) ← rename(state, …)`, a new state that is never made, and
`store ← state.store`, a copy that is old as soon as there is a new `state`.
**A type can outlive its store.** After an attempt that was dropped, the number of an unknown made in it means nothing, or later another unknown. In OCaml it lives on.
This happened to me in `steps.tes` with `returns`, and only the comparison found it. All that holds a type has to go back together.

## Speed

Instructions in millions, start included. Memory is the same on both sides (a million unknowns: 117 MB, OCaml 120).

| | OCaml | Tessera |
|---|---|---|
| 100,000 definitions, 10 unknowns each, types of about ten parts | 1,553 | 7,136 |
| the same with types of one part | 707 | 2,306 |
| chain of 10,000 / 100,000 / 1,000,000 unknowns | 12 / 253 / 6,214 | 17 / 172 / 1,720 |
| 100,000 attempts with 20 / 150 / 2,000 unknowns there | 75 / 75 / 75 | 181 / 374 / 2,815 |

Every `Con` is an object and an array of two more, each allocated and freed by itself. My first version made an array of pairs for each two types: 12,534 in place of
7,136. For the compiler's own 1,480 lines, with 10,600 calls of `unify`, I estimate 1 to 4 ms.

## The comparison

`./check types SEED COUNT`: 7.9 million lines of steps in 27,000 files, half with types of our programs, all the same. It found no mistake in `types.tes` or `fit.tes`. Making it
found one in the compiler, repaired: `=` on `Grow a ← Leaf | Node(a, Grow (Array a))` never ended, nor did the hint for an order.

## The tools

- **check:** all mistakes at once, each exact. The one for an imported case led me the wrong way three times; it now names the type.
- **test:** quick. My own tests found only 2 of the 9 wrong old states; with two more tests it is 5.
- **compare:** the best one. Of 14 wrong changes that compile it found 8, with a short example. It was blind for `resultIntoKinds`: 949 of 1,175 inputs stop, since it
  makes up stores that no program can build. **For an opaque type it should use the functions of its file.**
- **places:** right, but told me nothing new. **Functions below their type:** good, `Store.unify` reads like a module. **`impossible`:** used twice, fits.

## What was clumsy or is missing

- A name can stand only once within a function, also in lambdas inside: 10 of my mistakes. It protects from old stores, but `ty` becomes `one`.
- State in state: `⟨..run, now: ⟨..run.now, state: ⟨..run.now.state, store⟩⟩⟩`.
- `?` for an `Option` and `0..<n` as a value are not built. A record pattern needs every field; I wrote `..` three times.
  What is handed to `okOr` is always worked out: slow for a message.

## Advice

**The rest of the checker in the same form**, one `State` with store, names and what is checked later, handed along as in the parser. First: (1) after each
definition put the final types into its tree, so that no later piece needs a store; (2) `compare` for opaque types. Cheaper small objects can wait, but
every later piece of the compiler gains from them.

## What the review found (2026-12-29)

- **A chain of 100,000 unknowns is not always cheaper than in OCaml.** The reviewer's chain cost 2.2 times as much; it depends on the shape of the chain.
- Small types: confirmed, 4.5 to 5.2 times the instructions. In a small checker written in both languages freeing memory was about 30%, not nearly half.
  That checker took 3.6 times the instructions and 2.6 times the time of OCaml. If the rest is like it: about 0.25 s against 0.1 s for 10,000 lines
  and 9 s against 3.4 s for 350,000, on one core and without parsing.
- **A second holder of the store copies all slots at each write.** `intoKinds` had `store ← state.store` and wrote through it: 16,000 steps cost 1,850 M
  instructions, 156 M since `state.store` is handed over. The most natural form does the same and is open in the compiler:
  `match unify(state.store, …)` with `Ok(store) → ⟨..state, store⟩` and `Err(store) → …` costs 1,714 M, one new state behind the `match` 20 M.
- The 20 old states of the author are not kept. The reviewer planted 24 others: 23 compile, and one of them is harmless.
