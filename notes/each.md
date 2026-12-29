# `items[].price` and `.price`

bn-1bs, decided by Bob on 2026-12-29. Built in `src/parser.ml` (`step`, `steps`) and `src/expressions.ml` (`each`, `reads`).

**The law.** A step is `.name`, `."any name"`, `.0`, `[index]` or `[]`. All steps behind a `[]` belong to it:

- `xs[] STEPS` is `map(xs, x ↦ x STEPS)`
- `.STEPS` is `x ↦ x STEPS`, so `xs[].a.b` is `map(xs, .a.b)`

`orders[].items[].price` follows from it, with its shape: `map(orders, o ↦ map(o.items, x ↦ x.price))`. Nothing is flattened. So `[]` goes
through an array in general and is no special case of fields. The typed tree holds a plain `map` with a lambda; lengths, places, `compare` and
the evaluator needed nothing new.

## Decided on the way

1. **Steps end at everything else.** `items[].x²`, `-items[].x`, `items[].x × 2`, `f(items[].x)` and `items[].x → sum` are about the whole
   array. Two forms could be read either way and are refused, each with the `map` to write: `items[].cost?` (names `tryMap`; Bob) and
   `items[].f(1)`.
2. **`items[]` with nothing behind it is refused.** By the law it would be `items`. Whoever writes it means something else, mostly
   `items[] × 2`, and refusing keeps the form free for later.
3. **Only arrays.** `item[].price` of an `Option` or a `Result` would hide that there may be none; the message names `map(item, .price)`. For a `Dict` and a
   `Set` it names `values(d)[]` and `items(s)[]`. A `Stream` (not built yet) should be refused too: what comes out is no array, and `map(lines, .name)` says so.
4. **An index is worked out for each item**, as the law says. `grid[][0]` stops at an empty row with the usual message and its line.
   Once for all rows would differ if the index itself stops and there are no rows, so only the optimizer may do it. A `?` in there is refused, since it
   would end only the work for one item. `rows[]["name"]` of `Dict`s gives an `Array (Option …)`.
   `items[].price[0]` is refused if a price has no index; the first price is `(items[].price)[0]`.
5. **Parsing.** `[` is a step only if no space stands in front, as before, so `ys ← []`, `f([])` and `xs is []` stay arrays. `x .name` stays a
   field, also at the start of a further line. So a line `.map(f)` below `xs` gets a message about functions, not about accessors.
   `.5` is no number: the message says `0.5`.
6. **`.price` needs to know its record**, from the function that takes it or from a type: `f: Item → I64 ← .price`. `.price > 18` is refused;
   it is not `x ↦ x.price > 18`, because then nobody could see where the function ends.

## What it leaves open

- **`sqrt[](xs)`** (under discussion): no clash. It is parsed already, as a call of `sqrt[]`, and refused with `map(xs, sqrt)`; `sqrt[][](grid)` too. But then `[]`
  would have two meanings, told apart by what stands in front, a function or an array. An array of functions, `handlers[](x)`, has to stay refused.
  In a pipeline `xs → sqrt[]` is parsed as `sqrt(xs)[]`, so there the parser would need one change: `[]` right behind the name goes to the name.
- **`⟨..items[], price: 0⟩`**: the form is free, since `items[]` alone is refused. But the law does not give it a meaning: steps end at the comma, so the `[]` would have
  to reach out of the record around it. And in `⟨..items[], price: items[].price × 2⟩` the second `items[]` is the whole array, not this item. A function reads better:
  `map(items, x ↦ ⟨..x, price: x.price × 2⟩)`.
- **`x.0.1`** is refused, and so is `xs[].0.1`: the lexer reads `0.1` as a number (bn-2rc, older than this).
- **Functions that go item by item**: decided against (Bob). `points[].x² + points[].y² → map(sqrt)`.

## What it costs

Instructions for each item of 200,000 records with three fields, native:

| | `items[].price` | `map` with a lambda | `fold` by hand |
|---|---|---|---|
| `sum` of one field | 134 | 134 | 57 |
| `sum(items[].price × items[].count)`, with `arrays` merged | 319 | 141 | 67 |

The array between is what costs. bn-3as is about that. In the second row the `map` is `x ↦ x.price × x.count`, which builds one array instead of two.

With `arrays` merged (two small conflicts, in `src/calls.ml` and `parser.tes`: keep both sides) all its tests and these pass, and
`particles[].position + particles[].velocity × dt` uses the record's own `×` and `+`. For `items[].price × items[].count` the compiler knows that the lengths are equal.

The checker in Tessera says "not built here yet: items[].price and .price"; `Not_in_tessera.form` stands in `plain_expr` and `need_whole` of `src/expressions.ml`. The two new
messages for old forms, `items.price` of an array and an `Array I64` for an `Array F64`, it has.
