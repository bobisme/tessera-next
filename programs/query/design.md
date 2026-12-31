# query: the outline

`query "select city, avg(price) from sales join shops on … group by city order by 2 desc limit 10" sales.csv shops.csv` answers in CSV, with `--table` as a table for people and with `--json` as a list of objects. A table has the name of its file, or `name=path`. Judge: `sqlite3`.

A package has no folders inside, so each folder here is a package, and only what its `lib.tes` offers can be used from outside:

| Folder | Files | What the others see |
|---|---|---|
| `values/` | value, order, key, arithmetic, rounding, casts, texts, characters, likes | `Value`, `Kind`; `compare(a, b)`; `keyOf(value)` for a `Dict`, the same for 1 and 1.0; `add(a, b) → Result Value String`; no file here stops for any input |
| `sql/` | token, lexer, syntax, cursor, expressions, forms, from, clauses, query | `parsed(text) → Result Query Problem`; the types of the syntax. A `Problem` has a place in the text |
| `src/` | main, arguments, load, scope, checked, names, kinds, operators, typing, plan, planner, sources, evaluate, run, join, sorting, functions, grouping, grouped, parts, aggregates, group, totals, output, aligned, objects | nothing |

**The way of a query:** text → tokens → `sql.Query` → (names and kinds: `typing`) → `Checked` expressions, whose columns are numbers → `Plan` → rows. **Walls:** `syntax.tes`, `checked.tes`, `names.tes` and `plan.tes` hold types only, for the whole
of the language. Whoever reads a plan needs of `sql` only `Operator` and `JoinKind`, and no names.

A plan is always built in this order: `Scan`, `Join`, `Filter` (where), `Group`, `Filter` (having), `Project` (what is selected, and behind it what `order by` needs), `Distinct`, `Sort` (by the number of a column), `Slice` (limit), `First` (without the columns
that were only for sorting). A row is an `Array Value`, as long as its plan is wide. A `Join` gives the columns of its left side and then of its right; a `Group` its keys and then its aggregates.

**The first piece** went from one end to the other: select, from one table, where, order by, limit, with comparisons, `and or not`, `+ - * / %`, `is null`. **Then three agents built the rest at once,** and [showed.md](showed.md) says what got in their way:
joins (`from`, `scope`, `join`, `using`, `left join`, `a.*`); groups (`group by`, `having`, `distinct`, aggregates, `keys`); expressions (`case`, `like`, `in`, `between`, `cast`, `||`, functions, and `--table` and `--json` as output).

`judge.py` asks this program and SQLite the same random questions: `python3 judge.py QUERY --only joins`, with `QUERY` made by `tessera build src/main.tes -o QUERY`. By hand and before landings, never in the suite.

**Joins:** `sources` makes a `Joined` for each table behind the first one, from left to right, also behind a comma. Its condition decides which rows fit. Its `keys`, parts of the condition such as
`a.id = b.id`, only say where to look: `join` puts the right side into a `Dict` by them. So `keys` may leave out anything, and if one cannot be worked out, all pairs are tried. More of
them come from `where`, for `from a, b where a.id = b.id`. If the last join is no left join, it asks the whole of `where` itself, without a `Filter`, so that nobody holds all pairs of both tables.
Tables are joined in the order in which they stand: nobody looks for a better one.

**One row after the other:** `run.folded` hands on the rows of a plan, and nobody keeps them but the right side of a join, `Sort` and `Distinct`. Behind a `limit` and `offset` of up to 100,000 each, `Sort` keeps at most about twice as many as they need; `Group` keeps its keys and what its aggregates have so far. A file is read twice, since the kind of a column is known only at its last row:
`load.table` finds the kinds, `load.rows` gives the rows. So it has to be a file and no pipe, and one that changes in between is an error where the kinds do not fit any more. Only columns are kept whose names stand in the query.
If a key of a join cannot be worked out for a row, only this row goes through all rows of the right side: so an error of another row does not come where the condition is false before it.

**Behind `group by`** the same `typing.checked` is used, with `Names.group`: `grouping.replaced` says for each part of an expression, from the outside in, whether it is a key or an aggregate, and gives its column behind the `Group`. So `sum(a) + 1` and `having` need nothing
of their own. `grouped.staged` finds the aggregates of `select`, `having` and `order by` before that, in the syntax (`parts.found`), and puts what stands in front of `as` in the place of its name. `typing` hands its `checked` to `grouping`, since two files may not use each other. Which aggregates there are and what they take stands in `aggregates`; `group` works out the steps `Group` and `Distinct`, and `totals` one aggregate. A call of anything else goes to `functions.checked`.

## Where SQL surprises, and what we do

- **null:** three-valued as in the standard and in SQLite: `null = null` is null, `false and null` is false, `where` and `on` keep only what is true. `group by` and `distinct` take all nulls as one, aggregates pass over them, `sum` of nothing is null and `count` 0. Without `group by` all rows are one group, also if there are none. In an order null comes first.
- **A cell** is null if it is empty, also as `""`, which `std.csv` does not tell apart. A column is whole numbers if all its cells are, else numbers, else text. `007`, `+5` and what does not fit into 64 bits are text, so that nothing is lost; so are numbers with a point beside a whole one beyond 2⁵³, which an F64 would round. Digits behind the point that an F64 has no room for are lost: `1e-400` is 0.0. A null in an answer with one column is an empty line, which `std.csv` refuses to read again. A column with only empty cells is of the kind `Nothing`, which goes with every other one.
- **Whole numbers and F64** mix, the result is an F64; they are compared exactly. `7 / 2` is 3, cut toward zero, and `x / 0` and `x % 0` are null: all as SQLite.
- **Names behind `as`:** in `order by` such a name comes before a column of the same name, in `group by` and `having` behind it, as in SQLite. `=`, `<>`, `is`, `like`, `in`, `between` bind less than `<` and `>`.
- **Ties** keep the order of the file. The order of texts is that of their characters, capitals first. Names of tables and columns have no large and small letters.
- **`like`** takes `%` and `_`, has no escape, and `a` to `z` are the same as `A` to `Z`, as in SQLite. `lower` and `upper` know all letters, not only those of ASCII.

- **`substr`** counts from 1, from the end for a negative start, and backwards for a negative count: all as SQLite, also from 0 on. `trim` takes away blanks only, or the characters of its second argument.
- **`round`** gives an F64, takes a half away from zero and goes by the exact value: `round(2.675, 2)` is 2.67. Fewer than 0 places are 0.
- **`case`, `coalesce`** work out only what they need. `between` works its value out twice.

**On purpose not as SQLite:**

- `case` and `coalesce` give values of one kind. A whole number beside an F64 becomes one, so `coalesce(price, 0)` is `0.0`; SQLite says 0, and then `/ 2` cuts or does not, row by row.
- `||` takes every kind and writes it as in a cell: `true`, and all digits of an F64, where SQLite keeps 15. `like`, `length`, `lower` and the like take only texts: write `cast(price as text)`.
- `--json` refuses two columns of the same name, since most readers keep only the last one.
- What does not fit is an error, never another number: SQLite turns `9223372036854775807 + 1` into an F64 without a word (only its `sum` fails), and an F64 that is too large into `Inf`.
- Kinds are checked before anything runs: `price > 'a'`, `where price` and `1 + 'a'` are errors with a place. SQLite says that every text is larger than every number.
- A whole number that an F64 would round is an error in `case`, `coalesce`, `round` and `cast` too, where it has to become one. In a sum such as `k + 0.5` it is rounded, as all F64 are.
- `having` needs no `group by` and no aggregate, and `order by count(*)` none in `select`: then all rows are one group. SQLite refuses both.
- `cast` of a text that is no number, or of a number that does not fit, is an error. SQLite makes 12 of `'12abc'` and 0 of `'abc'`. An F64 is cut toward zero, and so is a text such as `'12.9'`; `'1e3'` is 1000 and not 1.
- A comparison gives `true` and `false`, not 1 and 0. `"citty"` is always a name, and an error if there is none; SQLite takes it for a text then.
- A column beside an aggregate has to be in `group by`. SQLite takes the value of some row.
- `select distinct` can be ordered only by what is selected.
- `sum` of whole numbers is an error only if the result does not fit; SQLite's also if a step in between does not. `sum` and `avg` of texts and truth values are errors.
- A name behind `as` is not known in `where`.
- `using (id)` with two columns `id` on its left side is an error; SQLite takes the first one. So are two tables with one name in the query, as in `from a join a`.
- `join` needs `on` or `using`, and `cross join` and a comma have neither. `on` can speak only of the tables up to its own.
