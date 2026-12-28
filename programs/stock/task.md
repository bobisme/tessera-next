# stock

A command `stock FILE` for a small storeroom. The file has one move on each line, in the order in which they happened:

```text
in bolt 40
out bolt 38
```

- `in ITEM PIECES` brings pieces in, `out ITEM PIECES` takes them out. Pieces are 1 to 10000. Words stand apart by any white space.
- Blank lines, and lines whose first word is `#`, are skipped. They count as lines in messages.
- The result is a table with one row for each item, sorted by name: what came in, what went out, what is left. The name is 10 wide
  with spaces behind it, each number 7 wide with spaces in front. A row with less than 5 left ends with a space and `low`.
- The last line is `total` with the sums of the three columns, never with `low`.
- The first mistake in the file ends the program with code 1, prints nothing to the standard output, and goes to the error output
  as `FILE: line N: ...`: `unknown move "add"`, `"4x" is no count from 1 to 10000`, or `expected 3 words, got 2`.
- Mistakes in the form of a line come first. If there are none, taking out more than there is, is one:
  `FILE: line N: only 2 of bolt left, not 3`.
- A file that cannot be read ends it with code 1 and `reading FILE: NotFound`; no file at all with code 2 and `usage: stock FILE`.

It stands in four files, so that each can be tested by itself: `moves.tes` reads lines, `stock.tes` counts, `report.tes` writes the
table, `main.tes` puts them together.

## Worked out by hand

`in bolt 40`, `out bolt 38`, a blank line, `# second day`, `in nut 7`, `in axle 5`, `out nut 2`, `in bolt 1`:

```text
item           in    out   left
axle            5      0      5
bolt           41     38      3 low
nut             7      2      5
total          53     40     13
```

An empty file gives the head and `total` with three zeros.
