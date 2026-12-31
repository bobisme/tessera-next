# What linkcheck showed

Written from the guide alone, on 2026-12-30: [the request](task.md), then three files of 590 lines with their tests. What got in the way, in the order in which it did:

1. **`?` in a function that gives an `Option`** was in the guide and not built. The program wants it in seven functions. It is built now, also in the lines of a `for`.
2. **`'0'..='9' →` in a pattern.** Only whole numbers have ranges there, and the guide shows no others. Written with `if '0' ≤ rune ≤ '9'`. A question for Bob.
3. **A function of my own called `scan`** is refused, since the library has a `scan` for an `Array` too. The message says what to do. Four more names of values were refused because they already had
   a value at that place: right each time, and quickly repaired.
4. **`return` in the middle of an `if`** does not exist. The message names `guard`, and that made it shorter.
5. **`check` lists calls of which it cannot tell whether they keep `shrinks length(text) - i`.** All of them do. Behind `if i ≥ length(text) then … else` it sees that for `i + 1`, but not for a place that another function gave
   back.

Left open, all of them rare: the third of `State`, `State 1`, `State` is `#state-2` on GitHub, and is not found here; links in `<!-- … -->` count; four spaces in front make no code.

What helped:

- Somebody else's Python version of the request, on 8,500 random folders. It found that a fence in a list item hid the rest of the file, and that backquotes in two items could swallow a link.
  My tests knew neither, since I had not thought of them for the program.
- The tests from promises found a mistake that my own tests had missed: a title that ends in a backslash, `[a](b "c\`, stopped the program.
- `Array.drop` in a loop over the text made it four times as slow with twice the text. Nothing warned of that; a file of 8,000 lines showed it.
- Tests on a disk in memory: each one is a list of files and the lines that should come out, in the same table as every other test.
