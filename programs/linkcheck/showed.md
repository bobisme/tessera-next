# What linkcheck showed

Written from the guide alone, on 2026-12-30: [the request](task.md), then three files of 590 lines with their tests. What got in the way, in the order in which it did:

1. **`?` in a function that gives an `Option`** was in the guide and not built. The program wants it in seven functions. It is built now, also in the lines of a `for`.
2. **`'0'..='9' →` in a pattern.** Only whole numbers have ranges there, and the guide shows no others. Written with `if '0' ≤ rune ≤ '9'`. A question for Bob.
3. **A function of my own called `scan`** is refused, since the library has a `scan` for an `Array` too. The message says what to do. Four more names of values were refused because they already had
   a value at that place: right each time, and quickly repaired.
4. **`return` in the middle of an `if`** does not exist. The message names `guard`, and that made it shorter.
5. **`check` lists calls of which it cannot tell whether they keep `shrinks length(text) - i`.** All of them do. Behind `if i ≥ length(text) then … else` it sees that for `i + 1`, but not for a place that another function gave
   back.

Left open at first, all of them rare: the third of `State`, `State 1`, `State` is `#state-2` on GitHub, and was not found here; links in `<!-- … -->` counted. Both are right since the program reads
Markdown with the package that it shares with `site`. Four spaces in front still make no code. New: backquotes can pair up across a line `===`, which is a heading on GitHub and here a part of its paragraph (bn-257v).

**With the package** (the same day): 295 lines instead of 666. On 11,064 files of others, both versions name the same 24,000 dead links and paths but for 14, and in those files the old one was wrong each time: `_program_` in a
heading, links in a comment, `\[`. A fence in a list item that is closed too far to the left ends with the item, as on GitHub; a test had it otherwise.
A reviewer found what these files do not have: at first the package took only what is a link on GitHub, so `linkcheck` said nothing of eight kinds of `](target)` that the request counts, such as one whose `[` stands
in the paragraph before, or a link in a table cell beyond the head. No test asked for them, neither here nor before. Now the package says of them, too, and they are tests.
Lists thousands deep on one line, `- - - …`, and thousands of `[` before the first `]`, or of pictures in pictures, take the square of their size here since then, as in `site`.
At first it was also slower: 73.8 G instructions on 2,340 files, where the old one took 45.5. `perf` and `tessera explain memory` named two lines: a list behind `∈` that was made anew for each character (bn-27ck), and
tests for headings, fences and `---` that took each line apart first. Now it is 39.7 G, with a third less memory.

What helped:

- Somebody else's Python version of the request, on 8,500 random folders. It found that a fence in a list item hid the rest of the file, and that backquotes in two items could swallow a link.
  My tests knew neither, since I had not thought of them for the program.
- The tests from promises found a mistake that my own tests had missed: a title that ends in a backslash, `[a](b "c\`, stopped the program.
- `Array.drop` in a loop over the text made it four times as slow with twice the text. Nothing warned of that; a file of 8,000 lines showed it.
- Tests on a disk in memory: each one is a list of files and the lines that should come out, in the same table as every other test.
