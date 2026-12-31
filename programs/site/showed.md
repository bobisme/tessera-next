# What site showed

Written from the guide alone, on 2026-12-30: [the request](task.md), then eleven files of 2,087 lines with their tests, without a single `use`. What got in the way, in the order in which it did:

1. **`uses fs`** for all three was in the guide and not built. It is built now.
2. **Limits at a local function**, `go(i: I64[0..])`, are not built, as the guide says. I knew that from `linkcheck`, and wrote functions of the file at once.
3. **A list of records behind `=`** needs the name of the type at its first record: `assert entries = [Entry⟨…⟩, ⟨…⟩]` (`bn-1ami`, repaired the same day).
4. **A test cannot simply do something.** `must(fs.createDir("out"))` on a line of its own is refused, so there stands `assert isOk(fs.createDir("out"))`.
5. **Two names of mine, `words` and `find`,** were those of the library for the same first argument. Three more names had a value already. The messages said what to do each time.
6. **No text over several lines.** The style sheet and the script are 54 lines of `"…",` in a `join`, each quote in them escaped. A question for Bob.
7. **No character by its number** in a text: the mark that some editors write in front of a file is `String.from([must(Rune.fromCodePoint(65279))])`. A question for Bob.

**Full names instead of `use`:** nothing was unclear, and no line at the top had to be kept up to date. At first 192 of them stood there. While I wrote, types began to stand alone in a package
(`bn-2rhm`): 136 are left, all of functions. Two types had to get another name for that, `Piece` and `Problem`, which two files had each.

What helped:

- Once the compiler had no more messages, 93 of 95 tests passed at the first run. One of the two others was a mistake of the program (an empty list item counted as a blank line), one a
  mistake of the test.
- The tests from promises found two functions that stopped for a place behind the end of a text.
- Another Markdown library (markdown-it) as a judge: the same pages for our 33 files, and for 8,146 random texts 38 differences, of which none that was looked at is a mistake here.
- Sizes: 33 pages take 0.03 seconds. Three shapes took time with the square of their size: thousands of `<!--` without an end, of `[a](`, and of paragraphs below each other. A trial with 17 shapes
  showed the first two and a reviewer the third; no message did. For the third `tessera explain memory` named the line at once: the old state was read once more after the new one was begun, so
  each paragraph copied all before it. My two guesses before that were wrong. Lists and quotes
  that are thousands deep still take the square, and so does `a_ *` thousands of times in one paragraph. Lists indented line by line are worse: 500 deep, a file of 250 KB, take 17 G instructions.
- A reviewer found what the tests did not ask: a link in the folder with the pages led the program to files outside of it, and it replaced them. Tests have no links, so this is tried by hand
  on the real disk. Now `site.json` has a checksum for each file, and what is not as the program wrote it stays.

**With the package `markdown`** (the same day): 1,118 lines instead of 2,087; the reader and what a link leads to moved, 1,134 lines with their tests. Its pages for our 53 files are the same to the byte,
and against markdown-it nothing changed. What the package showed:

- The two readers did not agree on one thing: a picture in a link. `site` had dropped it, so nobody would have learned that such a picture is gone. Now it is named, and so is one in a table cell
  beyond the head, which GitHub does not show.
- What was made quicker for one is there for both: lists indented line by line, 500 deep, took 1.2 seconds and take 0.03, since a cursor knows where the first sign of its line stands. Targets such as `[a](<b`
  without an end, thousands on a line, took the square and do not any more.
- A local name `markdown` hides the package. The message says so and what to do.
