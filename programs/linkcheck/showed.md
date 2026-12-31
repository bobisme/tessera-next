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
Markdown with the package that it shares with `site`. Four spaces in front still make no code. A line `===`, which makes a heading on GitHub, ends its paragraph here, so backquotes do not pair up across it (bn-257v).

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

## `--web`

Written on 2026-12-31 from the guide alone, by an agent that did not know the compiler: 224 lines, of which 88 were tests; after the review it is about 300. `std.http` and `std.task` go well together: 300 addresses on 50 names of a server on the same PC took 0.2 s, with 100
requests at the same time and never more than 2 for one name. By hand on our own files: 133 addresses in 44 s, 2 dead, 8 not checked (six pages of publishers say 403 to programs, two were too slow). What got in the way:

1. **`Redirected(address)` does not say whether it was a 301 or a 302,** and a redirect on the same server is followed without a word. So the program never says that an address has moved, and the last line says `moved unknown`.
   Nor can it count the steps on one server: each server on the way has five of its own. And a page to which another address on its server leads is asked twice, if it stands there too.
2. **A server that does not exist is a `NoAnswer(String)`** like one that refuses the connection. The program compares the words `Name or service not known`, which other systems do not say.
   In the same way `Untrusted` is a wrong certificate of the server, and also a PC whose own certificates cannot be read.
3. **A page is read to its end,** or up to 8 MiB, only to hear its code. `LimitExceeded` and `InvalidText` come only behind a good code, so they mean that the page is there; the guide does not say that.
   A page that answers 200 and then is too slow for 10 seconds, shorter than it said or packed although nobody asked for that is `not checked`, though it is there.
4. **The time counts for each server and not for an address,** since two Timestamps cannot be subtracted: up to 60 seconds in place of 10 if five redirects lead to five servers.
5. **At most two requests for one server** is no word of `mapConcurrent`. One call inside of another does it: the servers outside, the pages of each inside. A redirect to another server would go past that, so the program goes in rounds: first all
   addresses, then those they led to. That is short and right, but each round waits for its slowest page.
6. **No test can see how many calls are under way,** since a site of `std.http.pretend` answers at once. Only the run by hand shows it.
7. **The guide does not name** `std.http.redirect`, six of the errors and the 8 MiB. `tessera show std.http.get` finds nothing.
8. `f(x: I64) ← x` is refused with "expected → and the type of the result"; `std.http.with(x)` with "std stands only in front of a module of the library", where the reason is the word `with`.

Left open: a password with a `"`, `<`, `>`, a backquote or a `\` in it, or in a table a `|`, ends an address that just stands in the text, so the part in front of it is printed.
   What has a `:` and later an `@` is called `an address with a password`, also a harmless `https://a.b:80/c@1`, but not `https://a.b/@me`. A link around a link in the words of a picture, `![a [b [c](d.md) e](https://x.y) f](g.png)`, is missed.

**The review** found what no test had asked for: a password behind `https:///`, or in the path of a redirect, was printed; signs that clear the terminal came through, which they still do without `--web`; a PC without certificates called every page dead; 160,000 brackets in a row took
14 seconds; `https://a.b.:8443` was no address. All of that is repaired and has a test.
The password took three rounds: each time the program looked for the forms that somebody had thought of, and the reviewer found another. Now it asks what is surely harmless. The two at a time held with 600 addresses.

What helped: the property "every address is found out about, whatever stands in it" found two places beyond the end of a text at once.

For 1 to 4 there is [a proposal](../../notes/http.md#what-linkcheck---web-lacks).
