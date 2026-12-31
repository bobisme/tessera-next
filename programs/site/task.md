# Our notes as web pages

We write a guide and notes in Markdown, about fifty files in a few folders. Make me a command that turns them into web pages, which I can put on any
server that hands out files.

    site guide notes README.md --to public
    site guide notes README.md --to public --source https://example.org/ours/blob/main/

I start it in the top folder of the project. The words are Markdown files and folders; of a folder I mean all files in it that end in `.md`, also in the folders
below, without files and folders whose name begins with a dot or an underscore. A file that I name twice is one page. `--to` is needed, `--source` is not.

At the end it says what it did, and ends with exit code 0:

    47 pages, 3 files written, 1 removed

**Which page is where.** `guide/WRITING.md` becomes `guide/WRITING.html` in the folder behind `--to`. A `README.md` becomes the `index.html` of its folder. If there is no
`index.html` at the top then, make one that only lists all pages. Every page works if I copy the folder somewhere else, so all links between pages are relative.

**What is on a page.**

- Its title: the first heading, or the name of the file if there is none. It stands in `<title>` too.
- At the side the titles of all pages, by folder, as links; the page itself is marked with `aria-current="page"`.
- If it has at least three headings below the title: a table of contents, `<nav class="contents">`, with those of level 2 and 3, one inside the other.
- The text, in `<main>`.
- A field for the search.

**Markdown.** What we use, and it should look as on GitHub:

- Headings with one to six `#`. Each gets the `id` that GitHub gives it: small letters, spaces become `-`, letters, digits, `-` and `_` stay, everything else goes. The second one
  with the same name gets `-1` behind it, the third `-2`.
- Paragraphs, quotes with `>`, lines across (`---`, `***`, `___`).
- Lists with `-`, `*`, `+`, and with `1.` or `1)`, also inside of each other, with several paragraphs, code or a quote in one item. If a blank line stands between items or between
  the parts of one, its paragraphs are `<p>`, and otherwise the text stands in the `<li>` directly. A list with numbers starts with its first number.
- Tables, with `:--`, `:-:` and `--:`. A `\|` in a cell is a `|`. Rows that are too short or too long are filled up or cut.
- Code between lines of three or more backquotes or `~~~`. A word behind them says the language.
- In a text: `*a*`, `_a_`, `**a**`, `__a__`, code in backquotes, `[words](target)` with or without a title, `<https://…>`, a `\` in front of a sign, and a line that ends with `\` or two
  spaces for a new line. `snake_case_name` and `2 * 3 * 4` have no emphasis.
- Not needed: headings underlined with `===`, code by four spaces, links with the address elsewhere (`[a][b]`), footnotes, `&amp;` and the like: that stands on the page as it was
  written. We have no pictures. `![words](target)` becomes a link with these words.

**Signs of HTML in a text** are text: `<script>` stands on the page as `<script>`, wherever it was written, in a heading, a cell, a title, the name of a file. Only these do what they do
in HTML, and only outside of code: `<br>`, and `<kbd>`, `<sub>`, `<sup>` with plain text and the closing tag behind it, `<kbd>Ctrl</kbd>`. In small letters and without anything
else in them. A comment `<!-- … -->` is not on the page.

**Links.** They work as in Markdown: from the folder of the file, or from the top folder if they begin with `/`; `%20` is a space.

- To one of the pages: to its `.html`, with the `#heading`.
- To a folder: to its `index.html`, if it has one. Otherwise as the next.
- To another file or folder that is there: with `--source` to this address and the path behind it, `https://example.org/ours/blob/main/src/lexer.ml#L20`. Without it, only the words
  stay.
- `http:`, `https:` and `mailto:` stay as they are. Any other word with a colon, such as `javascript:`: only the words stay.
- What is not there, a file or a heading, is a mistake. Name all of them on stderr, with file and line, write nothing at all, and end with exit code 1:

      guide/WRITING.md:14: there is no file guide/PACKAGE.md
      notes/lexer.md:9: there is no heading #state in notes/parser.md
      2 dead links, nothing is written

**Code with colors.** A block of `tessera` gets a `<span>` around each comment, text (also `'a'` and `f"…"`, with all that is in its braces), number, reserved word and name with a
capital letter, with the classes `comment`, `text`, `number`, `word` and `type`. All other languages stay black. The text itself, copied from the page, has to be exactly what was
in the file.

**Search.** A file `search.json` with one entry for each part of a page, from one heading to the next: `{"title": …, "heading": …, "address": "guide/WRITING.html#loops", "text": …}`. `text` is
what one reads there, without signs of Markdown, code included. The field finds the parts that have all words that I type, shows the first twenty, those with the words in the
heading first, and takes a few lines of JavaScript, not a library. There is no other JavaScript on the page. Without it the pages work, only the search does not.

**Only what changed is written.** I look at the folder with a tool that copies new files to the server. So a file that would be the same as the one that is there is left alone. A page
whose Markdown is gone is removed. But never touch what you did not make: if the folder behind `--to` has files in it and none of them is yours, say so and end with exit code 2. If
I put a file of mine beside the pages later, leave it there.

If something else goes wrong, a word that is no file, a file that cannot be read, two files that would become the same page, say it on stderr and end with exit code 2.

Write tests. The one that I care about most: whatever somebody writes into the Markdown, no tag gets onto the page but those that you make yourself and the four above.
