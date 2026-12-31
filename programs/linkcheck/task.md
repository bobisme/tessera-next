# Which links in our notes lead nowhere?

We have about fifty Markdown files: notes, a guide, a README. Files get renamed, headings get rewritten, and nobody notices that something
pointed there. Make me a command that finds these places.

    linkcheck notes guide README.md AGENTS.md

I start it in the top folder of the project. Each word is a Markdown file or a folder; of a folder I mean all files in it that end in `.md`, also
in the folders below. Leave out files and folders whose name begins with a dot or an underscore. Without any word it takes the folder in which I am.

It should print something like this:

    README.md:14: there is no file guide/WRITTING.md
    guide/PACKAGES.md:80: there is no heading #using-packages in guide/PACKAGES.md
    notes/lexer.md:9: #state is not clear: this heading stands 2 times in notes/parser.md
    notes/lexer.md:31: src/lexer.ml is gone
    4 problems in 48 files

and end with exit code 1. If all is well: `no problems in 48 files`, and exit code 0. For one it is `1 problem` and `1 file`. A file that I name twice counts
once. It does not go into folders that are only linked to. If I name a file or folder that does not exist, or one of the
files cannot be read, say so on stderr and end with exit code 2.

**Links.** `[words](target)` and pictures `![words](target)`, with or without a title: `[words](target "title")`. Our lines break anywhere, so the
words often begin on the line above: take every `](target)` as a link, and say the line of the `](`. The target and its title stand on one line. A target has
no spaces, and brackets in it come in pairs, as in `a_(b).md`. It can also stand in `<…>`, and then it may have spaces. The target is a path from the folder of the file in which the link stands. One that begins with `/` starts in the
top folder. It can lead to a file or a folder. `%20` in it is a space, and so on. What begins with `http:`, `https:` or `mailto:`, in fact with any word and a
colon, does not count: do not look at it.

**Headings.** `other.md#some-heading` and `#some-heading` have to lead to a heading of that file: a line with one to six `#` and a space. The name
that GitHub makes of a heading: small letters, every space becomes a `-`, letters, digits, `-` and `_` stay, everything else goes away. So `## What's new, in 2.0?` is
`#whats-new-in-20`. Backquotes and stars go away like any other sign. Of a link in a heading only the words count, and `#` signs at the end of
the line do not. If the same name stands more than once in the file, a link to it is not clear, and
that is a problem too. GitHub calls the second one `#some-heading-1`; such a link is fine. A heading behind a path that is no `.md` file, such as `lib.rs#L20`,
does not count, only the file does.

**Paths in backquotes.** We often write `src/lexer.ml` or `src/lexer.ml:120`. If the text between two backquotes is a path with at least one `/` and a
file ending (letters or digits behind the last dot), and consists only of letters, digits, `.`, `-`, `_` and `/`, then this file has to be there: from the
folder of the Markdown file or from the top folder, either is fine. A `:120` or `:120:7` behind it does not count. What begins with `/`, `~` or `.maw/` is not ours: leave
it alone.

**Code.** Between two lines of three or more backquotes (or `~~~`) stands code. Nothing in there counts, no link, no heading and no path. A `[a](b)` between
backquotes on a line is no link either.
Such a text between backquotes ends with as many of them as it began with. It may go over the end of a line, but not out of its paragraph, list item, row of a table or
heading; if the end is missing, the backquotes are signs like any other. A `\` in front of a sign takes its meaning away, but not between backquotes.

One line for each problem, in the order of the files (by path) and of the lines. If a line has several, from left to right.

Write tests as well. I want to be able to believe it when it says that there are no problems.
