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

## And the links that lead out

*(Asked for on 2026-12-31.)* `linkcheck` says nothing about links to other servers. Pages out there go away too, so I want to find those as well:

    linkcheck --web notes guide README.md

`--web` is the first word. Without it everything stays as it is, and nobody is asked anything. With it I get all of the above and also the addresses that begin with `http://` or `https://`: in a link or picture,
`<https://…>`, and one that just stands in the text, which ends at a blank or at one of `<`, `>`, `"` and a backquote; the signs `.,;:!?'*_` and a `)` without its `(` at the end do not belong to it. If no name follows, as in `https://...`, it is only talk about addresses, but not in a link. Those in code or between backquotes do not count, nor one in the words of a link: there the link counts.

    notes/a.md:12: https://example.org/old is dead: 404
    notes/a.md:14: https://gone.example/ is dead: there is no such server
    notes/a.md:20: https://example.org/a has moved to https://example.com/b
    notes/b.md:3: https://slow.example/x could not be checked: no answer within 10 seconds
    2 problems in 48 files
    31 addresses: 2 dead, 1 moved, 1 not checked

These lines stand among the others, in the same order. The last line is there only with `--web`. For one it is `1 address`.

**Dead** is what will not come back by itself: the codes 404 and 410, a server whose name does not exist, a certificate that is wrong or too old, and what is no address at all, as in `[a](https://...)`. Only this is a problem: it counts in the line with the
problems, once for each place, and for the exit code. The last line counts addresses. **Not checked** is everything else that went wrong: 401, 403, 429, 500 and above, any other code, no answer in time, a connection that breaks off or is refused, an answer that nobody understands. Many servers do not like programs, and
I do not want to hear every day that a page is dead that I can open. Say in a few words what happened. The same for an address with a name and a password in it: do not ask, and do not print it.

**Moved.** Follow redirects, to other servers too, up to 5 for one address. If the end is dead, the address is dead; say where it led: `https://example.org/old is dead: 404 at https://example.com/gone`. If the page is there,
all is well, but if every step on the way there was one that is meant to last (301 or 308), tell me the new address so that I can write it down. It is no problem and does not count for the exit code. Do not tell me of the others (302, 303, 307).

**A page is alive** if the server says so (200 to 299), however long it is and whatever is in it: a picture, a PDF of 50 MB, text in an old encoding. Do not load more of it than you need.

**Be polite and quick.** Each address is asked once, also if it stands in ten places; what stands behind the `#` does not make it another one, and nobody looks whether there is such a heading. Many servers at the same time, but never more than two requests at a time to the
same one, also after a redirect. `http://` and `https://` of one name are the same server. An address gets 10 seconds. Print each place where it stands.

An address can have letters such as `ä` in its path; a browser turns them into `%C3%A4`, so do that too.

Tests must not ask any real server.
