# `check` looks only at what has changed (bn-15j)

Aim: after changing one body in 352,000 lines, `check` below 0.5 s and `test` below 1 s. Measured on 2026-12-28 with 201 files of 1,760
lines ("large") and 1,001 files of 350 lines, on a busy machine. Instructions in millions, since times vary.

## Where the time went

2.5 s, 39,200 M: tokens 1.0 s, parser 0.45, names 0.25, bodies 0.7, effects 0.2, promises 0.1; making Core nearly nothing. Within that the
garbage collector took about a third. Reading and digests: 0.02 s.

## Steps

1. **Waste (a).** The lexer tried 45 signs one after the other, and the parser compared tokens with the general `=`. A young heap of 8 MB and
   `space_overhead` 400 (since 2026-12-29 1000: 3 % fewer instructions, 3 % more memory for `check` and 14 % for `clif`); a larger young heap needs fewer instructions but more time, since it does not fit into the cache. Now 25,900 M,
   2.0 s. A program of 300 lines: 191 M → 99 M.
2. **Several cores (b): no.** The checker has state for the whole process (`Types.undo`, `Scope.hints`, ...), the total work stays the same, and
   the other agents need the cores. Four of them on the tokens and the parser would have left more than 1.2 s.
3. **Results kept on disk (c).** 331 more lines in `src` and `bin`.

| `check`, large project | before | now |
|---|---|---|
| first run | 2.5 s, 39,200 M | 2.6 s, 30,500 M |
| nothing changed | 2.5 s | 0.14 s, 1,500 M |
| one body, or a function more without `pub` | 2.5 s | 0.24 s, 3,100 M |
| a mistake in a body | 2.5 s | 0.20 s |
| a signature that one file uses | 2.5 s | 0.34 s |
| a signature in a file that all use, also through others | 2.5 s | 2.3 s |
| `test` after one body | 2.6 s | 0.53 s, 7,700 M |

1,001 files: the same or a little less. 88,000 lines: 0.08 s for one body, 0.15 s with `test`. The first run writes 54 MB. `test` reads all
functions back (0.3 s of its time), since Core is made of the whole program.

## How it works

- `src/kept.ml` keeps four things for each file in `~/.cache/tessera/checked`: a **header** (what others can see of it), **facts** (types,
  constants, the functions that say an effect), its **effects** (who mentions whom, read only if something is worked out anew) and the **rest** (functions,
  tests), which only `test`, `build` and promises read.
- The key is a digest of the compiler, the path, the text, what the file has asked of others when it was checked last, and what these *offer* now, with all that this hangs on in
  turn ([kept by name](kept-by-name.md), piece 2). So an entry never has to be deleted because something else changed, and workspaces share results. What a file offers has columns but no lines: a line more at its top changes nothing for others.
- Offered is all in front of the ← of a function, and everything of types and constants. Functions without `pub` do not count, with two
  exceptions: `toJson`, `fromJson`, the look in a text, operators, 0 and 1 below a type (`counts_everywhere` in `scope.ml`), and all of them if a constant of the file has no type, since it gets that of its value.
- **Some answers hang on the bodies of functions in other files**, so the facts say into which files, and with which text. If one of them has changed, that
  answer is worked out again. They are: promises, limits that only the evaluator can judge (all files below this one), the way back of a function with
  `shrinks`, and whether a look in a text calls a function that the value holds. Of more than eight files only one digest is kept, of all files
  below this one, so what is kept grows with the files and not with their square.
- All else about effects hangs on signatures: if each function mentions only functions that say no more than itself, none does more than it says. So that is
  kept for each file. If one file is not right, the effects of the whole program are worked out, for the messages.
- **Nothing may go through the whole program for each file**: neither all types nor all paths, also in what is kept. `test/walks.ml` counts the items
  gone through and the bytes kept for 8 and 32 files, as part of `./check kept`; `./check growth` counts instructions (bn-1uwq).
- Only files without a mistake are kept, also if others have some. A program below 100 KB keeps nothing,
  and `--all` uses nothing that is kept.
- Each kept file begins with a digest of its name and content. If anything is damaged or gone, the check does the work itself. Files are
  written under another name first. After 7 days without use they go, and the oldest ones if all together have more than 4 GB.
  `TESSERA_CACHE_LIMIT=10GB` (or `500MB`) sets another limit. It is not in `tessera.toml`, since one folder serves all projects.

## How it is checked

`./check kept SEED COUNT` edits a program step by step, also through versions with mistakes: signatures, types, constants, effects, `pub`,
files with other names, damaged and misplaced files in the cache, three processes at once. Each version is checked with what is kept from all
versions before, and without. Mistakes with their places, or the finished Core with the lines in its messages, have to be the same.
180,000 versions: 0 wrong. It found one mistake of mine: a good file under the name of another one counted. 250 versions run in every `./check`, with
44 fixed edits that also say which files have to be checked anew.
**Whoever lets the checker of one file see more of another** has to add that to `Kept.header`, and an edit to `one_change` in `test/kept_same.ml`.

## Left out

- A changed signature in a file that everybody uses checks everybody anew, also those who do not use this name. Keys for each name would
  help, but one that is forgotten there would accept a wrong program. Only with a real project that suffers from it.
