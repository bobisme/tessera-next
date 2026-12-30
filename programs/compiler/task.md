# compiler

The compiler of Tessera, in Tessera. So far: the lexer, the parser, the types with the check whether a value fits (`types.ml`
and `fit.ml`), and the first stage of the rest of the type checker (`notes/checker-in-tessera.md`), under the same names in `src/` here. `src/main.tes` is a command around them that shows what they find, so that both can be compared:

- `compiler tokens FILE`: the tokens
- `compiler tree FILE`: the syntax tree
- `compiler types FILE`: what comes of steps with types, see below
- `compiler library FILE`: the same with the rules for files of the library, such as `Array.map(...)` as the name of a function

`src/checker.tes` is a second command, until the checker is whole. `checker LIBRARY FILE ...` shows checked programs, each with all files that it uses, see below. LIBRARY is `lib/prelude.tes`; without a
FILE it shows the library itself, checked: what it declares, and each of its definitions. `checker mistakes LIBRARY FILE ...` prints only the mistakes, for `./check growth`. `checker check LIBRARY FILE` prints them as `tessera check FILE` does, see below.

## What goes in

A file of Tessera, UTF-8, at most 8 MiB.

## What comes out: tokens

One line for each token, the last one is `end`:

```text
LINE:COLUMN [first] [glued] KIND [VALUE]
```

- Line and column count from 1, the column in characters.
- `first`: the token is the first of its line. `glued`: no white space and no comment stands in front of it. The first token of a line, and
  of the code in a text, is not glued.
- KIND and VALUE: `int` and `float` with the number, `text` with quotes and escapes, `rune` as `'a'`, `lower`, `upper`, `word` (reserved)
  and `sign` in its main spelling, `×` for `*`; `end`.
- `format` is a text such as `f"a {b}"`. Its parts follow on lines two spaces further in: `letters "a "`, or `code`, with its tokens again
  two spaces further in. The last of these is the `end` at the closing brace.

For the lines `a ← 2*x` and `f"n {a}"`:

```text
1:1 first lower a
1:3 sign ←
1:5 int 2
1:6 glued sign ×
1:7 glued lower x
2:1 first format
  letters "n "
  code
    2:6 lower a
    2:7 glued end
3:1 first end
```

## What comes out: the tree

One line for each node, its parts below it, two spaces further in: `[LINE:COLUMN] KIND [WORDS]`. The place is there if the tree has one. The kinds are those of
`src/syntax.tes`; `test/trees.ml` and `src/tree.tes` name them all. For `half(n: I64) → I64 ← n // 2`:

```text
1:1 function half
  param
    1:6 name n
    1:9 type I64
  result
    1:16 type I64
  1:24 floorDivide
    1:22 value n
    1:27 int 2
```

## Steps with types

`compiler types FILE` reads one step from each line and does it. The words of a line are separated by tabs, numbers and names within a word by
spaces. Types have numbers from 0, in the order in which they are made. Steps that ask print a line (`show` one for each type).

| Step | |
|---|---|
| `con NAME PARTS`, `tuple PARTS`, `fun PARAMS RESULT`, `var NAME`, `fresh` | makes a type of others; `fresh`: an unknown one |
| `put TYPE NAMES PARTS` | makes this type with others in the place of its parameters |
| `type NAME PARAMS MARKS`, then `field NAME TYPE [default]` or `case NAME PARTS [WORD]` | declares a type. MARKS: `ordered`, `opaque`, `library` |
| `own SIGN ASKED` | below the last type stands `+ - × < 0` or `1`, and asks this of its parameters: `Ord:0 Num:1` |
| `given GROUP NAME`, `returns [TYPE]` | what the signature says; what the function around it returns |
| `unify A B` | makes both equal: `good` or `no`. What was learned before a `no` stays |
| `attempt`, then `keep` or `back` | `back`: as if nothing since `attempt` had been done, types and `returns` included |
| `again`, `peek TYPE` | right behind `back`: does it once more; or only shows a type as it was before `back` |
| `show TYPES`, `holds A B`, `shape NAME PARTS`, `names TEXT`, `group GROUP TYPE`, `order TYPE` | ask `src/types.tes` |
| `demand GROUP TYPE`, `expect A B`, `inside TYPE`, `error WANT TYPE`, `result GOOD BAD TYPE handOn` or `keep` | ask `src/fit.tes`: `good`, a value, or the message |

## Checked programs

`checker` prints `---- FILE` in front of each program, and in it `-- report.tes` in front of each of its files, each behind those that it uses, the one that was given last.
A mistake in one of them is its result, and the command still ends with code 0.

- First what the file declares: `type NAME PARAMS [ordered] [opaque]` with its `field`, `case` and `own` lines, and `signature NAME ID : TYPE [where GROUPS]`.
- Then for each definition a line `== LINE:COLUMN KIND NAME` and its typed tree, or its first mistake as `LINE:COLUMN: MESSAGE`. A line of the tree is
  `LINE:COLUMN KIND [WORDS] : TYPE`, its parts two spaces further in. Local names are counted anew in each definition: `line#1`.
- Between the parameters of a function and its body: `requires "WORDS"` with the condition, and `shows "NAME"` for each value that a message shows, and in the library `advice`, a text behind the message; `validates` with the condition
  and the `Err`; `ensures [LINE] "WORDS"` with the patterns that have to fit (`fits`), those of the lines above it (`unless`), the condition and `shows`.
- For a type whose cases have words: the function that reads them, `State.parse`, with its body. The body of an own `toJson` ends with the test whether its text is JSON.
- In front of the lines of a property: `draw NAME : TYPE` for each value.
- In front of the tree of a definition: `LINE:COLUMN: nobody uses this ...` for each such name. If the definition has a mistake, only that is said.
- `not built here yet: ...` as the message: this checker does not know that form yet. It says nothing about the program.
- At the end of each file `== together`: what only all files of the program show, effects, calls that are certain to break a `requires`, as in `half(-1)`, and places that are none, as in `[1, 2][5]`: `LINE:COLUMN: MESSAGE` for each mistake that stands in this file. If any definition of the
  program has a mistake: `not asked, since there is a mistake`; a name that nobody uses is none here. If this checker does not know a form in one of them: `not asked, since a form in this program is
  not built here yet`. `LINE:COLUMN: not built here yet: what NAME does`: nobody was asked about this call, since that needs this function of the library, which has such a form. Today none of them has one.
- Not asked yet, and nothing says so there: lengths and limits in types that cannot be proven. A program without a message here
  can still be refused by `tessera check`.
- A mistake in the names of a file is all that is printed of it. Of the files that use it: `nothing is said about it, since a file that it uses has a mistake in its names`.
- If a file cannot be read, has a mistake in its form or uses itself through others, only that is printed, for all files under the name of the one that was given.
- `report.tes:LINE:COLUMN: MESSAGE` if a mistake stands in another file than the one that is shown: in a constant of that file.

`test/checked.ml` prints the same from OCaml, `./check checker SEED COUNT` compares all files, the refused programs and COUNT damaged ones.

## Mistakes as `tessera check` prints them

`checker check LIBRARY FILE` prints the mistakes of one program to stderr, byte for byte what `tessera check FILE` prints there, with the same exit code: the path, the line, a mark below the place.

- 0: a good program. 1: it has mistakes. 2: FILE cannot be read.
- 3, only here: the checker met a form that it does not know, `not built here yet: ...`, so nobody knows whether the other messages are all.
- stdout, where the compiler prints its hints: `not asked: lengths and limits in types, hints`. Nothing if FILE cannot be read.
- First the mistakes in the names of all files, then those in the definitions, file after file, each behind those that it uses. If there is a mistake that only all files together show, all are sorted by path and place.
- Different from the compiler: a file that is no UTF-8 or has more than 8 MiB ends with 3 here, since `fs.readText` refuses it.

`./check checker` compares both from outside for all files, all refused programs and each tenth of the damaged ones and of those with odd types. `test/refused/messages.txt` has programs for the order.

## Mistakes

A mistake ends the program with code 1. It prints nothing else, and `LINE:COLUMN: MESSAGE` to the error output, with the words of the OCaml
compiler. A file that cannot be read: code 1 and `reading FILE: NotFound`. Other words than those above: code 2 and how to call it.

## How it is checked

`test/tokens.ml` and `test/trees.ml` print the same forms from OCaml. Both have to agree byte for byte, for all `.tes` files of the repository, the programs in
`test/refused`, and at least 5,000 damaged pieces of them: `./check tokens SEED COUNT`, `./check tree SEED COUNT` and `./check library SEED COUNT`. A few pieces
are in the suite. For the types, `test/steps.ml` does the steps in OCaml, and `./check types SEED COUNT` compares COUNT files of random steps, half of them with
the types of our programs.

One difference is known: the OCaml lexer names the place of bytes that are no UTF-8, and lets them pass in a comment. Here `fs.readText`
refuses the whole file: `reading FILE: InvalidText`.
