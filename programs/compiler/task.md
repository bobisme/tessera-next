# compiler

The compiler of Tessera, in Tessera. So far its first two pieces: the lexer and the parser, `lexer.ml` and `parser.ml` in OCaml, `src/lexer.tes` and
`src/parser.tes` here. `src/main.tes` is a command around them that shows what they find, so that both can be compared:

- `compiler tokens FILE`: the tokens
- `compiler tree FILE`: the syntax tree
- `compiler library FILE`: the same with the rules for files of the library, such as `Array.map(...)` as the name of a function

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

## Mistakes

A mistake ends the program with code 1. It prints nothing else, and `LINE:COLUMN: MESSAGE` to the error output, with the words of the OCaml
compiler. A file that cannot be read: code 1 and `reading FILE: NotFound`. Other words than those above: code 2 and how to call it.

## How it is checked

`test/tokens.ml` and `test/trees.ml` print the same forms from OCaml. Both have to agree byte for byte, for all `.tes` files of the repository, the programs in
`test/refused`, and at least 5,000 damaged pieces of them: `./check tokens SEED COUNT`, `./check tree SEED COUNT` and `./check library SEED COUNT`. A few pieces
are in the suite.

One difference is known: the OCaml lexer names the place of bytes that are no UTF-8, and lets them pass in a comment. Here `fs.readText`
refuses the whole file: `reading FILE: InvalidText`.
