# compiler

The compiler of Tessera, in Tessera. So far its first piece: the lexer, `src/lexer.ml` in OCaml, `src/lexer.tes` here. `src/main.tes` is a
command around it, `tokens FILE`, that shows what the lexer finds, so that both can be compared.

## What goes in

A file of Tessera, UTF-8, at most 8 MiB.

## What comes out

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

A mistake ends the program with code 1. It prints no tokens, and `LINE:COLUMN: MESSAGE` to the error output, with the words of the OCaml
lexer. A file that cannot be read: code 1 and `reading FILE: NotFound`. No file: code 2 and `usage: tokens FILE`.

## How it is checked

A small OCaml command in `test/` prints the same form from the OCaml lexer. Both have to agree byte for byte, for all `.tes` files of the
repository and for at least 5,000 damaged pieces of them.

One difference is known: the OCaml lexer names the place of bytes that are no UTF-8, and lets them pass in a comment. Here `fs.readText`
refuses the whole file: `reading FILE: InvalidText`.
