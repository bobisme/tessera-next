# The lexer of the compiler, in Tessera (2026-12-28)

`src/lexer.ml` as `programs/compiler/src/lexer.tes` (bn-124). By one agent, not reviewed. It had read the compiler and the OCaml lexer before, so
"few attempts" says little about an agent that has only the guide.

**Judgment: a lexer is good to write in Tessera, and as fast as in OCaml. That does not carry over to the parser as a matter of course:** there the
state goes through every function, and the one danger that showed up here gets large, see "Values that never change".

## Numbers

Best of 15 rounds in turn, on a machine that others used too. Instructions do not depend on them.

| | OCaml | Tessera |
|---|---|---|
| Lines of the lexer, with empty lines and comments | 251 | 239, of them 38 are tests and texts for messages |
| Characters | 8,839 | 10,980 |
| 4 MB of source to 1,037,884 tokens | 287 ms, 5.6 G instructions | 211 ms, 4.4 G instructions |
| Memory for it | 163 MB | 182 MB |

Compiling, on one core: `check` 14 ms, `build` 52 ms, `test` 57 ms. A program of one line takes 9, 17 and 18 ms. So 302 lines cost about 5 ms to check,
4 ms to the text for Cranelift, 26 ms for machine code and linking. If that grows in proportion, 5,900 lines take about 0.7 s, most of it
Cranelift. That is an estimate: nobody has compiled so much, and long lists of records are known to be slow.

`./check tokens SEED COUNT` compares both lexers. All 173 `.tes` files and 66,000 damaged pieces with several seeds gave the same, byte for byte; about
60% of the pieces have a mistake. The pieces are valid UTF-8, since `fs.readText` refuses anything else. So "this is not valid UTF-8" with its place is
the one message that this lexer lacks.

## Refused before the first run

Once, with five messages, all for things that were not built: local functions that call themselves (3), names in alternatives, `F64.parse`. After
they were built it compiled, and its first run and first comparison were right. In the small test programs beside it there were two mistakes of mine, both in
patterns of arrays (below).

## Values that never change

- **Mostly no trouble here.** A lexer has one state, and each token makes the next one. `⟨..s, i: end, glued: true⟩` reads better than five
  assignments, and since nobody holds the old one, it changes in place.
- It made one thing better: `Line` (number and start) does not change within a line, so a place is a subtraction. The OCaml lexer counted the
  characters from the start of the line for each token, 3% of the time of our tests. It counts on now.
- **Each function that reads returns a pair**, the token and the place behind it: `(token, end) ← text(s.line, s.i)?`. That is noise, but the compiler
  finds a forgotten one.
- **What it does not find is an old state.** After `(one, behind) ← atom(p)?` both `p` and `behind` are there, and `peek(p)` is a silent wrong
  answer. A name cannot be bound twice, so there is no way to let `p` go. Here only few places have two states. In `parser.ml` nearly every function
  calls three or four others. I wrote its part for types as a trial: 58 lines instead of 65 in OCaml, as clear, and with ten such places.

## Where it was slow

- The table of 46 signs. A local function that calls itself becomes an object each time the function around it runs, here for each sign: 7.2 instead of
  4.7 G instructions for the same function at the top of the file. One more condition (the first character) hides that now. If the parser
  has such places, a local function that is only called could get what it takes along as arguments, without an object.
- Text has to become an `Array Rune` first, 8 bytes for each character. That took 27 of the 211 ms.

## Where the guide misled me, or said nothing

1. **What a text costs.** `slice(text, i, i + 1)` and `length(text)` count from the start. 20,000 single characters took 0.3 s, and it grows with the
   square. Nothing in the guide says so, and nothing says "take `toRunes` first". An agent without the compiler's sources would write this.
2. "A function may call itself on a part of its argument, or on a smaller number", otherwise it needs `shrinks`. But its own example `go(i + 1)` counts up without
   `shrinks`, and so does everything in a lexer. `shrinks` was not built, so nobody noticed. Since bn-2ttt it is, and nobody has to write it: also a function that counts up works without.
3. The array patterns: `[a, .., b]` is refused, it has to be `[a, .._, b]`. The message, "expected a pattern, found ,", does not say it.
4. `for`, `is` and `loopDecreasing` are not built. None was missed; calls in the last place did it all.

## Messages

- "there is no function go" for a local function that calls itself without types. It says now what to do.
- "there is no F64.parse" sounded like a wrong name. It says now "or it is not built yet", as for the functions of a module.
- "Int is defined twice", when one is imported with a type and the other one stands in the file: it does not name the other place.

## Mistakes that it found

- `src/lexer.ml` took `'`, a new line and `'` as a character. All lines behind it had wrong numbers. Refused now.
- `glued` was only right for signs and numbers. Now it is for all tokens.
- The random programs put a text where a list was wanted, if they found nothing on one line.
- None in the code that the compiler makes. What it was tried on is a program without functions in records, large tables or files that use each other.

## The syntax tree

It can be written today. The compiler accepts this, for `src/syntax.ml`; `Definition` is shortened:

```tessera
pub type Type ← ⟨shape: TypeShape, at: Place⟩
pub type TypeShape ← Name(String, Array Type) | TupleOf(Array Type) | Kinds(Array Type) | FunctionOf(Array Type, Type)

pub type Pattern ← ⟨shape: PatternShape, at: Place⟩
pub type PatternShape ←
  Any | Named(String) | IntIs(I64) | TextIs(String) | RuneIs(Rune) | BoolIs(Bool) | CaseOf(String, Array Pattern)
  | Parts(Array Pattern) | Fields(Array (String, Pattern)) | Items(Array Pattern, Option Pattern, Array Pattern)
  | Between(Option I64, Option I64) | Either(Array Pattern)

pub type Expr ← ⟨shape: ExprShape, at: Place⟩
pub type ExprShape ←
  Int(I64) | Float(F64) | Text(String) | Character(Rune) | Bool(Bool) | Unit | Format(Array Piece)
  | Value(String) | Member(String, String) | Call(Expr, Array Expr) | Field(Expr, String) | Part(Expr, I64) | Index(Expr, Expr)
  | List(Array Item) | Tuple(Array Expr) | Record(Option Expr, Array (String, Expr)) | Lambda(Array Param, Expr)
  | If(Expr, Expr, Expr) | Match(Expr, Array Arm) | Let(Binding, Expr) | Line(Expr, Expr)
  | Arithmetic(Operation, Expr, Expr) | Compare(Expr, Array (Order, Expr)) | In(Expr, Expr)
  | And(Expr, Expr) | Or(Expr, Expr) | Not(Expr) | Negative(Expr) | Try(Expr) | Primitive

pub type Param ← ⟨name: Pattern, kind: Option Type⟩
pub type Arm ← ⟨pattern: Pattern, guard: Option Expr, body: Expr⟩
pub type Binding ← ⟨target: Pattern, annotation: Option Type, value: Expr⟩
pub type Function ← ⟨name: String, params: Array Param, result: Type, body: Expr, public: Bool, at: Place⟩
pub type Definition ← AFunction(Function) | AConstant(Constant)
```

What the language lacks for it, none of it in the way:

- **A case cannot name its parts.** `If(Expr, Expr, Expr)` does not say which is which. Our `Function of { name; params; … }` needs a type of its own and
  two names, `AFunction(Function)`: nine more types.
- **Cases of two types in one file, or imported into one, cannot have the same name.** `Int`, `Float` and `Text` are tokens and expressions. So the parser
  writes `lexer.Text(t) → syntax.Text(t)`, which is clear, or one of them gets another name.
- The place of a mistake: OCaml raises `Mistake` from anywhere, here each function returns a `Result`, and each call has a `?`.
