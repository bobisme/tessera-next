# Names without `use`

The proposal of 2026-12-30, with what it cost when it was written. **Built in the OCaml compiler** (bn-2rhm), in the third form, with short cases. The rules that hold today stand in the guide; where this note says "today", it
means the language with `use`.

**Aim.** A definition can be read, parsed and checked with its own text and the signatures that it names. Adding a file, a dependency or a definition never silently changes what
another one means: either nothing changes, or `check` refuses something and says what to rename.

**What was taken:** the third form, in which types stand alone in their package: `at: Place`, but `self.lexer.quoted`. [It has a section of its own](#the-third-form-types-stand-alone), which says what it
changes in the rules below. These are the rules with full names for everything.

## The rules, as the guide would have them

> **Full names.** There are no imports. What stands in another file is written with its full name, everywhere:
>
> | | | |
> |---|---|---|
> | the standard library | `std.` module `.` name | `std.fs.readText(path)`, `std.cli.Exit` |
> | another file of your package | `self.` file `.` name | `self.lexer.Lexeme`, `self.report.total(rows)` |
> | a package from `tessera.toml` | package `.` name | `weather.today(site)` |
>
> What follows is a field, a case, or a function below the type: `self.syntax.ExprShape.In(a, b)`, `self.shop.config.port`. Another file only sees what has `pub`.
>
> **Short names.** Without anything in front stand only:
> - names that the definition itself binds: parameters, bindings, patterns;
> - what stands in the same file;
> - the built-in types and functions, such as `Array`, `IOError`, `map` and `sum`. The list belongs to the edition. A function that comes later is written `Array.name(xs)` until the next edition.
>
> A name in your file must not be that of a built-in type. A function may have the name of a built-in one only if its first argument is of a type that the built-in one does not take:
> `lower(p: Parser)` is fine, `count(xs: Array I64)` is refused.
>
> **Found through a type.** Nothing needs to stand in front where a type that is already known decides:
> - a function below the type of the first argument: `price → toText`, from whatever file `Price` comes. A function that stands below no type has its full name: `rows → self.report.total`;
> - fields, operators, the look in text and JSON;
> - a case, in a pattern and where one is made: `Circle(r) → …`, and `shape: Shape ← Circle(3)`. If the type is not known there, write `Shape.Circle(3)`.
>
> The type of a record has to be known too: `at: self.lexer.Place ← ⟨line: 1, column: 1⟩`. Its fields alone do not say it. A constant states its type, unless its value is a number, a text or a `Bool`.
>
> **Dots.** The first word decides. If the definition binds it, or it is a constant of the file, the rest are fields: `user.name`. Otherwise it is `std`, `self` or a package. Nothing may be called `std` or
> `self`. A constant or function of a file may not be called like a package in `tessera.toml`; a parameter may, and then means the parameter.
> Behind `→` everything up to the bracket is the function: `path → std.fs.readText`, and `x → handlers.save` calls the function in the field `save`. For a field of a result write `f(x).name`.
>
> **What a package offers** stands in the file `lib` of its `src`. For something from another file, a line there says so: `pub self.amounts.Amount`. Users write `money.Amount`. In the file itself the line makes no short name.

## The five questions

1. **`self.lexer.Lexeme`, not `lexer.Lexeme`.** Files are called like the values that they are about. In the compiler, 34 of 45 files have parameters or bindings that are called like another file, about 270 of them
   (counted with a text pattern), `scope` most of all. With `lexer.Lexeme`, `scope.fresh(…)` is a field or a function depending on the parameters, and today's compiler refuses at least five definitions until somebody renames something.
   A file and a package of the same name would also clash. `self` costs 3.2 % more tokens than that; see below.
   - **Cases** are short where the type is known, also where they are made. This is new: today a case is made with its type in front. It takes the length out of the bodies, where it hurts most, and is as
     safe as in a pattern: the wanted type decides, and no other type is looked at.
   - **Functions of a type** need no file. The type decides, not what a file imports: 451 calls in the compiler, against 1,703 of built-in ones. A new function below a type cannot take a call away:
     if one of the file fits as well, `check` refuses it today already.
   - **The same file** needs no `self.lexer.` in front. With it the compiler would have 9.5 % more tokens and 368 lines over 160 characters.
2. **The built-in list stays as it is:** 20 types and 151 names of functions. What touches the world stands in `std`, what only works with values is built in. 59 of the 151 names occur in no program
   of `programs/`, mostly mathematics, but a longer name for `sqrt` would help nobody. What has to change is not the list but its precedence. **Today one's own function comes first, and that is
   silent:** with `evens(xs: Array I64) → I64 ← count(xs, x ↦ remainder(x, 2) = 0)`, somebody adds `count(xs: Array I64, holds: I64 → Bool)` further down, and `evens([1, 2, 4])` is 1 and not 2.
   No `use` is involved. So full names alone do not reach the aim; the rule about built-in names does.
   Types are the same: a `type Step` of one's own hides the built-in one in the whole file today. No program in `programs/` does that, but five files in `test/good/` have such a type.
3. **Parsing needs no file.** `a.b.c` is one tree whatever `a` is, and so is what stands behind `→`. Today the parser has to know the `use` lines for that. What `a` means says the definition itself, except for a
   constant of the file and a package: these two need the file and `tessera.toml`, but can never be mistaken for each other. `x → user.name` is refused today and would call the field.
   I found no program that reads a field behind `x → f`.
4. **`pub use` goes, one line for packages stays.** Between the files of a program nobody needs it: the full name says where a thing stands. A package needs it, since `lib.tes` is what others see and the code stands
   elsewhere (`programs/money`). Second names nearly do it today, `pub type Amount ← amounts.Amount` and `pub one ← amounts.one`, with cases and
   the functions below the type. But a function with type parameters cannot get one, and each second name is one more definition for the reader. So `pub self.amounts.Amount`, one form for everything, which only offers.
5. **The compiler can move a program by itself.** Tried: a copy of the compiler wrote down what each name means, and a script put the full names there, at 3,816 places in four programs. For the check, the names had
   a form that today's compiler takes. The rewritten checker says the same as the old one about all 132 files that both were given. It needs care only for `⟨a, quoted⟩`, which becomes `⟨a, quoted: self.lexer.quoted⟩`.
   By hand, or with a message: 2 functions called like a built-in one (`count` and `table` in `programs/stock`). The compiler can also write the types of 21 records and about 30 constants, since it knows them.

## What it costs

Tokens are those of `o200k_base` (tiktoken) for the whole files with comments; `cl100k_base` gives the same percentages to 0.3. They are not the tokens of every model. "Long" are lines over 160 characters;
nothing was wrapped anew. The types of records and constants from the rules above are not in it.

| | today | `self.lexer.` | `self.lexer.`, short cases | `lexer.` | types alone, short cases |
|---|---|---|---|---|---|
| compiler, 45 files, 298 `use` lines: tokens | 148,890 | 153,729 (+3.3 %) | **151,730 (+1.9 %)** | 148,965 (+0.1 %) | **146,719 (−1.5 %)** |
| long lines | 43 | 209 | **187** | 107 | **62** |
| lines | 8,742 | 8,385 | 8,385 | 8,385 | 8,385 |
| `stock`, 4 files: tokens | 1,758 | 1,759 (+0.1 %) | 1,744 (−0.8 %) | 1,742 (−0.9 %) | 1,716 (−2.4 %) |
| `tickets`, 1 file | 3,302 | 3,309 (+0.2 %) | 3,309 (+0.2 %) | 3,309 (+0.2 %) | 3,309 (+0.2 %) |
| `scores`, 1 file | 192 | 185 (−3.6 %) | 185 (−3.6 %) | 185 (−3.6 %) | 185 (−3.6 %) |

`stock` and `scores` have no long line in any form, `tickets` one in each. `lexer.` is only for files of one's own; the library has `std.` there too. Only cases from other files were shortened, those of the same file could be too.

- **With full names for everything, small programs cost nothing, and a large one pays in its signatures:** 2,141 of the 3,766 places in the compiler are types, 1,106 functions and constants, 503 cases, 16 records.
- **144 more long lines are the real price**, 187 and not 43, even with short cases. They have to be wrapped, and `tessera fmt` is not built. A signature with one parameter on each line would do it.
- A second name in a file, `type Place ← self.lexer.Place`, already works for types and would shorten signatures. I would advise against it: it is an import again, and the reader has to look it up.
- A definition that moves to another file has to be rewritten, there and wherever it is named. The compiler can do that as in 5, but not before it is built.
- A new `pub` function below a type in a package can break a user who has one of the same name for that type. It is loud, and renaming helps, but [PACKAGES.md](../guide/PACKAGES.md) says today that adding one never does harm.
- To be built twice, in OCaml and in Tessera: names, cases by the wanted type, the clash with built-in names, records, constants, the line for packages, and the move. Which files belong to a program can
  still be found without parsing, by looking for `self.` and a word. Files that use each other in a circle stay refused.

### The five lines that grow most

Characters today, with `self.lexer.`, with `lexer.`, and with types alone. All are signatures, so short cases change nothing. The three lines are the first, second and last of these.

`arithmetic.tes:176`: 145, 265, 205, 138

```tessera
scope: Scope, state: State, at: Place, want: Type, value: typed.Expr, item: Type, one: (Scope, State, Type, syntax.Expr) → Checked) → Checked ←
scope: self.scope.Scope, state: self.scope.State, at: self.lexer.Place, want: self.types.Type, value: self.typed.Expr, item: self.types.Type, one: (self.scope.Scope, self.scope.State, self.types.Type, self.syntax.Expr) → self.scope.Checked) → self.scope.Checked ←
scope: Scope, state: State, at: Place, want: Type, value: Expr, item: Type, one: (Scope, State, Type, ParsedExpr) → Checked) → Checked ←
```

`arithmetic.tes:157`: 153, 253, 203, 144

```tessera
scope: Scope, state: State, at: Place, want: Type, sign: syntax.Operation, a: syntax.Expr, b: syntax.Expr, left: Argument, right: Argument) → Checked ←
scope: self.scope.Scope, state: self.scope.State, at: self.lexer.Place, want: self.types.Type, sign: self.syntax.Operation, a: self.syntax.Expr, b: self.syntax.Expr, left: self.arguments.Argument, right: self.arguments.Argument) → self.scope.Checked ←
scope: Scope, state: State, at: Place, want: Type, sign: Operation, a: ParsedExpr, b: ParsedExpr, left: Argument, right: Argument) → Checked ←
```

`fit.tes:197`: 149, 248, 203, 149

```tessera
pub resultIntoKinds(scope: Scope, state: State, at: Place, good: Type, bad: Type, value: Expr, handOn: Bool) → Result ((Expr, Bool), State) Mistake ←
pub resultIntoKinds(scope: self.scope.Scope, state: self.scope.State, at: self.lexer.Place, good: self.types.Type, bad: self.types.Type, value: self.typed.Expr, handOn: Bool) → Result ((self.typed.Expr, Bool), self.scope.State) self.lexer.Mistake ←
pub resultIntoKinds(scope: Scope, state: State, at: Place, good: Type, bad: Type, value: Expr, handOn: Bool) → Result ((Expr, Bool), State) Mistake ←
```

`fit.tes:156`: 110, 198, 158, 110

```tessera
pub intoKinds(scope: Scope, state: State, at: Place, want: Type, value: Expr) → Result (Expr, State) Mistake ←
pub intoKinds(scope: self.scope.Scope, state: self.scope.State, at: self.lexer.Place, want: self.types.Type, value: self.typed.Expr) → Result (self.typed.Expr, self.scope.State) self.lexer.Mistake ←
pub intoKinds(scope: Scope, state: State, at: Place, want: Type, value: Expr) → Result (Expr, State) Mistake ←
```

`promises.tes:95`: 148, 235, 190, 146

```tessera
validated(scope: Scope, state: State, name: String, result: Type, test: syntax.Condition, bad: syntax.Expr) → Result ((Expr, Expr), State) Mistake ←
validated(scope: self.scope.Scope, state: self.scope.State, name: String, result: self.types.Type, test: self.syntax.Condition, bad: self.syntax.Expr) → Result ((self.typed.Expr, self.typed.Expr), self.scope.State) self.lexer.Mistake ←
validated(scope: Scope, state: State, name: String, result: Type, test: ParsedCondition, bad: ParsedExpr) → Result ((Expr, Expr), State) Mistake ←
```

### One function

Today, from `calls.tes`:

```tessera
caseFunction(at: Place, name: String, count: I64) → syntax.Expr ←
  names ← map(0..<count, i ↦ f"part {i}")
  params: Array syntax.Param ← map(names, one ↦ ⟨name: ⟨shape: syntax.PatternShape.Named(one), at⟩, kind: None⟩)
  value(one: String) → syntax.Expr ← ⟨shape: syntax.ExprShape.Value(one), at⟩
  ⟨shape: syntax.ExprShape.Lambda(params, ⟨shape: syntax.ExprShape.Call(value(name), map(names, value)), at⟩), at⟩
```

With full names and short cases:

```tessera
caseFunction(at: self.lexer.Place, name: String, count: I64) → self.syntax.Expr ←
  names ← map(0..<count, i ↦ f"part {i}")
  params: Array self.syntax.Param ← map(names, one ↦ ⟨name: ⟨shape: Named(one), at⟩, kind: None⟩)
  value(one: String) → self.syntax.Expr ← ⟨shape: Value(one), at⟩
  ⟨shape: Lambda(params, ⟨shape: Call(value(name), map(names, value)), at⟩), at⟩
```

## The third form: types stand alone

> A `pub type` has a name that no other type in the package has, and stands alone in all files of it: `at: Place`, `→ Result Expr Mistake`, `Token.End`, `Place.from(…)`. A second one is refused where it is defined,
> with the place of the first. A type without `pub` counts in its file only. It may not be called like a `pub` one of the package either. Functions and constants of another file keep the
> full name, `self.lexer.quoted`, and so does everything from `std` and other packages: `std.cli.Exit`, `weather.Site`.

The other rules stay. In `lib.tes` a type is offered as `pub Amount`, a function as `pub self.amounts.total`. Checked as before: the compiler with these names and the renamed types gives the same answers as the old one about 132 files.

**It is shorter than today**, −1.5 % tokens, or −0.8 % if cases are not short. Of the 62 long lines, 25 are new, and only 4 of these are signatures. The five that grow most:

| | | why |
|---|---|---|
| `syntax.tes:30` | 148 → 238 | cases of `ParsedExprShape`: `If(ParsedExpr, ParsedExpr, ParsedExpr)` |
| `steps.tes:65` | 153 → 230 | seven times `self.types.` in front of a function |
| `syntax.tes:31` | 153 → 225 | cases, as above |
| `fit.tes:234` | 68 → 134 | a row of a test: `self.types.array(self.types.i64)` |
| `arithmetic.tes:163` | 109 → 169 | five functions and constants of other files |

**17 of 135 types in the compiler need another name.** None is called like a built-in one, and in `stock` and `money` there is nothing to rename.

- 14 names are `pub` in two files. Twelve of them in `syntax.tes`, ten with a twin in `typed.tes`: `Arm`, `Condition`, `Definition`, `Expr`, `ExprShape`, `Item`, `Pattern`, `PatternShape`, `Promises`, `Statement`; then `Type` (`types.tes`) and
  `Binding` (`expressions.tes`). I called those of `syntax.tes` `ParsedExpr` and so on. The other two: `Row` in `syntax.tes` and `cover.tes` (now `TestRow`), `Source` in `scope.tes` and `whole_arrays.tes` (now `ArraySource`).
- 3 without `pub` are called like a `pub` one: `State` (`lexer.tes`), `Signature` (`parser.tes`), `Names` (`unused.tes`).
- 7 names stand in two files, both without `pub`: `Found`, `Line`, `Mention`, `Missing`, `Named`, `Node`, `Seen`. They may stay.

**A private type called like a `pub` one: refused, yes.** The stronger reason is not the move. If it were allowed, somebody who adds a private `State` to a file would silently change what `State` means in all other definitions
there, which is what the aim forbids. A definition that moves takes a risk anyway: a private function of the same name can wait in the new file. So whoever moves something has to compare the private names, or let the compiler do it.

**Does moving a type change nothing for its users? Yes, their text stays as it is.** Tried: `Place` and `Mistake` moved from `lexer.tes` to a new file. Nobody else had to change a line that would exist without `use`, and the
answers about 122 files were the same. What can be refused, always with a message:

- a private type must become `pub`, and private functions that the lines below it use must come along, or become `pub` and get their full name;
- the old file loses the inside of an `opaque` type;
- the two files may now use each other in a circle, as long as that is refused. This is a reason to allow it, at least for types.

A function that moves still changes all its users, except one below a type.

**What is lost**

- **The reader does not see the file.** `Place` could come from anywhere in the package, or be private. But there is one answer, and one search finds it: `type Place`. In exchange, `self.` now always means a function or a constant.
- **Two people add the same name at the same time.** Each branch passes, the merge has no conflict, and `check` fails on what was merged. It is loud, but late, and hits whoever merges second. So the merged state has to be
  checked before it is pushed. Today this cannot happen with types in two files, though it can with two functions in one file.
- **A package of a million lines** runs out of short names. 8,700 lines had 14 clashes already, nearly all from two views of the same thing. People would write `BillingAddress`, which is the file in front again, only chosen by
  hand. The way out is several packages, each with names of its own. I have not measured where that begins.
- **The files of a program are no longer found by following names**, since `Place` names none. All of `src/` has to be looked through for `type`. That is quick, 0.08 s for a million lines in 5,400 files, but the package needs an edge: with
  `tessera.toml` it is `src/`. A file without one is a program of its own and has no `self`. In `test/files/` many programs lie in one folder and use each other's files, so they would need folders.
- **A file that nobody uses counts too:** its `pub type` takes a name.

**Why I would take it.** The aim holds as well as with full names, since a clash is refused and never decided. The price falls where it was highest: signatures are as long as today, and `tessera fmt` need not come first. Types are few and
have names that somebody chose, 135 against 746 functions in the compiler, whose names are short and repeat, so for those the file in front is worth its place. It can also be undone:
from unique names to full ones the compiler can rewrite everything, while the other way needs new names.

## Decided

Bob, 2026-12-30: the third form; short cases where they are made; `tessera.toml` is the edge of a package. The other question, one's own function with the name of a built-in one, is bn-2sew.

## Short cases: what can collide

The rule: a capital name in a value is a case of the type that is wanted there. If nothing says the type, only the four built-in cases stand alone (`Some`, `None`, `Ok`, `Err`), and the only case of a type that is called like
it: `Cents(250)`. Everything else is refused there, with `Shape.Circle(3)` in the message. "Wanted" is what records use since bn-2bxs. Tried with records in the workspace `record-names`: result, arguments,
arms, branches, lambdas in `map`, both sides of `=`, nested cases and `Some(…)` all say it.

| | what happens |
|---|---|
| an own case `None`, `Some`, `Ok`, `Err` | The wanted type decides: `None` is `Color.None` where a `Color` is wanted, an `Option` where one is wanted or nothing is known. Two readings of one word in one file, but never a change that nobody sees: the other type does not fit. The compiler has none of them. |
| a case called like another type, `type Pet ← Cat(Cat)` | `Cat(c)` is `Pet.Cat(c)` where a `Pet` is wanted, and the only case of `Cat` where nothing is. 16 names of cases in the compiler are also types (`Part`, `Function`, `Line`). `Part.Letters` stays the type: in front of a dot stands no case. |
| handed on, `map(xs, Circle)` | Works if the result says it: `→ Array Shape ← map(xs, Circle)`. In a pipeline that goes on it is refused. |
| `=` and `∈` | `s = Dot` and `Dot = s` both work. `p ∈ [Dot]` is refused, since the list is read by itself. |
| `f"{Dot}"`, `match Dot`, `x ← Dot` | Refused: nothing is wanted. 10 bindings in the compiler. |
| arms and branches | The wanted type goes into each. In a binding without a type the first one decides: `if a then s else Dot` works, `if a then Dot else s` is refused. So changing the order can make a good line a refused one. |
| nested, `Not(Value(x))` | Works, if the outermost is known. |
| a new case elsewhere | Changes no good line: a line that means the new case was refused before. A second case in `Cents` makes `x ← Cents(1)` refused, not different. |
| a new type elsewhere | None is looked for by its cases, so nothing changes. A type of the same name is refused where it is defined. |
| another signature | `g(None)` follows the parameter of `g`. This is the one that remains silent: if `g` takes a `Color` instead of an `Option`, the same text means another value. The line names `g`, so it keeps the aim. |

## In pieces

Each passes all checks by itself. They were planned for both compilers and built in OCaml only: the compiler in Tessera is written with the new names, but does not read all of them itself.

| | what | OCaml, `src/` | Tessera, `programs/compiler/src/` | waits for |
|---|---|---|---|---|
| 1 | The edge: `tessera.toml` is read, `self` needs one, its message. 17 programs in `test/files` and `test/kept` get folders | `files.ml`, new `manifest.ml`, `bin/main.ml` | `files.tes`, new `manifest.tes`, `main.tes` | nothing |
| 2 | Short cases | `scope.ml`, `calls.ml`, `expressions.ml`, `patterns.ml` | `cases.tes`, `calls.tes`, `expressions.tes`, `scope.tes` | `record-names`, `own-names` |
| 3 | Full names beside `use`: `self.lexer.quoted`, `std.fs.readText`, one tree for `a.b.c`. Needs 1 | `parser.ml`, `syntax.ml`, `files.ml`, `scope.ml`, `type_names.ml`, `calls.ml`, `fmt.ml` | `parser.tes`, `syntax.tes`, `tree.tes`, `files.tes`, `scope.tes`, `names.tes`, `calls.tes`, `functions.tes` | both, `nested-updates`, `syntax-edit` |
| 4 | Types alone and unique in the package, 17 renamed, the line in `lib.tes`. Needs 3 | `files.ml`, `declarations.ml`, `scope.ml`, `type_names.ml`, `kept.ml` | `files.tes`, `declarations.tes`, `scope.tes`, `names.tes`; the renames in about all | as 3 |
| 5 | The move: a script writes the new names into all our files, from what the checker says about each name. Judge: the same answers before and after. Needs 2 to 4 | `scope.ml` (says what a name means), a tool in `test/` | all 45, by the script | no other workspace open, so together with `fmt` over our files, as two commits |
| 6 | `use` and `pub use` go; whoever writes one is told what to write instead. Guide. Needs 5 | `parser.ml`, `syntax.ml`, `files.ml`, `scope.ml`, `unused.ml` | the same six and `messages.tes` | nothing more |
