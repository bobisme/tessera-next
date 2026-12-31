# Writing a Tessera program

> **This page is the language.** The compiler is on its way there: what it cannot do yet, it refuses with "not built yet".
> [programs/README.md](../programs/README.md) says what comes next. If the page and the compiler disagree on something that is built, one
> of them has a mistake. A change to the language starts with a change here, and Bob decides it.
> *(proposed)* marks what is not decided.

**Not built yet.** `check` refuses these, though this page shows them. A test tries both columns.

| on this page | until then |
|---|---|
| lengths and limits at a local function, `small(k: I64) → Day`, and `requires`, `shrinks` or anything like that below it | a function of the file; or leave them out, if nothing asks for them |
| in the type of a function: `f: Day → String` | `f: I64 → String`, and hand over a lambda that compares: `apply(n ↦ if 1 ≤ n ≤ 7 then name(n) else "none", 3)` |
| inside of the type of a field or a part of a case: `days: Array Day` | `days: Array I64` |
| what a field or a case says of its value, where a parameter, a binding or a lambda takes it apart: `number(Cents(n): Cents) → I64[0..]` | a function of the file with a `match`, and call it: `number(c: Cents) → I64[0..] ← match c` |
| limits of the items of the second array of `zipWith(labels, counts, (label, count) ↦ bar(count))`, in a lambda or a function handed on by its name | `map(zip(labels, counts), ((_, count)) ↦ bar(count))` |
| two lengths: `Array F64 [m, n]`, `Array F64 [rows, columns]`, `[_, _]`, `type Image a [h, w]`; and that rows are equally long, behind `transpose`, `@`, `toGrid`, `reshape` and `size(a) = size(b)` | `Array (Array F64)`, and compare: `length(a[0]) = length(b[0])`, `all(grid, row ↦ length(row) = n)` |
| a word about rules that go through a whole list | such a rule is checked for each new value, so keep the list short or count along |
| `shrinks` for a function that comes back to itself through others, an operator or its own signature | leave it out |
| `loopDecreasing` | a function that calls itself, with `shrinks`, or `loopFuel` |
| a function of your own as a condition: `where area(s) → F64` | hand it over: `totalArea(shapes, area)` |
| patterns for lines: `p"{name: String}"` | `match words(line)`, `split`, `stripPrefix` |
| `std.random.keys`, and a text as a label in `std.random.derive` | `std.random.split`, and a number as the label |
| `std.io.lines`, `std.io.readText`, `std.fs.writeLines`, `Stream.cancel`, and more for streams: the section about them says what there is | go through the lines of a file, or keep them in an array |
| `std.fs.readAt`; single bytes of a `Bytes`, and a way from it to a text | `std.fs.chunks` reads any file in pieces, from its beginning |
| `r"[a-z]+"`, a text in which a backslash is an ordinary character | `"\\d"`, with `\` written twice |
| a main with other parameters than one text, which reads them as JSON | `main(input: String) → String`, and `(Array I64).fromJson(input)` |
| `std.io.printError`, and the effects `stdin`, `stderr` and `task` | `main(input: String) → String` takes the input, and `Err(std.cli.exit(1, message))` from `main` prints to stderr |
| `std.env.secret` | `std.env.get("HOME")` |
| `Secret`, `expectFailure`, `std.http.post`, `std.http.siteWith`, `std.json`, `std.net`, `std.regex`, `std.stats`, `std.test`, `std.url` | nothing yet |
| `std.time.sleep`, `std.time.seconds`, `-` between two Timestamps | `std.time.now()`, and `<` between two |

`check` says at the place of a mistake what to write there, if there is one repair. `tessera check FILE --fix` makes those with nothing to choose and says what is left: the errors
behind `→ Result T _`, an effect that is missing in a function that is neither `pub` nor `main` and whose callers all have it, the type in front of a case that no other type has,
`&&`, cases beside `ensures`, and a name in front of a record in a pattern. A `_` stays while the errors of a function that it calls are not known. What is *seen only now* was there before, but the file could not be read.

`tessera check FILE --json` says the same for programs. Its exit code is 1 if there are mistakes.

```json
{"good": false, "mistakes": [{"message": "nothing here says the type of this case; write Color.Red", "places": [{"file": "src/main.tes", "line": 3, "col": 7,
  "repair": {"fix": true, "edits": [{"line": 3, "col": 7, "endLine": 3, "endCol": 10, "text": "Color.Red"}]}}], "morePlaces": 0}], "moreMistakes": 0,
 "hints": [], "moreHints": 0, "olderHints": 0}
```

Each message stands once, with all its places. Lines and columns count characters from 1, and `endCol` is behind the last one. `repair` is there if only one is possible, `fix` says whether
`--fix` makes it. `morePlaces`, `moreMistakes` and `moreHints` say how many a long list leaves out; `--all` leaves out none. Behind edits of your own: `tessera fmt`.

This page is enough for an ordinary program. Outside a `test`, `expression ⇒ value` shows a result and is not program syntax.
`#` starts a comment, also as a heading between parts of a file. `##` lines document the definition right below them.

## A complete program

```tessera
## One sighting per line: bird, place, count.
type Sighting ← ⟨bird: String, place: String, count: I64⟩
## The lines read so far.
type Read ← ⟨good: Array Sighting, problems: Array String⟩

limit ← 500
places ← ["marsh", "lake", "forest"]

parseCount(word: String) → Result I64 String ←
  match I64.parse(word)
    Ok(n) if 1 ≤ n ≤ limit → Ok(n)
    Ok(n) → Err(f"{n} is not in 1 to {limit}")
    Err(_) → Err(f"\"{word}\" is not a number")

parseLine(line: String) → Result Sighting String ←
  match words(line)
    [bird, place, word] →
      count ← parseCount(word)?
      if place ∈ places then Ok(⟨bird, place, count⟩) else Err(f"unknown place {place}")
    found → Err(f"expected 3 words, got {length(found)}")

readLine(state: Read, (index, line): (I64, String)) → Read ←
  if isBlank(line) then state
  else match parseLine(line)
    Ok(row) → ⟨..state, good: [..state.good, row]⟩
    Err(why) → ⟨..state, problems: [..state.problems, f"line {index + 1}: {why}"]⟩

birdRow((bird, rows): (String, Array Sighting)) → String ←
  total ← sum(rows[].count)
  mean ← formatFixed(total ÷ length(rows), 1)
  f"{padEnd(bird, 8, ' ')}{padStart(f"{total}", 5, ' ')}{padStart(mean, 7, ' ')}"

main(input: String) → String ←
  read ← fold(enumerate(lines(input)), Read⟨good: [], problems: []⟩, readLine)
  # Most sightings first, then by name.
  sorted ←
    read.good → groupBy(.bird) → entries → sortBy(((bird, rows)) ↦ (descending(length(rows)), bird))
  join(["bird    total   mean", ..map(sorted, birdRow), ..read.problems], "\n")

test parseLine
  "good": "heron marsh 4" ⇒ Ok(⟨bird: "heron", place: "marsh", count: 4⟩)
  "short": "heron marsh" ⇒ Err("expected 3 words, got 2")

property "each line that is not blank is counted or reported"
  for input: String
    read ← fold(enumerate(lines(input)), Read⟨good: [], problems: []⟩, readLine)
    assert length(read.good) + length(read.problems) = count(lines(input), l ↦ ¬isBlank(l))
```

Three forms of test: rows for one function (its arguments separated by commas, `⇒`, the result; the arguments and the
result can be any expressions; no brackets around the arguments, and a row ends with its line except inside brackets; a name in front
is worth it if the row does not show what it is there for), a block with `assert`, and a property for random values of any type.
In a block and a property each line is a binding, an `assert` or a `for wanted in 1..=6` with such lines below it, never an `if` or a `match`: `assert isOk(after) = (amount ≤ a)`,
or `assert match ...` with a `Bool` in each case. If an `assert` in a `for` fails, the test says with which values and ends.

```tessera
test quotient
  7, 2 ⇒ 3
  "cut toward zero": -7, 2 ⇒ -3

test "sorting and joining"
  words ← ["b", "a"]
  assert join(sort(words), "+") = "a+b"

test "it needs two items"
  std.test.expectFailure(std.test.Failure.Bounds, second, () ↦ second([4]))     # std.test; also Arithmetic, Precondition, Assertion
```

`tessera test p.tes` runs the tests of this file and of all files that it uses. A test that stops counts as failed, and the others run on.
Below the first one that fails stands how its wrong value came about: which calls, arms and conditions, with their lines and values, so there is no need to print them.
More of it, or the same for any call: `tessera explain values p.tes parseLine -- '"heron marsh"'`.
What passed before is left out as long as nothing that the test reaches has changed, and the last line says so:
`3 tests run, 0 failed; 412 unchanged since they passed`. That is certain and no guess, so there is no need to run them again; `--all` would.

Behind that stands what compiles, but takes no notice of a case or a field that is new since the last commit in git:

```text
Archived is new in State. These places compile, but do not name it:
  `≠ State.Closed` is true for it: report.tes:12 openOnes
  names all 4 others, but not it: words.tes:7 parseState
```

Look at each: is that right for the new case? A test that names `Archived` and reaches a place takes it off the list. `tessera places p.tes` shows
the whole list without running tests, and who uses functions with other code; `tessera places p.tes main` compares with that commit.

Before you change a function, constant or type of a package: `tessera show parseLine` prints its text, the signatures of all that it calls, the types in it, who
calls it in any file of the package, and its tests, each with its place. Paste its text back once you have changed it. `report.total` is the one in `report.tes`,
`Money.cents` stands below a type, and `tessera show total Money src/main.tes` asks from another folder, for two at once. Long lists end with a count: `--all`.
What it cannot know, since a file does not check, stands below `# missing`. Of a type it says who makes a value in the code; `fromJson` and random values are not among them.

After a change that should not change what a function returns, `tessera compare p.tes` gives the same inputs to the old function of the last
commit and to the new one; `tessera compare p.tes main` takes the old one from that commit:

```text
total gives something else for 207 of 728 inputs:
  total([⟨price: 0, count: 1⟩]) was 0, is 1
    first step that differs:
    was p.tes:5  costs ← map(items, i ↦ i.price × i.count)   # a part of it = 0
    is  p.tes:5  costs ← map(items, i ↦ i.price + i.count)   # a part of it = 1
  so do its callers: report
shorten: the same for 684 inputs; no input reaches p.tes:14
```

The same for all inputs that were tried is no proof, least of all for a line that none reaches; `not compared` says nothing at all. Packages of the same repository are taken from that
commit too; `not in this commit, so taken as they are now` names those of which nobody knows how they were. Functions with effects are not compared, so
keep calculations in functions of their own. If a difference is wanted, write a test for it.

A property may draw several values: `for n: I64, d: I64[1..=9]`. They keep what their types say, also of each other: `for a: Array F64 [n], b: Array F64 [n]` are always
equally long. A type that contains itself works too, `for e: Expr`.
Values that fail or stop are made smaller before they are shown, as in `with e = Expr.Mul(Expr.Num(1), Expr.Num(0))`: what still stands there is needed for the failure. In a test nothing can return an `Err`, so write `must(...)`, not `?`.

For the lines `owl forest 2`, `heron marsh 4`, `heron lake 11` and `owl desert 1` it returns

```text
bird    total   mean
heron      15    7.5
owl         2    2.0
line 4: unknown place desert
```

`tessera run p.tes < in.txt` gives the input text to `main` and prints exactly the text it returns; it adds no newline.
`tessera build p.tes -o report` makes a command of it that does the same: `./report < in.txt`.

A program that uses `args` gets all words behind its name, as in `./scores a.csv`, or those behind `--` in
`tessera run scores.tes -- a.csv`. Every other program refuses them.

Only a `main(String) → String` takes plain text. A command whose `main` has any other parameters reads them from stdin as a JSON list:
`./add < in.json`, with `[2, 3]` in the file. It refuses empty input. Since stdin holds the arguments, `tessera build` refuses a
`main` that has parameters and also uses `stdin`.
`TESSERA_JSON=1 ./add < in.json` prints the result, or the error, as JSON.

**A program can do what the `uses` of its `main` says, and nothing else.** Nobody has to allow it at the start, and nobody can add to it.
Only the text that `main` takes and returns, its error and `debug` need no word there. To hold
it to certain files or servers, start it in a sandbox such as playpen. A file name that comes from a user, a file or the network
can lead anywhere, so check it before you use it.

To check a program, run the examples you were given, add short cases with outputs worked out from the request, write three to
six properties and run one large input. Read the request once more, sentence by sentence, against the program. Then you are done.
Do not write it again in another language to compare: in 61 programs that found two mistakes, and a misread rule is in both
versions. Tests and properties stay in the file, for whoever changes it next.

## The two rules behind every call

**1. The thing a function works on is its first argument.** A pipeline passes its value there.

```tessera
map([3, 1, 2], x ↦ x × 2) ⇒ [6, 2, 4]
[3, 1, 2] → sort → map(x ↦ x × 2) → filter(x ↦ x > 2) ⇒ [4, 6]
"a, b" → split(",") → map(trim) ⇒ ["a", "b"]
```

**2. The type of the first argument picks the function.** `map` of an `Array`, of an `Option` and of a `Result` are three
functions with one name. `length`, `contains` and `get` exist for several types too. Nothing has to be imported for this. No other argument and no
expected result has a say in it.

The full name is `Type.name`: `trim(line)` and `String.trim(line)` are the same call. Write the full name when there is no
first argument of that type yet, such as `Dict.from([("a", 1)])`, `Set.from([1, 2])` or `Array.repeat(3, 0)`, or to be clear.
A function can be passed by its name, short or full: `map(lines, trim)`, `map(texts, std.date.Date.parse)`, `map(found, Some)`.
`_` leaves a gap: `double ← Array.map(_, x ↦ x × 2)` is a function that waits for its array. A gap is one whole argument of a call,
as in `map(rows, join(_, ", "))`; for more, as in `_ × 2`, write a function: `x ↦ x × 2`.
The other arguments are worked out once, right away, also if the function is never called: in `map(xs, f(_, g(y)))`, `g` runs once, in `map(xs, x ↦ f(x, g(y)))`
once for each item.

A function of your own may have the name of a built-in one if its first argument has another type: `abs(m: Money)` stands beside `abs` of numbers, and
`abs(x)` means yours for a `Money`. For the same type, as in `abs(n: I64)`, or for any type, as in `length(x: a)`, it is refused, wherever it stands:
take another name. The same beside a built-in one that takes any type, as `min(a: Bool, b: Bool)`. For your own types there is no such limit, but
for `iterate` and `loopFuel`, and for `max`, `min`, `compare` and `descending` of a type that has an order: these exist already. And for F64 beside one
for I64, as `gcd(x: F64)`, since a 4 can be both. A function with a name of its own inside of another one, as in `lines ← x ↦ …`, takes that name for the rest of the
block, so there `lines(text)` means yours too. Parameters, and names in the patterns of a `match`, may be called like a function: `count`, `lines`. If nobody knows yet what `x` is, as in `x ↦ abs(x)`, yours is meant.
To find out which one is meant, a call or a calculation in the first place is looked at by itself, without the type that yours wants there: beside `trim(xs: Array F64)`
write `trim([1.0, 2.0] × 2)`, not `trim([1, 2] × 2)`. **A type of your own cannot have the name of a built-in
one** that stands without `std.`, such as `Dict`, `Step` or `Option`; `Date` and `Exit` are free. A value called `count` or `lines` does not get in the way of the function `count(...)` or `lines(...)`.

## Definitions and expressions

- A definition starts in column one, in any order. Give every parameter and the result a type. A helper may leave them all out,
  a `pub` function may not.
  Bodies are indented: bindings `name ← value`, then the result. A binding can take a tuple or a record apart:
  `(whole, part) ← pair`. Another arm next to it, a later `match` or another function may use the same name.
- A binding can state its type, which an empty value needs: `seen: Set I64 ← Set.from([])`.
  Local functions: `double ← x ↦ x × 2`, `free(j: I64) → Bool ← j > n`. One that states its types may call itself:
  `go(i: I64) → I64 ← if i = n then 0 else i + go(i + 1)`. A constant is a top-level `limit ← 100`, or with its type `start: Game ← ⟨...⟩`, which `[]` and `None` need;
  it may be any expression.
- `if a then b else c`, also `else if`. After `then`, `else` and the arrow of a `match` case, several lines may follow, indented:
  bindings, then the value.
- Types: `I64` (whole numbers of 64 bits), `I64[1..=9]` (a part of them), `BigInt` (whole numbers of any size), `F64`, `Bool`, `String`, `Rune` (one character, `'a'`), `Unit` (its value is `()`),
  `Array a`, `Dict k v`, `Set k`, `Option a`, `Result a e`, tuples `(I64, String)`, functions `(I64, I64) → Bool`.
  `pair.0` is the first part of a tuple.
  Put brackets around a compound argument: `Array (Array I64)`, `Result (Option I64) String`.
- A whole number written out is an `I64`, `count ← 42`, unless another number is wanted: `share: F64 ← 42`. There is no `Int`.
  An `I64` that would need more than 64 bits, about 9 × 10¹⁸, stops the program; it never wraps around. `BigInt` is for larger numbers;
  it comes after the first stable version.
  `sum` and `product` stop only if their result does not fit, not because of a step in between; a `fold` stops at the step.
  A `BigInt` calculates with an `I64`: `big × 2 + n`. But an `I64` does not become one by itself, so write `BigInt.from(a) × b`: `a × b` alone
  would be worked out in 64 bits first. Back it goes with `I64.from(big)`, an `Option`.
- An `I64[1..=9]` fits wherever an `I64` is wanted. The other way around, compare first: after `if 1 ≤ n ≤ 9 then` or in the case
  `1..=9 →` of a `match n`, `n` is an `I64[1..=9]`. `n + 1` fits where it is known to stay within the limits, as behind
  `if 1 ≤ n < 9 then`. A number written out fits if it lies in the range, `f(4)`, and what fits also fits inside a tuple or an array. `type Day ← I64[1..=7]` gives a range a name,
  and `Day.from(n)` an `Option Day`, for a number that was worked out.
- Types and cases start with a capital, everything else with a lowercase letter. Reserved: `if then else
  match for in is with and or not true false assert` (`with` has no use yet). `pub opaque type test property`, and in packages
  `replaced deprecated group`, are special only at the start of a
  definition, `where uses shrinks requires validates ensures` only in signatures and below a type, `as` behind a case, and `guard` at the start of a
  line where a value follows: `guard(n)`, `guard ← 1` and `guard - 1` are a function and a value of yours.
- A name can be bound again if the right side uses its old value: `(one, p) ← atom(p)?`, then `(two, p) ← atom(p)?`. From there on the name means the new value, so
  a state that has been used up cannot be taken by mistake. Without the old value on the right it is refused: `total ← 0` a second time is a
  mistake. No value changes by it, so it is also refused inside of a `for` or a lambda for a name from outside: `total ← total + x` there would be forgotten
  after each round. Use `fold` or `sum`.
  A name that got a new value inside of a block, an arm or an `if` is refused behind it, where it would have its old value.
- A parameter needs a name that has no value yet: no constant of the file, and in a lambda or a local function no name of the function around it. In a function with
  a `tally` write `fold(xs, tally, (now, x) ↦ add(now, x))`.
- A local name that nobody uses is refused: of a binding, a pattern, a lambda or a local function. Write `_` for it: `(two, _) ← atom(p)?`, `_ ↦ 0`,
  `Some(_)`, `h: _` for a field of a record, `..` for the rest of an array; or leave the binding out. Parameters of named functions, names of results and the values of a
  property may stand there for nothing.
- A binding may take its value from a `match` or an `if` that stands below it. Comments may stand between any two lines.
- An array may state its length: `Array I64 [3]`, or a name for it: `dot(a: Array I64 [n], b: Array I64 [n]) → I64` takes two
  arrays of equal length. If the compiler cannot know that they are equal, compare them first:
  `if length(a) = length(b) then dot(a, b) else 0`, or write `requires length(a) = length(b)` in your own signature.
  `[n + 1]` can stand alone too: in `end(xs: Array a [n + 1]) → a ← xs[n]`, `n` is one less than the length, and `xs` has an item.
  A length or limit in a type has to be proven, or the call is refused. A `requires` that cannot be proven is a hint, and `xs[i]` is checked when the
  program runs. What the call itself shows to be wrong is refused in all three cases: `[1, 2][5]`.
  Equal lengths do not say that the items belong together: two columns that were sorted one by one are equally long.
- `Day.from(n)` makes an `Option Day` of a number, for each `type Day ← I64[1..=7]`: `if Day.from(n) is Some(day) then`, `filterMap(numbers, Day.from)`, `okOr(Day.from(n), "no day")?`.
- Lengths and limits may also stand inside of `Array`, `Option`, `Result`, `Dict`, `Set` and a tuple: `week(days: Array Day)`,
  `at((day, minute): (Day, I64))`, `→ Option (Index [n])`, `Dict Day (Array Sale [1..])`. What is in there has them: `days[0]`, the `d` in `map(days, d ↦ name(d))` and in `Some(d)`. Whoever makes one needs
  them for each item: `filter(xs, x ↦ 1 ≤ x ≤ 7)`, `map(xs, x ↦ modulo(x, 7) + 1)`, `if 1 ≤ x ≤ 7 then Some(x) else None`, or `xs` itself behind `if all(xs, x ↦ 1 ≤ x ≤ 7) then`.
  A loop keeps them if its start has them and each step does: `fold(xs, [], (ds, d) ↦ [..ds, d])`. But inside of the step nothing is known of `ds` yet, so a function that wants an
  `Array Day` does not take it.
- A constant or a binding may have them: `weekend: Array Day ← [6, 7]`, `row: Array F64 [n] ← column(i)`. The value has to be proven there, and below that line
  it is known. In the brackets stand numbers, and names that have a value above.
- Fields and the parts of a case may have lengths and limits too: `type Person ← ⟨name: String, age: I64[0..=150]⟩`,
  `type Sale ← Sold(I64[1..]) | Returned`. A field that is an `I64` may stand in the others: `type Span ← ⟨low: I64, high: I64[low..]⟩`.
  Every value of the type keeps them. So where one is made, or copied as in `⟨..p, age⟩`, it has to be proven; where one is read, it is known.
  Inside of another type, `days: Array Day`, a field cannot have them yet.
- Of items is known what anybody sees: one of `filter(xs, x ↦ x > 0)`, or of `xs` behind `if all(xs, x ↦ x > 0) then`, is above 0, and one of
  `people[].age` is the age of a person. A `sum` of what is not below 0 is not either, nor a `fold` that starts there and never goes below.
  But `filter(xs, x ↦ x > 0)` written twice counts as two arrays, since these are two functions. Give the array a name: `positive ← filter(xs, x ↦ x > 0)`.
- A record may have a length itself: `type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩`. In a signature, `Table [n]` and `Table [n + 1]`
  say how long it is, `Table` or `Table [_]` that it may be any length. To leave out rows, filter the places, once for all columns:
  `keep ← filter(0..<length(t.names), i ↦ t.ages[i] ≥ 18)`, then `map(keep, i ↦ t.names[i])` for each.
- `Index [n]` is an `I64[0..<n]`, a place in an array of this length: `at(xs: Array a [n], i: Index [n]) → a ← xs[i]`.
  For grids and arithmetic with arrays see [Arrays of numbers](#arrays-of-numbers).
- `*` `/` `==` `!=` `<=` `>=` also work for `×` `÷` `=` `≠` `≤` `≥`, and so do `and` `or` `not` for `∧` `∨` `¬`; `fmt` writes the signs. Logic is `a ∧ b`, `a ∨ b`, `¬a`.
  `x ∈ xs` and `x ∉ xs`, also `x in xs` and `x not in xs`, ask whether an array, a set or a
  text contains something, or a `Dict` a key. `-x` is a negative.
  `1 ≤ n ≤ 9` works, and so does `0 ≤ n < 9`. Texts are ordered by the code of their characters: digits, capitals, small letters.
- What binds closest comes first: `x?`, `f(x)`, `xs[i]`; `-x`, `¬x`; `×` `÷` `//` `@`; `+` `-`; `..<` `..=`; `=` `<` `∈` `is` and the like; `∧`; `∨`; `→`.
  So `wanted - got → abs` is `abs(wanted - got)`, and `¬` needs brackets in front of a comparison: `¬(a < b)`. `if`, `match` and a
  lambda reach as far as they can: in `if full then xs else ys → sort` only `ys` is sorted.
- Arguments are worked out from left to right, all of them: `getOr(found, fetch(url)?)` always fetches; use `match`. `∧` and `∨` stop early.
- `if` always has an `else`: `if verbose then std.io.print("reading")? else ()`. A line whose value nobody uses is refused, such as
  `std.io.print("reading")` without the `?`.
- An `F64` is seldom exact, `0.1 + 0.2` is not `0.3`. So compare it with a tolerance: `assert mean = 2.5 ± 0.01`, also item by item for
  arrays. Arrays of different lengths are not equal. `±` stands only behind `=` and `≠`; `+-` is the plain spelling.
  An F64 is rounded, so take a tolerance larger than the difference that you expect: `1.1 = 1.0 ± 0.1` does not hold, as `1.1 - 1.0` is a little more than `0.1`.
  An `I64` is exact and has none, `48 ≤ n ≤ 52`; and in a row with `⇒` there is none either.
- `÷` of whole numbers gives an `F64`: `7 ÷ 2 ⇒ 3.5`; of two `F32` an `F32`. Whole division is `7 // 2 ⇒ 3`; it rounds
  down, `-7 // 2 ⇒ -4`, and goes with `modulo`. `quotient` cuts toward zero and goes with `remainder`. An `F64` holds about 16 digits,
  so for exact results with larger numbers use `//`, not `÷`.
  An `I64` and an `F64` do not mix; only a number written out fits both: write `F64.from(n) × x`, and `sum(xs) ÷ F64.from(length(xs))` for the
  mean of `F64`s. `total ÷ length(rows)` of two `I64` needs nothing.
- **The type you want comes first.** `F64.from(n)`, `String.from(runes)` and `Set.from(items)` make it of another value; `I64.parse(text)` and
  `std.date.Date.parse(text)` read a text and give a `Result`. Name such functions of your own types in the same way. `I64.from(2.7)` is refused:
  choose `round`, `floor`, `ceiling` or `truncate`.
- `[1, ..xs, ..(if long then [2] else [])]` puts the items of other arrays in.
- `tessera fmt FILE...` lays programs out, always in the same way: what fits on a line stands on one, or else each argument, field or item gets its own.
  Comments, blank lines and texts stay; of a text only the signs in `{…}` change, as in `f"{a ∧ b}"`. `tessera fmt --check FILE...` only says which files would change.
- Inside brackets of any kind a line may end anywhere, and a function, `match` or `if` may take several lines:

```tessera
priced(rows: Array Row) → Array Row ←
  map(rows, row ↦
    price ← row.price × 2
    ⟨..row, price⟩)
```

## Records and cases

```tessera
type Size ← ⟨w: I64, h: I64⟩
type Shape ← Circle(I64) | Oval(I64, I64) | Box(Size) | Group(Array Shape) | Empty

grow(s: Size) → Size ← ⟨..s, h: s.h + 1⟩

area(shape: Shape) → I64 ← match shape
  Circle(r) → 3 × r²
  Oval(a, b) → 3 × a × b
  Box(⟨w, h⟩) if w = h → w²
  Box(size) → size.w × size.h
  Group(items) → sum(map(items, area))
  Empty → 0

grow(⟨w: 1, h: 2⟩) ⇒ ⟨w: 1, h: 3⟩
area(Group([Circle(1), Box(⟨w: 2, h: 5⟩), Empty])) ⇒ 13
```

- `Circle(3)` alone stands where its place says the type: a parameter, a declared result, a field, a binding such as `s: Shape ← Empty`, the other side of `=`, a
  pattern. Everywhere else its type stands in front: `s ← Shape.Circle(3)`, `f"{Shape.Empty}"`. The same holds for a case as a function, `map(sizes, Circle)`. That
  type alone decides, also for a case of yours called `None`, so a type or case that is added elsewhere never changes what a line means.
- Only `Some`, `None`, `Ok` and `Err` say their type themselves, and the only case of a type with the same name:
  after `type Cents ← Cents(I64)` write `Cents(250)`. Give a type with a single case that form. That is so in the file of the type, and for `money.Cents(250)` of a package.
  In the other files of a package `Cents(250)` too stands alone only where its place says the type; elsewhere write `Cents.Cents(250)`. If another type has a case `Cents` too, `f(Cents(250))` is refused
  where a function `f` for each of the two would take it: then write `Cents.Cents(250)`.
- `f"{shape}"` is `Circle(3)`. A failed test, a stopped program and `tessera compare` say `Shape.Circle(3)`, so that you can copy it into a test.
- A type may contain itself where that can end: in an `Option`, an `Array`, a `Dict`, a function, or beside a case without it. `type Node ← ⟨value: I64, next: Node⟩` is
  refused, since each `Node` would need another one first: write `next: Option Node`.
- Two types may have cases of the same name. If the type of a value is not known yet where its pattern stands, as in `x ↦ match x`, write the case as it is made:
  `Shape.Empty → …`, `Cents(n) → …`. So a type that is added elsewhere never changes what a pattern means.

- Fields are separated by commas, or each stands on its own line. `⟨w, h⟩` is short for `⟨w: w, h: h⟩`, also in patterns.
- `⟨..s, h: 5⟩` is `s` with another `h`. The old record stands first; at the end it is refused.
- `⟨..run, now.n: 1, now.store.used: 2⟩` changes fields of fields, at any depth; all else stays, and the values on the right see the old record. A path
  goes only through records. For an `Option` or an `Array` on the way write `now: map(run.now, x ↦ ⟨..x, n: 1⟩)`.
- A record pattern names every field, `above: _` if you do not need it.
- A field may have a default, a fixed value. Two dots at the end take the defaults of all fields that are not given:

```tessera
type Settings ← ⟨top: I64 ← 10, above: F64 ← 0.0⟩

slowest(runs, ⟨top: 2, ..⟩)      # above is 0.0
slowest(runs, ⟨..⟩)              # all defaults
```

  The dots know nothing of settings that you have already: `⟨..settings, top: 2⟩` keeps the others, `⟨top: 2, ..⟩` resets them.

  Without the dots every field has to be given, and with them those that have no default. Use defaults for settings, not for data: a
  missing price is a mistake and not `0.0`. Use the dots where you choose settings, not where you copy a record field by field: there
  the compiler should tell you about a new field.
- A record type is a type of its own: two types with the same fields cannot be mixed up. `⟨w: 1, h: 2⟩` alone stands only where its place says the
  type: a parameter, a declared result, a field, a binding such as `size: Size ← ⟨w: 1, h: 2⟩`, the record behind `..`, the
  other side of `=` (`found = [⟨w: 1, h: 2⟩]`), or if what stands before it says the type, as in `[..sizes, ⟨w: 1, h: 2⟩]`. Everywhere else the name of the type stands in front, without a space, also if only
  one type has these fields: `Size⟨w: 1, h: 2⟩`, `report.Row⟨name⟩`, `Settings⟨..⟩`. A new type never changes what other code means; at most a call of a
  generic function is refused then. A list is shorter with its type: `sizes: Array Size ← [⟨w: 1, h: 2⟩, ⟨w: 3, h: 4⟩]`. A pattern has no name in front.
- Types can take types and lengths: `type Pair a b ← ⟨left: a, right: b⟩`, `type Image a [h, w] ← ⟨name: String, pixels: Array a [h, w]⟩`,
  used as `Pair String I64`, `Image F64 [480, 640]`.
- `type Names ← Array String` is only a second name for that type. For a number that must not be mixed up with others:
  `type Meters ← Meters(F64)`. Two types that only have limits, a day and a minute, are both numbers and do mix.
- A record type can state a rule for its values:

```tessera
type Score ← ⟨points: I64, most: I64⟩
  requires 0 ≤ points ≤ most
  requires most ≤ 1000
```

  Every `Score` keeps the rules, so a function that takes one need not check them. `⟨points: 6, most: 9⟩` is checked by the
  compiler. For values it cannot know, `Score.make(⟨points, most⟩)` gives a `Result Score BrokenRule`; `f"{why}"` of the error
  is the rule that is broken, such as `0 ≤ points ≤ most`. A plain record with such values is refused, and so is `⟨..score, points⟩`,
  unless an `if` or a `guard` in front of it says that they keep the rules.
  Functions that stand below the type itself may write the plain record: the compiler proves the rule, or checks it when it runs
  and stops the program. For input use `make` there too, `Ok(Score.make(⟨points, most⟩)?)`; `check` names the places that it cannot prove.
  A rule may call your own functions. One that does, or that can stop itself, such as a sum, is checked for each new value, also in a built
  program. One that only compares is not where the compiler has proven it. A broken rule stops the program and shows the rule with its values.
  A rule that stops itself, as `items[0] > 0` does for an empty array, stops `make` and `fromJson` too: put `¬isEmpty(items)` on a line in front of it.
  A record type with a length or a limit has `make` too, unless you write your own `make` below it.
- With `<` between them the cases have an order, the smallest first: `type Level ← Debug < Info < Warning`, `Low < High`. Then `level ≥ Info`,
  `sort` and `max` work. With `|` they have none, and the two do not mix. If some cases rank equally, write a function that gives a
  number, and `sortBy(things, place)`.
- `match` must cover every case. Patterns: cases, literals, `1..=9` and `1..<9`, `0 | 2 | 4` (also inside another pattern, and between
  cases, `Circle(r) | Ball(r)`: each alternative has the same names, with the same types),
  tuples, records, `[]`, `[a, b]`, `["max", a, ..rest]`, `[..before, last]`, `[first, ..]`, a name or `_`. An `F64` is no
  pattern: write `n if n = 1.5`. A guard is `if` before the arrow and
  covers all alternatives of its line: if it says no for one that fits, the next one is tried, as in Rust. `(a | b, c | d)` stands for four patterns; one line
  with a guard may stand for 64.
- A name in a pattern of a `match` or an `is` is always a new one. One that already has a value at this place is refused, be it a parameter, a binding
  above, a name of the pattern around it or a constant, also one of another file: `Some(limit)` would not compare
  with `limit`. Write `Some(n) if n = limit`. Only the matched name itself may come again: `match user` with `Some(user)`,
  or `user is Some(user)`. Where the test has succeeded, `user` is then the value inside; everywhere else, as in the `else`, it is still the old one.
- `x is PATTERN` asks for one pattern and gives a `Bool`. Its names can be used where the test has succeeded, behind `∧` and `then`,
  and behind the arrow of a guard:

```tessera
if token is Name(text) ∧ length(text) > 3 then text else "?"
filter(shapes, s ↦ s is Circle(_))
assert loaded is Err(NotFound)
```

  `is not` is the opposite and binds no names. To compare with a value, write `x = limit`: a lone name behind `is` is refused, and so
  is another one that already exists, as in `x is Some(limit)`; write `x is Some(n) ∧ n = limit`. Instead of a chain of `if` and
  `else if` that asks the same value again, use `match`, which tells you about a case that you forgot.
- Tuples, records and the case of a type with only one can be taken apart in parameters too: `value(Meters(m): Meters) → F64 ← m`.

## Reading from each item

```tessera
type Supplier ← ⟨name: String⟩
type Item ← ⟨price: I64, supplier: Supplier⟩
type Order ← ⟨items: Array Item⟩

total(items: Array Item) → I64 ← sum(items[].price)
names(items: Array Item) → Array String ← items[].supplier.name
prices(orders: Array Order) → Array (Array I64) ← orders[].items[].price
cheapest(items: Array Item) → Array Item ← sortBy(items, .price)
```

- `items[].price` is the price of each item, `map(items, x ↦ x.price)`. Everything that is read right behind the `[]` belongs to it: fields, `pair.0`, an
  index as in `grid[][0]`, and a further `[]`. The shape stays, so `prices` gives an array for each order. `items.price` is refused.
- What stands around it is about the whole array: `items[].price → sum`, `(items[].price)[0]`.
- `.price` alone is the function `x ↦ x.price`, for `map`, `filter`, `sortBy`, `groupBy` and the like; also `.supplier.name`. For more than reading write a
  function: `filter(items, x ↦ x.price > 18)`, `sortBy(items, x ↦ descending(x.price))`.
- `[]` goes through arrays only. For an `Option` write `map(found, .price)`, for a `Dict` `values(all)[].price`.
- Results stay as they are: `rows[].amount` of `Result`s is an array of `Result`s. To stop at the first `Err`, write `tryMap(rows, .amount)?`; `rows[].amount?` is refused.
- It calls no function: `map(names, trim)`, not `names[].trim()` and not `trim[](names)`.

## Option and Result

`x?` takes the value out of `Ok`, or returns the `Err` from the nearest function or lambda. Where that returns an `Option`, it
does the same with `Some` and `None`. It may stand anywhere in an expression; after a pipeline, `a → f(b)?`, it covers all of it.

```tessera
type Problem ← TooShort | BadNumber(String)

number(word: String) → Result I64 Problem ← mapErr(I64.parse(word), _ ↦ Problem.BadNumber(word))
numbers(all: Array String) → Result (Array I64) Problem ← tryMap(all, number)
third(all: Array String) → Result I64 Problem ←
  word ← okOr(get(all, 2), Problem.TooShort)?
  number(word)

numbers(["1", "x", "y"]) ⇒ Err(Problem.BadNumber("x"))
third(["1"]) ⇒ Err(Problem.TooShort)
getOr(get([1, 2], 9), 0) ⇒ 0
map(Some(4), n ↦ n + 1) ⇒ Some(5)
```

`okOr` puts your own error in the place of `None` or of any other error: `okOr(std.date.Date.parse(day), "bad date")?`.

`guard CONDITION else VALUE` on a line of its own goes on if the condition is true. Otherwise the nearest function or lambda ends with the value, which is
only worked out then:

```tessera
checkName(name: String) → Result String String ←
  guard ¬isEmpty(name) else Err("empty name")
  guard length(name) ≤ 20 else Err(f"{name} is too long")
  Ok(lower(name))
```

The value is the whole result, of any type: `Err(…)` for a `Result`, but also `None`, `[]` or `0`. It may take several lines, further in. The lines
below know the condition, and the names that it binds: `guard token is Name(text) else None`, then `text`;
or `guard user is Some(user) else None`, and below it `user` is the value inside. In a `for` it leaves the function around that,
as `?` does; to go on with the next item write `if … then … else ()`. In the last line write an `if`.

A function that can fail in several ways lists them: `Result Config (IOError | Problem)`. `?` accepts each of them, and so
does a `Result` with one of them as the value of the function. A `match` on the error has to cover the cases of all. To wrap errors in a type of your own, use `mapErr(result, LoadError.Read)?` with
`type LoadError ← Read(IOError) | Parse(Problem)`.

A case of a type from another file is made as `NoAnswer` where the type is known, else as `Problem.NoAnswer`; for another package as `rates.Problem.NoAnswer`. In a pattern it is
`NoAnswer`, with nothing in front. If two errors of one `Result` have a case of the same name, write there which one: `Err(Problem.NotFound) → …`.

The standard library's types may get new cases later, so a `match` on them needs a line `_`; `check` asks for it. The common ones of `IOError`: `NotFound`,
`Denied`, `Exists`, `NotEmpty`, `DiskFull`, `LimitExceeded`, `InvalidText`, `Closed`. Anything rarer is `Failed(reason)` with the words of the system, such
as "Is a directory". A test makes one with `IOError.NotFound`, without anything in front.

`impossible("why")` stands where something cannot happen, and fits every type. If it is reached after all, the program stops with
`line 4: this cannot happen: a table has at least one column`. Write the reason there, as a text or an f-string:

```tessera
longest(widths: Array I64) → I64 ← match max(widths)
  Some(n) → n
  None → impossible("a table has at least one column")
```

It is never for wrong input: that is an `Err`. If the caller owes something, say so with `requires`. Behind a `_`, or a name that takes everything, it is
refused where the cases can be named: write `Closed | Archived → impossible(...)`. So the compiler asks again when somebody adds a case. Numbers, texts, the length of an array
and the errors of the library have no such names, and there `_ → impossible("two words")` is fine.
An `if … else impossible(…)` hides later cases too, and nothing checks that: use `match`. The reason needs words of its own; `f"{x}"` is refused.

Write `_` for the errors and let the tool list them: `→ Result Config _` and then `tessera check --fix`.

Toward the top of a program, `context(result, "reading a.csv")` turns any error into text with these words, a colon
and a space in front: `reading a.csv: NotFound`. A text goes in as it is, so contexts add up: `a.csv: line 4: bad amount`. In `context(I64.parse(cell), f"line {n}")` the text is made only if there is an error.

What can fail because of its input gives a `Result` or an `Option` under its plain name. `must(x)` takes the value out, or stops
the program with the error: `must(std.fs.readText("schema.sql"))`. Mistakes in the program stop it too: division by zero (also of an `F64`), an `I64` or an `F64` that gets too large, as in `exp(1000.0)`, the root of a negative number, `xs[i]` or
`slice` out of range, a broken promise (see below). `get(xs, i)` gives an `Option`. A program that stops closes its files, runs
its cleanup and ends with code 101, also if it is a server.

A `Dict` never stops for a missing key: `ages["Ada"]` is short for `Dict.get(ages, "Ada")` and gives an `Option`. So write
`getOr(ages["Ada"], 0)`, `ages["Ada"]?`, a `match`, or `must(ages["Ada"])` if the key has to be there.

## Loops

```tessera
tally(pairs: Array (String, I64)) → Dict String I64 ←
  start: Dict String I64 ← Dict.from([])
  fold(pairs, start, (counts, (key, n)) ↦ insert(counts, key, getOr(get(counts, key), 0) + n))

entries(tally([("a", 1), ("b", 2), ("a", 3)])) ⇒ [("a", 4), ("b", 2)]
scan([1, 2], 0, (sum, x) ↦ sum + x) ⇒ [1, 3]
foldWhile(1..=100, 0, (sum, x) ↦ if sum > 9 then Step.Stop(sum) else Step.Continue(sum + x)) ⇒ 10
[0, ..[7, 8], ..1..=3] ⇒ [0, 7, 8, 1, 2, 3]
```

- To count, use a range: `0..<n` or `1..=n`. A range is an array.
- `for name in names` with lines below it does something for each item, and has no value. `?` in it leaves the function:

```tessera
greet(names: Array String) → Result Unit IOError
  uses stdout
  ←
  for name in names
    std.io.print(f"hello {name}")?
  Ok(())
```

- `foldWhile` and the two loops below take a step that gives `Continue(state)` or `Stop(answer)`. A `foldWhile` that never stops gives
  the last state.
- A loop until something is reached says what gets smaller in each round. The compiler proves that it does, or it is checked in each round:
  if the number does not get smaller, or goes below zero, the program stops and shows both numbers. `check` refuses only a loop that certainly
  does not get smaller:

```tessera
divisor(a: I64, b: I64) → I64 ←
  loopDecreasing((a, b), ((_, y)) ↦ abs(y), ((x, y)) ↦
    if y = 0 then Step.Stop(x) else Step.Continue((y, remainder(x, y))))
```

- To give up after a number of rounds: `loopFuel(start, 100, step)` gives `Ok(answer)`, or `Err(state)` at the limit:

```tessera
loopFuel(1, 50, n ↦ if n > 99 then Step.Stop(n) else Step.Continue(n × 3)) ⇒ Ok(243)
```

- `iterate(start, n, step)` applies a step `n` times: `iterate(1, 3, x ↦ x × 2) ⇒ 8`.
- A function may call itself on a part of its argument (a field, an item, `rest`), or on a smaller number. `shrinks` says which
  number, and it is proved or checked like that of a loop. It may always be left out; then nothing promises that the function ends. Write it where that is not
  plain to see: a list that is split or filtered, `shrinks length(xs)`, or functions that call each other, each with its own `shrinks`, whose number has to
  be smaller than at its own call before:

```tessera
power(base: I64, n: I64) → I64
  shrinks n
  ← if n = 0 then 1 else base × power(base, n - 1)
```

## Files, output and other effects

A signature lists what a function does besides returning a value. Without `uses` it does nothing else.

```tessera
type Problem ← BadLine(I64)

readScores(path: String) → Result (Array I64) (IOError | Problem)
  uses fs.read
  ←
  input ← std.fs.readText(path)?  # at most 8 MiB; std.fs.lines(path) for more
  tryMap(enumerate(lines(input)), ((index, line)) ↦
    mapErr(I64.parse(line), _ ↦ Problem.BadLine(index + 1)))

main() → Result Unit (std.cli.Exit | IOError)
  uses args, fs.read, stdout
  ←
  path ← okOr(get(std.cli.args(), 0), std.cli.exit(2, "usage: scores FILE"))?
  scores ← context(readScores(path), f"reading {path}") → mapErr(why ↦ std.cli.exit(1, why))?
  std.io.print(f"total {sum(scores)}")
```

- Effects: `args`, `env`, `stdin`, `stdout`, `stderr`, `fs.read`, `fs.write`, `fs.remove` (`fs` is all three), `process`, `net`, `time`, `random`, `task`.
  On one line with commas, or one on each line below `uses`. An effect that is missing is
  refused; `tessera check --fix` adds it where nobody else has to change for it. `uses` is an upper bound: callers go by it, also where the
  function needs less, so a function that needs less later changes no caller; and a constant, a default or a condition can call no function with `uses`. A test can use `fs`, and nothing else. `tessera check` gives a hint for an effect that is not used.
  A function that takes a function has the effects of what it is given: `map(xs, f)` needs no word about it.
- **Files in tests:** each test, row and round of a property has an empty disk of its own in memory. A test makes the files that it
  needs, and never reaches the real ones. `/` is the folder in which it runs. There are no links and no permissions.

```tessera
countLines(path: String) → Result I64 IOError
  uses fs.read
  ← map(std.fs.readText(path), text ↦ length(lines(text)))

test "lines are counted"
  assert isOk(std.fs.writeText("scores", "3\n5\n"))
  assert countLines("scores") = Ok(2)
  assert countLines("missing") = Err(IOError.NotFound)
```

- `std.cli.args()` is an `Array String` without the name of the program.
- `std.env.get("HOME")` is an `Option String`: `None` if the variable is not set.
- **Any name of a file is a text.** One that is not valid UTF-8 needs nothing from you: in what `std.fs.list`, `std.cli.args` and `std.env.get` give, each byte that does not fit is one
  of 128 private characters, U+10FE80 to U+10FEFF. `std.fs`, and `std.process` in the arguments, turn it back into the byte, so the name opens, renames and removes its own file and never another one.
  A text that no name can have gives `Err(InvalidText)`, and as an argument of a program `Err(Failed("Invalid argument"))`. Such a character means the byte also if it comes from elsewhere, as from what is in a file.
  What is in a file, in the input or printed by a program is never changed like that: if it is not valid UTF-8, it is an error. Only what a program printed that ends badly is there in any case,
  in `out.stdout` and `out.stderr`, with � for such bytes.
- `std.env.secret("API_KEY")` is an `Option (Secret String)`. A `Secret` cannot be printed, compared or turned into text; `check`
  refuses it. Only what needs one takes it, such as a header of a request. Text made with one is a `Secret` too: `f"Bearer {key}"`.
  `Secret.from(text)` makes one. Use it for every key and password.
- `debug(x)` prints to stderr in `run` and `test` and hands the value on. It needs no `uses`, and `tessera build` refuses it.
- What stands in a module of the library has its full name everywhere: `std.fs.readText`, `std.cli.Exit`. There are no import lines. For names from other
  files of your own see [Using a package](#using-a-package).
- `Err(std.cli.exit(code, message))` from `main` prints the message to stderr and ends with that code, 1 to 125. A newline is
  added; an empty message prints nothing. `main` can also return `Result Unit String`: an `Err` is printed and ends with 1.
- `std.io.print(line)` adds a newline and gives a `Result Unit IOError`, so it can be the last line of `main`; in between, write
  `std.io.print(line)?`. The error output needs no entry in `uses` when it only comes from an `Err` of `main`.
- `←` may stand at the end of the last line of the signature, on a line of its own, or in front of a body that is one expression.
- To undo something whatever happens, also on Ctrl-C: `std.task.bracket(old, body, release)` calls `body(old)`, and then always
  `release(old, outcome)`, where `outcome` is `Ok(value)`, `Err(Failed)` or `Err(Canceled)`. It is called exactly once: after a value, which can
  also be an `Err` that `?` hands back, after a mistake that stops the program, and after a signal. The innermost bracket comes first.
  - Inside of a bracket the first Ctrl-C, SIGTERM or SIGHUP cancels: `body` does not go on, all that is open is released, and the program ends as one that
    this signal has ended. **The second one ends it at once,** also in the middle of a release. Only the same signal again within a tenth of a second counts as one, since `timeout` and others send
    it twice. Whoever sends two different ones at once, as systemd with `SendSIGHUP=yes` does, ends the program without its releases. Outside of all brackets the first one ends the program at once.
  - A signal is seen where the program waits, and in a calculation at the next round of a loop or the next call; no loop has to look for it. A release that has begun
    comes to its end first. If it stops, it is not called again, and the others still are, with `Err(Failed)`.
  - Whatever stops the program decides how it ends: after a mistake with 101 as always, also if a signal comes during the releases or if a release stops after a signal.
  - A program of `std.process` that began in there and still runs ends too, with what it has started: first SIGTERM, then after at most a second SIGKILL. What stays: a process with a session of
    its own, as a daemon has, one that a program left behind which had ended before, and what those have started that were more than 4,096 at once. In a bracket these programs have no terminal, so they cannot ask there for a password; only that of `std.process.show` has it, and there only the program itself ends.
  - Nothing is released after SIGKILL, after any other signal such as Ctrl-\ (SIGQUIT), or if the power fails. So the next run should cope with what is left behind.

```tessera
## Calls work with a new folder that is gone afterwards.
inFolder(path: String, work: String → a) → a
  uses fs.read, fs.write, fs.remove
  ←
  _ ← must(std.fs.createDir(path))
  std.task.bracket(path, work, (old, _) ↦ must(std.fs.removeAll(old)))

test "the folder is gone"
  assert inFolder("copy", path ↦ std.fs.list(path)) = Ok([])
  assert std.fs.info("copy") = Ok(None)
```

- To wait for several programs at the same time: `std.task.mapConcurrent(items, limit, f)` gives the same array as `map(items, f)`, while at most
  `limit` of the calls are under way. An `Err` is an answer like any other, and the others go on; `tryMap(answers, one ↦ one)` gives the first one, or all values.
  - The calls take turns in one thread, so a calculation gets no faster. **One gives way to another only while it waits for a program of `std.process` or a server of `std.http`, or for its turn with `std.process.show`.
    That is a promise:** it never does so for a file, for what is printed or in a calculation. So reading a file and then writing it stays together, with nothing in between.
  - A mistake that stops the program cancels the other calls, and their brackets are released, with `Err(Canceled)`. The message is that of the first item that stops, as with `map`: so the
    calls for items in front of it still go on to their end, and only those behind it end at once. Ctrl-C cancels all of them.
  - Each program under way takes two open files, and many systems allow 1,024. With more, `std.process.run` answers with an `Err`: so a `limit` of a few hundred is the most.
  - A release can wait too, and others go on meanwhile. A call has 64 MB for calls in calls, not 1 GB as `main` has.

```tessera
## What each of the folders has changed, eight at a time.
changes(folders: Array String) → Array (Result String std.process.Error)
  uses process
  ← std.task.mapConcurrent(folders, 8, folder ↦ std.process.run("git", ["-C", folder, "status", "--short"]))
```

## Arrays of numbers

```tessera
## How far each prediction is off: one number for each row of `inputs`.
residuals(inputs: Array F64 [rows, columns], weights: Array F64 [columns], wanted: Array F64 [rows]) → Array F64 [rows]
  ← map(inputs, row ↦ sum(row × weights)) - wanted

grid ← [[1, 2, 3], [4, 5, 6]]
grid × 2 ⇒ [[2, 4, 6], [8, 10, 12]]
map(grid, sum) ⇒ [6, 15]                         # each row
map(transpose(grid), sum) ⇒ [5, 7, 9]            # each column
sum(flatten(grid)) ⇒ 21                          # everything
grid @ transpose(grid) ⇒ [[14, 32], [32, 77]]    # the product of two matrices; also of a matrix and an array

table ← [[1.0, 6.0], [3.0, 2.0]]
totals ← map(transpose(table), sum)
map(table, row ↦ row ÷ totals) ⇒ [[0.25, 0.75], [0.75, 0.25]]                  # the share of each number in its column

cells ← [["name", "age"], ["Ada", "36"]]
map(transpose(cells), column ↦ must(max(map(column, length)))) ⇒ [4, 3]        # how wide each column of texts is
```

- **A grid is an array of rows.** `Array I64 [2, 3]` is exactly `Array (Array I64 [3]) [2]`, so every function sees rows: `length(grid)` is
  the number of rows, `grid[0]` the first one, `grid[0][2]` a number, and `map`, `filter` and `reverse` work on rows.
  Columns come from `transpose`; to add up those of a large grid, `fold(grid, [0, 0, 0], (all, row) ↦ all + row)` is faster.
- `+ - × ÷ //`, `²` and `-x` work item by item. Two arrays need the same lengths; if the compiler cannot tell, that is a hint, and the program
  stops there if they differ. A single number goes with every item.
  **Nothing is repeated to make sizes fit:** to add a row to every row, write `map(grid, row ↦ row + extra)`.
  If a calculation has several mistakes, giving a step a name can change which one stops the program.
- Functions and comparisons do not work item by item: `map(xs, abs)`, `map(row, F64.from)`, `map(xs, x ↦ x < 2)`.
  With fields: `points[].x² + points[].y² → map(sqrt)`.
- `sum(grid)` is refused, because a row has no `0`: that depends on its length. Say which sum you mean, as above.
- **What the compiler knows about lengths:** arrays written out; names in signatures; `map`, `tryMap`, `sort`, `reverse`, `enumerate`, `scan`, `set`,
  `swap` and the operators keep a length, and so does `zip`; `transpose` turns two around; `0..<n`, `Array.repeat(n, 0.0)` and
  `take(xs, n)` with the same `n` are equally long if there are so many; `[1.0, ..row]` has one more. `windows(xs, width)` has
  `length(xs) - width + 1` items, and `keys(d)` as many as `values(d)`. A `fold` keeps a length that each of its rounds keeps:
  `fold(ks, xs, (ys, k) ↦ update(ys, k, y ↦ y + 1))` is as long as `xs`. `filter` loses it.
- A comparison tells it, in an `if`, also in a pattern, a `guard` or a `requires`: `length(a) = length(b)`, and for grids `size(a) = size(b)`, where
  `size(grid) ⇒ (2, 3)` gives rows and columns.
- In a signature a length may be a number that is handed over, or a sum: `zeros(n: I64) → Array F64 [n]`,
  `withOnes(table: Array F64 [m, n]) → Array F64 [m, n + 1]`.
- `_` is a length that nobody knows, `[_, _]` a grid of unknown size whose rows are equally long. `toGrid(rows)` gives a
  `Result (Array a [_, _]) Uneven` for rows that were read; `Uneven(index)` is the first row that is not as long as the one before.
  With `type Table [n] ← ⟨names: Array String [n], ages: Array I64 [n]⟩`, a `Table [_]` has some length, the same in both columns.
  A name that stands only in the result is refused, since `[m]` is often a slip for `[n]`.
- `reshape(xs, [rows, 3])` makes a grid of a plain array and stops if the count does not fit. A length named in the signature is an `I64`
  in the body, as `length(xs)` is: `sum(xs) ÷ F64.from(n)`.

## Streams

A `Stream a e` is a list whose items arrive one at a time: the lines of a big file, or of your input. It never holds all of them.

```tessera
errors ← count(std.fs.lines("big.log"), line ↦ contains(line, "error"))?

first ← std.io.lines() → filter(line ↦ ¬isBlank(line)) → take(10) → toArray?
```

- `map`, `tryMap`, `filter`, `take` and `enumerate` give another stream and read nothing yet. `fold`, `tryFold`, `foldWhile`,
  `length`, `count`, `any`, `all`, `find` and `toArray` use it up and give a `Result`, because reading can fail.
- There are so far: `std.fs.lines`, `std.fs.chunks`, `std.process.lines`, `std.csv.rows`, `Stream.from`, `Stream.unfold`, and for a stream `map`, `tryMap`, `mapErr`, `context`, `fold`, `tryFold` and `toArray`. What
  you hand to `tryMap` and `tryFold` has the error type of the stream; `mapErr` changes that. A line has at most 8 MiB.
- `std.fs.chunks(path, size)` reads any file, also a picture: each piece is a `Bytes` of `size` bytes, only the last can be shorter. `length` counts the bytes, `=` compares
  them, `Bytes.from(text)` gives those of a text, and `f"{piece}"` shows them as `ff d8 ff`: at most the first 16, and then how many there are. Two files are the same if
  `std.hash.sha256(std.fs.chunks(path, 65536))?` is the same for both. `Bytes` has no JSON and no `<`.
- A stream cannot stand in a tuple, a record, a case or an array yet, and no type parameter stands for one.
- A stream can be used once; the compiler refuses a second use. For two results go through it once with `fold`, or keep the items with
  `toArray`. If you stop early or something fails, the file is closed. `Stream.cancel(s)` closes one that you do not use.
  `take(n)` reads nothing behind the n-th item, and the next `std.io.lines()` goes on there.
- `for line in std.io.lines()?` goes through a stream, too. The `?` stands for reading, which can fail at each line.
- What is printed is printed, also if a later line of the stream fails. If nothing may appear then, use `toArray?` first.
- **The effects of a stream count where it is made:** a function that returns `std.fs.lines(path)` says `uses fs.read`. One that is handed a
  stream needs no word.
- Errors add up: `std.fs.lines(path) → tryMap(parseSale)` is a `Stream Sale (IOError | Problem)`. `mapErr` and `context` work on a stream, so
  `std.fs.lines(a) → context(f"reading {a}")` tells later which file it was. A line that is not valid text is an `Err`.
- What needs all items, such as `sort` or `xs[i]`, needs `toArray` first.
- **A function that reads takes a stream, and one that writes returns a stream.** Then the caller decides where it comes from and
  goes to, a test needs no files, and only the caller needs the effects of writing:

```tessera
report(sales: Stream Sale e) → Stream String e
  ← sales → filter(sale ↦ sale.amount > 0) → map(sale ↦ f"{sale.day} {sale.amount}")

report(sales) → std.fs.writeLines("report.txt", _)?   # a file
report(sales) → std.io.printAll?                      # the screen
must(report(Stream.from([sample])) → toArray)     # a test
```

- `Stream.from(items)` makes one of an array; it cannot fail and fits every `e`. `Stream.unfold` makes one of a step:
  `Stream.unfold(start, step)`, where the step gives `Ok(Some((item, next)))`, `Ok(None)` at the end, or an `Err`.
- A connection on which both sides talk stays a value that you read from and write to, and `std.fs.readAt` reads in the middle of a file.

## Starting other programs

```tessera
log ← std.process.run("git", ["log", "--oneline"])?          # all it prints, as a String

fixes ← std.process.lines("git", ["log", "--oneline"])        # line by line, as a Stream
  → filter(line ↦ contains(line, "fix"))
  → toArray?

sort ← std.process.command("sort", ["-n"])                    # nothing starts yet
sorted ← std.process.runCommand(⟨..sort, input: numbers⟩)?   # also directory: "src", variables: Dict.from([...])

matches(word: String, file: String) → Result (Array String) std.process.Error
  uses process
  ← match std.process.run("grep", ["--", word, file])
    Ok(text) → Ok(lines(text))
    Err(Exited(out)) if out.code = 1 → Ok([])    # grep: nothing found
    Err(why) → Err(why)
```

- A program that ends with another code than 0 gives `Err(Exited(out))` with `out.code`, `out.stdout` and `out.stderr`. As text:
  `git log: exit code 128: fatal: not a git repository`. The error `NotFound` means that there is no such program. What
  a program that succeeds writes to stderr goes to ours. One that a signal ends gives `Err(Killed(out))`, with 128 and the number of the signal as code.
- If what it prints is not valid UTF-8, the error is `InvalidText(place)`, with a place such as `line 3, byte 7 is \xe9`.
  If it prints names of files, say so: `⟨..std.process.command("git", ["ls-files", "-z"]), printsNames: true⟩`. Then such bytes are written as in what `std.fs.list` gives, and
  each name opens its own file. Of any other output that would make odd characters without a word.
- `std.process.run` keeps at most 8 MiB; for more there is `std.process.lines`. That gives the lines as they come, and if the program ends badly, the last item is that `Err`, so
  part of an answer never looks like all of it. `out.stdout` is empty there. Of stderr at most the last 64 KiB are kept.
- **A command has `program`, `args`, `input`, `directory`, `variables` and `printsNames`.** `std.process.runCommand(command)` gives what `std.process.run` does, and
  `std.process.commandLines(command)` what `std.process.lines` does. `⟨..command, directory: "src"⟩` changes all but `program`: that name stays the one in `std.process.command`.
  - The program is looked for from our own folder and with our own `PATH`, and only then gets its directory and variables. So `./tool` is the one next to us, not the one in `directory`.
  - `variables` come on top of what the program sees anyway, and the same name counts here. A name that is empty or has `=` in it is an `Err`, and so is `TESSERA_JSON`.
  - Names of files are turned back into their bytes in `args`, `directory` and `variables`, but not in `input`, which is sent as it is: so give names as arguments.
  - `input` can be of any size. If the program does not read all of it, that is no error. A directory that is not there gives `directory src: No such file or directory`.
- The standard input of the program is empty, or the `input` of its command; it never takes ours. Whoever stops reading early ends the program, but not
  others that it has started itself.
- A test cannot start programs. Keep the part that reads what they print apart from the call, and test that: `summary(lines: Stream String e)`.
- `std.process.show(program, args)` lets the program use the terminal itself, as an editor does, and gives a `Result Unit std.process.Error`. It has our standard input and output too,
  so `out.stdout` and `out.stderr` are empty. It also sees `TERM`, `COLORTERM`, `TERMINFO` and `TERMINFO_DIRS`, which say what terminal this is.
  - Meanwhile Ctrl-C belongs to that program. It ends ours too only if it ends the other one; then brackets are released as always. SIGTERM and SIGHUP do what they do during `std.process.run`.
  - Ctrl-Z halts both. While we are halted, and after a signal has ended the program, the terminal has the mode that it had before. What a program that ends by itself has set there stays:
    `std.process.show("stty", ["-echo"])`.
  - In `std.task.mapConcurrent` the others go on, and a second `show` waits until the first one is over. What others print then appears in between, and Ctrl-C at the terminal also ends the
    programs that others run outside of any bracket.
- No shell reads the arguments. But a text from a user that starts with `-` is still an option: write `"--"` in front of it.
- The program sees `PATH`, `HOME`, `TZ`, the language settings, and the variables that your program reads with `std.env.get`; never one that is read
  with `std.env.secret`, and never `TESSERA_JSON`. If it fails, `out.heldBack` names those that it did not see.

## Using a package

A single file is a program. A program of several files is a package: they stand in `src/`, and beside that stands `tessera.toml`. If several people or agents write it at once, give each part a file of its own for its tests and examples too: most of their conflicts come from lists to which everyone adds. These two lines are enough:

```toml
[package]
name = "blog"
```

`version` is `"0.1.0"` and `edition` is `"1"` if you leave them out. A key that is unknown is refused. The name has only letters and digits and starts with a small letter.

A function or a constant of another file has its file in front: `self.report.total(rows)` is `total` in the file `report.tes`, and needs `pub` there. **Types stand alone:** a `pub type Row` is `Row` in all
files of the package, so no other type in it can have this name. A type without `pub` counts in its file only. Two files may not use each other in a circle.

To use another package, list it in the table `dependencies` with its folder. The word there is the `name` of the package, and its names are written with it, `weather.today(city)`,
`weather.Weather`. How to write one stands in [PACKAGES.md](PACKAGES.md).

```toml
[package]
name = "blog"
version = "0.1.0"
edition = "1"

[dependencies]
weather = { path = "../weather" }
```

- You can use what its `lib.tes` in `src` offers, and only of packages that your own `tessera.toml` lists, not of those that they use.
- Types with the same name in two packages are two types: `markdown.Table` and `csv.Table`.
- The same folder is one package, however many need it. Two folders with the same `name` in one program are refused, and so are packages that need each other in a circle.
- `test` runs the tests of your own package only.
- So far only `path` is built: no versions and no addresses.

Programs of an edition work with every later compiler. A single file without a `tessera.toml` is edition 1; there is no other one yet.

A package that you use may do nothing outside of your program, unless `tessera.permissions.toml` allows it. The file stands
beside `tessera.toml`:

```toml
[weather]
uses = ["fs.read"]
process = ["git"]
```

- `check`, `run`, `test` and `build` refuse a package that needs more.
- **The owner of the project decides about this file.** Do not add a permission to make `check` pass: look at what the package does
  with it, and ask. `check --fix` does not touch the file.

```text
../notes/src/disk.tes:8:3: the package notes uses fs.write; this program gets there from src/main.tes:4. Only the owner of the project
decides whether it may: ask before you write uses = ["fs.write"] below [notes] in tessera.permissions.toml
```

## Types with their own functions

Functions, operators and the look in text stand below the type. `pub` makes a name available to other files.

```tessera
pub opaque type Cents ← Cents(I64)
  Cents(a) + Cents(b)  ← Cents(a + b)
  Cents(a) < Cents(b)  ← a < b
  Cents(a) × (k: I64)  ← Cents(a × k)
  0                    ← Cents(0)
  f"{Cents(n)}"        ← f"{if n < 0 then "-" else ""}{quotient(abs(n), 100)}.{padStart(f"{remainder(abs(n), 100)}", 2, '0')}"

  pub number(Cents(n): Cents) → I64 ← n

  pub from(n: I64) → Cents ← Cents(n)
```

- `sum(prices) × 3`, `sort(prices)`, `max(prices)` and `f"{price}"` then work for `Cents`. `sum` needs `+` and `0`.
- `a < b` gives `>`, `≤`, `≥`, `sort`, `min`, `max` and `descending` as well. `=` compares all parts and cannot be changed; for a `Dict` and a `Set` the order does not count.
  The other side of an operator may have another type, as in `× (k: I64)`; `3 × price` needs a line of its own.
- One line for each sign and type, for every value of the type: `Point(x, y) + Point(v, w) where Num a ← Point(x + v, y + w)`. If the result is of another type, that stands in front of the `←`:
  `Cents(a) ÷ Cents(b) → F64 ← a ÷ b`. `0` and `1` stand for the numbers in generic code and in `sum`; a program writes `Cents(0)` all the same.
  With `+ - ×`, `0` and `1`, all for two of the type, it is a `Num`.
- If neither of two values is smaller, `sort` leaves them in their order, and `≤` holds both ways although they may not be `=`. A `<` that is no proper order gives some order, but loses nothing.
  A type whose cases stand with `<` between them has its order already and gets no other one.
- For a record, name the two sides: `(a: Goods) + (b: Goods) ← ⟨pieces: a.pieces + b.pieces, cents: a.cents + b.cents⟩`.
- Arrays work item by item: `prices × 2`.
- A type with one case around one value, such as `Cents(I64)`, takes no memory of its own, and `sort` and `sum` are about as fast as for plain numbers.
- `number(price)` and `Cents.number(price)` are the same call. `Cents.from(250)` needs the full name, since its first argument is no `Cents`.
  Two types can have a function of the same name: the type of the first argument says which one is meant. If it is not known there, write the full name.
  A call means one function or is refused: what stands in the first column cannot have this name if it takes such a value too, also a constant that holds a function. `min`, `max`, `compare`, `descending` and `debug` take every type, so no function that takes a value of its type first is called so.
- Another file calls `number(price)` for any `Cents` that it has, if `number` is `pub`. The full name is `Cents.number`.
- `f"{price}"` gives `2.50` wherever a `Cents` becomes a text: also inside of others, as in `[2.50, 3.00]` and `Some(2.50)`, in a failed test and in the message of a
  broken `requires`. In the look stands one value, as a pattern or with a name: `f"{goods}" ← f"{goods.pieces} pieces"`. JSON, `State.parse` and `as "word"` have nothing to do with it.
  An opaque type without a look shows only its name in other files: `Cents(…)`. It is the file with the f-string that counts.
- The look, operators and `0` have no `pub`: they count wherever a value of the type is.
  They have no effects, and neither has `toJson`. So they call no function that the value holds, as `r.read(path)` would: its type does not say what it does.
  `f"{app}" ← join(app.commands[].name, " ")` is fine, whatever else a command holds.
- What stands below a type is further in, all in the same column. Rows for a test: `test Cents.number`. Below a second name, as in `type Names ← Array String`, nothing can stand.
- Amounts, units and identifiers that must not be mixed up deserve such a type.
- `pub type` offers a type with its fields and cases. `opaque` hides the inside from other files: the case `Cents` here, or the fields of `pub opaque type Token ← ⟨...⟩`. `=` and `f"{price}"` work there all the same, JSON only with a `toJson` below the type. A property there cannot draw one; it draws what `from` takes. An opaque type says what its
  parameters need: `pub opaque type Index k ← Parts(Dict k I64)` with `where Key k` below it.
- Rules come first below a type, then operators, then functions. `make` of a type with rules is as public as the type; that of an opaque type can only be called in its own file.

## What a function promises

```tessera
## Uploads every item, and tries the failed ones again up to `tries` times.
pub upload(items: Set a, url: String, tries: I64)
  → Result (receipts: Dict a Receipt) (Unsent a)
  where toJson(a) → String
  uses net, time
  shrinks tries
  ensures length(receipts) = length(items)
  ←
  (sent, failed) ← sendOnce(items, url)
  assert length(sent) + length(failed) = length(items)
  if isEmpty(failed) then Ok(sent)
  else if tries = 0 then Err(Unsent(failed))
  else
    std.time.sleep(std.time.seconds(1))
    rest ← upload(failed, url, tries - 1)?
    Ok(merge(sent, rest))

average(scores: Array F64) → F64
  requires ¬isEmpty(scores)
  ← sum(scores) ÷ F64.from(length(scores))

position(items: Array a, wanted: a) → Option I64
  where Eq a
  ensures
    Some(i) → items[i] = wanted
    None → wanted ∉ items
  ← findIndex(items, item ↦ item = wanted)

type OrderError ← BadCount(I64) | TooFew(I64)

order(stock: I64, count: I64) → Result (left: I64) OrderError
  requires 0 ≤ stock
  validates 0 < count else OrderError.BadCount(count)
  validates count ≤ stock else OrderError.TooFew(stock)
  ensures 0 ≤ left < stock
  ← Ok(stock - count)

order(5, 2) ⇒ Ok(3)
order(5, 0) ⇒ Err(OrderError.BadCount(0))
```

- `requires` is what the caller owes, `ensures` what the function promises. One condition on each line. If one is broken, the
  program stops and says whose mistake it is. They are checked each time, also in a built program, unless the compiler can prove
  them; `check` names those that go through a whole list. It refuses a call that is certain to break one.
  `main` has no `requires`, since nobody in the program calls it: use `validates` there. A function handed on by name, as in `map(xs, average)`, is
  called for by the line where its name stands.
- A simple condition costs next to nothing. An `ensures` can: a function with one that calls itself is no loop any more, and one that compares the result with
  a parameter keeps the old value alive, so that each `insert` into a `Dict` copies the whole.
  Where it cannot tell whether a `requires` holds, `check` gives a hint with the line of the call and the condition; the program compiles all the same. Of hints that the last commit
  had already it says only how many there are, and `--all` shows them too. If the
  value comes from outside, add a `validates` or an `if` there. If it comes from another function, let that one say it with `ensures`. It follows
  `if`, `guard`, patterns, comparisons and sums of whole numbers, lengths, and `ensures`. There is no hint for calls in a test, for `must`, for the
  places of `update` and `swap`, which stop like `xs[i]`, nor where `gridStencil`, `transpose`, `size` and `@` need equally long rows.
- `tessera test` tries every function that has a `requires`, `validates` or `ensures`, or limits in its types, on random values, without a test of yours. It takes only values that
  `requires` allows; bad input has to give the error that `validates` names, `ensures` has to hold, and the function may not stop: no index out of bounds,
  `must(None)`, `impossible`, division by zero or broken `requires` of another function. If not, it is a failure, with a small
  example, and for a stop often with the `requires` that is missing. Functions with effects are left out, and those that take a function; it says which. A lowercase type is `I64` there. Values of an opaque type come from what has `pub` in its file.
  If hardly any value satisfies `requires`, it says that the function is not tested by this: write a test with such values, and they are used here, too.
  Two notes are no failures: `position gave None for all 200 inputs`, and that numbers get too large for some inputs.
  A function that calls itself with what its own `requires` forbids is a failure.
- `validates CONDITION else ERROR` is for input that may be wrong, such as what a user types: if the condition is false, the function returns
  `Err(ERROR)` and its body does not run. So the result has to be a `Result` whose errors include this one. The first broken line decides, from top to
  bottom, and `requires` is checked before them. A wrong count from a file: `validates`. A count that only a mistake in the program
  can make wrong: `requires`. For a check in the middle of a function there is `guard`.
- A result gets a name in the signature, like a parameter: `→ (answer: I64)`, `→ (before: Array a, after: Array a)`. The name is
  only a label. An `ensures` counts whenever all that it names is there: the one of `order` says nothing about an `Err`.
- If each case of the result promises something else, write a line for each below `ensures`, as in `position`: a pattern as in `match`, `→` and one condition.
  The first line that fits decides. No `if` stands in front of the `→`, and several conditions for one case are put together with `∧`. Not every case
  needs a line; `tessera test` says which results had none, and `None → true` says that you mean it. Promise something about `None` and `Err` too: only
  then does a test find a `position` that always gives `None`.
- `where`, `uses`, `shrinks`, `requires`, `validates` and `ensures` stand between the signature and `←`, in any order; `tessera fmt` sorts them.
- `assert CONDITION` is a line in the middle of a function, for what has to be true there. In a pipeline, `→ assert(isSorted)`
  hands the value on. Write an assertion where you would write a comment such as "there is exactly one line here".
- Try them in this order: a type that cannot be wrong (`Set` instead of "no duplicates", a rule on a record), then `requires` and
  `ensures`, then `assert`. Leave out what the signature says already: `shrinks n` means `n ≥ 0`, a `Dict k v` that `k` is a `Key`.

## Generic functions

Lowercase names in a signature stand for any type. `where` says what the type must be able to do.

```tessera
largest(items: Array a) → Option a
  where Ord a
  ← fold(items, None, (best, x) ↦ match best
      Some(b) if b ≥ x → best
      _ → Some(x))

totalArea(shapes: Array s) → F64
  where area(s) → F64
  ← sum(map(shapes, area))
```

- Built-in groups: `Eq` (`=`: everything but functions, streams and a `Secret`), `Ord` (`<`), `Key` (key of a `Dict`, item of a `Set`: not `F64`, `F32`, functions or a `Dict`, nor
  what contains them), `Num` (`+ - ×`, `0`, `1`, `=`; no order),
  `Whole` (a `Num` with `<`, `quotient`, `remainder` and `F64.from`, also a `Key`), `Float` (a `Num` with `<`, `÷`, `sqrt`, `-x` and `F64.from`). Several, also mixed:
  `where Ord s, scale(s, I64) → s`. Tuples have an order if their parts do. `f"{x}"` works for every type but a `Secret`.
- `where area(s) → F64` accepts every type that has such a function, also one from another file. Nothing has to be declared.
- To use a type that lacks the function, turn it into one that has it: `totalArea(map(boxes, toShape))`.

## Library

What a type can do. `a`, `b`, `k`, `e` are any type. No imports needed. `isEmpty(x)` is for `Array`, `String`, `Dict` and `Set`.

`Array a`:

```text
length(xs) → I64                        get(xs, index) → Option a          # also first(xs), last(xs)
map(xs, f: a → b) → Array b             filter(xs, keep: a → Bool) → Array a
filterMap(xs, f: a → Option b) → Array b                                   # without the None
fold(xs, start: b, step: (b, a) → b) → b                                   # also scan, foldWhile
tryMap(xs, f: a → Result b e) → Result (Array b) e
tryFold(xs, start: b, step: (b, a) → Result b e) → Result b e
partition(xs, test: a → Bool) → (Array a, Array a)                         # those for which it is true come first
splitResults(xs: Array (Result a e)) → (Array a, Array e)                  # the good ones and the errors, each in order
sum(xs) → a                             product(xs) → a                    # 0 and 1 for an empty array
min(xs) → Option a                      max(xs) → Option a                 # minBy(xs, key) and maxBy → Option a, the first of equal ones
sort(xs) → Array a                      sortBy(xs, key: a → k) → Array a   # key may be a tuple; equal keys stay in order
                                        # descending(x) turns one key around: (descending(r.sum), r.name)
                                        # An array is a key too: the first item that is different decides, and [1] comes before [1, 2].
                                        # There is no < between arrays, and so no sort, min or max of them: sortBy(rows, row ↦ row)
sortWith(xs, compare: (a, a) → I64)     reverse(xs) → Array a
contains(xs, item) → Bool               indexOf(xs, item) → Option I64     # the first one, as with find
find(xs, wanted: a → Bool) → Option a   findIndex(xs, wanted) → Option I64
any(xs, holds: a → Bool) → Bool         all(xs, holds) → Bool
count(xs, holds) → I64                  distinct(xs) → Array a             # also distinctBy(xs, key)
take(xs, n) → Array a                   drop(xs, n) → Array a              # requires 0 ≤ n; what there is, if n is too large;
                                        # also takeLast, dropLast, and takeWhile, dropWhile with a test
slice(xs, start, end) → Array a         set(xs, index, item) → Option (Array a)
swap(xs, i, j) → Array a                # stops if there is no such place, like xs[i]
flatten(parts: Array (Array a)) → Array a                                  # transpose, reshape, size and toGrid: see Arrays of numbers
enumerate(xs) → Array (I64, a)          zip(xs, ys) → Array (a, b)         # requires equal lengths
flatMap(xs, f: a → Array b) → Array b
groupBy(xs, key: a → k) → Dict k (Array a)                                 # each group in the order of xs, none empty: it fits Array a [1..]
frequencies(xs) → Dict a I64            # how often each item occurs
chunkBy(xs, key: a → k) → Array (k, Array a)                               # runs of equal keys
chunks(xs, width) → Array (Array a)     windows(xs, width) → Array (Array a)    # requires 1 ≤ width
pairs(xs) → Array (a, a)                # each item with the next one: pairs([1, 4, 9]) ⇒ [(1, 4), (4, 9)]
join(pieces: Array String, separator: String) → String
Array.repeat(n: I64, item: a) → Array a
update(xs, i, f: a → a) → Array a       # f of the item there; stops without such a place. In a grid: update(g, r, row ↦ update(row, c, f))
mapFold(xs, start: s, step: (s, a) → (s, b)) → (s, Array b)                # a state, and an item from each step
splitWhen(xs, breaks: (a, a) → Bool) → Array (Array a)                     # splitWhen([5, 20, 60], (a, b) ↦ b - a > 30) ⇒ [[5, 20], [60]]
allPairs(xs) → Array (a, a)             # each two of them: allPairs([1, 2, 3]) ⇒ [(1, 2), (1, 3), (2, 3)]
partitionPoint(xs, holds) → I64[0..=n]  # how many fit, by halving: partitionPoint([1, 3, 5, 5], x ↦ x < 5) ⇒ 2
                                        # All that fit have to stand in front, as in a sorted array; nobody checks that.
Array.unfold(start: s, step: s → Option (a, s)) → Array a                  # items until None
zipWith(xs, ys, f: (a, b) → c) → Array c                                   # requires equal lengths; zipWith([3, 1], [2, 5], max) ⇒ [3, 5]
table(xs, ys, f: (a, b) → c) → Array (Array c)                             # f of each with each, a row for each of xs
cells(grid) → Array ((I64, I64), a)     # each item with its row and column
stencil(xs, offsets: Array I64, edge: Edge a, f: (a, Array a) → b) → Array b
                                        # f gets an item and those at the offsets, -1 for the one before:
                                        # stencil([1, 5, 3], [-1, 1], Edge.Constant(0), (x, near) ↦ x + sum(near)) ⇒ [6, 9, 8]
gridStencil(grid, offsets: Array (I64, I64), edge, f)                      # the same with (row, column): (-1, 0) is the one above.
                                        # All rows have to be equally long; if not, it stops.
```

`Edge a ← Skip | Constant(a) | Nearest | Wrap` says what stands beyond the edge: nothing (`near` is shorter there), this value, the item at the edge, or
the array again from its other side. A `match` on it ends with a line `_`, since the library's types may get new cases.

`update`, `set` and `swap` change the array in place if nobody needs the old one any more, and copy it otherwise. So read first:
`old ← xs[i]` on a line above `(update(xs, i, f), old)`, not `(update(xs, i, f), xs[i])`, which copies the array each time.

If a loop over a state or a large array is slow, ask which lines copy: `tessera explain memory slow.tes counts`, with the file and the function.

```tessera
counts(xs: Array I64, n: I64) → Array I64 ←
  fold(xs, Array.repeat(n, 0), (seen, x) ↦
    more ← update(seen, x, k ↦ k + 1)
    if seen[x] = 9 then seen else more)
```

```text
counts(xs, n)  slow.tes:1
  copies
    line 3  update(seen, x, k ↦ k + 1)  always: seen is used again in line 4
  new memory
    line 2  Array.repeat(n, 0)  always
```

`always` is each time that line runs, here once for each item. So let line 4 read `seen` before anything changes it, and take the new array only there:
`if seen[x] = 9 then seen else update(seen, x, k ↦ k + 1)`. Then it says `copies: none`.
`depends on the caller` means that this function is fine as it is, and that it copies only if whoever calls it still needs the array: the lines below
`called from` say which calls do. What stands below `all items written again`, as `[x, ..all]` or `reverse(all)`, costs the whole array each time, whoever holds it.
`sort(all)` stands there too, but it sorts in place if nobody else holds `all`: numbers take no memory beside it, texts, tuples and cases up to one word for
each item, and `sortBy` up to five. For a type with a `<` of its own, and with `sortWith`, both take twice the array.

If a program is slow and you do not know where, first run it: `tessera explain memory slow.tes -- WORDS < input` counts which lines copy and allocate how
much, also if you stop it with Ctrl-C. Then ask for the function that its last line names. With a `main` that calls `counts` for 5,000 lines:

```text
slow.tes: copied 40 MB, allocated 41 MB; copied is 98.3 % of allocated
  counts of this run with this input; they say nothing about time
  copied, with its share of all that is allocated
    slow.tes:3  5,000 times  40 MB  98.3 %  more ← update(seen, x, k ↦ k + 1)
  allocated, with its share of all that is allocated
    slow.tes:3  10,000 times  40 MB  99.0 %  more ← update(seen, x, k ↦ k + 1)
    2 more lines, together 1.0 %: --all
  why slow.tes:3 copies: tessera explain memory slow.tes counts
```

`String` and `Rune`:

```text
length(text) → I64                      slice(text, start, end) → String   # slice("abcd", 1, 3) ⇒ "bc"
lines(text) → Array String              words(text) → Array String         # lines("a\n\nb\n") ⇒ ["a", "", "b"], lines("") ⇒ []
                                        # lines drops a \r directly before \n, and keeps every other one; split(text, "\n") keeps all
split(text, separator) → Array String   # split("a,,b", ",") ⇒ ["a", "", "b"], split("a", ",") ⇒ ["a"]
                                        # split("ab", "") ⇒ ["", "a", "b", ""], as in Rust
cut(text, separator) → Option (String, String)                             # cut("a=b=c", "=") ⇒ Some(("a", "b=c"))
trim(text) → String                     isBlank(text) → Bool
startsWith(text, prefix) → Bool         endsWith(text, suffix) → Bool
contains(text, part) → Bool             replace(text, old, new) → String   # every place
stripPrefix(text, prefix) → Option String                                  # None without it; also stripSuffix
removePrefix(text, prefix) → String     # unchanged without it; also removeSuffix
lower(text) → String                    upper(text) → String
I64.parse(text) → Result I64 NumberError                                    # I64.parse("+07") ⇒ Ok(7)
F64.parse(text) → Result F64 NumberError
padStart(text, width, fill: Rune) → String                                 # padStart("7", 3, '0') ⇒ "007"
padEnd(text, width, fill: Rune) → String
toRunes(text) → Array Rune              String.from(runes: Array Rune) → String
Rune.fromCodePoint(n) → Option Rune                                        # None if no character has this number
isDigit(rune) → Bool  # 0 to 9 only     codePoint(rune) → I64[0..=1114111] # also isLetter, isUpper, isLower, isSpace
```

`Dict k v` and `Set k`, both in the order of insertion; `insert` keeps the place of a key that is there.
If you go on with the new `Dict` only, as in a `fold`, an `insert` costs the same however many keys there are. If you keep the old one too, it
copies the whole each time:

```text
Dict.from(pairs: Array (k, v)) → Dict k v                                  # Dict.zip(keys, values), of equal lengths
get(dict, key) → Option v               contains(dict, key) → Bool         # dict[key] is get(dict, key)
insert(dict, key, value) → Dict k v     remove(dict, key) → Dict k v
entries(dict) → Array (k, v)            keys(dict) → Array k               # also values(dict)
mapValues(dict, f: v → w) → Dict k w    merge(left, right) → Dict k v      # right wins
length(dict) → I64
Set.from(items: Array k) → Set k        insert(set, item) → Set k          # also remove, contains, length
items(set) → Array k                    union(a, b) → Set k                # also intersection, difference
```

`Option a`, `Result a e` and numbers:

```text
map(x, f)                               getOr(x, other: a) → a             # for both; must(x) → a stops without a value
filter(option, keep) → Option a
okOr(x, error: e) → Result a e          orElse(option, other) → Option a   # okOr for both; also isSome, isNone, isOk
mapErr(result, f: e → d) → Result a d   context(result, words: String) → Result a String
toOption(result) → Option a             andThen(x, f)                      # f gives an Option or a Result itself
quotient(a, b) → a                      remainder(a, b) → a                # quotient(-7, 2) ⇒ -3, remainder(-7, 2) ⇒ -1
modulo(a, b) → a                        abs(n)                             # modulo(-7, 2) ⇒ 1
min(a, b)                               max(a, b)                          # everything with <; also compare(a, b) → I64: -1, 0 or 1
gcd(a, b) → a                           F64.from(n) → F64
floor(x: F64) → I64                     sqrt(x) → a                        # requires 0 ≤ x; also ceiling, round, truncate
exp(x) → F64                            ln(x) → F64                        # requires 0 < x; also log2, log10; there is no log
sin(x) → F64                            atan2(y, x) → F64                  # in radians; also cos, tan, asin, acos, atan
pow(x, y) → F64                         pow(a: I64, n) → I64               # pow(2, 10) ⇒ 1024, exact, requires 0 ≤ n; for x², write x²
F64.pi                                                                     # a constant: cos(F64.pi) ⇒ -1.0
formatFixed(x: F64, places: I64) → String                                  # formatFixed(2.0, 2) ⇒ "2.00"
                                        # halves go to the even side, as in Python: round(2.5) ⇒ 2, formatFixed(124.25, 1) ⇒ "124.2"
```

Files and input. All of these give a `Result` with an `IOError`; the arrow shows what is in `Ok`, and nothing means `Unit`:

```text
# std.fs, in a test an empty disk in memory
std.fs.readText(path) → String      std.fs.writeText(path, text)           # the whole file, at most 8 MiB
                                        # the old file stays until all is written; the new one keeps its permissions
std.fs.append(path, text)               # after an Err a part of the text can stand there
std.fs.rename(old, new)                 # replaces a file that has the new name; only on the same disk
std.fs.list(path) → Array String        # the names in a folder, sorted
std.fs.createDir(path)                  # also the folders above; fine if it exists
std.fs.info(path) → Option std.fs.Info  # Info ← ⟨size: I64[0..], changed: Timestamp, kind: std.fs.Kind⟩; None if nothing is there
                                    # Kind ← File | Folder | Link | Other; std.time.now() is a Timestamp too, with < and -
std.fs.remove(path)                     # one file, link or empty folder
std.fs.removeAll(path)                  # a folder with all that is in it; does not follow links
std.fs.lines(path) → Stream String IOError itself, not a Result
std.fs.chunks(path, size) → Stream Bytes IOError itself     # any file, also one that is no text, in pieces of 1 to 8388608 bytes
std.fs.writeLines(path, lines: Stream String e)                            # Err: IOError | e. The old file stays until all is written;
                                        # the new one keeps its permissions
# std.io
std.io.print(line)                  std.io.printAll(lines: Stream String e)    # Err: IOError | e. Each line as soon as it is there
std.io.printError(line)                 # to stderr
std.io.readText() → String          std.io.lines() → Stream String IOError itself
```

JSON: `toJson(x)` gives the text of a value, `Config.fromJson(text)` a `Result Config JsonError`, and
`(Array Sale).fromJson(text)` reads a list. Records and a `Dict String a` are objects, `None` is `null`, cases are `"Empty"` and `{"Circle": 3}`, a `Date` is a text.
A type with a single case around one value is written as that value: `Meters(3.5)` is `3.5`. A second case would change that.
Fields that the type does not have are ignored. A missing field gets its default, or `None` if it has none and is an `Option`; any other missing field, a value of another type, a word that is no case, a broken rule and a value beyond a length or limit in its type are an `Err`. The error names the place:
`[1].priority: "critical" is none of low, normal, high`, or `[0].age: expected I64[0..=150], found 200`. For files that a person writes, take
`Config.fromJsonStrict(text)`: there an unknown field is an `Err` too, also in the records inside, so that a mistyped
name does not go unnoticed. The error names all of them with their places, such as `servers[2].allowdDown: unknown field`.
Functions, streams, a `Secret` and opaque types without a `toJson` of their own have no JSON.

A type can say itself how it looks as JSON, with functions below it:

```tessera
type Cents ← Cents(I64)
  toJson(Cents(n): Cents) → String ← toJson((n, "ct"))

  fromJson(text: String) → Result Cents String ←
    (n, unit) ← okOr(((I64, String)).fromJson(text), "expected an amount and its unit")?
    if unit = "ct" then Ok(Cents(n)) else Err(f"{unit} is no unit")
```

- They are used wherever a `Cents` is written or read, also in other files, without `pub`: `toJson([price])` is `[[250,"ct"]]`, and
  `(Array Cents).fromJson(text)` reads that. An error gets its place in front: `[1]: kg is no unit`. For an `Err` of type `JsonError` the places inside count too.
- The text goes in as it is. If it is no JSON, the program stops; so it does for `null` in a `Some`, since `null` in an `Option` always means `None`.
- With only one of the two, the other direction is refused. Both stand only below the type that they are for, and have no effects and no `requires`. For `Array I64` or
  a type of another file, write a type of your own around it. `toJson(box: Box a) → String` with `where toJson(a) → String` is for every `Box`; reading such a type is not built yet.

A table with commas is read by `std.csv`. The first line names the columns, and the program says which it wants:

```tessera
times(text: String) → Result (Array (String, F64)) String ←
  rows ← mapErr(std.csv.read(text, ["bench", "ms"]), why ↦ f"{why}")?
  tryMap(rows, row ↦
    ms ← context(F64.parse(row.cells[1]), f"line {row.line}, ms")?
    Ok((row.cells[0], ms)))

times("ms,note,bench\n12.5,\"cold, first\",sort\n") ⇒ Ok([("sort", 12.5)])
times("bench,ms\nsort,fast\n") ⇒ Err("line 2, ms: NotANumber")
times("bench,time\n") ⇒ Err("line 1: there is no column ms, only bench, time")
```

`std.csv.read(text, columns: Array String)` gives a `Result (Array std.csv.Row) std.csv.CsvError`: `std.csv.Row ← ⟨line: I64[1..], cells: Array String⟩` with the cells of these columns, in this
order, and `std.csv.CsvError ← ⟨line: I64[1..], message: String⟩`. An `Err` is also a wanted column that stands there twice, a row with more or fewer cells than the header, and a quote
in a cell that does not stand in quotes, or text behind the closing one. Cells are as they stand in the text, with their blanks: use `trim`. Blanks around a name in the header
do not count. Blank lines are skipped. But if the header has a single column, a blank line with rows behind it is an `Err`: write an empty cell as `""`.

For a table of any size, `std.csv.rows(std.fs.lines(path), columns)` gives the same rows as a `Stream std.csv.Row (std.csv.RowsError IOError)`, and holds only one of them. Its error is `Reading(why)` if
the lines cannot be read, or `Table(why)` with a `std.csv.CsvError`. A row has at most 8 MiB. It expects lines without their ends, as `std.fs.lines` gives them. If you do not know the columns, `std.csv.header(std.fs.lines(path))?` gives their names and reads no further. With both functions a line in a cell ends with `\n`, also in a file with `\r\n`.

Straight into a type of your own *(proposed)*: a record is a row, and each field takes the column of its name, wherever it stands.

```tessera
type Size ← Small as "small" | Large as "large"
type Sale ← ⟨city: String, amount: F64, size: Size, returned: Option std.date.Date, rep: String ← "nobody"⟩

total(text: String) → Result F64 std.csv.CsvError ←
  sales ← (Array Sale).fromCsv(text)?
  Ok(sum(sales[].amount))

total("size,city,amount,returned\nsmall,Oslo,2.5,\nlarge,Rome,4,2026-03-02\n") ⇒ Ok(6.5)
mapErr(total("city,amount,size,returned\nOslo,8O,small,\n"), why ↦ f"{why}") ⇒ Err("line 2: amount: expected a number, found \"8O\"")
mapErr(total("city,ammount,size,returned\n"), why ↦ f"{why}") ⇒ Err("line 1: there is no column amount, only city, ammount, size, returned; did you mean ammount?")
toCsv([Sale⟨city: "Oslo, east", amount: 2.5, size: Small, returned: None, ..⟩]) ⇒ "city,amount,size,returned,rep\n\"Oslo, east\",2.5,small,,nobody"
```

- `(Array Sale).fromCsv(text)` stops at the first mistake. `fromCsvStrict` also refuses columns that the type does not have; `fromCsv` ignores them. For a table of any size, `Sale.fromCsvRows(std.fs.lines(path))` is a
  `Stream (std.csv.RowOf Sale) (std.csv.RowsError IOError)`, with `row.line` and `row.value`.
- `Sale.fromCsvEach(lines)` gives a `Result (std.csv.RowOf Sale) std.csv.CsvError` for each row and goes on behind a bad one, for a program that says all mistakes:
  `(rows, mistakes) ← splitResults(toArray(Sale.fromCsvEach(std.fs.lines(path)))?)`. A mistake names all cells of its row that are wrong by themselves, `amount: …; size: …`; what two fields say about each other is
  looked at when each is good. A broken header or a quote that is never closed still ends the stream with an error.
- A missing column is an `Err`, also for an `Option`, unless the field has a default. Rules and limits of the type count.
- A cell can be a `String`, `I64`, `F64`, `Bool` (`true` or `false`), a `Date`, a case that holds nothing, an `Option` of these, or a type of your own with a look and `parse(text: String) → Result Cents String` below it. In another file
  `parse` needs `pub`, and it has no effects and no `requires`. If a table of such a type is written, `check` proposes the property that both agree: `Cents.parse(f"{x}") = Ok(x)`.
- Blanks around a cell do not count, but stay in a `String`, and a `parse` gets those that stand in quotes. `007` is an `Err` for a number, since it would lose its zeros: take a `String`, or a type of your own. So is `1,234.5`.
- An empty cell is `""` for a `String`, `None` for an `Option`, and an `Err` for anything else. But `""` in quotes is `Some("")` in an `Option String`, and some programs write quotes around every cell: if an empty text means nothing to you, take
  `Option Name` with a type `Name` whose `parse` refuses blanks.
- `toCsv(sales)` writes the header, also without rows, and quotes only where they are needed. `fromCsv` gives the same back, except that `\r\n` in a text is `\n` then. A text that begins with `=`, `+`, `-` or `@` is a formula for a
  spreadsheet, and `toCsv` leaves it as it is.

The names in JSON are the names of the fields, so write them as the other side does. A name that Tessera cannot write stands in
quotes, wherever it stands: `⟨"content-type": String, size: I64⟩`, `part."content-type"`. Nothing renames a field. A case can have a word of its own
for JSON: `type State ← Open as "open" | OnHold as "on-hold"`, also in an order, `Low as "low" < High as "high"`; `f"{state}"` shows the word
too, and `State.parse("on-hold")` reads it and gives a `Result`. A case without a word goes by its name. One type is enough while the JSON and what the program works
with look the same. As soon as they differ, write two types and a function between them:

```tessera
type PostJson ← ⟨id: I64, created_at: String⟩     # what the server sends
type Post ← ⟨id: I64, created: std.date.Date⟩              # what the program works with

toPost(p: PostJson) → Result Post std.date.DateError ← Ok(⟨id: p.id, created: std.date.Date.parse(p.created_at)?⟩)
```

The web *(proposed; `std.http.site`, `within`, `get` and `pretend` can be tried)*: `site ← std.http.site(address)?`
leads to one server. `std.http.get(site, path)` and
`std.http.post(site, path, body: String)` give a `Result String std.http.Error`. A redirect on the same server is followed; every other code
outside of 200 to 299 is `Err(Status(code, body))`. No answer is `Err(NoAnswer(why))`, or after 30 seconds `Err(TimedOut(why))`; `std.http.within(site, 5)` gives it 5.
`https://` is checked against the certificates of the system. In a test nobody is asked: `std.http.pretend(address, request ↦ Ok(std.http.answer(200, "text")))` makes a
site whose answers come from a function of `request.path`.
`std.http.siteWith(address, headers: Dict String (Secret String))` when each request needs a key. `std.url.encode(text)` for what goes into a path.

Only what this page shows is promised. Other modules, such as `std.task`, `std.net` and `std.json`, are experimental, and so is
`parMap(xs, f)`, a `map` that may use several cores, for an `f` without effects.
Experimental are also: `einsum`, `swapAxes`, `sliceAxis`, `compact`, `∑i,j x[i] × x[j]`, `sim` and `bench` declarations, `noSuspend`, and `discard(result)`.

More modules: `std.cli`, `std.env`, `std.url`, `std.time` (`std.time.now()`, `std.time.sleep(std.time.seconds(1))`),
`std.stats` (`std.stats.mean(xs: Array a) → a where Float a`: for whole numbers `std.stats.mean(map(ns, F64.from))`), `std.http`, and

```text
# std.date: type std.date.Date ← ⟨year: I64, month: I64, day: I64⟩, with the rule that the day exists
std.date.Date.make(⟨year, month, day⟩) → Result std.date.Date BrokenRule      # as for every type with a rule
std.date.Date.parse(text) → Result std.date.Date std.date.DateError        # only the form 2024-02-28, and only days that exist
addDays(date, n) → Date                         toDays(date) → I64                   # subtract two for the days between
weekday(date) → I64[1..=7]                      # 1 is Monday; f"{date}" gives 2024-02-28; < compares
std.date.daysIn(year, month) → I64[28..=31]     # std.date.daysIn(2024, 2) = 29
# std.hash
std.hash.sha256(parts: Stream Bytes e) → Result String e   # 64 digits, as sha256sum prints them: std.hash.sha256(std.fs.chunks(path, 65536))
# std.random
std.random.key(42) → std.random.Key             # from a number of 0 or more; the same key gives the same numbers at every start
std.random.derive(key, label) → Key         # a key for each draw: std.random.derive(key, i); one key gives one number, however often you ask
std.random.uniformI64(key, 1..=6) → I64         # one of these numbers
std.random.uniformF64(key) → F64                # from 0 to below 1
std.random.split(key, 100) → Array Key      # a key for each of many draws: std.random.split(key, 100) → map(roll)
std.random.keys(key) → Stream Key e         # the same keys without an end: std.random.keys(key) → map(roll) → take(10) → toArray?
std.random.systemSeed() → Result I64 std.random.RandomError    # another number at each start, for std.random.key(seed); print it to repeat a run.
                                                # It uses random, the others need no effect
# std.regex
std.regex.matches(text, pattern) → Bool     # std.regex.matches("a12", r"^[a-z][0-9]+$") ⇒ true
std.regex.split(text, pattern) → Array String   # also std.regex.replace(text, pattern, new)
std.regex.find(text, pattern) → Option Match    # Match ← ⟨text: String, start: I64, end: I64, groups: Array (Option String)⟩
# the usual syntax: [a-z] [^,] \d \s . * + ? {1,5} ( ) | ^ $; write patterns as r"...", where \ is an ordinary character
```

## Text and numbers

```tessera
digits(s: String) → Bool ← s ≠ "" ∧ all(toRunes(s), isDigit)
meters(cm: I64) → String ← f"{quotient(cm, 100)}.{padStart(f"{remainder(cm, 100)}", 2, '0')}"

digits("+7") ⇒ false
meters(1205) ⇒ "12.05"
f"{1 + 1} of {[1, 2]}, {{x}}" ⇒ "2 of [1, 2], {x}"
```

A text ends on the line where it begins. One of several lines is `join(["first", "second"], "\n")`. Behind a `\` stands `n`, `t`, `r`, `0`, `\`, `"` or `'`, and nothing else;
other signs stand there as they are. Only in an f-string are `{` and `}` written twice: `"{\"a\": 1}"` and `f"{{\"a\": {n}}}"`.

`I64.parse` accepts a sign and leading zeros; test with `digits` if your format does not. Keep decimals exact as an `I64` of
hundredths, as in `meters` (for 0 or more), or in a type like `Cents`. An f-string has no format after a colon. `check` warns if an `Option` or a `Result` stands in one: `f"{price}"`
would show `Ok(5)`, and a `?` is missing. To join text write `f"{a}{b}"`; `+` adds.

A pattern reads a line of a fixed form, the other way around from an f-string. Every field has a type, and the whole line has to match:

```tessera
type Reading ← ⟨name: String, value: F64, unit: String⟩

readLine(line: String) → Result Reading PatternError ← parse(line, p"{name: String} = {value: F64}{unit: String}")

readLine("width = 9.4mm") ⇒ Ok(⟨name: "width", value: 9.4, unit: "mm"⟩)
```

A `String` ends where the next fixed text begins, so it cannot stand directly in front of another field.

## What does not exist

Mutation, `while`, `return`, `null`, exceptions, classes, traits, `x.f()`, default or named arguments, list comprehensions, `%`,
`!`, `&&`, `||`, `+` on text, gradients and GPU builds.
