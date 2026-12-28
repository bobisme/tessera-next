# Attack on the second Tessera compiler, 2026-12-28

Tested: a copy of `.maw/workspaces/rules` as of 12:02. Since then the workspace changed in `lexer.ml` (messages for `±`, `²`, `+-`), in tests and
in texts. `memory.ml`, `check.ml`, `cover.ml`, `parser.ml`, `lower.ml`, `clif.ml`, the prelude and the runtime are the same, so all of this still holds.

- Every finding was seen on the **unpatched** copy, `/tmp/opencode/attack/src`. The programs are in `/tmp/opencode/attack/findings/`, by number.
- `cmp FILE` in `/tmp/opencode/attack` runs a file in the evaluator, natively, and natively with checked memory. `t COMMAND FILE` is the compiler with limits.
- `src2` is a second copy where I patched findings 1 to 3, only to see what lies behind them: `trial_patch.diff`. With it the suite passes
  (109 of 109). It is a proof of the causes, not a proposal for the final code; the patch for 3 costs copies that a better one avoids.

# Certain findings, worst first

## A. Memory, wrong results

### 1. Memory is used after it was freed, or the compiler crashes: a part of a part, used next to that part

```tessera
type Name ← ⟨first: String, last: String⟩
type Person ← ⟨name: Name, age: I64⟩
type Card ← ⟨title: String, person: Name⟩
card(p: Person) → Card ← ⟨title: p.name.first, person: p.name⟩
main(input: String) → String ← f"{card(⟨name: ⟨first: f"{1}", last: f"{2}"⟩, age: 3⟩)}"
```

`tessera run`: dies by a signal. With `TESSERA_CHECK=1`: "calls are nested too deeply" (see 25). Expected: `⟨title: "1", person: ⟨first: "1", last: "2"⟩⟩`.
In a variation (`01c`) the freed length is read as a size, and the program says "out of memory": without a limit it may ask for any amount.

```tessera
turn(u: Ship) → Ship ← ⟨..u, pos: ⟨x: u.pos.y, y: u.pos.x⟩⟩      # with type Ship ← ⟨pos: Pos, hp: I64⟩
```

`Fatal error: exception Not_found`, for texts and for numbers. 7 of the first 38 generated programs (30 functions each) did not compile because of it. An assertion in `memory.ml:362`
that failed for another program has the same cause.

**Cause:** `memory.ml:414-419` (`bind`, case `Part`). When `p` has been taken apart, `p.name` belongs to a variable of its own. But
later uses still stand in `rest.uses` as "part 0 of `p`". `mine`, `others_look` and `taken` compare them as they stand, without translating them through
`env.opened` and `env.names` (`live` does translate). So `p.name` is taken apart too, although it is needed whole behind that.

### 2. A `?` that returns leaks the memory that waits to be used again

```tessera
type Item ← ⟨n: I64, t: String⟩
change(x: Item, r: Result I64 String) → Result Item String ← match x
  ⟨n, t⟩ → Ok(⟨n: n + r?, t⟩)
main(input: String) → String ← f"{change(⟨n: 1, t: input⟩, Err("no"))}"
```

`TESSERA_CHECK=1`: "something was never freed". `02b` does it in a loop: 780 MB resident and "out of memory" under the 2 GB limit after 0.2 s.
The same with `if r? then ...` behind a record that was taken apart (`02c`).

**Cause:** `memory.ml`: line 354 (`NIf`) and 449 (`bind`) hide `env.memory` from the test or the value, since it is for what comes later. `NReturn` in line 364
does not know of it and so releases nothing. The memory that waits has to go along to the `NReturn`s inside.

### 3. Circles exist: an append in place can put an array into itself, and that is never freed

```tessera
type State ← ⟨score: I64, before: Array State⟩
step(history: Array State, n: I64) → Array State ← [..history, ⟨score: n, before: history⟩]
main(input: String) → String ← f"{length(fold([1, 2, 3], [], step))}"
```

`TESSERA_CHECK=1`: "something was never freed". In a loop (`03b`): out of memory after 0.1 s. Also with a closure that takes the array along (`03c`).

**Cause:** `lib.rs:319` (`grow`) appends into the free room even if others hold the array. If the new item holds that array, the buffer holds itself.
`notes/memory.md` says "Values never change, so there are no circles": that is true for values, but not for buffers with room behind them. The place matters for the
design. Possible: the compiler knows from the type of the items whether they can hold such an array (types that contain themselves, functions), and only
those are copied if the array or its buffer has another holder. For texts and flat records all can stay as it is.

### 4. A pattern behind `..` counts as covering everything: the wrong arm, or memory behind the end

```tessera
f(xs: Array String) → String ← match xs
  [] → "nobody"
  [boss, ..["deputy"]] → f"{boss} with a deputy"
main(input: String) → String ← f(["Ann", "Bob"])
```

Gives `Ann with a deputy`. With `[a, ..[b, c]]` and one item it reads behind the array and crashes (`04b`). Guide: "`match` must cover every case."
**Cause:** `cover.ml:69` only asks whether there is a rest, not for its pattern. Either look into it or refuse anything but a name and `_` there.

### 5. A function of the program called `equal`, `show`, `compare`, `hash` or `random` collides with one that the compiler makes

```tessera
equal(a: a, b: a) → Bool
  where Eq a
  ← a = b
main(input: String) → String ← f"{equal(words(input), ["a"])}"
```

Never ends. `show` and `compare` stop with "calls are nested too deeply"; `hash` and `random` crash the compiler (`Invalid_argument("List.fold_left2")`). It happens with one type
parameter and a type that needs a function of its own (records, arrays, tuples).
**Cause:** `lower.ml:143` (`derived`) and `lower.ml:545` (`func`) make the same name, `equal<Array String>`. Also `tessera_entry` (`lower.ml:589`): a function of
this name crashes the compiler.

### 6. A type of the program with the name of a library type replaces it, for the library too

```tessera
type Dict k v ← ⟨name: k, value: v⟩
main(input: String) → String ← f"{groupBy([1, 2, 3], n ↦ n // 2)}"
```

Prints addresses and foreign memory: `⟨name: 140663645347960, value: [8245168131106930690, 0, ...`. More: `type NumberError ← Zero | Odd` shows the
error of `I64.parse("x")` as `Zero`. `type Result a e ← Waiting | Ok(a) | Err(e)`: `Ok(f(t)? + 1)` gives `Ok(1)` instead of `Ok(2)`. `type Option ← Yes | No`: the compiler crashes.
Guide: "Your own types and cases come first too: a `type Date` of yours goes on working if there is a built-in one some day."
**Cause:** one table for both sides, `check.ml:683`; functions, cases and constants have two.

### 7. `Dict` is an open record for `=`, keys, properties and fields

| Program | What happens | The guide |
|---|---|---|
| `insert(insert(Dict.empty(), "a", 1), "b", 2) = ` the same in the other order | `false` | "for a `Dict` and a `Set` the order does not count" |
| a `Dict` as the key of a `Dict` | accepted | "`Key` (... not `F64`, `F32`, functions or a `Dict`, nor what contains them)" |
| `for d: Dict String I64` in a property, then `insert(d, "a", 1)` | never ends (the slots are random numbers) | "a property for random values of any type" |
| `⟨..d, entries: []⟩`, `d.slots` | accepted; then reads behind the end of an array | |
| a record of the program with the fields `entries` and `slots` | "Bag and Dict have these fields; say which one is meant" | |

`f"{d}"` shows hashes and slots. The guide does not say what it should show.

### 8. Functions of the library that check nothing can be called from programs

`Array.at([1, 2, 3], 1000)` gives `0` or whatever stands there; `Array.put(["a"], 7, "b")` writes behind the array and crashes; `Array.exchange` is the same. The short names
`at(xs, 5)` and `put(xs, 5, x)` lead there too, and an agent may well guess them. They are not in the guide. Only the library should see them, or they check.

### 9. `÷` for `where Num a` calculates with the bits of whole numbers

```tessera
ratio(a: a, b: a) → F64
  where Num a
  ← a ÷ b
main(input: String) → String ← f"{ratio(9007199254740993, 4611686018427387904)}"
```

Gives `2.225073858507202e-308`; right is `0.001953125`. `ratio(-6, 3)` stops with "too large". Guide: `Num` has "`+ - ×`, `0`, `1`, `=`", so it should be refused.
**Cause:** `check.ml`, `Arithmetic` with `Div` asks for `Num`; `ToFloat` is only put in if the type is already `I64`.

### 10. `slice` out of range does not stop

`slice([1, 2, 3], 1, 10)` gives `[2, 3]`. Guide: "Mistakes in the program stop it too: ... `xs[i]` or `slice` out of range". (`tes_Array_slice` clamps.)

### 11. A property for a function crashes

`for f: I64 → I64` and `assert f(1) = f(1)`: jumps to address 0. `lower.ml:286` gives 0 for every type that it does not know. Refuse it.

## B. The compiler crashes or never ends

### 12. It never ends (stopped by the limit of 10 s; the first one was at 1 GB by then)

- `type A ← B` and `type B ← A`; `type A ← Array A`: `resolve`, `check.ml:72`.
- `f(x: a, n: I64) → I64 ← if n = 0 then 0 else f([x], n - 1)`: a new copy of `f` for each type, without end.
- `type Nested a ← Flat(a) | Nest(Nested (Array a))` in `f"{...}"`: `comparable`, `types.ml:107`.
- A `match` on a record or tuple of many fields, where each arm looks at another field: 12 fields 0.07 s, 16 fields 7 s, 20 fields not in 10 s.
  `missing` (`cover.ml:100`) goes two ways at each column.

### 13. It ends with an exception

- `empty: Array a ← []`, as a constant or a binding: `Failure("a type is left open: a")`. `resolve_in` never asks whether `a` is known.
- A tuple of more than 64 values, a case of more than 63, a function that takes more than 63 values along: `Failure("an object with more than 64 words is not possible
  yet")`. Only records are checked.
- `p.4611686018427387904`: `Invalid_argument("List.nth")`. And `p.9223372036854775808` is accepted as `p.0` (`parser.ml:329`).
- `tessera core FILE` and `clif FILE` without a `main`: `Not_found`. `build ... -o` into a folder that does not exist: `Sys_error`.

### 14. Properties stop for ordinary types that contain themselves

`type Json ← Null | Number(F64) | List(Array Json) | Object(Array (String, Json))` with `assert j = j`: "out of memory". `type Tree ← Leaf | Fork(Tree, I64, Tree, Tree)`: "calls are
nested too deeply". The values have more than one child on average, so they grow without end. It needs a depth that counts down.
**Cause:** `random_function`, `lower.ml:290`, and the same in `eval.ml`.

## C. Good programs that are refused

### 15. A bracket or comma behind a block of several lines, inside of a `match` arm or an `else`

```tessera
  n ← fold([1, 2, 3], 0, (total, x) ↦ match x
    1 → total
    _ →
      y ← x × 2
      total + y)
```

"expected the end of the line, found )". Also with `else` and two lines, and with a `match` in the last arm of a `match`. Without the `match` around it works, and with `)` on a line of its own too.
Guide: "Inside brackets of any kind a line may end anywhere, and a function, `match` or `if` may take several lines". Programs will hit this often.
**Cause:** `parser.ml:77`: `p.indent > 0` stands for "not inside brackets", but the arm around the block has set it again.

### 16. A second name for a type works only by luck

- `type Grid ← Array (Array I64)`, `type Found ← Option (Array I64)`: taken for a type with a **case** called `Array`, `Option`. Then "there is no length for Grid".
- `type Id ← String` works, but not as the last definition of the file: there it is a case called `String`.
- `type Marker ← Here` (one case) is the other way around: "there is no type Here", unless it stands last.

Guide: "`type Names ← Array String` is only a second name for that type", and "put brackets around a compound argument".
**Cause:** `parser.ml:492` decides by the next token, even if that is on the next line, and by `(` whether glued or not. Better decide in `check.ml`, where the names of types are known.

### 17. A constant that is a function cannot be called

`double ← (x: I64) ↦ x × 2` in column one, then `double(4)`: "there is no function double". `map(xs, double)` works. Guide: a constant "may be any expression".
**Cause:** `is_function_local`, `check.ml:559`, only knows locals.

### 18. `()` as a pattern

`Ok(()) → ...`: "expected Unit, got ()". Guide: "`Unit` (its value is `()`)", and `Ok(())` is what `Result Unit e` is made of. `check.ml:205`: an empty tuple should be `Unit`.

### 19. `pair.0.1`

"expected the name of a field, found 0.1": the lexer reads a decimal. `(pair.0).1` works. Guide: "`pair.0` is the first part of a tuple."

### 20. Whole numbers written out, next to decimals

`[1, 2.5]`, `if a then 1 else 2.5`, `f() = [1, 2]` and `f() = Some(1)` for an `F64` inside, `length(xs) × 2.5`, `2.5 × length(xs)`: "expected I64, got F64" and the like.
Guide: "An `I64` and an `F64` do not mix, except for a number written out and a `length`". `[2.5, 1]` works, the other order does not.
`length` next to a literal: `operands`, `check.ml:402`, never gets to the case for `length` if the other side is a literal.

### 21. Smaller ones

- Fields each on a line of its own without commas: "expected , or ⟩". Guide: "Fields are separated by commas, or each stands on its own line."
- `x?` alone on a line for a `Result Unit String`: "nobody uses this value". That is how `okIf(...)?` and `io.print(...)?` will stand.
- `show(x: a) → String ← f"<{x}>"` wants `where Eq a`. Guide: "`f"{x}"` works for every type but a `Secret`."
- `map([1], Some)` where a value called `part0` exists: "part0 already has a value here" (`check.ml:504`).

## D. Accepted, but should be refused

### 22. Names and types

- `f(a: I64, a: I64)`, `(a, a) ↦ a`, `for a: I64, a: String`: the last one wins. Guide: "A name is bound once in its block". Inside of one pattern it is checked.
- `⟨w: 1, w: 2⟩` as a pattern: the second is ignored.
- `type Names ← Arry Strin`: nobody looks at a second name that is not used. `type P a ← Array b` is accepted and used. `type P a a ← ...`.
- `type I64 ← String` followed by another definition: from then on `I64` is a text. (`type I64 ← ⟨...⟩` is refused.)

### 23. `1e400` is `inf`

`f"{1e400}"` prints `inf`. All of the arithmetic makes sure that there is none. `lexer.ml:97`.

### 24. A built command ignores its arguments

`./echo one two` runs. Guide: "Every other program refuses them."

## E. Misleading messages

### 25. Every access to bad memory says "calls are nested too deeply"

`lib.rs:636` handles all of SIGSEGV. It hid findings 1, 4, 8 and 11 at first. The handler gets the address: near the end of the stack it is the
stack, anywhere else it is a mistake of the compiler, and that is what it should say.

### 26. Others

- `7 // 0`: "in the library, line 37: division by zero", and no line of the program. The same for `sum` of `F64` and the smallest number `// -1`. `quotient` does it right.
- `x?` for an `Option` in a function that returns an `Option`: "expected Result _ _, got Option I64; take the value out of the Option with match or ?". The program did that; it is not built yet.
- Not built, but not said so: `for`, `assert` in a function, `f(_, 1)` ("there is no value _"), `r"..."`, `p"..."`, `⟨top: 1, ..⟩`, defaults of fields, fields in quotes,
  `Low < High`, `as "word"`, `(A | B)` as an error, rules and operators below a type ("a definition starts in the first column"), `[1, 2] × 2`, `fs.readText`.
- `f(xs: Array a) → Bool ← xs = xs`: "= does not work for Array a", without a word about `where Eq a`.

# Doubts

- `sum([1e308, 1e308, -1e308])` stops. The guide says of `sum` "not because of a step in between", in a paragraph about `I64`; the prelude calls it exact.
- `[1][3] < [1][5] < 9` works out the middle first, so it stops with index 5. Everything else goes from left to right.
- `f"{-4261618739708722 ÷ -3}"` ends in `.3` natively and in `.2` in the evaluator. Both are shortest and read back. But random programs can fail over it.
- `I64.parse("99999999999999999999x")` is `TooLarge`, not `NotANumber`.
- `lines("a\r\nb")` keeps the `\r`. The guide does not say.
- `a ← f(1)` with `f(n: I64) → I64 ← a + n`: accepted, stops with "calls are nested too deeply". Direct circles are found.
- A loop that goes through a lambda which calls a function that only borrows needs stack: 125 MB for 2 million rounds (`d1_loop_through_lambda.tes`).
- Time to compile grows with the square of one definition: a list of 1,000 records 0.35 s, of 4,000 records 5.9 s; 16,000 numbers 1.7 s.
- `sort(["b", "a"])` is refused if the program has a `sort(xs: Array I64)`. The guide can be read both ways.
- A local function cannot call itself: "there is no function fact". The guide does not promise it.
- `"\0"` inside of a value is shown as the raw character, not as `\0`. A file with a byte order mark is refused with "unexpected".
- `padStart("abc", -9223372036854775808, 'x')` stops with an overflow in the library.

# Tried without finding anything

- **Generated programs** (`gen.py`; types that contain themselves, records with 26 fields, records and lists of closures, constants, `?` anywhere, `Dict` with 8 kinds of keys, guards,
  nested patterns, functions that call themselves and each other), evaluator = native = checked memory: with all three patches about 3,500 programs, 123,000 calls, no difference. With
  the first one or two patches about 3,900 more; the only differences were findings 2 and 3. One was killed: it really makes an enormous text.
- The random programs of the suite: seeds 700000 to 700399, on the patched copy.
- **Arrays** (`arrays.py`, unpatched): 3,000 programs that grow, shrink at both ends, turn, join with themselves, put and exchange, up to 1,500 items, with shared parts, against Python's lists.
- **Numbers and texts** (`oracle.py`, unpatched, 3 seeds against Python): `+ - × // ÷`, quotient, remainder, comparing, chains, `sum` at the edges of `I64`, 1,900 stops of which 450 were run;
  `I64.parse`; the text of 3,000 `F64`, `formatFixed`, literals; `length`, `words`, `isBlank`, `padStart`, `padEnd`, `<`, quoted texts with `\0`, combining marks, 1 to 4 bytes, all spaces of Unicode;
  `Dict`, `groupBy` and `sortBy` with up to 3,000 words.
- **Wide objects**: cases, tuples, records and closures with 22, 23, 24, 62 and 63 parts, changed, compared and shown.
- **By hand**: empty arrays of every kind, `Dict` of `Dict`, keys that are records, tuples, arrays, cases, `Option`, `Unit`; constants with lists of functions; chains of 200,000 links compared and freed; `?` in guards,
  lists and tuples; loops of 1 to 3 million rounds in constant memory; tail calls between two and three functions with shared arguments; `match` with alternatives, ranges to both ends of `I64`, nested arrays.
- **Coverage**: apart from 4 every hole that I left was found, also in nested types that contain each other.
- **Layout**: comments and blank lines everywhere, `else` in all places, deep indentation, trailing commas, Windows line ends, no newline at the end, a line of 600 KB, 20,000 nested brackets, 800 nested calls and lambdas.
- **Broken sources**: 5,000 files with tokens taken out, put in and swapped, through the compiler of the patched copy without the object writer. Always a proper message, no exception, no hang.
- **Commands**: input that is not UTF-8, 3 MB of input, `\0` in the input, a full disk, exit codes.

Not looked at: `bench/`, more than the 1,024 constants that the checking mode has room for, counts near 2³².

What every program in `findings/` said on the unpatched copy: `findings_output.txt`.
