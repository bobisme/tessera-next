# Does a changed function still give the same? (bn-36s)

`tessera compare FILE [COMMIT]` runs the functions that differ from the last commit, old and new, with the same inputs. Below stands what
was found before it was built, on 2026-12-28, with a rough version, and at the end numbers for changes that were not in view then.

## 1. How often can it say anything?
A changed function can be compared if it has no effects, takes and gives no functions, and has the same signature before and after.

| changed functions in | comparable | other signature | effects or state | functions as values |
|---|---|---|---|---|
| programs of this repository, all branches | 9 of 15 | 5 | 1 | 0 |
| programs of agents, tasks 1 to 5 (TypeScript) | 25 of 36 | 11 | 0 | 0 |
| programs of agents, task 13 with four changes (Python) | 36 of 55 | 15 | 4 | 0 |
| our library | 24 of 77 | 48 | 0 | 5 |
| library and packages of the first Tessera | 80 of 392 | 165 | 0 | 147 |

So two of three in programs, and one of four in libraries. This was counted on the text and is rough. For the others the nearest callers that
can be compared take their place: often `main(input)`, seldom something in the same file of a library (34 of 389).

## 2. Do random inputs find the differences?
Ten changes by hand to programs of `notes/attack-2`. All five mistakes were found: order of equal words, a mean that rounds down, the largest of
nothing, port 65535, the ninth roll of bowling. Of the five that should keep everything four were quiet. The fifth, `checkEven([], 0, 1)`, differs
indeed, but no caller calls it so.

Then 186 small planted changes (`<` for `≤`, 5 for 6, ...) in the same 24 programs. 158 can be compared; about 7 of these change nothing.
Found, for three seeds, and without one of the sources:

| all | without constants of the code | without inputs from the tests | without changing inputs that reach something new | plain random |
|---|---|---|---|---|
| 144, 147, 146 | 135, 137, 137 | 138, 142, 141 | 141, 144, 140 | 120, 122, 120 |

Again on 2026-12-29 with what is on main: 145 found, 13 the same, 28 not compared. **The tests of these programs let 86 of the 145
through**, 23 of them in programs without tests. That is the use of it.

- Kept: the three sources of the table, and arguments that all callers write in place (`factors(n, 2, [])`), which avoid needless
  differences: they find no more mistakes, but without them 6 of 8 right refactorings of such functions give a difference, with them 1.
- Left out, since they found 0 or 1 more: small values first, texts of the tests, and lines made from patterns like `["port", "=", n]`. Solving
  conditions was not tried: what is missed needs a hundred thousand steps or a whole input with sales, not a clever number.
- It takes 0.2 s for most changes, at most 4 s.

## 3. When does the agent see it?
Only if it asks. A wanted change gives a difference each time, and most changes are wanted; of the notes below the tests 40 of 43 of one kind
were needless, and that kind had to go. So `tessera test` does not say anything. The command is for a change that should keep the behavior, and
for a look before a commit. Its answer is short: one line for a function that is the same, one or two examples for one that is not, and the names of
the callers that pass the difference on.

## How it runs
Old and new are two programs in one process, in the evaluator. So values need no way between processes, lines that ran are known, and steps can
be counted: what takes more than 100,000 is not compared. Each function has a process of its own with a limit of memory and time, so nothing that
goes wrong there harms the rest. The price: a difference that only native code has is not seen, and long loops are not run.

- Inputs that break `requires` do not count. What only the new `requires` refuses is told by itself.
- Two that both stop are the same, whatever their messages say. Changes in the library itself are not compared.
- "The same for 700 inputs" is no proof. Changed branches that no input reaches are named.
- A type that changed: the old value is taken over if the new type can hold it; new fields get their defaults.

## Changes that were not in view
- 24 changes to the same programs by an agent that did not know how this works. The tests let all 12 mistakes through; `compare` found 11. Missed:
  the first instead of the last of two equal labels, in a program without tests. Of 12 refactorings 10 gave no difference, and two one that no
  caller can cause: `roman(-1)`, `column([])`.
- 33 planted changes in programs that had not been used: 18 can be compared, all 18 were found, the tests let 13 of them through.
