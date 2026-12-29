# After a change: which places compile but may have to change too? (bn-1sy)

## Eight changes, and the list I would want

Written by hand on 2026-12-28, before the tool. "Plain" is every place of the four kinds: each `_` or name that takes the new case, each
comparison with another case, each `⟨…, ..⟩` that takes the default, each caller of a changed function. Tests included.

| | Change | Plain | Wanted |
|---|---|---|---|
| 1 | tickets: `State` + `Archived` | 73 `≠ Closed`, 78 `≠ OnHold`, 199 and 203 in properties: 4 | 73, 78 |
| 2 | tickets: `Priority` + `Critical` | 77 `= Urgent`, 78 `≥ High`: 2 | 77; 48, whose message lists the words "low, normal, high or urgent" |
| 3 | stock: `Kind` + `Lost` | none | moves.tes 13: `parseKind` reads "in" and "out", and refuses "lost" |
| 4 | compiler: `Operation` + `Remainder` | none | parser.tes 440: `factor` makes the operations from their signs |
| 5 | compiler: `Token` + a case | about 45, nearly all in the parser: "a comma? no: go on" | 539 `atom` and 251 `singlePattern`, which go through all tokens |
| 6 | compiler: `PatternShape` + a case | 212, 419 | `singlePattern`, which makes the patterns |
| 7 | tickets: `Flags` + `state: Option State ← None` | 57 `⟨..⟩` | `readFlags` (no option sets it), `readRequest` (does not hand it on) |
| 8 | tickets: `daysOpen` counts otherwise; compiler: `isHidden` | 3 callers; 3 callers | none, tests reach them; the 3, since no test reaches the parser |

## What this says

1. **The plain list is good for small types and useless for large ones.** For `State` it is right; for `Token` 2 of about 45 matter.
   What tells them apart: the wanted ones treat the new case like *few* others. `≠ Closed` takes 3 other cases, the `_` of `atom` takes 1,
   but the `_` behind "is it a comma?" takes 9. So: a place counts if at most three other cases went the same way before.
2. **In 5 of 8 changes the most important place is not in the plain list at all.** It is a function that names the other cases or fields
   and not the new one: `parseKind`, `factor`, `singlePattern`, `readFlags`, `readRequest`, and the message in 48. This is also what
   happened in cases 66 (a copy field by field), 68, 69 and 79 of failures.md. So there is a fifth kind:
   **a function that names more than half of the other cases or fields, and at least two, but not the new one.** Words in texts count.
3. `⟨..⟩` takes the default, but in 7 that is right; the loss is where the value should be set or handed on. It stays, behind the others.
4. A test can take a place off the list: if it names the new case itself and reaches the place, somebody has thought of it.
   A property that only draws random values of the type has not: it compares with the same old rule.

## Compared with what

`git diff --name-only HEAD` gives the changed files, `git cat-file` their old text. **The old text is only parsed, not checked**: the
declarations of types and the text of functions are all that is needed. So old code that does not compile does no harm, and it takes no
second check of the program. A type is found by its name in the same file, or in another changed file if it was moved; a renamed type by its
cases. As many cases gone as new: renamed, nothing is said. No state of its own. After a commit the list is empty: it is about the work
in hand.

## Where an agent meets it

At the end of `tessera test`: that is what everybody runs before they say "done", and only there it is known which tests passed.
`tessera places FILE` gives the whole list without the limit.

## What came out

The first version on the same eight changes: 14 of the 14 places that I wanted, and 1 that I did not (`≥ High` in 2). For 5 it shows two places
and says that 71 more treat the new case like many others (I had guessed 45). Three filters were needed that I had not thought of: a function that
only got an arm for the new case does not count as other code; the callers that were changed too are left out; what stands alike in many
places stands on one line, six places at most, and ten lines for everything.

A generated program (402 files, 312,000 lines, 10,001 tests), where the state is compared in 300 places: 6 lines. It takes no
measurable time beside the check: 1.51 s with nothing changed, 1.54 s with a new case, 1.53 s with a comment in each of 400 files. The first
version took 4.4 s for the last one, since it read all files twice; now only the definitions that differ are read.

The filters were chosen with these eight changes in view. Six others afterwards (`Order`, `Statement`, `Base`, `ExprShape` with a new case,
`left` and `quoted` with other code): five right lists. For `ExprShape` + `Range` it says nothing, although the parser has to make it: no
function there names more than half of the 28 others.
