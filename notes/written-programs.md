# What lengths and limits cost agents, and what they gave them (2026-12-30)

Bob's question: do lengths help agents, or cost them? 34 small tasks: 12 of the kind that people write, the ten of `hints/programs`, 12 array tasks of `agent-tasks`. Agents who
had only `guide/WRITING.md` wrote all programs before they checked the first one. Then they repaired one after the other, and each version was kept with what `check --all` said.
Four agents (68 programs) should say in the types what is true and useful. Two others (34 programs, the same tasks) should leave lengths and limits out of types.

| | with lengths and limits | without |
|---|---|---|
| tries until `check` and the tests passed | 3.47 (3.06, 3.71, 2.94, 4.18 for each agent) | 1.59 (1.82, 1.35) |
| accepted at the first try | 3 of 68 | 19 of 34 |
| given up | 0 | 0 |
| a length, limit or rule taken out of a type or a constant to get through | 24 of 68 | |
| programs with a new `guard … else impossible(…)` | 13 of 68 | |
| programs in which `check` found a real mistake | 5 of 68, in 3 tasks | 0 of 34 |

168 tries failed with lengths: 27 only for something else (`±`, `shrinks`, an `if` in a property), 141 for a length or a limit. Of these 141, 136 were refused for something that was right, and 5
for a real mistake. Of the 1.9 tries more for each program, about 1.3 were for forms that the guide showed and the compiler did not have, and about 0.7 for facts that got lost on the way. For the
first kind the guide now has a table, "Not built yet".

**The five mistakes.** Shares of a table by column, by turning it around twice: `shares([[], []])` loses its rows. Both programs with lengths were refused for that; the one without
has the same mistake, and neither `check` nor a test nor its writer noticed. Twice a product of matrices whose type promised a width that a matrix without rows does not have. Once a headline
wider than its line, which the only caller never hands over.

**What lengths did not find.** The writers without lengths found four mistakes by reading their programs again: numbers near the end of `I64` that stop the program (H04, H05, H07), and a rounding (H08). The three
with `I64` also stand, unnoticed, in all six programs with lengths.

What this does not say: these are small new programs with one author. What a length is worth when somebody else calls the function, or changes it a month later, was not measured. And two agents without lengths are few.

**The set.** `test/written/` has the 68 programs as they were first written, with every limit, and only slips about other things repaired, and what was really wrong in five of them. `./check written` says how many are still refused though they are right, and
for what: 65 on this day, 43 since limits of a property, a constant and a binding are built (bn-10z9), 39 with `±` (bn-15iu), 36 with rules below a record type (bn-1zy), 34 with `shrinks` (bn-2ttt). If the kinds are built one after the other: limits of a property, a constant and a binding 43, `±` 39, what gets lost in loops, `zipWith` and library functions 32, arithmetic and `max` 29, rules below a type, `shrinks`,
fields and patterns 22, grids 4. These four (`beyond` in `kinds.txt`) need a guard for good: nothing in their types says it. All of that is an estimate, since one message can hide another.

Whoever builds for these programs knows them. So at the end new tasks for new agents count, again with and without lengths.
