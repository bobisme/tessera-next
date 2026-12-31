# What if a limit that is not proven were a hint? (2026-12-30)

Bob decided that a length or limit in a type is refused if it cannot be proven (`lengths-design.md`, points 1 and "decide" 1). This is another way out, on paper and measured with a switch, and a plan to
find out with agents. Nothing of it is built. The switch is a commit in the workspace `hints-trial` (`TESSERA_HINTS=1`, 29 lines), only for the trial.

**The proposal.** As with `requires`: a hint in `check`, a check when the program runs that names the place, refused only if it is surely wrong. `tessera test` calls functions that promise or ask for something with random inputs already; a stop at a
length or limit would count as a failure there.

| measured with the switch, after bn-10z9 | |
|---|---|
| of the 65 programs that were refused | 22 accepted by bn-10z9, 12 more by hints, 31 wait for a form that is not built (`±`, `[m, n]`, `requires` below a type, `shrinks`) |
| hints in these 12 programs | 29, all about right code |
| the five real mistakes, in the versions in which they were found | 3 become hints; 2 (T11) stay refused, since the form itself is: a length that stands only in the result |
| these 3 in `tessera test` as it is today, with its random inputs | all 3, each with an input: `shares([[]])` twice, `center("10a0aaaword", 10)`. One fails, two are only a remark, "stops for 15 of 200 inputs" |
| the same with the 12 right programs, also if every function is called | no stop at a length or limit |

So of 32 hints 3 were right, and `tessera test` told these 3 from the 29. Small programs, and one example of each kind of mistake: this shows that it can work, not how often.

**What it loses.** Accepted no longer means that no length can be wrong in use. A value of type `Day` is still never wrong, because the check stands where it is made.

**What else rests on "proven":**
- Builds leave out every check of a length or limit. They would need those that are not proven, so the prover has to tell the backend which: today it says only yes or no for a file.
- The facts of the prover stay true: behind a check that has passed, the condition holds, as behind a `requires`.
- A check inside of an array costs a loop, for `Array Day` at each call. And a check of a length can hold an old array that `update` could have changed in place: 1,000 copies once (`lengths-design.md`, point 10).
- The type of a function, `Day → String`, cannot be checked at all. It is not built, and would stay refused.

**Recommendation:** hints, if `tessera test` counts a stop at a length or limit as a failure. But the trial comes first: that 3 mistakes in 12 small programs were told from 29 right places is too little to change
the design for, and what a hint costs an agent has not been measured at all. Bob decides.

About 150 lines (estimated): the hints in `check`, the checks in builds only where they are needed, and stops that count in `tessera test`. Then much need not be proven any more: 12 of the 43 programs,
among them two of the four that would need a guard for good.

# The trial with agents: a plan

**Who.** Fresh agents who have only the guide, eight in each of three groups. Each does ten new tasks: five programs to write, and five finished programs to change or to call from new code. Half of the agents
begin with the changes.

| group | types | what is not proven |
|---|---|---|
| A | without lengths and limits; the guide without these parts | |
| B | with them, as built | refused |
| C | with them | hint, checked when it runs; `tessera test` fails if its random inputs break one |

**First the switch gets the rule of group C.** Today `TESSERA_HINTS=1` only gives hints and checks when the program runs; a stop at a length or limit is a remark in `tessera test`, "stops for 15 of 200 inputs", as
for any other stop. Without the rule the trial would test another design than the one recommended here. So before the first run: such a stop fails `tessera test`, with the input, the place and exit code 1, also if it happens in a
function that the tested one calls; every other stop stays a remark. It is ready when the three known mistakes that become hints fail, and the 12 right programs pass. Then all groups get the same newest compiler; only the
switch and the guide differ. Somebody who has not written it looks at the rule, as at any other piece.

**Runs.** 24 agents, 240 pieces of work. Before them 6: one writes the five finished programs, one the tasks and the judge, one looks for mistakes in both, and three try the tasks without lengths. If fewer than 20 % of
their changes at a trap are wrong, the tasks are too easy and get changed before the 24 begin. 30 in all.

**The changes.** The finished programs are the same in all groups; for A a script takes the lengths out, and the machine code stays the same. In three of the five changes the obvious way breaks a length or a limit (rows left out
of one column only, a place in one array used in another, a number beyond its range); in two nothing of the kind lurks. Nobody tells the agents. No task needs a form that is not built.

**What is counted.** Wrong at the end: a judge with a right program of its own, on random inputs that the task allows; written before the first run, and it has to find each trap. Tries until `check` and the tests pass.
Tokens. Where a mistake was seen first: `check`, `tessera test`, or only the judge. Limits taken out of types, and `else impossible(…)`.

**What a result means**, written down before the first run. "Wrong" is of the 40 changes of a group.

| result | then |
|---|---|
| A has fewer than 6 wrong | the trial says nothing about the use of lengths, only what they cost |
| B or C has at most half as many wrong as A, and at least 5 fewer | lengths pay |
| neither has, and A has 6 or more | lengths do not pay where they should most: the guide advises them only for functions that others call, and nothing more is built for them |
| lengths pay, but cost more than one try more for each piece than in A, or more than 1.3 times the tokens | they stay, but the guide says where they are worth it, and the most frequent cause of tries comes next |
| C has at most 2 more wrong than B | hints: they need no more proofs, and 12 programs of the set are accepted at once |
| C has 5 or more wrong than B | refused, as it is |
| between the two, 3 or 4 more | hints only if C needs at least 0.5 tries fewer for each piece |

**What it can see.** If 40 % of the changes at a trap are wrong without lengths and 10 % with them, eight agents in a group show it in 77 of 100 trials; four would in 31. If there is no difference at all, "lengths pay"
comes out in 6 of 100. A smaller use, 40 % against 20 %, is found in only 45 of 100. (Worked out with agents that differ by 40 %.)

**When.** Before more proofs are built (bn-28wn, bn-322p, bn-25j3): if hints win, nobody needs these.

# The trial: what was fixed before the first of the 24 runs

Bob said yes on 2026-12-30. What a result means stands above and is not touched any more. What came to mind afterwards stands under "Not planned", if there is such a part.

**The same for all.** Compiler and guide of main at 6354c970, which has the rule that `tessera test` counts a stop for an allowed input as FAILED (bn-2u9z), in all three groups. That effects are an upper bound (bn-2nic), records with the type in front and nested
updates were not in main then, so no group has them. Group C has the same with one commit on top, the switch: 2a3f151d in the workspace `limits-frozen`, never for main. Model claude-opus-5-6, effort high, through the subscription
login. Each agent sits in a folder of its own and sees nothing else: no sources, no notes, no other agent. The network is open, since the model needs it; the logs are searched for anybody who used it or another language. It has `tessera`, `GUIDE.md`, `RULES.md` (the same text for all), `TASKS.md` and the five finished
programs. Agent k of each group has the same order of tasks; those with an odd k begin with the changes. The runs go in blocks of three, one of each group, in mixed order.

**What differs.**
- A: the guide without lengths and limits in types, and the finished programs with these taken out by a script (`tessera core` gives the same for both). What a `requires` can say about lengths stays, and so does the advice to filter places.
- B: guide and programs as they are.
- C: the programs of B. The guide says that a length or limit that is not proven is a hint. `check` shows it like the hints for `requires`, with the whole message that B gets; a program looks at every length and limit when it runs. "How many items a filter keeps nobody knows" is a
  hint, too. Refused stays what is surely wrong, and what `requires` below a type says, as in all groups. `tessera test` tries the same functions as in B: those with a promise, a length or a limit in the signature, so not `f(t: Table) → Table`.

**Wrong.** A program of its own that is right, for each task, and 200 random inputs that the task allows, the same for everybody. The output has to be the same letter by letter, but for a line break at the very end. Wrong is: one other output, a stop, a program that `check` refuses, a task left out.
Each program runs as its group has it, so a stop at a limit in C is a stop. The judge finds the obvious way of each trap, in all three groups. No person and no agent says who is right. If an answer looks defensible by the text of the task, somebody who sees only the
stripped program and not the group decides, once for all runs with this answer.

**Tries.** For each piece: how many different versions `tessera` got (`check`, `test`, `run` or `build`) until `check` and the tests passed on the same one; all, if none did. The program as it was given is no try. What is tried out beside a task counts for it. **Tokens**: what a run would cost at list prices, since that weighs kept, new and written tokens; the written ones are given as well.

**Where a mistake was seen first**, for the first version of a changed program that `tessera` got, if it was wrong. Whether it was is judged without its lengths and limits, the same way in all groups. Seen by: refused by `check`, a hint, a failure in `tessera test`, or nothing of these.

**Left out** is a run only if the machine, the login or the limit of the week ended it, and then it is done again in the same place. The runs stop at 50 % of the limit of the week.

**Known, and the same for every run, so it stays:**
- A wrong program can get past `check` in B, with its tests passing: `water` if somebody takes `[n]` out of two signatures, `tram` with a comparison of the place, `garage` with a filter or `min(minute, 1439)`, much as the message says. It counts as wrong.
- In B and C `tessera test` tries more functions than in A, since a limit in a signature is a promise. That belongs to lengths and limits.
- In C a program looks at every length and limit when it runs, also at those that are proven. For 150,000 items that took 15 s instead of 0.1 s. A finished C would leave the proven ones out. The inputs of the judge are small.
- That was about the small programs. In the large one B accepts, with all tests passing: `begins: modulo(leaves, 1440)` with the old day (`delays`), and `if sailing.route < 8` (`summer`). Both count as wrong.
- B refuses some right forms: `persons × less // 100` with a chosen percentage (`regulars`), the day after the last night (`sundays`, which so is not free of limits), `sailing.leaves + late` even with the right limit (`delays`), and leaving lines out in both readers (`leavers`).
  In C the last one stops, and `tessera test` reports the one before for an input that no real program causes.
- `check` gives 14 hints of `requires` for the large program in A and none in B and C, since equal lengths are proven there. All agents are told that these may stay, and only new ones are counted.

**How the tasks were tried out, 2026-12-30.** The first ones, five new tasks and seven changes to programs of 150 to 200 lines, went to three agents in group A: all 36 pieces right, 0 of 15 changes at a trap wrong. By the plan that is too easy. To see whether the agents or the tasks are the reason, nine more got
the same in group A: Haiku 5.5 and Sonnet 5.6 (effort high) and Opus 5.6 (effort low), three each. 0 of 45 at a trap were wrong, and 2 of 45 new programs. No first version of a change was wrong either. So it is not the strength of the agents, and one large program takes the place of the five small ones.
**There is only this one round.** If fewer than 20 % of the changes at a trap are wrong with the large program as well, the tasks do not get harder once more: whoever makes them harder until somebody fails chooses the result. Then Bob gets the numbers and decides whether the 24 still run, only to see what lengths cost.

**The large program, tried out on 2026-12-30** by three agents in group A (Opus 5.6, effort high): 28 files, 2,037 lines, five changes, three of them with a trap. 1 of 9 at a trap counts as wrong (`delays`), below 20 %, so the tasks stay as they are. That one is not the trap: the agent put a shift that begins after midnight
into the week in which it really begins, and the reference puts it into that of the timetable. All 15 new programs were right. Over all fifteen agents nobody went the obvious way in 69 changes at a trap.
If 1 of 9 is the true share, group A gets 6 or more wrong in only 4 of 100 trials. So the 24 can say what lengths cost, and hardly whether they pay.

**Bob, 2026-12-30: the 24 run, for what lengths cost.** Written before the first of them:
- The table above stands. Its first row counts if A has fewer than 6 wrong changes: then the trial says nothing about the use of lengths, only what they cost.
- In that case the three rows that compare C with B say nothing either. "At most 2 more wrong" holds almost by itself where hardly anybody makes a mistake, and is no sign that hints are safe.
- What is told then: tries for each piece and list price of a run in A, B and C, new programs and changes apart, with the spread over the eight agents; how many tries went to a refused length or limit, and how many of these were about right code.
  The marks of the table are used as they are: one try more for each piece than A, 1.3 times the tokens, half a try between B and C.

## Result, 2026-12-30

All 24 ran to the end, 240 pieces, eight agents in each group. The numbers come from `count.py` and `cost.py`, which were written before the first result was looked at.

| | A, without | B, refused | C, hints |
|---|---|---|---|
| wrong changes, of 40 | 4 | 5 | 4 |
| wrong new programs, of 40 | 0 | 0 | 0 |
| tries for each piece | 1.30 | 2.20 | 1.46 |
| of these new programs / changes | 1.35 / 1.25 | 1.85 / 2.55 | 1.38 / 1.55 |
| list price of a run (spread over the agents) | $2.77 (0.19) | $3.58 (0.22) | $3.16 (0.46) |

| against each other, eight pairs with the same order of tasks, 95 % | tries for each piece | list price |
|---|---|---|
| B against A | +0.90 (+0.51 to +1.29) | 1.29 times (1.21 to 1.39) |
| C against A | +0.16 (-0.06 to +0.39) | 1.13 times (0.98 to 1.30) |
| B against C | +0.74 (+0.38 to +1.09) | 1.14 times (0.98 to 1.33) |

**By the table above:**
- A has 4 wrong, fewer than 6: **the trial says nothing about the use of lengths, only what they cost.** The rows that compare C with B say nothing either, as written before the first run: 4 against 5 is no sign that hints are safe.
- What lengths cost if they refuse: just below both marks (one try more, 1.3 times the tokens), and both marks lie within the spread. Hints cost a sixth of these tries.
- C needs 0.74 tries fewer than B, more than the half that the table asks for.
- Versions with a refused length or limit: 57 in B, 8 in C, which has 48 with a hint. Without lengths, 25 of the 57 were right, 31 wrong and one did not compile. See below for what the 31 are.

### Not planned

- **All 13 wrong changes are in `delays`, and none is the trap**: shifts and the pay for Sundays are right in all 24. In 12 of them a ship makes its sailings in the order in which it really leaves, where the reference keeps that of the timetable; one differs
  in the rest between duties for one input of 200. The text does not say which order holds. I had added a sentence there after the last review and did not see this question. So no finished program of the 24 has one of the mistakes that lengths would catch.
- Of the 57 refused versions in B, 48 were right or differed only by that open question. 8 were wrong or unfinished: four times `summer`, three times `delays`, once `regulars`.
- **`check` as a list of what is left to do.** In `summer`, four of eight agents in B changed only the number and asked; the message named just the other place, and they repaired it. In A all eight found that place by reading. Both groups ended with 8 of 8 right.
- 36 of the 57 refusals are in `delays`, 19 of them "too much to work out". Most are about lists of `Index [n]` that a function reads and gives back.
- In a function with a limit in its signature, agents wrote `impossible` less often: 24 times in A, 10 in B, 6 in C.

### What it does not show

- Whether lengths prevent mistakes. Agents who read the whole program (2,037 lines) did not make these. Not tested: programs too large to read, and long work in which something read earlier is forgotten.
- Whether hints are safe. Nobody got into the place where that shows.
- Anything about other models: only Opus 5.6 with effort high ran. The try-outs with Haiku and Sonnet were in A and with small programs.
- Minutes: other work ran on the PC at the same time, so they are not told here. In the third block the runs got a common limit of memory, which none came near.
