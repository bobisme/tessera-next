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
