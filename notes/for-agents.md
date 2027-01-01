# Rules for an agent that works in a workspace of its own

Whoever hands out a task names the workspace, the bones and the files that are the agent's own for that time. The rest is always the same:

- Change nothing outside of the workspace, except by landing. Commit after each step, with the bone in the
  message.
- `guide/WRITING.md` is the language. If it leaves a question open, take the simplest answer that can be changed later, and list it
  under "Questions for Bob" with your reason.
- Other agents change the compiler at the same time. Outside of your own files change as few lines as possible, in one place; tests go into files of
  your own in `test/good/`, `test/refused/`, `test/stops/`, `test/planted/`.
- **Limits.** Start every script of your own with `./limited COMMAND ...`, and never a compiler, a compiled program or a generator without it or
  `./check`. It ends what takes more than 6 GB or ten minutes, and gives eight cores at most. `ulimit` alone does not do: it counts each process, and what a script keeps itself is
  easily forgotten. Twice a script without limits took over 80 GB, and the kernel ended Bob's OpenCode and terminals.
- **Never change Bob's settings.** No `git config --global`, nothing in `~/.config` or `~/dot`, not even with another `HOME`: `XDG_CONFIG_HOME` still points
  to the real folder. Settings for a test belong into its own repository, with `git -C REPO config`. Within `./limited` those folders cannot be written.
- `/tmp` is memory. Use a folder of your own below `/tmp/opencode/`, less than 1 GB, and delete it at the end.
- The disk is 96 % full, and nobody but Bob can delete folders below `~/.cache/`; reviews took 45 GB in an hour on 2026-12-31. So each agent has two clones for
  reviews and measurements, `~/.cache/tessera-review/AGENT/new` and `…/main`, and keeps them for good: the next review does `git fetch` and
  `git checkout --detach COMMIT` there instead of making new ones. Caches (`XDG_CACHE_HOME`) stand beside them and are used again as well. At most 4 GB for each
  agent, its reviewers included: say so in what you ask a reviewer. Less than 60 GB free (`df -h /home`): make nothing new, and tell the lead.
- A clone is 10,000 files, and `/tmp` has room for a million: put clones on the disk, below `~/.cache/`. In tests, folders come from `Own_folder.make` (`test/own_folder.ml`, `own_folder.py`):
  they go away also if the test is killed. `Filename.temp_dir` and `tempfile` do not.
- At most 4 cores outside of the test commands. No `pkill` with a pattern: end only processes whose number you know.
- The OCaml tools are in `~/.opam/default/bin`. Use `./check`; plain `dune test` in a workspace tests the main checkout.
- A guard blocks `eval`, `rm -rf` and redirects to paths in variables. Write scripts to files; do not get around it.

- **New forms of the language are built in OCaml only** (Bob, 2026-12-30). The compiler in Tessera (`programs/compiler`) stays as a large test program: it
  has to compile and pass its own tests, so change it where a new rule refuses it, but do not teach it anything.
- **Rare cases come last.** Repair at once what gives a wrong result without a word, or what a real program ran into. Anything else gets a bone in one line, and you go on.
- **Do not wait.** While something long runs or somebody reads your work, start the next task of your list. If you are stuck on a question, ask it and take the next one.

Before the review: `git merge main`, `./check all`, `./check planted --changed main` (two to five new mistakes for each part), `./check random SEED 300` with a
seed of your own if you changed what programs mean. Not the whole `./check planted`: it runs twice a day on main. Only whoever makes a test
weaker or quicker, or splits one, runs all of them, since the mistakes that it found may stand in files that did not change.

**What the suite may cost** (2026-12-31). `./finish` compares `./check all` with what it cost in main, [suite-cost.md](suite-cost.md). Up to the line there a landing may add 0.3 G, above it 0.1.
Once the suite is at 50 G the line moves there by itself; it never goes up. If it stops you, it names the parts that grew and the ten dearest. Make room with work that is done twice or for nothing.
Fewer cases or a weaker test only if you run the planted mistakes of that part before and after, and a line in the commit says what is tested less. No test moves elsewhere to get round the
limit. A landing that repairs a wrong result may add more, up to the 60 G: then "repairs a wrong result" stands in its message, in these words. For anything else only the lead gives an
exception, once and for one bone: ask with the number. Then "the lead allows 0.8 G more (bn-2q9w)" stands in the message, and `./finish` stops at more than that. `./finish --cost` shows the ten dearest parts and
what grew within a day.

**The review** you start yourself: a fresh subagent that has not seen your reasons. Give it the workspace, the commit, what the change has to hold to, and
these rules, nothing that you suspect to be fine. 15 minutes; it changes nothing in the workspace, tries to break the change, and ends with "land" or "do not land". Repair
what it finds, with a test. A second look only if the repair is larger than a few lines. No review for changes that touch only notes, bones or new tests. Then
land it yourself, `./finish NAME "MESSAGE"` in the main checkout, unless the task says otherwise. A change to the guide that Bob has not decided does not land.

`./finish` runs the long tests beside those of others and then waits for its turn, first come first served: so start it once, in the background, and do not
start it again because main has moved. A turn ends after 20 minutes or if its owner dies. Do not call `./land` yourself: it goes past those who wait.
If every test passed and only the suite cost too much, because machine code had to be made anew, it runs the suite once more by itself; the limit stays.
What has passed within a day for exactly the same files does not run again, and the last line says how long each part took ([where the time goes](landing.md)).

**The report** comes when your list is empty or you need an answer, not after each task. It has at most 10 lines: what works, with a small example; what is left out and why; the numbers of the tests; questions for Bob; where it
is weak. What the reviewer said stands in it, also what you did not repair.
