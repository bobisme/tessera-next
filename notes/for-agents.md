# Rules for an agent that works in a workspace of its own

Whoever hands out a task names the workspace, the bones and the files that are the agent's own for that time. The rest is always the same:

- Change nothing outside of the workspace. No merge into main, no push. Bones only as comments. Commit after each step, with the bone in the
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
- At most 4 cores outside of the test commands. No `pkill` with a pattern: end only processes whose number you know.
- The OCaml tools are in `~/.opam/default/bin`. Use `./check`; plain `dune test` in a workspace tests the main checkout.
- A guard blocks `eval`, `rm -rf` and redirects to paths in variables. Write scripts to files; do not get around it.

Before the report: `git merge main`, then `./check all`, `./check planted` (all found, two to five new ones for each part), `./check random SEED 300` with a
seed of your own, and `python3 bench/edits.py 1` before and after your work.

**The report** has at most 25 lines: what works, with a small example; what is left out and why; the numbers of the tests; questions for Bob; where it
is weak. Another agent reviews it.
