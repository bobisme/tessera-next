# Do our tests find mistakes?

In `test/planted/` stand more than 1,700 small mistakes that somebody could make in the compiler. Plant each of them into a copy of the repository, one at a time, run the tests
there, and tell me which ones no test finds:

    planted [WORDS]             only mistakes whose name or file has these words
    planted --changed main      only those in files that differ from this commit, and new ones
    planted --again             also those that were found with exactly these files before

An entry has a name, a file, the lines as they are (`--`) and the lines with the mistake (`++`):

    == ≤ is <
    src/clif.ml
    --   | ILessEqual -> Some ("icmp sle", false)
    ++   | ILessEqual -> Some ("icmp slt", false)

It prints a line for each: `found` with the first test that failed, or `MISSED`, `BROKEN` (it does not compile), `OUT OF DATE` (the lines do not stand there exactly once), `ENDED` (the
machine and not a test), and at the end how many of how many were found. The exit code is 1 if one was not found.

- Sixteen copies work at the same time. All tests together may take 48 GB: 8 for a complete run, 2 for a part of the suite.
- One failed test is enough, so a run ends there, with everything that it has started. It also ends after 90 seconds. Some mistakes make programs that never
  end or take all memory.
- What found a mistake the last time runs first and alone. If it finds nothing now, everything runs. `MISSED` is only said after a complete run.
- First everything runs without a mistake. If that fails, say so and stop at once.
- "Found" is kept for a day, together with a digest of all files, the entry and the tools. If one byte differs, it runs again. Two of these commands can run at the same time.
- If I stop it with Ctrl-C, or it is ended in another way, nothing may stay behind: no process, no copy. A failure leaves nothing behind either.
- What a copy says never depends on the others.

Today this is `test/planted.py`. How it looks in Tessera, and what is missing for that, stands in [draft.md](draft.md).
