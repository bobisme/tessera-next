# Where do we get in each other's way?

Several of us, people and agents, work on the same repository at the same time. I want to see from its history where that hurts. Make me a command:

    hotspots [REPOSITORY] [--since 2026-12-01] [--until 2026-12-31] [--folder src] [--lines 10] [--json]

It asks `git log --numstat` and tells me three things:

    812 commits, 341 files, 2026-12-01 to 2026-12-30

    files that change most often
      commits  added  deleted  file
          212   9120     4410  src/lower.ml
          180   4011     1200  test/suite.ml

    files that change together
      commits  share  files
           96    41%  src/eval.ml, src/lower.ml

    commits that touch the most files
      files  lines  commit
         64    812  1e5c7aa0 2026-12-30 dice runs
    left out of the pairs: 3 commits with more than 50 files

(The numbers are invented.)

- Without `REPOSITORY` it is the one in which I stand. `--since` and `--until` are days, and both of these days count. `--folder` looks only at what is below this folder of the
  repository or folder that I named. `--lines` says how many lines each of the three lists has at most, 10 if I say nothing.
- **Files:** the ones with the most commits first; among equal ones those with more lines added and deleted, then by name. `git` counts no lines in a picture: that is 0 lines, but a commit.
- **Pairs:** in how many commits both files changed, and which share that is of the commits in which at least one of them did. The most commits first, then the larger share, then by
  name. A pair that changed together only once is no pair. A commit with more than 50 files, such as one that formats everything, says nothing about pairs and would bring thousands of
  them: leave it out there, also from the share, and say how many there were if there were any.
- **Commits:** the ones that touch the most files first, then the most lines, then the newer one.
- Merges do not count, since their changes stand in the commits that were merged. A file with a new name is another file.
- If there is no commit, say `no commits`, and that is no error.
- `--json` prints the same as one line of JSON, with whole numbers and no rounded share: `together` and `either` in its place.
- Some of our repositories have 100,000 commits. It must not keep the history in memory for that.
- A mistake in the words ends with code 2, says what is wrong, and shows how to use it. If `git` fails or is not there, end with code 1, say what `git` said, and print nothing else.
  `git` itself takes almost any words as a date and then guesses, so do not leave that to it.

Write tests too, also for the parts that need no `git`.
