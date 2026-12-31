# What query showed

Written on 2026-12-31 to see what gets in the way when several agents work in one Tessera project. One agent made [the outline](design.md), the types and a first piece that ran from one end to the other. Then three fresh agents
built joins, groups and expressions at the same time, each in a workspace of its own, landing by itself, with the guide and nobody to ask. From 08:46 to 09:00 they added 1,700 lines in five landings, tests and judge included: now 46 files with 3,000 lines of Tessera.

**What got in the way of working together,** in the order of what it cost. The minutes come from the times in their logs and from git, not from what they guessed.

1. **Landing one after the other: about 8 minutes of the three together.** `finish` stopped twice since another part of `query` had landed first, in the same lines. Then the whole suite has to run again. A third time a test's expected answer was wrong, a fourth time it had
   been started before the commit was done. While it runs, its workspace cannot be used.
2. **Lists to which everyone adds.** 6 of the 9 conflicts in their logs were in such lists: the table of files in `design.md` and its list of differences, the table of tests in `main.tes`, the examples in `test/parts/query.ml`, the choices in `judge.py`. Three were in code,
   two in `planner.tes` and one in `run.tes`. A table of files that the compiler can make itself should not be written by hand.
3. **A function that moves.** One agent took `truth` out of `typing` into a file of its own, and both others used it. `check` named each place after the merge: a minute each.
4. **The same thing written twice.** Two made keys for a `Dict` in the same minutes, seen at the merge. What a number or a name in `order by` and in `group by` means is still looked up in two files, and `*` is spread out in two. Nothing warns of that, and the review found it.
5. **Reading.** Each read the guide and the whole program first, 1,500 lines: 1 to 2 minutes. With a larger program this would grow.

**The language** cost them almost nothing: no message of the compiler was wrong, and in two logs a whole piece passed `check`, tests and judge at the first try. One thing it was: files may not use each other in a circle, so `typing` hands its function
`checked` to `grouping` as an argument. **The outline** cost more: a review before the split found two types that could not have carried the parts (names behind `as`, `using`), and that would have hit all three.

**What was missing,** with the number of its uses here:

- Files that use each other in a circle: 2 (`names.tes` stands alone for it, and the argument `checked`). `bn-2av`.
- Folders inside of a package: 2 (`values/` and `sql/` are packages for it, with a `lib.tes` each; that also made good walls). `bn-gq6k`.
- Limits inside of the type of a field, `limit: Option I64[0..]`: 1. `bn-3nqw`.
- A character by its number in a text, `"\u{1b}"`: 2 (the mark in front of a file, control characters). `bn-2ekh`.
- The names of the columns before `std.csv` reads the rows: 1 (`header.tes`, 54 lines, read the first line by itself). `bn-1v78`, built: `std.csv.header`.
- `check` said "there is no value answer; write std.http.answer" where `ensures` stood at a result without a name. `bn-pit9`, repaired.

**Right or wrong.** `judge.py` found no wrong answer in the landed parts, in 30,000 random queries of all kinds. A reviewer found four that it could not ask, all of them rare: `replace` of an empty text, whole numbers beyond 2⁵³ in `coalesce`, `cast` one below the smallest
number, and digits of an F64. Before the split another one had found a crash and three silent wrong answers in the first piece, which 3,000 random queries had not: the judge asked for no name behind `as`.

**Speed,** 100 MB, 2.3 million rows, `select city, count(*), avg(price), sum(sold) … group by city`, on a machine with other work, so only roughly: 2.1 s of computing and 3 to 9 s in all, 880 MB. `sqlite3` with its import: 1.3 s and 1.4 s, 122 MB. Then all rows were kept as values before they were
grouped. Since `run.tes` hands on one after the other (the same day): 2.0 s and 4 MB, where `sqlite3` takes 1.2 s and 125 MB. Of 65 objects for each row 40 are the streams' own (`bn-3ay4`). A sort of all rows by one column took 3.5 s and 370 MB.
It was mostly the program: it compared values and not plain numbers, and kept every row for `limit 1`. Since then `order by price limit 1` takes 1.3 s and 2 MB, and all rows about half the time of before; they still need 144 bytes for a row of two values.
