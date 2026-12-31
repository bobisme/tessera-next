# What an edit costs `tessera check` in a large program (bn-c9vj)

Measured on 2026-12-30, after bn-1uwq; nothing built for it. Seconds on a quiet PC, one core. The program is generated: files of about 300 lines, each uses `file0`
and the three before it, so a file in the middle has half of all files below it and is itself below the other half.

| | 1 M lines, 3,356 files | 3.6 M lines, 12,081 files | 3.6 M without `reaches` (bn-2lvh) |
|---|---|---|---|
| first check (before bn-1uwq: 115 on a busy PC, and more than 16 minutes) | 12.3 | 43 | 30 |
| nothing changed | 0.5 | 1.8 to 2.2 | 1.8 |
| one body, in the middle | 1.2 | 7.1 to 7.9 | 4.0 |
| one body, in the file that all use | 0.6 | 2.0 | 2.8, on a busy PC |
| one signature that only `main` can see | 2.3 | 19 | 5.8 |
| one signature that half of the files see, and none uses | 5.1 | not measured | |
| one signature in the file that all use, and none uses | 7.6 | 35 | 24 |
| memory: first check, nothing changed | 2.6 GB, 0.5 GB | 12.1 GB, 1.4 GB | 7.7 GB, 1.4 GB |

Copies of a real program (`large` of the trial with lengths, 13,232 files, 0.97 M lines): first check 37, nothing changed 0.6, one more function in a file that all
use 31. More than half of the 37 and the 31 are proofs of promises, lengths and limits.

**Where it goes**, 3.6 M lines, seconds of CPU:

| | nothing | one body | signature in `file0` |
|---|---|---|---|
| read all files, digests, headers | 0.33 | 0.35 | 0.32 |
| read what is known of each file (types, effects) | 0.53 | 0.60 | 0.03 |
| names of the files that a changed one sees; for changed files also tokens and parser | 0 | **4.5** | **20.7** |
| check bodies | 0 | 0.001 | 5.9 |
| effects of all functions, worked out anew | **0.83** | 1.1 to 1.5 | 0.9 |
| everything else, with writing | 0.03 | 0.35 | 6.5 |

**What follows**

1. After one body, the body itself is a thousandth of a second. The rest is making the names of all files below it, though it uses four of them, and in that
   two thirds is `reaches`: each file copies the list of all files below it, which grows with the square (bn-2lvh). That comes first: small, and without a new key. **Done on 2026-12-30: one bit for each file.**
2. Then effects: they are worked out for the whole program each time, though nothing has changed. That is nearly half of "nothing changed". **Done on
   2026-12-30: kept for each file with what they hang on.** After both, 3.6 M lines: first check 26 s and 7.5 GB, nothing changed 0.8 s and 0.9 GB, one body in
   the middle 2.3 s, one signature that only `main` can see 4.0 s, one in the file that all use 22 s.
   **Since 2026-12-31** a changed file makes only the names that it asks for ([kept by name](kept-by-name.md)): at 3.6 M lines one body in the middle costs 19 % more than nothing changed, instead of 149 %. Nothing changed itself costs 8 % more.
3. (On paper: piece 2 of [kept by name](kept-by-name.md).) Keys for each definition help where a signature changes that many see and few use: there nearly everything is done for nothing. They do nothing for 1 and 2.
4. 0.2 s for 3.6 M lines, as Blood says of itself, is out of reach as long as each run reads all files and what is known of them: that alone is 0.9 s. It would need
   a process that stays, or one file for all that is kept, of which only some parts are read.

The scripts: `/tmp/opencode/kept-from-cleanup/reviews/edit-cost`.
