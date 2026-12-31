# What planted showed

The first program with tasks: [the request](task.md), then on paper what the language lacked for it, then the language, then this program (`bn-250q`). It runs since 2026-12-31, first next to
`test/planted.py`, and now in its place.

**The same verdicts.** Both ran the 50 mistakes in `src/eval.ml`: 50 of 50 found by both. The test that found one was the same for 32 to 38 of them: several tests fail, and the first one to speak counts. The same
verdict too for eleven entries made for this: found, missed, never ends, takes all memory, does not compile, the suite does not run, output that is no valid text, and lines that are not there or stand there more than
once. Both read all 1,810 entries alike. Where an entry names a file that does not exist, the Python one stops with an error of its own, and this one says `OUT OF DATE`.

**Nothing stays behind** after Ctrl-C, SIGTERM or SIGHUP at five different moments: no folder, no group, no process. A second Ctrl-C can end it before it has cleaned up. So does SIGKILL, and `dune` then goes on for about
four seconds, and the tests, with the process that keeps their group, until 20 seconds after their end. The next run removes such folders, five times of five, even if it starts at once.

**Time**, on a machine with a load of about 100: 39 to 59 s when it knows what found each mistake the last time, 69 to 78 s when it does not. The Python one, which knew, took 30 to 46 s.

**What the review found**, after all of the above but for the last entries had agreed. An entry whose lines had changed kept its old `found`; 28 entries without a space behind `--` were always `OUT OF DATE`; a full disk
could give `found`, and a suite that did not run gave `MISSED`. Fifty entries of one file show none of that. So `test/planted_trial.sh` now makes a small repository with one entry for each verdict, in 4 seconds.

What the language got for it: `std.task.bracket` with the signals, `std.time.now`, and `std.task.mapConcurrent`, which gives way where a task waits for another program.

What got in the way:

1. **A program that is started sees only the variables that this one has asked for.** So `main` asks for ten that `systemd-run`, `dune` and `cargo` may need, and drops the answers. If one is missing, only the other program
   can say so.
2. **There were no words for the folder and the variables of a command.** Everything that needed them went through `sh`, with the script as a list of lines in quotes. Since `std.process.command`
   (`bn-3981`) 3 calls of `sh` are left of 10: one asks for our own number, one puts the warnings of `dune` where its output is, and one starts the tests, with a pipe and without the variables of
   `TESSERA_`, which a command can add and not take away. What the scripts did with loops, `sort` and `awk` stands in Tessera now, where the checker sees it. That is longer: 309 lines in place of
   234. Its review found six things that the scripts had done along the way: `rm -rf` is content if nothing is there and takes a link too, and a loop of the shell passes over a name that is no valid text.
3. **Output that is no valid text ends `std.process.lines` with an `Err`.** A test may print such bytes, and the rest of its output is still wanted. `perl` puts a sign in their place on the way.
4. **There was no queue that the copies share.** Each got its entries at the start, and at the end of a round some copies had nothing to do. Now a folder is the queue: a copy is free if a file with its name stands
   there. That works since tasks take turns only while they wait for a program.

**Since `bn-26z0` it does all that the Python one does:** `--changed`, `--count`, mistakes in the Rust parts, and those that only the runtime that counts can find. On 2026-12-31 both ran all 1,978 entries, twice: the
same verdict for each of them. The second time both knew what had found each mistake before, and it took 14:17 minutes against 14:35 of the Python one. So `./check planted` starts this one now, and
`./check planted --python` the other, until this has been right for two days.
