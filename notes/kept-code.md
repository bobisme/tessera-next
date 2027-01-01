# Machine code is kept for the next program (bn-zv8k)

`tessera run` spent most of its time in Cranelift: 20 of 36 ms for `tickets` (291 lines), 153 of 250 ms for the compiler in Tessera. After an edit nearly all
functions are as they were: of the 195 of `tickets`, 0 to 3 were new after another number somewhere. So the object writer keeps the machine code of
each function in `~/.cache/tessera/code` (`backend/object/src/kept.rs`).

| the object writer alone, M instructions and ms | nothing kept | all kept |
|---|---|---|
| `scores`, 23 functions | 21, 3.3 | 2, 1.3 |
| `tickets`, 195 | 222, 22 | 14, 2.3 |
| the compiler in Tessera, 1,319 | 1,861, 150 | 104, 10.5 |

What did not pay: one object with the functions of the library for all programs. 84 % of the code of `tickets` is of the library, but made for its types; only 4 % of it
stands in another program. And quicker settings of Cranelift for tests: they would test other code than users get.

## The key

A digest of 128 bits over two things.

- **The object writer**, by the build ID that the linker writes into it (`backend/object/build.rs`): a digest of the whole program. So Cranelift's version, the settings, the
  target with its features, the reader and the compiler that built it all count, and nobody has to think of a new one. The target is a fixed one, not the CPU of this PC.
- **The text of the function**, with the signatures of all that it calls. The numbers of functions and data are taken out, since one function more in front changes all of them.
  Each becomes its place in the order in which they come, and function 1 and data 1 stay different. The machine code says "the third name" where an address goes.

Not in it: the runtime and the linker. They come behind the object.
What only Cranelift's own reader can read is not kept, so that the tests hear of it each time.

## The files

`new` and `old`, for all programs and workspaces, and `lock`. Who made something writes it behind the rest of `new`, with the lock, and then its place into a table of slots in front.
At 256 MB, at 262,144 functions or after a week `new` becomes `old`, and what stood in `old` is gone. What is found in `old` is written into `new` again. So
all together has at most about 0.5 GB, and what nobody used for one to two weeks goes.

Readers take no lock. Each entry has a digest over all of it and its key, so what is damaged, cut off, half written or from somebody else is as good as not there.
No error of these files ends a build, and nobody waits longer than 40 ms for the lock: then what was made is not kept.

## Without it

`TESSERA_KEEP_CODE=0` in front of `tessera` or `./check`: nothing that is kept is used, and nothing is kept. `./check all` may use it. `./check planted` always works
without it (`programs/planted` sets the switch), and so does the run on main twice a day, so that a mistake here cannot hide another one for long. The object is the same to the byte with and without: `./check code SEED COUNT` compares all programs here,
random ones and random changes, eight processes at once and with damage; a little of it is in the suite (`test/parts/same_code.ml`).

## Which functions passed the checks of the plan

With `TESSERA_CHECK_PLAN=1` a build looks at each memory plan (`src/plan_check.ml`, `src/lost.ml`). A function that has passed is not looked at again (`src/passed_plans.ml`): its key, a digest of
all that the two read of it, stands in `~/.cache/tessera/plans/passed`, 1 MB for all programs. The text for Cranelift is no such key: it does not say what the table of cases says, what marks say,
or what stood in front of the passes, so a wrong plan can have the text of a right one.

- **Used** by the command `tessera`, also where the tests start it. **Not used** with `TESSERA_KEEP_CODE=0`, and never by the suite itself, `./check plans`, random programs and `./check planted`:
  they look at everything. With `TESSERA_KEEP_CODE=old` it is read, and nothing is written. Without `TESSERA_CHECK_PLAN=1` nobody opens it.
- **The compiler** is in each key, so another version of it knows nothing.
- Whether a key says enough is tried with one thing changed at random in a real plan: `test/changed_plans.ml`, `./check plans changed SEED COUNT`.

## The whole program of `tessera run`

If nothing has changed, nobody needs to check it either (`src/kept_program.ml`). One file for each program in `~/.cache/tessera/programs`: the finished program, and behind it
what the compiler read to make it. The start reads those files again and compares their digests; then this process goes on as the kept program.

- **In the name of the file:** the compiler, the object writer, the runtime, the linker and its words (`Build.setup`), the path as it was given and the real folder, and every variable
  that begins with `TESSERA_` or `LD`.
- **Compared at each start:** the digest of each file that the compiler asked for, also of those that were not there, such as `tessera.toml`; and the names of the `.tes` files beside
  the first one, since one more can say a type twice. A pipe is never read for this. Of packages the same: their `tessera.toml`, their files and the names of these, and
  `tessera.permissions.toml`, and where their folders are once links are followed. The compiler reads all of it through `Build.disk`; what goes past that is not noticed.
- **Not kept:** a program with a mistake, one during whose build somebody made another tool, and one whose `tessera.toml` or other file is a folder or a pipe.
- A digest over all of it, with its name, says whether it is damaged. What nobody started for a week goes, and the oldest ones above 500 MB.

| `tessera run`, best of 25, ms | nothing kept | after an edit | nothing changed |
|---|---|---|---|
| `scores`, 15 lines | 12.1 | 9.7 | 2.7 |
| `tickets`, 291 lines | 44.3 | 21.0 | 2.8 |
| the compiler in Tessera, 45 files | 250 | 118 | 3.3 |

Measured on 2026-12-30 on a busy PC, until the program has ended; the edit is one more function that nobody calls.
