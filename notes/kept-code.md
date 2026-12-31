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
without it (`test/planted.py` sets the switch), and so does the run on main twice a day, so that a mistake here cannot hide another one for long. The object is the same to the byte with and without: `./check code SEED COUNT` compares all programs here,
random ones and random changes, eight processes at once and with damage; a little of it is in the suite (`test/parts/same_code.ml`).
