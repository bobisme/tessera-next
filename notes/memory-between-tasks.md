# Memory between tasks

Design from 2026-12-30 (`bn-2ox`), nothing of it is built. Written and measured by one agent; a second one read it and repeated
the first table. It decides only who holds what; how tasks
start, wait and end stands in `tasks.md`.

**What has to hold.** Programs without tasks stay exactly as fast. Nobody has to learn a rule about memory. No data race can arise.

## Recommendation

1. **First version: all tasks on one thread.** They take turns where they wait, as the rules in `tasks.md` say. Then nothing goes over to anybody: a task gets a
   value as a function does, with one holder more. Counts, constants, writing in place and freeing stay as they are, and there can be no data race. It is
   enough for waiting on the network and on time. **Not for files:** `tasks.md` does not count them among the places where a task gives way, and Linux cannot
   tell when a file is ready (`epoll` refuses it), so all tasks wait for a slow disk. See "Before step 1".
2. **Several threads later, when a real program computes for too long, and only for functions without effects** (`task.both`, `task.mapConcurrent` over such a
   function). Their order cannot be seen, so the rule that nobody interrupts a task between two waits stays true. Then:
   - **At the start** what the tasks get is marked as shared, with all its parts. The walk stops at what is marked already, so each object is
     visited once in its life. A count below 0 is the mark: such counts are changed atomically, all others as today.
   - **At the end** the result goes back without a walk and without a copy. What a task made itself nobody else can reach once it has ended.
   - **Only programs that use this** get the test for the mark at each count. The compiler sees the whole program, so all others are the
     same files as today.

## Before step 1

These have to be decided first, since programs will rely on the answer:

- **What a canceled task holds.** Cancellation takes effect where it waits, so its stack still holds values. Nothing here unwinds a stack (`backend/build`). If it is
  thrown away, all of that is never freed, and what it shares with others keeps a holder too many: it is never written in place again. A server with deadlines grows with
  each canceled request. Proposal: a wait that was canceled returns, and each function that can wait then drops what it holds and returns as well. Not measured.
- **Do files give way?** If not, reading and then writing a file stays together, and other tasks stand still meanwhile. If they do later, programs that were right become wrong.
  Promise one of the two in the guide. Files need `io_uring` or a thread for the second one, and `fs.load` with `fs.loaded` may then not leave its text in the runtime between the two.
- **No data race is not no race.** Read, wait for the network, write: two tasks lose one change, on one thread as well. Of 57 such mistakes in Node.js, which has one thread, 65 % were of
  this kind ([Wang and others, 2017](https://doi.org/10.1109/ase.2017.8115663)). Values cannot be seen half changed, files can. The guide has to say it.
- **What step 2 may not change.** A function without effects can still fail, or never end. For `task.both(f, g)` where `f` fails, `g` never begins on one thread. With several, the failure
  of the first in order has to win, and a `g` that never waits has to be stopped, though a task is only canceled where it waits. So promise now: the first in order wins. And
  step 2 needs a test in loops, or processes, which can be ended.

## What the ways cost

Cycles against today, ten layouts of each program (`./check cycles`). "Test" is a real compiler with the test at each count, but nothing is ever marked except constants.

| | birds | checker | `tree` | tickets | size |
|---|---:|---:|---:|---:|---:|
| every count atomic | +72 % | +112 % | +111 % | +85 % | -1 to 0 % |
| a test at each count | +4 % | +8.5 % | +7.7 % | +7.7 % | +6 to 24 % |
| the same, and lists of free memory for each thread | +4.4 % | +9.9 % | +7.8 % | +8.3 % | +6 to 24 % |

"Every count atomic" also counts constants, and never asks first whether the count is 1. With that question it is about 10 points less, without constants
in birds another 5 (on a busy PC): still far too much.

Uncertain by 0.4 to 2.8 points. Loops over numbers cost nothing more. birds with shuffled lines: median +66, +4 and +5 %, but in one of the ten layouts, the same
for both kinds of test, +50 %. The cause is not known.

| One large value | objects | mark | copy |
|---|---:|---:|---:|
| all of birds: sightings and groups, 82 MB | 2.97 M | 7 ms | 89 ms |
| syntax tree of a file of 600 KB | 0.84 M | 2.6 ms | 6.5 ms |
| rows at random places, 34 MB | 1.2 M | 6.8 ms | 29 ms |
| short texts, 25 MB | 0.8 M | 0.8 ms | 3.5 ms |

So marking costs 1 to 6 ns for each object, and copying 2.5 to 13 times as much. (A better copy could be faster for birds, where many objects have several holders.) One more and one less on a
count: 0.5 ns, atomic 8 ns, and with eight threads on the same count 92 ns.

| Way | Who does it | For us |
|---|---|---|
| every count atomic | Swift, Rust's `Arc` | 1.7 to 2.1 times the time, also without tasks. No |
| mark when handed over | Lean 4, Koka | the recommendation for step 2 |
| copy when handed over | Erlang | no test at a count, but memory twice and several times the walk. No |
| hand over what has one holder | Rust, by its types | without rules in the language only a walk can find it; see below. Only for results, where it is free |
| counts per task | biased counting: tried for Swift, used in Python without its lock | an object has no room for its owner, and each count needs a comparison as well: 3.7 % slower than plain counts [there](https://iacoma.cs.uiuc.edu/iacoma-papers/pact18.pdf), so no gain over the test. No |
| a process for each task (`fork`) | Parmap for OCaml | inputs without a mark, a test or a second kind of code; results are copied. **To compare first**, see below |
| uncounted while the scope holds it | idea in `bn-2ox` | the same test, and wrong once the task gives a part back. No |

**`fork`** gives a second process all values of the first at once; the kernel copies a page when somebody writes to it, and a count is a write. Measured in C with 82 MB on a busy PC: 1 ms
if the child ends at once, 9 ms if it reads everything, 26 ms if it changes a count in each object; for 1 MB 0.1 to 0.3 ms. Marking birds takes 7 ms, and then 4 to 10 % of all that
runs. Nothing in the runtime has to be safe for threads, and a task that never waits can be ended. Against it: a result is copied through shared memory (as copying above), and
small work does not pay. It fits large inputs with small results.

**How often would a copy be needed?** `guide/` here has no example with tasks yet. Those of the first Tessera (order service, HTTP worker, the page on groups), read by hand, give
memory to a task or a message in 7 places. In 5 the giver still holds it: an order, its id twice, a delivery, a message. All but one are a handful of objects. Results are
new or constants. So most inputs would be copied, and no result.

## What would break today with several threads

The counts are only one of six places. All others need an answer in step 2 too:

- **Constants of the program** are counted like everything else (in birds more than half of all counts in the program). They get a count that is never changed; "test" above does that.
- **A constant is worked out when it is first needed.** Two tasks could do that at once. So: all that a parallel function can reach, before the tasks start. Lean has a
  [use after freeing](https://github.com/leanprover/lean4/issues/17432) from marking constants while a task uses their parts.
- **An append goes into free room behind an array, also if others hold it.** Two tasks would write to the same place. Marked arrays have to be copied there.
- **Writing in place** asks whether the count is 1. A marked count never is, so it copies: right without a change. The price: the first write to a
  value after it was handed over copies one array or record, even if nobody else holds it any more. That can be avoided: a marked count of one holder (-1, read with
  acquire) cannot grow behind his back, so he may set it to 1 and write. Its parts stay marked. Not built.
- **The lists of free memory, and of what waits to be freed,** belong to the thread. A task's lists have to go back when it ends,
  or memory grows with each round. Not solved here.
- **The stack:** each task needs one, also on one thread, and it will be small. A large frame can jump over the guard page today (`bn-1gw`). With tasks it would land in the stack of another
  one. That has to be closed before step 1.

## What speaks against it

- One thread does not compute faster, and a task that computes for a second lets all others wait for a second. A server feels that first.
- Step 2 makes two kinds of machine code, and a program becomes 4 to 10 % slower the moment it uses it. Small work does not win that back.
- What was marked stays marked, unless the last holder takes the mark away, as above. Without that, a program that hands over its large state each round works on it with atomic counts and copies the array it writes to, each round.
- Tasks that count the same object slow each other down. How often that happens is not measured.
- With messages between threads a large value that changes would be walked over again and again. That is why step 2 has no messages.

## The smallest experiment that would refute it

For step 1: the first real program with tasks. If it has to compute while others wait, one thread is not enough, and step 2 comes first.

For step 2, no language, one function in the runtime on top of the version "test, own lists": it runs two functions on two threads, marks what they get, and waits. Two programs:
the checker over two halves of the files, with the marked library in both, and birds over two halves of the lines. The same two programs with `fork` beside it. **Step 2 is refuted if** `fork` is as fast, or if, on a quiet PC,
two threads need more than 60 % of the time of today's program; or if memory grows over 100 rounds; or if a race detector finds anything. Then copying
comes back.
