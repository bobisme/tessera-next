# Tasks and cancellation: what the first Tessera worked out

**Built here: `std.task.bracket` with the signals, and `std.task.mapConcurrent` (2026-12-30, see below). Nothing else.** For the rest start with this page, not from zero: the first compiler
(`~/src/tessera`) spent a week on it, and its last part never landed. Written on 2026-12-29.

What is marked **Bob** was decided by him, for the first compiler. The rest is a proposal that held up there. The guide promises only
these two so far, and calls `std.task` experimental. What a program can see goes into `guide/WRITING.md` first, and Bob decides it.

## What has to hold

Bob, 2026-12-27: at least as much confidence in the design as [asupersync](https://asupersync.com) has in its own. So these
guarantees were written down, and the rules were checked against them. (In the old bones 5 is the messages.)

1. Every task belongs to one open scope, and no name of a task is used twice.
2. When a scope has ended, nothing of it runs, waits or is held.
3. After a cancellation, a task runs only its releases. Each one whose body has begun runs exactly once.
4. Nobody waits for a task that has ended.
5. No failure is lost: that of a task fails its scope, and that of a scope fails its caller.
6. A task never has a right that its parent does not have.
7. Every ready task gets its turn after a bounded number of turns of others, and what can never go on is reported.
8. Every message that was accepted has one fate that somebody learns. **Only a wish:** there is a proof for a single queue, but no design and
   nothing built.

## The rules

- **Scopes.** The function given to `task.scope` is itself a task of that scope, its owner. It has the name and the rights of its caller, and goes on with
  the caller's numbers for its children. The caller waits. A group (`task.both`, `task.mapConcurrent`) is a scope without an owner and follows the
  same rules. Special cases for groups were wrong twice.
- **Where a task gives way.** Only where it waits: sleep, yield, join, the end of a scope, a full or empty channel, a socket; and before a network
  operation, if the 64 before it did not have to wait. Else one fast client stops all others. Between two waits nobody interrupts a task, so two effects
  without a wait between them belong together.
- **Turns.** A turn lasts until the task waits or ends. Scopes take turns, in the order in which they were opened. One that is opened during a round waits
  for the next round. In a scope the owner goes first, but never twice in a row while another task there is ready. The others go in the order in
  which they became ready.
- **What belongs to the same turn.** Entering and leaving a scope. If a task ends in its turn, and that ends the wait of its owner, the owner goes on at once;
  so does the caller of a scope or group whose last task that was. **If a deadline or a stop ended it between two turns, the caller becomes ready and
  waits for its turn.** Somebody has to wake it.
- **A task that goes on after its inner scope** does so in the turn of that scope. This does not count as a turn of its own scope: if an owner goes on that
  way, the others there still come first. Without this rule they starve.
- **Cancellation.** It takes effect where a task waits, and before a task has begun; that one runs nothing at all. It reaches everything below,
  also through tasks that only wait for others. It does not reach what a release has started, until that release has ended. A canceled task of
  a group cancels the whole group.
- **Failure.** It cancels the scope. When all tasks there have ended, the caller fails.
- **Releases** (Bob, 2026-12-23): they may wait and start tasks, and others run meanwhile. No cancellation and no deadline from outside cuts them short,
  only the signal that ends the program at once.
- **Deadlines.** One that passes cancels the group or the joined task. A group still returns only when all its tasks have ended, so it can
  return late. `joinUntil` returns at once, and the task stays with its scope.
- **Stuck.** A channel belongs to one scope, so nothing outside a scope can wake its tasks. A scope is stuck if no task in or below it is ready, sleeps, has
  a deadline, or waits for a socket. It fails at once, the innermost first, also while other scopes go on. Look at the end of a turn, and again after a
  cancellation: that can leave only releases whose wait can never end.

## Stopping a program

- **Bob, 2026-12-23:** a server shuts down gracefully by default, and it is hard to miss how. The only loop without an end is
  `task.serve(next, work, shutdown)`. When the program is asked to stop, it ends the wait in `next`, lets `work` finish, and calls `shutdown`. That one is
  required, so its author has to say what happens at the end. There is no time limit by default. What Ctrl-C, SIGTERM and SIGHUP do:

  | What runs | First | Second | Third |
  |---|---|---|---|
  | a serve loop and a bracket | finish | cancel and release | end at once |
  | a serve loop | finish | end at once | |
  | a bracket | cancel and release | end at once | |
  | neither | end at once | | |

- **Bob, 2026-12-26:** a mistake in one request ends the whole server, after its cleanup, because the state may be wrong already. The guide says so too.
  A boundary around one request (`task.attempt`) is only proposed: later, when a real server needs it.
- **Bob, 2026-12-24:** all other loops end. So `for` and `fold` do not read from a plain channel, which two tasks can feed forever. Agreed instead, but only
  tried in prototypes: `task.produce(…)` would start a task, give it the sender, and close the channel when that task returns. Loops would accept only
  its receiver.

## How `std.task.bracket` is built (2026-12-30)

`backend/runtime/src/task.rs`; the evaluator does the same for stops, and hears no signals.

- **Nobody goes back through the calls.** A stop and a signal always end the program. So the stack stays as it is, and the open releases run on a new one, the innermost first. What the
  canceled part held is not given back: the program ends. **With several tasks this is no longer enough:** a canceled task ends, and the others go on.
- **Exactly once:** a release counts as begun before it is called, and never begins again. If it stops, the ones around it still run.
- **A signal only sets a word.** The program looks at it at each round of a loop and at the start of each function that calls another one; what waits for the system is interrupted. Only programs
  with a bracket have code for this, about two instructions each time. A signal that comes right before a wait knocks again every 10 ms until somebody has seen it.
- **A full stack** can happen in the middle of anything. So the program goes on for a moment on 512 KB more, until it looks at the word.
  A bracket needs 256 KB for its release, or its body does not begin and it is released at once. Else a stop, a value or a signal at the last depths lost a release: the review found four ways.
- **Other programs** that begin in a bracket have a session of their own. So Ctrl-C reaches only us, and we reach what they have started.
- **Files:** a task will never give way there (Bob, 2026-12-30), but where another program is awaited it will.

Checked: `./check brackets SEED COUNT [EVERY]` compares random programs with a model in which a stop and a signal are exceptions (`test/bracket_model.ml`), and sends a signal behind each EVERYth
instruction. Mistakes to plant: `test/planted/brackets.txt`.

## How `std.task.mapConcurrent` is built (2026-12-30)

`backend/runtime/src/tasks.rs`. The evaluator calls one item after the other, which is allowed: only what is printed meanwhile comes in another order.

- **Agreed with Bob, 2026-12-30:** a task gives way where it waits for another program, and never for a file. An `Err` is a value. Only a stop or a signal cancels.
- **A stack for each running call,** 64 MB of addresses, used again for the next item. Changing from one to the other saves six registers. A program without tasks has the same machine code as before; its
  runtime asks at each wait whether there are others.
- **One place gives way:** `wait_for`. It polls the files of all tasks, and begins behind the one that had the last turn, so none starves.
- **Nobody takes a task apart.** A stop and a signal both end the program, so a canceled task is just not continued. At the end `gather` puts the open brackets of all tasks into one list, those of a
  task behind those of its caller, and from there it is a program with one task. This differs from the rules above, where a canceled task releases at once: a deadline needs that, and there are none yet.
  The programs of a canceled task do end at once.
- **The first stop in the order of the items wins,** as with `map`, whatever the times are. So the items in front of it go on until they end or stop too, and those behind it are canceled. That can take
  as long as they need: whoever waits for a program that never ends in front of a mistake does not hear of it before Ctrl-C.
- **What a wait leaves behind for the next call** (the line of a stream, the code and the errors of a program) is one word for all tasks. No task may give way between writing and reading it.
- **Not built:** `sleep`, deadlines, scopes, messages, tasks with a stack smaller than 64 MB. Closing a stream early waits up to a second for its program, and all others wait too.

Checked: `./check tasks SEED COUNT [MOMENTS]` runs random programs (`test/tasks_model.ml`) several times and compares with the evaluator what they answer, or which stop they report. Each bracket has to be
released once, the inner ones first, and never more than `limit` calls may be under way. Then a signal comes at MOMENTS places. Mistakes to plant: `test/planted/tasks.txt`.

## What went wrong there

- **It was fitted into three schedulers that were there already.** That was most of the work. Begin with the rules.
- **Tasks starved.** Beside an owner that yields, a task that opened one short scope after the other left no turn to a sibling that was ready. The rule
  itself was wrong. Three reviews had passed it; the search through all states found it.
- **Nobody woke the caller.** A deadline dropped the last task of a group between two turns, and its caller waited forever. Random programs found it. The search
  had not, because the model had no groups yet: it says nothing about what it leaves out.
- **A model with special cases that were copied from the code** agreed with the code, also where both were bad. Write the rules first, then the code.
- **A shortcut had a mistake of its own.** Programs without a bracket ran through less code, and one with a file open aborted at the deadline of a
  group. Nearly all random programs had brackets, so thousands of them found nothing; a reviewer and an old program did.
  Each shortcut needs random programs that take it.
- **Real clocks** made comparisons unreliable. On a clock that moves only when all tasks wait, output, times and failures have to be exactly the same.

## What is there to use

All of it is in one commit of the first repository, on Bob's PC only: `git -C ~/src/tessera show refs/keep/nested-scopes-final:PATH`.

| PATH | |
|---|---|
| tests/fixtures/machine/task-scheduler.tes | **the exact rules**, 757 lines of the first Tessera: a function from a state and an event to the next state, and guarantees 1 to 5 and 7 as functions that do not use the rules |
| tests/fixtures/machine/task-identity.tes | the same for the names and rights of tasks: 1 and 6 |
| notes/investigations/bn-3975f/faults.py | 28 mistakes to plant in the two models: a start for `test/planted/`. When it runs, it prints which guarantee notices each |
| notes/investigations/bn-3975f/fate.tes, `Fate.lean` | guarantee 8 for one queue that only counts its messages: a model, and a proof in Lean that was translated by hand |
| tests/fixtures/tasks/nested/ | 38 programs, most of which found a mistake once. `expected.txt` has what each does; that was recorded, not worked out by hand |
| notes/investigations/bn-79tl9/clockfuzz.py | compares random programs on the exact clock of tests/fixtures/time/fake-clock.c. `cancelfuzz.py` beside it makes them. `one.py` runs one saved program, also with signals |
| notes/language/expansion.md | the rules for users: cancellation points, releases, serve loops, signals, sockets |

They are written in the first Tessera and have to be translated. `tessera machine check` searches through all states. It belongs to the first
compiler, and only the one built from this commit allows enough steps. So check it out in a workspace of its own, `cargo build --release`, and there:

```text
target/release/tessera machine check tests/fixtures/machine/task-scheduler.tes --step stepPairs --invariant holdsPairs --max-depth 100000 --max-steps 100000000
```

`Pairs` is the smallest size, 558 states. For the others replace it in both names.

**How far it was checked.** The file has 16 sizes: how many tasks (2 to 4), scopes (up to 3), timers, channels, brackets and groups there are at most. In 15 of
them the guarantees hold in every state, up to 994,068 of them. The last one, `Releases`, was stopped before its end; an older version of it had passed. How
long a ready task waits is counted in 8 sizes, none of them with channels. About 20,000 paths through the model did the same in native and in Rust builds,
and many more in the interpreter, but not all were played again after the last changes. Nothing about the scheduler was proven.

**Not in the model:** sockets, `task.serve`, open files, brackets inside brackets of one task, `receiveUntil`, closing a channel, and channels with room for more
than one message. No size has channels and groups together.

## If it is built here

Proposals; none of them has been tried.

- **The rules once, in Tessera**, as a part of the library that the evaluator and native programs share. The runtime then has only what Tessera cannot do: stacks,
  the clock, signals and sockets. Measure first what a turn costs that way. In the first compiler the new rules, written in Rust, cost up to 2.9 times as much
  as the old ones where tasks only yield.
- **The search through all states** starts on the day the first rule is built. It needs a small search of its own here. Only the smallest sizes fit into
  `./check`; the others run by hand. The 28 mistakes go to `test/planted/`.
- **The three ways to run a program** (native, native with checked memory, evaluator) are compared on the exact clock from the start.

## Questions for Bob, when it is time

1. **Messages** (guarantee 8). In the first compiler they were lost when a receiver was canceled, but also when it returned or the scope ended. One proposal hands
   them back to the owner of the scope (bn-33qyn there). A newer one, which is in no bone: a handler for each message, whose result says handled, not started or
   interrupted; no second attempt by itself; unread messages at the end of a scope are an error, unless they are dropped on purpose.
2. **Several senders** to one queue, such as many request handlers and one task that writes a log. `task.produce` has only one.
3. **How a connection goes** from the loop that accepts it to a task of its own.
4. **A pause before the server stops listening.** Load balancers go on sending for a few seconds after SIGTERM.
