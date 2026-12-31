# Copies for known functions (bn-1s63, 2026-12-31)

`Stream.fold(rows, 0, (sum, row) ↦ sum + row.size)` called its step through a value: nobody knew there which function it is, so all that it got and gave was an object. Now `fold` has a
copy for this lambda (`src/known.ml`, between `Memory.norm` and `src/cases.ml`). In it the step is called like any other function, and what the lambda takes along is a parameter.
The same goes for a record or a tuple with functions in it, as a `Stream` is, and on from function to function. `TESSERA_KNOWN=0` leaves it out.

## The rules

- **The same answers, stops and messages.** Nothing changes its order. Messages, `explain memory` and the counts name the original: `Core.original` takes the number out of `Stream.fold ~12`.
- **Two calls share a copy if the functions in their arguments are the same ones at the same places**, whatever these take along.
- **Limits:** a function of at most 1,000 pieces, 40 known values and 24 parameters for a call, and all copies together at most half as large as the program (our programs need 8 to 37 %).
  The last limit makes the order count, so `Lower.explained` makes the functions in the order of the program.
- **Nothing is made more often.** If a copy needs the lambda as an object after all, it would have to make it in each round, where the original only handed it on. Then the copy is given up,
  with all copies that hand such a one to it, and the calls stay as they were.
- **What comes back inside of a new function stays unknown** (`grows`): `turn(n, f) ← … turn(n - 1, x ↦ f(x) + 1)` would have a copy for each round, all for nothing, since the last one needs its
  function as an object. In `programs/query` one like that, with three lambdas in any order, took the room of all others: without this rule 8 % fewer cycles than without copies, with it 16 %.
  A record that is built anew around the same function, as a state is, is nothing new.
- **What nobody looks at is not made:** a parameter that the called function never reads is none of the copy. A check in front of `update(xs, i, f)` has `f` only because all have the same parameters.

## Who holds what

This is the part where mistakes copy arrays. `update(s.items, i, x ↦ x + total(s))` writes in place because the lambda is called for the last time there: with it goes `s`, and nobody else
holds the items. In the copy `s` is a parameter that is only read. It would be borrowed, so whoever calls holds it to the end, and each `update` copies the array. So a copy takes over what the
original gave to an unknown function (`give_away` and `taken_over`), also if it only hands it on. And if a call takes over an object together with a part of it that it writes to, that object is
taken apart in front of the call (`with_its_part` in `src/memory.ml`), else what is needed behind it would hold the array.

## What it brings

Builds without kept code against the same compiler with `TESSERA_KNOWN=0`, in turns, the best of three (the first build keeps what it has checked, so whoever builds only once each measures that):
`tstat` −4.9 %, `hotspots` −4.5 %, `planted` −4.1 %, the compiler in Tessera −2.9 %, `query` −2.2 %, `linkcheck` +1.0 %, `site` +1.1 %. Their code is as large or up to 8 % smaller. A program that calls the
same large function from 40 places, each with three lambdas of its own, costs 13 % more, 45 M instructions, and has 6 % more code.

## What it does not do

- A function that comes out of an array, or that only the run can choose, stays unknown.
- `run(step, k) ← step(y ↦ k(y) + 1)`, where `step` calls `run` again, also gets a copy for each round, until the room is used up (bn-52q1).
- `explain memory FILE f` says what `f` itself does. A copy of it can save an object that `f` makes, and what the caller's lambda does belongs to the caller.
- A function that calls itself in the middle, not as its last step, has what the lambda takes along in each of its frames. With a lambda that takes twelve numbers along, 5 million calls
  fit into each other instead of 22, and a million take 0.18 instead of 0.03 s. Loops and folds have no frames.
- An array in a field that nobody reads, or a function that gives back a field of a record, can copy an array with copies for known functions where it does not without, or the other way round (bn-ncb5).

## Is it true?

`./check random handed SEED COUNT` draws programs whose functions take functions, alone and in records, hand them on wrapped in new ones, and make streams of them. Each runs with and without
copies. `test/holders.tes` counts the arrays that are copied (`lambdaHolds` to `lambdaCopies`), `test/made/hand.txt` has what must not be made ("in copies"), and `test/planted/known.txt` the
mistakes. In `./check explained` the programs of `random handed` are judged too, by what they do from `main`.
