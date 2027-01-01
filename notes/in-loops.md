# Small functions in the place of their calls, in loops

2026-12-31, bn-sbl2. Cycles against Rust: [against-rust.md](against-rust.md).

`histogram` made four calls for each number: `//`, the promise of `update`, `update` and the write. Each puts the values of the loop aside and takes them back. `src/in_loops.ml` writes the code of
such a function in the place of its call.

## Behind the memory plan

`src/cases.ml` and `src/late.ml` do that too, in front of the plan, where the code of both can become shorter. But there a value that the function got stays until its last use in the loop, which
may cost a copy of an array, so they have to ask for that each time. Here the plan is made: what a function takes over it gives back or hands on itself, and what it is lent it only looks at. Its
code does the same in the place of the call, and each count goes up and down in the same order. So no object is copied or held that was not before: for 22 programs, and 28 in the review, the
counters of the runtime say the same objects, bytes, holds and copies with it and without, to the last one. To see that again, take `In_loops.without` out of `src/counted.ml`: `./check made` builds
without this.

The checker of plans looks at each loop that got something, as at any function. What Flat says of the words that a function gives, the variables in the loop say now.

## Which ones

- Only into a loop with no other loop in it, also none in a function that it calls, nor one that calls itself in any other way. What a round of an outer loop does takes longer than its calls.
- Not into a loop that may come back to itself while one of its rounds waits: by itself, through others, or through a function value. Each round that waits keeps its values on the stack. With
  18 more from a function in it a round had 224 bytes there and not 32, so a program that went 10 million rounds deep stopped after 4.8 million. The review found that.
  So two loops that hand over to each other get nothing either, also if no round ever waits: nobody asks for that.
- Not where the program ends behind it: nobody waits for the words of a stop.
- Not a function that calls itself, or that has a `?` in it that leaves it.
- First those that are called nowhere else, at any size: their code only moves. Then the smallest ones, over all loops of the program.
- At most 100 pieces of Core for one function, 400 for one loop, and 3 % of the program for all copies, or 200 pieces if it is small.

All functions are looked at once, which of them call each other says `src/circles.ml`, and then a queue says which one comes next. Only the loops that get something are written anew.

**Tried and left out:** also outer loops, with functions that have no loop themselves. The 18 programs did exactly the same number of instructions, `tstat` and `site` 1.5 and 0.7 % fewer in place of
0.5 and 0.4, and a build cost up to 3.6 % more.

## What holds it

- `./check plans passes SEED COUNT`: small random programs, in half of them a loop that calls the large function twice. They do the same before and after, and give back each object once.
  That found one mistake on the first day: a function that always stops took the end of its arm with it.
- `test/parts/in_loops.ml`: each line of the list above, with programs of a few lines in Core.
- `src/counted.ml` and so `tessera explain` build without this, since they say which function makes what. `TESSERA_IN_LOOPS=0` leaves it out anywhere.
