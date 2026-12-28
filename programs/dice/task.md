# Is our board game fair?

We are designing a small board game for two players and want to know whether the one who starts has an advantage. Simulate it.

The rules:

- A player rolls two dice and moves forward by their sum.
- With a double (two equal dice) the player rolls again, and moves again. After the third double in one turn the turn ends without the third move.
- Who lands exactly on field 13 or field 27 goes back 5 fields. That happens after each move, not only at the end of a turn.
- The player who first reaches field 40 or goes beyond it wins at once.
- The players take turns. Player one starts.

Make a command:

    dice 10000 [--seed 42]

It plays that many games and prints:

    games          10000
    player one     53.9%
    turns          6.21 on average
    longest        14 turns
    sums rolled    2: 2.8%  3: 5.5%  4: 8.4%  ...  12: 2.7%

(The numbers are invented.) `turns` counts the turns of both players together. The last line covers all rolls of all games.

- With the same seed the result has to be the same every time, so that we can talk about it. Without a seed, take another one at each start, and print it, so that we can repeat the run.
- Game number 500 has to be the same game, whether I simulate 1,000 games or 10,000.

Write also `replay(seed, number)`, which gives all rolls and positions of one game as text, so that we can check it by hand.

Write tests: for the rules, with rolls that you choose yourself, and for the dice: over many rolls each side comes up about equally often, the average of a die is about 3.5, and about one roll in six is a double.
