# Lengths of time, on paper

Proposed on 2026-12-31, for Bob. Nothing of it is built: today there is `std.time.now()`, and `<` between two Timestamps. The guide has `std.time.sleep(std.time.seconds(1))`, so a length of time is a type of its own.

1. The type is `std.time.Duration`. It counts whole nanoseconds and can be negative. Its fields are hidden, as with `Timestamp`.
2. One makes it with `std.time.seconds(1)` or `std.time.milliseconds(250)`, both from an `I64`.
3. `later - earlier` gives a `Duration`. If the second one is later, it is negative and no error, since somebody can set the clock back.
4. Durations have `=`, `<`, `+` and `-`, and a `Timestamp` plus or minus a `Duration` is a `Timestamp`. Nothing else until a program needs it.
5. It prints in seconds, with only the digits it needs: `1.25s`, `-0.5s`, `90s`.
6. A number comes out with `toSeconds(d)`, an `F64`, or `toMilliseconds(d)`, an `I64` rounded down.
7. `std.time.sleep(d)` returns at once for zero or less. In `mapConcurrent` the others go on meanwhile, and signals act as during `std.process.run`.
8. `std.time.toUnixSeconds(timestamp) → F64` gives the seconds since the beginning of 1970, the name that people look for. `programs/planted` calls `date` for that today.
