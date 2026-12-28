# When can we all talk?

Our people sit in several time zones. Make me two commands in one program.

    clock at tue 02:15
    clock meet tue 45

The offices are fixed in the program, with their distance from UTC in minutes. No summer time, please:

    Oslo        +60
    Kolkata    +330
    St. John's -210
    Honolulu   -600
    Kiritimati +840

`at` takes a day of the week and a time in UTC, and shows the local time in each office:

    Oslo        tue 03:15
    Kolkata     tue 07:45
    St. John's  mon 22:45
    Honolulu    mon 16:15
    Kiritimati  tue 16:15

`meet` takes a day of the week in UTC and a length in minutes. It looks for the best start on that day, in steps of 15 minutes from 00:00 to 23:45. A start is good for an office if the whole meeting lies between 08:00 and 18:00 local time, on Monday to Friday there. Print the start with the most offices, the earliest if there are several, and who can come:

    tue 02:30 UTC, 3 of 5: Kolkata, Honolulu, Kiritimati

- In the program a day of the week is a number from 1 for Monday to 7 for Sunday, because our calendar system wants it so. Write the functions in a way that nobody can pass them a 0 or an 8 by mistake.
- Offer a function `shift(day, minutes, offset)`, which gives the day and the minute of the day in an office, for any offset, also for one of several days in either direction.
- Wrong input ends with a message that says what was wrong: `no day called "tus"`, `25:10 is no time`, `a meeting takes 1 to 600 minutes`.

Write tests, and at least two properties for `shift`.
