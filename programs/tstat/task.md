# tstat

A command for the results of measurements, brought over from the first Tessera (`examples/packages/tstat` there).

```text
tstat summary FILE --by COLUMN --value COLUMN
tstat compare BEFORE AFTER --by COLUMN --value COLUMN
```

- A file is a table with commas. Its first line names the columns. `--by` is the column to group by, `--value` one with numbers. Other columns are ignored.
- `summary` prints one line for each group: how many, mean, median, standard deviation, least and most. The deviation divides by the count, not the count minus one.
  Of an even number of values the median is the middle between the two in the middle.
- `compare` prints the median of each group in both files, and the change in percent of the size of the first one, so from -2 to -1 is 50. `change` is empty if the
  first one is 0. A group that only one file has gets `only before` or `only after`, and empty cells.
- Both print a table with commas, ordered by the name of the group, with quotes only where a cell needs them. Numbers stand there in full, not rounded.
- A file can be larger than the memory: only the numbers of the groups are kept, 8 bytes for each row, since a median needs them all.
  While a group is calculated, its own numbers take up to four times that. A row has at most 8 MiB, and so has a file whose lines end with `\r` alone.
- Options and files can come in any order. A mistake in the words ends with code 2, says what is wrong, and shows how to use it.
- A mistake in a file ends with code 1, prints nothing to the standard output, and names the file, the line and the column:
  `runs.csv: line 3, ms: "fast" is not a number`. The header is line 1. Blanks around a number do not count; the name of a group is taken as it stands.
- Values can be large and close together, such as times in microseconds: mean and deviation have to be right for them too. A number above 1e100, or one that is not 0 and
  below 1e-100, is refused as too large or too small to calculate with.
- So do a table that is empty or has no rows, a column that is not there, a column that is asked for and stands there twice, a row with another number of cells than the
  header, a quote that is never closed, and text behind a closing quote.
- A mark in front of the file as spreadsheets write it, any kind of line end and blank lines do no harm.

## Worked out by hand

`before.csv` and `after.csv`:

```text
bench,ms            ms,bench
sort,3              4,sort
parse,1.5           0,new
sort,1              1,parse
"a, ""b""",7
parse,2.5
```

`tstat summary before.csv --by bench --value ms`:

```text
group,count,mean,median,deviation,least,most
"a, ""b""",1,7.0,7.0,0.0,7.0,7.0
parse,2,2.0,2.0,0.5,1.5,2.5
sort,2,2.0,2.0,1.0,1.0,3.0
```

`tstat compare before.csv after.csv --by bench --value ms`:

```text
group,before,after,change,status
"a, ""b""",7.0,,,only before
new,,0.0,,only after
parse,2.0,1.0,-50.0,both
sort,2.0,4.0,100.0,both
```
