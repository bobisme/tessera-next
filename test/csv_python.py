"""Tables with commas against Python's csv: python3 test/csv_python.py SEED COUNT

Python writes COUNT random tables, in several ways and some with a wrong cell. A program reads each into records and writes these again, natively, with checked memory and, the first
tables, in the evaluator. Python reads that and compares with what it had. What a cell means is described here a second time. ./check csv SEED COUNT.
"""

import csv
import datetime
import io
import os
import random
import re
import subprocess
import sys

from ending import bound

import own_folder

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILT = f"{ROOT}/_build/default"
os.environ["TESSERA_BACKEND"] = f"{ROOT}/backend/target/release"
FEW = 150

PROGRAM = '''type Level ← Low as "low" | Middle | High as "hi,\\"gh é"
type Cents ← Cents(I64)
  f"{Cents(n)}" ← f"{n} ct"

  parse(text: String) → Result Cents String ← match cut(text, " ct")
    Some((number, "")) → mapErr(map(I64.parse(number), Cents), why ↦ f"{why}")
    _ → Err("no amount")

## Any text, with its blanks.
type Mark ← Mark(String)
  f"{Mark(text)}" ← text

  parse(text: String) → Result Mark String ← Ok(Mark(text))

type Row ← ⟨n: I64, x: F64, s: String, flag: Bool, level: Level, day: std.date.Date, price: Cents, size: I64[1..=9],
  maybeN: Option I64, maybeS: Option String, maybeLevel: Option Level, maybeDay: Option std.date.Date, maybeMark: Option Mark, "a, \\"b\\"": String ← "default, one"⟩

type Reading ← ⟨next: Option (Array String), left: Array String⟩

byLines(text: String) → Result (Array Row) String ←
  cut: Stream String String ← Stream.from(lines(text))
  rows ← mapErr(toArray(Row.fromCsvRows(cut)), why ↦ match why
    Table(wrong) → f"{wrong}"
    Reading(wrong) → wrong)?
  Ok(rows[].value)

## Every row for itself: the good ones, and the line of the first mistake.
eachRow(text: String) → Result (Array Row) I64 ←
  cut: Stream String String ← Stream.from(lines(text))
  (rows, wrong) ← splitResults(mapErr(toArray(Row.fromCsvEach(cut)), why ↦ if why is Table(first) then first.line else 0)?)
  if wrong = [] then Ok(rows[].value) else Err(wrong[0].line)

again(text: String) → String ←
  all ← mapErr((Array Row).fromCsv(text), why ↦ f"{why}")
  if all ≠ byLines(text) ∨ mapErr((Array Row).fromCsv(text), .line) ≠ eachRow(text) then "the ways differ"
  else match all
    Ok(rows) → f"ok {toCsv(rows)}"
    Err(why) → why

main(input: String) → String ← join(map(split(input, "\\0"), again), "\\0")
'''

# Whoever goes through the header once for each column that is wanted needs minutes for this. The columns that are wanted stand in another order.
WIDE = '''main(input: String) → String ←
  names ← map(0..<100000, i ↦ f"c{i}")
  text ← f"{join(names, ",")}\\n{join(names, ",")}"
  f"{must(std.csv.read(text, reverse(names)))[].cells = [reverse(names)]}"
'''

BAD = object()
MISSING = object()


def whole(cell):
    cell = (cell or "").strip()
    return int(cell) if re.fullmatch(r"[+-]?(0|[1-9][0-9]*)", cell) and -(2**63) <= int(cell) < 2**63 else BAD


def number(cell):
    cell = (cell or "").strip()
    fine = re.fullmatch(r"[+-]?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?", cell) and abs(float(cell)) != float("inf")
    return repr(float(cell)) if fine else BAD


def text(cell):
    return (cell or "").replace("\r\n", "\n")


def flag(cell):
    return {"true": True, "false": False}.get((cell or "").strip(), BAD)


def level(cell):
    cell = (cell or "").strip()
    return cell if cell in ("low", "Middle", 'hi,"gh é') else BAD


def day(cell):
    cell = (cell or "").strip()
    try:
        return datetime.date.fromisoformat(cell) if re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", cell) else BAD
    except ValueError:
        return BAD


def price(cell):
    found = re.fullmatch(r"([+-]?[0-9]+) ct", cell or "")
    return int(found[1]) if found and -(2**63) <= int(found[1]) < 2**63 else BAD


def size(cell):
    found = whole(cell)
    return found if found is not BAD and 1 <= found <= 9 else BAD


def maybe(kind):
    return lambda cell: None if (cell or "").strip() == "" else kind(cell)


def mark(cell):
    """None: nothing but blanks, and no quotes."""
    return None if cell is None else text(cell)


COLUMNS = {
    "n": whole, "x": number, "s": text, "flag": flag, "level": level, "day": day, "price": price, "size": size,
    "maybeN": maybe(whole), "maybeS": mark, "maybeLevel": maybe(level), "maybeDay": maybe(day), "maybeMark": mark, 'a, "b"': text,
}


def some_text(r):
    return "".join(r.choice(["a", "B", " ", ",", '"', "\n", "\r\n", "\r", "é", "🙂", "\t", ";", "=1", "0", "\\", "'", "#"]) for _ in range(r.choice([0, 0, 1, 2, 5, 9])))


def around(r, cell):
    return r.choice(["", "", "", " ", "\t "]) + cell + r.choice(["", "", "", " "])


def some_cell(r, column):
    """None: nothing between the commas."""
    kind = column.removeprefix("maybe").lower()
    if column.startswith("maybe") and r.random() < 0.4:
        return r.choice([None, ""])
    if kind == "n":
        return around(r, str(r.choice([0, -1, 5, "+7", r.randrange(-(2**63), 2**63), 2**63 - 1, -(2**63)])))
    if column == "x":
        return around(r, str(r.choice([0, "-0", "1e3", "2.50", 5e-324, 1.7976931348623157e308, r.uniform(-1e6, 1e6), r.random() * 10 ** r.randrange(-300, 300)])))
    if column == "flag":
        return around(r, r.choice(["true", "false"]))
    if kind == "level":
        return around(r, r.choice(["low", "Middle", 'hi,"gh é']))
    if kind == "day":
        return around(r, str(datetime.date(r.randrange(1, 10000), r.randrange(1, 13), r.randrange(1, 29))))
    if column == "price":
        return f"{r.randrange(-500, 500)} ct"
    if column == "size":
        return str(r.randrange(1, 10))
    return some_text(r)


ODD = ["", None, " ", "007", "-01", "1,234", "NaN", "inf", "1.", ".5", "True", "yes", "Low", "2026-02-30", "2024-02-29", "9223372036854775808", "1e999", "0x10", "1_000", "1 2", "3 ct ", "0", "10", "null", "None", "\u00a01", "1.0", "--1"]


def some_table(r):
    """The text, and what comes out: the rows, or the line with the first wrong cell."""
    names = [name for name in COLUMNS if name != 'a, "b"' or r.random() < 0.7]
    names += r.sample(["more", "N", "", "x y"], r.choice([0, 0, 1, 2]))
    if r.random() < 0.6:
        r.shuffle(names)
    rows = [[some_cell(r, name) for name in names] for _ in range(r.choice([0, 1, 2, 2, 4]))]
    if rows and r.random() < 0.4:
        r.choice(rows)[r.randrange(len(names))] = r.choice(ODD)
    way = r.choice(["minimal", "all", "present", "present"])
    if way != "present":
        # Python writes None like "" here: nothing if quotes stand only where they are needed.
        rows = [[(None if way == "minimal" else "") if cell in (None, "") else cell for cell in row] for row in rows]
    quoting = {"minimal": csv.QUOTE_MINIMAL, "all": csv.QUOTE_ALL, "present": csv.QUOTE_NOTNULL}[way]
    end = r.choice(["\n", "\r\n"])
    out = io.StringIO()
    writer = csv.writer(out, quoting=quoting, lineterminator=end)
    writer.writerow([around(r, name) if name not in COLUMNS or name[0] != "a" else name for name in names])
    wanted, wrong = [], None
    for row in rows:
        if r.random() < 0.1:
            out.write(end)
        # A cell of Python's with a \r alone in it stands in quotes.
        line = len(re.findall(r"\r\n|\n|\r", out.getvalue())) + 1
        writer.writerow(row)
        # A parse gets a cell without its blanks if it has no quotes, and Python writes those only around , " \r and \n.
        given = dict(zip(names, row))
        if way == "minimal":
            given["price"] = (given["price"] or "").strip()
        if way == "minimal" and "maybeMark" in given and not re.search(r'[,"\r\n]', given["maybeMark"] or ""):
            given["maybeMark"] = (given["maybeMark"] or "").strip() or None
        values = {name: kind(given[name]) if name in given else "default, one" for name, kind in COLUMNS.items()}
        if BAD in values.values():
            wrong = wrong or line
        wanted.append(values)
    whole_text = out.getvalue()
    if r.random() < 0.3:
        whole_text = whole_text.removesuffix(end)
    return whole_text, wrong or wanted


def is_right(answer, wanted):
    if isinstance(wanted, int):
        return answer.startswith(f"line {wanted}: ")
    if not answer.startswith("ok "):
        return False
    written = answer[3:]
    header, *rows = csv.reader(io.StringIO(written, newline=""), strict=True)
    if header != list(COLUMNS):
        return False
    rows = list(csv.reader(io.StringIO(written, newline=""), strict=True, quoting=csv.QUOTE_NOTNULL))[1:]
    # What stands in a text is what was read: an end of a line is \n there already.
    kinds = {**COLUMNS, "s": lambda cell: cell or "", "maybeS": lambda cell: cell, "maybeMark": lambda cell: cell, 'a, "b"': lambda cell: cell or ""}
    return [{name: kind(cell) for (name, kind), cell in zip(kinds.items(), row, strict=True)} for row in rows] == wanted


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    tables = [some_table(r) for _ in range(count)]
    wrong = 0
    with own_folder.folder("csv") as folder:
        path = f"{folder}/p.tes"
        open(path, "w").write(PROGRAM)
        open(f"{folder}/in", "w", newline="").write("\0".join(text for text, _ in tables[:FEW]))
        limits = "ulimit -v 4194304 -t 60; exec \"$@\""
        subprocess.run(["sh", "-c", limits, "sh", f"{BUILT}/bin/main.exe", "build", path, "-o", f"{folder}/p"], check=True, preexec_fn=bound())
        runs = {"native": [f"{folder}/p"], "checked": ["env", "TESSERA_CHECK=1", f"{folder}/p"], "evaluator": [f"{BUILT}/test/evaluate.exe", path, f"{folder}/in"]}
        for name, words in runs.items():
            given = "\0".join(text for text, _ in tables).encode()
            done = subprocess.run(["sh", "-c", limits, "sh", *words], input=given, capture_output=True, preexec_fn=bound())
            if done.returncode != 0:
                sys.exit(f"{name}: code {done.returncode}: {done.stderr.decode()[:500]}")
            answers = done.stdout.decode().removesuffix("\n").split("\0")
            these = tables[:FEW] if name == "evaluator" else tables
            if len(answers) != len(these):
                sys.exit(f"{name}: {len(answers)} answers for {len(these)} tables")
            for answer, (table, wanted) in zip(answers, these):
                if not is_right(answer, wanted):
                    wrong += 1
                    if wrong < 6:
                        print(f"{name}: {table!r}\n  wanted {wanted}\n  got    {answer!r}")
    with own_folder.folder("csv") as folder:
        open(f"{folder}/w.tes", "w").write(WIDE)
        subprocess.run(["sh", "-c", limits, "sh", f"{BUILT}/bin/main.exe", "build", f"{folder}/w.tes", "-o", f"{folder}/w"], check=True, preexec_fn=bound())
        done = subprocess.run(["sh", "-c", "ulimit -v 4194304 -t 3; exec \"$0\"", f"{folder}/w"], input=b"", capture_output=True, preexec_fn=bound())
        if done.stdout.strip() != b"true":
            wrong += 1
            print(f"100,000 columns, in at most 3 s: code {done.returncode}, {done.stdout.decode()[:200]!r} {done.stderr.decode()[:200]}")
    good = sum(not isinstance(wanted, int) for _, wanted in tables)
    print(f"tables: {count}, {good} good ones, {count - good} with a wrong cell; {wrong} wrong in 3 ways to run")
    sys.exit(wrong > 0)


main()
