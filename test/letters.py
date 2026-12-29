"""Writes src/letter_tables.ml, the tables that the evaluator uses for upper, lower, isLetter, isUpper and isLower.

python3 test/letters.py FOLDER     with UnicodeData.txt, SpecialCasing.txt and DerivedCoreProperties.txt of unicode.org in it

Native programs use the tables of Rust. These come from Unicode itself, so that the evaluator is a second answer. Take the version that
Rust has (char::UNICODE_VERSION). If a newer Rust has a newer one,
test/against_python.py says that native programs and the evaluator differ.
"""

import itertools
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def rows(name):
    with open(f"{sys.argv[1]}/{name}.txt", encoding="utf-8") as f:
        for line in f:
            line = line.split("#")[0].strip()
            if line:
                yield [part.strip() for part in line.split(";")]


def ranges(wanted):
    """How many characters without the property, how many with it, and so on."""
    marks = bytearray(0x110000)
    for row in rows("DerivedCoreProperties"):
        if row[1] == wanted:
            first, _, last = row[0].partition("..")
            for code in range(int(first, 16), int(last or first, 16) + 1):
                marks[code] = 1
    return [len(list(run)) for _, run in itertools.groupby(marks)][:-1]


def runs(column):
    """Runs of characters whose other form is equally far away: first, last, step, distance."""
    found = []
    for row in rows("UnicodeData"):
        if row[column]:
            code = int(row[0], 16)
            distance = int(row[column], 16) - code
            if found and found[-1][3] == distance:
                first, last, step, _ = found[-1]
                if code - last <= 2 and (first == last or code - last == step):
                    found[-1] = (first, code, code - last, distance)
                    continue
            found.append((code, code, 1, distance))
    return [n for run in found for n in run]


def special(column):
    """A character, how many it becomes, and these."""
    out = []
    for row in rows("SpecialCasing"):
        # A fifth column is a condition: a language, or the sigma at the end of a word, which letters.ml knows.
        if len(row) > 5 and row[4]:
            continue
        new = row[column].split()
        if len(new) > 1:
            out += [int(row[0], 16), len(new), *(int(n, 16) for n in new)]
    return out


def written(name, numbers):
    lines, line = [], " "
    for n in numbers:
        if len(line) + len(str(n)) > 138:
            lines.append(line)
            line = " "
        line += f" {n}"
    return f'let {name} =\n  "' + " \\\n  ".join([*lines, line]).lstrip() + '"\n'


with open(f"{sys.argv[1]}/DerivedCoreProperties.txt") as f:
    version = f.readline().strip("# \n").removesuffix(".txt")
tables = {
    "alphabetic": ranges("Alphabetic"),
    "uppercase": ranges("Uppercase"),
    "lowercase": ranges("Lowercase"),
    "cased": ranges("Cased"),
    "ignorable": ranges("Case_Ignorable"),
    "to_upper": runs(12),
    "to_lower": runs(13),
    "special_upper": special(3),
    "special_lower": special(1),
}
with open(f"{ROOT}/src/letter_tables.ml", "w") as f:
    f.write(f"(* Made by test/letters.py, which says what the numbers mean, from {version} of unicode.org. *)\n\n")
    f.write("\n".join(written(*table) for table in tables.items()))
