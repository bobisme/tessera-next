#!/usr/bin/env python3
"""Random tables and random queries, answered by query and by SQLite, compared as rows.

  judge.py QUERY [--seed N] [--count N] [--only joins|groups|expressions|basic]...

QUERY is the built program. Started by hand and at landings, not in the suite. What query says is
"not built yet" is counted, not wrong. A seed that is printed gives the same table and query again.
"""
import argparse
import collections
import json
import math
import os
import random
import sqlite3
import subprocess
import sys
import tempfile

TEXTS = ["Oslo", "Bergen", "oslo", "a,b", 'say "x"', "it's", "50%", "a_b", "Åse", "", "x y", "10", "z"]
KINDS = ["whole", "real", "text"]
# Not 1.5e308: SQLite reads that one step too small.
WIDE = {"whole": [2**63 - 1, -2**63, 2**53, 2**53 + 1, 3037000500, 1], "real": [1e308, -1.25e308, 5e-324, 1e-200, 0.1]}


class Table:
    def __init__(self, r, name, rows, wide):
        self.wide = wide
        self.name = name
        self.columns = [("id", "whole")] + [(f"{name[0]}{k[0]}", k) for k in KINDS]
        self.rows = [[self.cell(r, k, wide) for _, k in self.columns] for _ in range(rows)]

    @staticmethod
    def cell(r, kind, wide):
        if r.random() < 0.15:
            return None
        if wide and kind in WIDE and r.random() < 0.4:
            return r.choice(WIDE[kind])
        if kind == "whole":
            return r.choice([r.randint(-5, 5), r.randint(-5, 5), r.randint(-10**6, 10**6)])
        if kind == "real":
            return r.randint(-40, 40) / 4
        # an empty text in a file is null
        return r.choice(TEXTS) or None

    def settled(self):
        """What the program takes a column for: a text column in which only 10 stands has whole numbers."""
        found = [{row[i] for row in self.rows} - {None} for i in range(len(self.columns))]
        return [(n, "whole" if values == {"10"} else k) for (n, k), values in zip(self.columns, found)]


def quoted(value):
    if value is None:
        return ""
    text = repr(value) if isinstance(value, float) else str(value)
    return '"' + text.replace('"', '""') + '"' if any(c in text for c in ',"\n') else text


class Maker:
    def __init__(self, r, parts):
        self.r, self.parts, self.columns, self.wide = r, parts, [], False

    def has(self, part, chance):
        return part in self.parts and self.r.random() < chance

    def column(self, kind):
        found = [n for n, k in self.columns if k == kind]
        return self.r.choice(found) if found else self.constant(kind)

    def constant(self, kind):
        r = self.r
        if r.random() < 0.07:
            return "null"
        if self.wide and kind in WIDE and r.random() < 0.3:
            return repr(r.choice(WIDE[kind]))
        if kind == "whole":
            return str(r.randint(-6, 6))
        if kind == "real":
            return repr(r.randint(-40, 40) / 4)
        return "'" + r.choice(TEXTS).replace("'", "''") + "'"

    def mixed(self, depth):
        """A whole number or an F64: ours is always an F64, SQLite says which one it was. After the cast both are the same."""
        inner = lambda: self.value(self.r.choice(["whole", "real"]), depth)
        return self.r.choice([f"cast(coalesce({inner()}, {inner()}) as real)",
                              f"cast(case when {self.truth(0)} then {inner()} else {inner()} end as real)"])

    def value(self, kind, depth=2):
        r = self.r
        if depth == 0 or r.random() < 0.35:
            return self.column(kind) if r.random() < 0.7 else self.constant(kind)
        inner = lambda k: self.value(k, depth - 1)
        if self.has("expressions", 0.6):
            made = r.randrange(5)
            if made == 0:
                other = f" else {inner(kind)}" if r.random() < 0.7 else ""
                return f"case when {self.truth(depth - 1)} then {inner(kind)} when {self.truth(depth - 1)} then {inner(kind)}{other} end"
            if made == 1:
                return f"coalesce({inner(kind)}, {inner(kind)})"
            if made == 2:
                return f"nullif({inner(kind)}, {inner(kind)})"
            if made == 3:
                k = r.choice(["whole", "real"])
                return f"case {inner(k)} when {self.constant(k)} then {inner(kind)} else {inner(kind)} end"
            whole = lambda: self.value("whole", 0)
            if kind == "text":
                return r.choice([f"substr({inner('text')}, {r.randint(-4, 5)}, {r.randint(-3, 5)})", f"substr({inner('text')}, {whole()})",
                                 f"trim({inner('text')}, {self.constant('text')})", f"({inner('text')} || {inner('whole')})",
                                 f"replace({inner('text')}, {self.constant('text')}, {inner('text')})",
                                 f"lower({inner('text')})", f"upper({inner('text')})", f"trim({inner('text')})",
                                 f"({inner('text')} || {inner('text')})",
                                 f"substr({inner('text')}, {r.randint(1, 4)}, {r.randint(0, 3)})",
                                 f"replace({inner('text')}, 'o', '0')", f"cast({inner('whole')} as text)"])
            if kind == "whole":
                return r.choice([f"cast(cast({inner('whole')} as text) as integer)", f"cast(' {r.choice(['', '-', '+'])}{r.choice(['7', '012', '3.9'])} ' as integer)",
                                 f"length({inner('text')})", f"abs({inner('whole')})", f"cast({inner('real')} as integer)"])
            return r.choice([self.mixed(depth - 1), f"round({inner('real')}, {r.randint(-1, 5)})", f"round({inner('whole')})",
                             f"round({inner('real')} / {r.choice(['8', '16.0', '3', '7.0'])}, {r.randint(0, 6)})", f"abs({inner('real')})", f"round({inner('real')})", f"cast({inner('whole')} as real)"])
        if kind == "text":
            return self.column("text")
        if kind == "whole":
            return f"({inner('whole')} {r.choice('+-*/%')} {inner('whole')})"
        a, b = r.choice([("real", "real"), ("whole", "real"), ("real", "whole")])
        return f"({inner(a)} {r.choice('+-*/')} {inner(b)})"

    def truth(self, depth=2):
        r = self.r
        if depth > 0 and r.random() < 0.45:
            if r.random() < 0.25:
                return f"not ({self.truth(depth - 1)})"
            return f"({self.truth(depth - 1)} {r.choice(['and', 'or'])} {self.truth(depth - 1)})"
        kind = r.choice(KINDS)
        no = r.choice(["", "", "not "])
        if self.has("expressions", 0.5):
            made = r.randrange(3)
            if made == 0:
                pattern = r.choice(["%o%", "o%", "_s%", "%", "a_b", "%\"", "", "OSLO", "%%b", "50%"])
                pattern = self.value("text", 1) if r.random() < 0.3 else f"'{pattern}'"
                return f"{self.value('text', 1)} {no}like {pattern}"
            if made == 1:
                return f"{self.value(kind, 1)} {no}between {self.value(kind, r.choice([0, 1]))} and {self.value(kind, 0)}"
            options = ", ".join(self.value(kind, 0) if r.random() < 0.3 else self.constant(kind) for _ in range(r.randint(1, 4)))
            return f"{self.value(kind, 1)} {no}in ({options})"
        if r.random() < 0.2:
            return f"{self.value(kind, 1)} is {no}null"
        other = kind if kind == "text" else r.choice(["whole", "real"])
        return f"{self.value(kind, 1)} {r.choice(['=', '<>', '!=', '<', '<=', '>', '>='])} {self.value(other, 1)}"

    def aggregate(self):
        r = self.r
        kind = r.choice(["whole", "real"])
        distinct = r.choice(["", "", "distinct "])
        return r.choice(["count(*)", f"count({distinct}{self.value(r.choice(KINDS), 1)})",
                         f"sum({distinct}{self.value(kind, 1)})", f"avg({distinct}{self.value(kind, 1)})",
                         f"min({distinct}{self.value(r.choice(KINDS), 1)})", f"max({distinct}{self.value(r.choice(KINDS), 1)})"])

    def of_group(self, keys):
        """A value for a whole group: an aggregate, or something made of aggregates and keys."""
        r = self.r
        if r.random() < 0.6:
            return self.aggregate()
        parts = [f"count({self.column(r.choice(KINDS))})", f"sum({self.column('whole')})", f"avg({self.column('real')})",
                 f"max({self.column('whole')})", str(r.randint(-3, 3))] + [k for k, kind in keys if kind != "text"]
        made = f"({r.choice(parts[:4])} {r.choice('+-*/')} {r.choice(parts)})"
        if r.random() < 0.3:
            return f"{made} {r.choice(['<', '>=', '=', '<>'])} {r.choice(parts)}"
        if self.has("expressions", 0.4):
            a, b, whole = r.choice(parts), r.choice(parts), f"sum({self.column('whole')})"
            text = f"{r.choice(['min', 'max'])}({self.column('text')})"
            return r.choice([f"case when {a} > {b} then {whole} else count(*) end", f"coalesce({whole}, count(*))",
                             f"{text} like '%o%'", f"{a} not between {b} and {r.choice(parts)}", f"{whole} in (1, null, count(*))",
                             f"coalesce({text}, 'none')", f"nullif({whole}, count(*))", f"length({text})"])
        return f"-{made}" if r.random() < 0.1 else made

    def having(self, keys):
        r = self.r
        one = lambda: r.choice(["count(*) > 1", "min(a.id) is not null", "sum(a.id) > 0", "max(a.id) < 5",
                                f"count(distinct {self.column(r.choice(KINDS))}) {r.choice(['=', '<', '>='])} {r.randint(0, 3)}",
                                f"max({self.column('text')}) >= min({self.column('text')})",
                                *[f"{k} is not null" for k, _ in keys]])
        return one() if r.random() < 0.6 else f"{r.choice(['', 'not '])}({one()} {r.choice(['and', 'or'])} {one()})"


def query(r, parts, tables):
    m = Maker(r, parts)
    m.wide = tables[0].wide
    first = tables[0]
    source = f"{first.name} a"
    m.columns = [(f"a.{n}", k) for n, k in first.settled()]
    if m.has("joins", 0.8):
        merged = 0
        for alias in "bc"[:r.choice([1, 1, 2])]:
            table = r.choice(tables)  # also one that stands there already
            new = [(f"{alias}.{n}", k) for n, k in table.settled()]
            way = r.choice(["join", "inner join", "left join", "left outer join", "cross join", ","])
            if "join" in way and way != "cross join":
                kind = r.choice([k for _, k in new])
                right = r.choice([n for n, k in new if k == kind])
                left = m.column(kind if kind == "text" else r.choice(["whole", "real"]))
                m.columns += new
                extra = f" {r.choice(['and', 'and', 'or'])} {m.truth(1)}" if r.random() < 0.3 else ""
                # With two columns `id` on its left side we refuse it, and SQLite takes the first one.
                using = r.random() < 0.25 and merged == len(m.columns) // 4 - 2
                merged += using
                source += f" {way} {table.name} {alias} " + (f"using ({r.choice(['id', 'ID'])})" if using else f"on {left} = {right}{extra}")
            else:
                m.columns += new
                source += f"{'' if way == ',' else ' '}{way} {table.name} {alias}"
        if merged and merged == len(m.columns) // 4 - 1:
            # `id` alone is that of a. b.id and c.id are still there.
            m.columns.append(("id", "whole"))
    if source == f"{first.name} a" and r.random() < 0.3:
        m.columns = [(n[2:], k) for n, k in m.columns]
    where = f" where {m.truth()}" if r.random() < 0.6 else ""
    if ("," in source or "cross" in source) and r.random() < 0.4:
        # Joined by what stands behind where: that goes another way through the program.
        k = r.choice(KINDS)
        left = [n for n, kind in first.settled() if kind == k]
        right = [n for n, kind in m.columns if kind == k and n[:2] in ("b.", "c.")]
        if left and right:
            where = f" where a.{r.choice(left)} = {r.choice(right)}" + (f" and ({where[7:]})" if where else "")
    grouping, keys = "", None
    if m.has("groups", 0.75):
        keys = [(m.value(kind, r.choice([0, 0, 1])), kind) for kind in r.choices(KINDS, k=r.randint(0, 2))]
        # a number or null alone would mean something else there
        keys = [k for k in keys if any(k[0].count(n) for n, _ in m.columns)]
        items = [k for k, _ in keys if r.random() < 0.8] + [m.of_group(keys) for _ in range(r.randint(0 if keys else 1, 3))]
        items = items or [keys[0][0]]
        r.shuffle(items)
        distinct = r.choice(["", "", "", "distinct "])
    else:
        items = [m.value(r.choice(KINDS)) if r.random() < 0.9 else m.truth(1) for _ in range(r.randint(1, 4))]
        if r.random() < 0.15:
            items = [r.choice(["*", "*", "a.*", "b.*"])] if " b " in source else ["*"]
        distinct = "distinct " if m.has("groups", 0.5) else ""
    written, names, hidden = list(items), [], []
    if not items[0].endswith("*"):
        for i, item in enumerate(items):
            if r.random() < 0.4:
                # also names that columns have
                name = r.choice(["id", "sw", "st", "x", "total", '"a b"'])
                if name not in names:
                    names.append(name)
                    written[i] += r.choice([" as ", " "]) + name
        # What is not selected; select distinct can be ordered only by what is.
        hidden = names + items + ([] if distinct else [m.value(r.choice(KINDS), 1)] if keys is None
                                  else [m.of_group(keys)] + [k for k, _ in keys])
        if keys:
            # A key by itself, by its number, or by its name if no column has the same.
            columns = {n.split(".")[-1] for n, _ in m.columns}
            by = []
            for k, _ in keys:
                ways = [k]
                if k in items:
                    ways.append(str(items.index(k) + 1))
                    name = written[items.index(k)][len(k):].removeprefix(" as").strip()
                    if name and name not in columns:
                        ways.append(name)
                by.append(r.choice(ways))
            grouping = " group by " + ", ".join(by)
        if keys is not None and r.random() < 0.4:
            condition = m.having(keys)
            columns = {n.split(".")[-1] for n, _ in m.columns}
            free = [n for n in names if n not in columns]
            if free and r.random() < 0.5:
                condition += f" and {r.choice(free)} is not null"
            grouping += f" having {condition}"
        # A constant there would be the number of a column, and an unqualified name one behind `as`.
        hidden = [h for h in hidden if h in names or "a." in h or "count(*)" in h]
    text = f"select {distinct}{', '.join(written)} from {source}{where}{grouping}"
    ordered = not items[0].endswith("*") and r.random() < 0.6
    if ordered:
        # By all columns, so that only equal rows can change places.
        numbers = list(range(1, len(items) + 1))
        r.shuffle(numbers)
        first = r.sample(hidden, min(len(hidden), r.choice([0, 0, 1, 2])))
        numbers = first + numbers
        text += " order by " + ", ".join(f"{n}{r.choice(['', ' asc', ' desc'])}" for n in numbers)
        if r.random() < 0.5:
            text += f" limit {r.randint(0, 6)}" + (f" offset {r.randint(0, 3)}" if r.random() < 0.4 else "")
    return text + r.choice([""] * 5 + [";"]), ordered


def cells(text):
    """The rows of a CSV text: None for an empty cell, and "" for one in quotes."""
    rows, row, i = [], [], 0
    while True:
        if text[i:i + 1] == '"':
            cell, i = "", i + 1
            while True:
                end = text.index('"', i)
                cell += text[i:end]
                i = end + 1
                if text[i:i + 1] != '"':
                    break
                cell, i = cell + '"', i + 1
        else:
            end = i
            while end < len(text) and text[end] not in ",\n":
                end += 1
            cell, i = text[i:end] or None, end
        row.append(cell)
        if text[i:i + 1] != ",":
            rows.append(row)
            row = []
            if i >= len(text) - 1:
                return rows
        i += 1


class Bare(str):
    """What stands in JSON without quotes: a number, true or false."""


def objects(text):
    """The same of JSON, or None if the answer has no rows, and so no names."""
    pairs = json.loads(text, object_pairs_hook=list, parse_int=Bare, parse_float=Bare)
    cell = lambda v: Bare(str(v).lower()) if isinstance(v, bool) else v
    return [[name for name, _ in pairs[0]], *([cell(v) for _, v in row] for row in pairs)] if pairs else None


def same(ours, theirs, is_json=False):
    if is_json and ours is not None and isinstance(ours, Bare) == isinstance(theirs, str):
        return False
    if ours is None or theirs is None:
        return ours is theirs
    if isinstance(theirs, str):
        return ours == theirs
    if ours in ("true", "false"):
        return theirs == (ours == "true")
    try:
        if isinstance(theirs, int):
            return "." not in ours and int(ours) == theirs
        return ("." in ours or "e" in ours) and math.isclose(float(ours), theirs, rel_tol=1e-12, abs_tol=1e-12)
    except ValueError:
        return False


def key(row):
    return [(0, "") if v is None else (1, f"{float(v):.6g}", v) if isinstance(v, (int, float)) else (2, v) for v in row]


def typed(row, like):
    """Our cells as values, only to bring both answers into one order."""
    made = []
    for cell, kind in zip(row, like):
        try:
            made.append(cell if cell is None or kind is str else int(cell) if kind is int else float(cell) + 0.0)
        except ValueError:
            made.append({"true": 1, "false": 0}.get(cell, cell))
    return made


def equal(ours, theirs, ordered, is_json):
    if len(ours) != len(theirs) or any(len(a) != len(b) for a, b in zip(ours, theirs)):
        return False
    if not ordered and theirs:
        found = [{type(r[i]) for r in theirs} - {type(None)} for i in range(len(theirs[0]))]
        kinds = [str if one <= {str} else int if one == {int} else float for one in found]
        ours = sorted(ours, key=lambda row: key(typed(row, kinds)))
        theirs = sorted(theirs, key=lambda row: key([v if v is None or isinstance(v, str) else v if k is int else float(v) + 0.0 for v, k in zip(row, kinds)]))
    return all(same(a, b, is_json) for x, y in zip(ours, theirs) for a, b in zip(x, y))


def main():
    options = argparse.ArgumentParser()
    options.add_argument("program")
    options.add_argument("--seed", type=int, default=random.randrange(10**6))
    options.add_argument("--count", type=int, default=300)
    options.add_argument("--only", action="append", choices=["basic", "joins", "groups", "expressions"])
    o = options.parse_args()
    program = os.path.abspath(o.program)
    parts = set(o.only or ["joins", "groups", "expressions"]) - {"basic"}
    counts, wrong = collections.Counter(), 0
    print(f"seeds {o.seed} to {o.seed + o.count - 1}")
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(o.seed, o.seed + o.count):
            r = random.Random(seed)
            wide = r.random() < 0.1
            tables = [Table(r, name, r.choice([0, 1, 5, 12, 12]), wide) for name in ("sales", "towns", "people")]
            db = sqlite3.connect(":memory:")
            # On purpose not as SQLite: these know all letters.
            db.create_function("lower", 1, lambda v: v if v is None else str(v).lower())
            db.create_function("upper", 1, lambda v: v if v is None else str(v).upper())
            files = []
            for t in tables:
                sql = {"whole": "integer", "real": "real", "text": "text"}
                db.execute(f"create table {t.name} ({', '.join(f'{n} {sql[k]}' for n, k in t.settled())})")
                db.executemany(f"insert into {t.name} values (?, ?, ?, ?)", t.rows)
                path = os.path.join(folder, f"{t.name}.csv")
                with open(path, "w", newline=r.choice(["\n", "\n", "\r\n"])) as f:
                    f.write("\n".join([",".join(n for n, _ in t.columns)] + [",".join(map(quoted, row)) for row in t.rows]) + "\n")
                files.append(path)
            text, ordered = query(r, parts, tables)
            try:
                found = db.execute(text)
                names = [column[0] for column in found.description]
                theirs = [list(row) for row in found]
            except sqlite3.Error as why:
                counts[f"SQLite: {why}"] += 1
                continue
            is_json = "expressions" in parts and r.random() < 0.3
            done = subprocess.run([program, *["--json"][:is_json], text, *files], capture_output=True, text=True)
            if done.returncode != 0:
                why = done.stderr.strip().split("\n")[0]
                if "not built yet" in why:
                    counts["not built yet"] += 1
                elif "is too large" in why and (wide or "*" in text or "sum" in text or "/ 0." in text):
                    counts["does not fit"] += 1
                elif wide and "has too many digits" in why:
                    counts["does not fit"] += 1
                elif is_json and "two columns are called" in why and len(set(names)) < len(names):
                    counts["two names in JSON"] += 1
                else:
                    wrong += 1
                    print(f"\nseed {seed}: {text}\n{done.stderr.strip()}")
                continue
            head, *ours = (objects(done.stdout) or [names]) if is_json else cells(done.stdout)
            if [name or "" for name in head] != names:
                wrong += 1
                print(f"\nseed {seed}: {text}\n  query:  {head}\n  SQLite: {names}")
            elif equal(ours, theirs, ordered, is_json):
                counts["same"] += 1
                counts["same, with rows"] += bool(theirs)
            else:
                wrong += 1
                print(f"\nseed {seed}: {text}\n  query:  {ours[:8]}\n  SQLite: {theirs[:8]}")
    print(f"{wrong} wrong;", ", ".join(f"{n} {what}" for what, n in counts.most_common()))
    if counts["same, with rows"] * 5 < o.count - counts["not built yet"] or not counts["same"]:
        print("too few answers with rows were compared, so this says nothing")
        wrong += 1
    sys.exit(wrong > 0)


main()
