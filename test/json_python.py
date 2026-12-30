"""JSON and dates against Python: python3 test/json_python.py SEED COUNT

Reads COUNT random texts, most of them damaged, as a type with a bit of everything, natively, with checked memory and, the first
1500, in the evaluator. What the answer has to be, a value or an error, is worked out here from Python's json module and a description of the type.
Then every day from 1800 to 2199 against datetime. ./check json SEED COUNT; ./check all runs a small one.
"""

import datetime
import json
import os
import random
import re
import subprocess
import sys
import tempfile

from ending import bound

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILT = f"{ROOT}/_build/default"
os.environ["TESSERA_BACKEND"] = f"{ROOT}/backend/target/release"

READER = '''use std.date (Date)
type Level ← Low as "low" < Middle < High as "hi\\"gh é"
type Shape ← Empty | Circle(F64) | Rect(F64, I64) | Deep(Shape)
type Meters ← Meters(F64)
type All ← ⟨n: I64, x: F64, s: String, flag: Bool ← true, level: Level ← Level.Middle, shape: Shape, far: Meters, pair: (I64, String),
  dict: Dict String (Option I64), items: Array All ← [], day: Date, one: Rune, "content-type": Option String, set: Set I64 ← Set.from([])⟩
main(input: String) → String ← join(map(split(input, "\\u0000"), text ↦ f"{line(All.fromJson(text))}\\n{line(All.fromJsonStrict(text))}"), "\\n")
line(read: Result All JsonError) → String ← match read
  Ok(value) → f"ok {toJson(value)}"
  Err(why) → if f"{why}" = "" then "no words" else "error"
'''.replace("\\u0000", "\\0")

DAYS = '''use std.date (Date)
main(input: String) → String ← join(map(lines(input), l ↦ match Date.parse(l)
  Ok(d) → f"{d} {toDays(d)} {weekday(d)} {addDays(d, 1)} {addDays(d, -400)} {d.day}"
  Err(why) → f"{why}"), "\\n")
'''


class Bad(Exception):
    pass


def bad(*_):
    raise Bad


# ---- the type, as Python sees it: each function gives the value as toJson writes it, or raises Bad


class Object(list):
    """The pairs of an object, also doubled ones."""


class Number(str):
    pass


def parse(text):
    try:
        return json.loads(text, object_pairs_hook=Object, parse_int=Number, parse_float=Number, parse_constant=bad)
    except (ValueError, RecursionError):
        raise Bad


def whole(v, strict):
    if not isinstance(v, Number) or not re.fullmatch(r"-?\d+", v) or not -(2**63) <= int(v) < 2**63:
        bad()
    return int(v)


def number(v, strict):
    if not isinstance(v, Number) or abs(float(v)) == float("inf"):
        bad()
    return float(v)


def text(v, strict):
    if not isinstance(v, str) or isinstance(v, Number) or any(0xD800 <= ord(c) < 0xE000 for c in v):
        bad()
    return v


def one(v, strict):
    return v if len(text(v, strict)) == 1 else bad()


def flag(v, strict):
    return v if isinstance(v, bool) else bad()


def day(v, strict):
    text(v, strict)
    if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", v):
        bad()
    try:
        datetime.date.fromisoformat(v)
    except ValueError:
        bad()
    return v


def listed(item):
    return lambda v, strict: [item(x, strict) for x in v] if isinstance(v, list) and not isinstance(v, Object) else bad()


def tupled(*items):
    def go(v, strict):
        if not isinstance(v, list) or isinstance(v, Object) or len(v) != len(items):
            bad()
        return [item(x, strict) for item, x in zip(items, v)]

    return go


def optional(item):
    return lambda v, strict: None if v is None else item(v, strict)


def as_set(v, strict):
    items = listed(whole)(v, strict)
    return items if len(set(items)) == len(items) else bad()


def pairs(v):
    if not isinstance(v, Object) or len(dict(v)) != len(v):
        bad()
    return dict(v)


def as_dict(item):
    return lambda v, strict: {text(name, strict): item(x, strict) for name, x in pairs(v).items()}


def cases(**holds):
    def go(v, strict):
        if isinstance(v, Object):
            if len(v) != 1 or holds.get(v[0][0]) is None:
                bad()
            return {v[0][0]: holds[v[0][0]](v[0][1], strict)}
        return v if text(v, strict) in holds and holds[v] is None else bad()

    return go


def every_text(v):
    """Also what is skipped has to be good JSON, and that means no half characters."""
    if isinstance(v, Object):
        for name, x in v:
            text(name, False)
            every_text(x)
    elif isinstance(v, list):
        for x in v:
            every_text(x)
    elif isinstance(v, str) and not isinstance(v, Number):
        text(v, False)


NEEDED = object()
FEW = 1500


def record(fields):
    def go(v, strict):
        if not isinstance(v, Object):
            bad()
        names = [name for name, _ in v if name in fields]
        if len(set(names)) != len(names) or (strict and len(names) != len(v)):
            bad()
        given = dict(v)
        return {name: read(given[name], strict) if name in given else bad() if other is NEEDED else other for name, (read, other) in fields.items()}

    return go


def level(v, strict):
    return cases(**{"low": None, "Middle": None, 'hi"gh é': None})(v, strict)


def shape(v, strict):
    return cases(Empty=None, Circle=number, Rect=tupled(number, whole), Deep=shape)(v, strict)


def everything(v, strict):
    return record(
        {
            "n": (whole, NEEDED), "x": (number, NEEDED), "s": (text, NEEDED), "flag": (flag, True), "level": (level, "Middle"),
            "shape": (shape, NEEDED), "far": (number, NEEDED), "pair": (tupled(whole, text), NEEDED), "dict": (as_dict(optional(whole)), NEEDED),
            "items": (listed(everything), []), "day": (day, NEEDED), "one": (one, NEEDED), "content-type": (optional(text), None), "set": (as_set, []),
        }
    )(v, strict)


# ---- random texts


def some_text(r):
    return "".join(r.choice(["a", "word", " ", "é", "日", "🙂", '"', "\\", "/", "\n", "\t", "\x01", "\x1f", "\x7f", "{", "]", ","]) for _ in range(r.randrange(6)))


def some_whole(r):
    return r.choice([0, 1, -1, r.randrange(-1000, 1000), 2**63 - 1, -(2**63), 2**53 + 1, r.randrange(-(2**63), 2**63)])


def some_number(r):
    return r.choice([0.0, -0.0, 1.5, 1e300, 5e-324, 1.7976931348623157e308, 3, r.random(), r.uniform(-1e18, 1e18), r.random() * 10 ** r.randrange(-300, 300)])


def some_shape(r):
    return r.choice(["Empty", {"Circle": some_number(r)}, {"Rect": [some_number(r), some_whole(r)]}, {"Deep": "Empty"}, {"Deep": {"Circle": 1}}])


def some_value(r, depth=0):
    v = {
        "n": some_whole(r), "x": some_number(r), "s": some_text(r), "flag": r.random() < 0.5, "level": r.choice(["low", "Middle", 'hi"gh é']),
        "shape": some_shape(r), "far": some_number(r), "pair": [some_whole(r), some_text(r)],
        "dict": {some_text(r): r.choice([None, some_whole(r)]) for _ in range(r.randrange(4))},
        "items": [some_value(r, depth + 1) for _ in range(r.randrange(3))] if depth < 2 else [],
        "day": f"{r.randrange(1, 10000):04}-{r.randrange(1, 13):02}-{r.randrange(1, 29):02}",
        "one": r.choice("aé🙂\n\""), "content-type": r.choice([None, some_text(r)]), "set": r.sample(range(9), r.randrange(4)),
    }
    for name in ["flag", "level", "items", "content-type", "set"]:
        if r.random() < 0.3:
            del v[name]
    if r.random() < 0.15:
        v[r.choice(["more", "n ", some_text(r)])] = r.choice([None, 1.5, [1, {"a": []}], {"b": "\n"}, some_text(r)])
    names = list(v)
    if r.random() < 0.5:
        r.shuffle(names)
    return {name: v[name] for name in names}


ODD = ["1.0", "1e3", "07", "-", "+1", "NaN", "Infinity", "1e999", "null", "true", "9223372036854775808", "-9223372036854775809", '""', "[]", "{}", '"\\ud83d"',
       '"\\ud83d\\ude42"', '"\\udc00\\ud800"', '"\\u00zz"', '"\\x"', "1.", ".5", "1e", "1E+2", "-0", "\u00a0", "\ufeff", "//", ",", ":", '"2026-02-30"', '"2024-02-29"', "\x0b", "]", "}"]


def damaged(r, t):
    for _ in range(r.choice([0, 1, 1, 1, 2])):
        i = r.randrange(len(t) + 1)
        kind = r.randrange(5)
        if kind == 0:
            t = t[:i] + t[i + 1 + r.randrange(3):]
        elif kind == 1:
            t = t[:i] + r.choice(ODD + list('{}[],:" 0e\\')) + t[i:]
        elif kind == 2:
            t = t[: r.randrange(len(t) + 1)]
        else:
            # another value in the place of one
            found = list(re.finditer(r'(?<=[:,\[] )(-?[0-9.e+-]+|"[^"\\]*"|true|false|null|\[\]|\{\})', t))
            if found:
                m = r.choice(found)
                t = t[: m.start()] + r.choice(ODD) + t[m.end():]
    return t.replace("\0", "")


def expected(t, strict):
    try:
        v = parse(t)
        every_text(v)
        return everything(v, strict)
    except Bad:
        return None


def outputs(source, given, few):
    """`few`: less of it, for the evaluator, which is slow."""
    with tempfile.TemporaryDirectory(prefix="tessera-json-") as folder:
        path = f"{folder}/p.tes"
        open(path, "w").write(source)
        open(f"{folder}/in", "w", newline="").write(few)
        limits = "ulimit -v 4194304 -t 60; exec \"$@\""
        subprocess.run(["sh", "-c", limits, "sh", f"{BUILT}/bin/main.exe", "build", path, "-o", f"{folder}/p"], check=True, preexec_fn=bound())
        runs = {"native": [f"{folder}/p"], "checked": ["env", "TESSERA_CHECK=1", f"{folder}/p"], "evaluator": [f"{BUILT}/test/evaluate.exe", path, f"{folder}/in"]}
        for name, words in runs.items():
            done = subprocess.run(["sh", "-c", limits, "sh", *words], input=given.encode(), capture_output=True, preexec_fn=bound())
            if done.returncode != 0:
                sys.exit(f"{name}: code {done.returncode}: {done.stderr.decode()[:500]}")
            yield name, done.stdout.decode()


def same(a, b):
    """1 and 1.0 are not the same here, and 0.0 is not -0.0."""
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    texts = []
    for _ in range(count):
        t = json.dumps(some_value(r), ensure_ascii=r.random() < 0.3, indent=r.choice([None, None, 1]))
        texts.append(damaged(r, t))
    wanted = [expected(t, strict) for t in texts for strict in (False, True)]
    wrong = 0
    for name, out in outputs(READER, "\0".join(texts), "\0".join(texts[:FEW])):
        got = out.split("\n")
        if len(got) != (min(len(texts), FEW) * 2 if name == "evaluator" else len(wanted)):
            sys.exit(f"{name}: {len(got)} lines for {len(texts)} texts")
        for i, (line, want) in enumerate(zip(got, wanted)):
            fine = line == "error" if want is None else line.startswith("ok ") and same(json.loads(line[3:]), want)
            if not fine:
                wrong += 1
                if wrong < 6:
                    print(f"{name}, strict {i % 2 == 1}: {texts[i // 2]!r}\n  wanted {'an error' if want is None else json.dumps(want)}\n  got    {line}")
    good = sum(w is not None for w in wanted)
    print(f"JSON: {len(wanted)} readings, {good} good ones, {len(wanted) - good} errors; {wrong} wrong in 3 ways to run")

    first, last = datetime.date(1800, 1, 1), datetime.date(2199, 12, 31)
    days = [first + datetime.timedelta(n) for n in range((last - first).days + 1)]
    epoch = datetime.date(1970, 1, 1)
    step = datetime.timedelta(1)
    none = [f"{y}-{m:02}-{d:02}" for y in (1900, 2000, 2023, 2024) for m in range(0, 14) for d in range(0, 33)]
    exists = {d.isoformat() for d in days}
    none = [t for t in none if t not in exists]
    want = [f"{d} {(d - epoch).days} {d.isoweekday()} {d + step} {d - 400 * step} {d.day}" for d in days] + [f"there is no day {t}" for t in none]
    texts = [str(d) for d in days] + none
    for name, out in outputs(DAYS, "\n".join(texts), "\n".join(texts[::50])):
        here = want[::50] if name == "evaluator" else want
        got = out.split("\n")
        off = [(a, b) for a, b in zip(got, here) if a != b]
        print(f"dates, {name}: {len(got)} texts, {len(off)} wrong {off[:3] if off else ''}")
        wrong += len(off) + (len(got) != len(here))
    sys.exit(wrong > 0)


main()
