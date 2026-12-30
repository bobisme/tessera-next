"""Compares numbers and letters with Python: native programs and the evaluator, on many random values and all characters.

./check && python3 test/against_python.py [SEED]

Not part of ./check, since it takes a minute. Run it after a change to these functions, and after an update of Rust, which may bring a new
version of Unicode (then see test/letters.py). Python can have an older one: characters that it does not know yet are counted apart.
"""

import collections
import fractions
import math
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import unicodedata

from ending import bound

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILT = f"{ROOT}/_build/default"
SMALL = 1000  # Values in one input: the evaluator copies an array for each item that it adds.

NUMBERS = """
whole(x: F64, f: F64 → I64) → String ← if x < -9223372036854775808.0 ∨ x ≥ 9223372036854775808.0 then "-" else f"{f(x)}"
one(line: String) → String ← match F64.parse(line)
  Err(why) → f"{why}"
  Ok(x) → join([f"{x}", whole(x, floor), whole(x, ceiling), whole(x, round), whole(x, truncate), if x < 0.0 then "-" else f"{sqrt(x)}",
    formatFixed(x, 0), formatFixed(x, 1), formatFixed(x, 2), formatFixed(x, 5), formatFixed(x, 20)], " ")
main(input: String) → String ← join(map(lines(input), x ↦ f"{one(x)}\\n"), "")
"""
PARSE = """
main(input: String) → String ← join(map(split(input, "\\n"), x ↦ match F64.parse(x)
  Ok(value) → f"{value}\\n"
  Err(why) → f"{why}\\n"), "")
"""
RUNES = """
bit(b: Bool) → String ← if b then "1" else "0"
one(r: Rune) → String ←
  text ← String.from([r])
  f"{bit(isLetter(r))}{bit(isUpper(r))}{bit(isLower(r))} {map(toRunes(upper(text)), codePoint)} {map(toRunes(lower(text)), codePoint)}\\n"
main(input: String) → String ← join(map(toRunes(input), one), "")
"""
WORDS = """
main(input: String) → String ← f"{upper(input)}\\n{lower(input)}\\n"
"""
LINES = """
main(input: String) → String ← f"{map(lines(input), x ↦ map(toRunes(x), codePoint))}\\n{map(split(input, "\\n"), x ↦ map(toRunes(x), codePoint))}\\n"
"""


def answers(program, inputs):
    """What the native program and the evaluator say, for all inputs together."""
    with tempfile.TemporaryDirectory(prefix="tessera-python-") as folder:
        path = f"{folder}/p.tes"
        with open(path, "w") as f:
            f.write(program)
        names = []
        for i, text in enumerate(inputs):
            names.append(f"{folder}/{i}")
            with open(names[-1], "wb") as f:
                f.write(text.encode())
        limited = 'ulimit -v 4194304 && ulimit -t 120 && exec "$0" "$@"'
        subprocess.run(["sh", "-c", limited, f"{BUILT}/bin/main.exe", "build", path, "-o", f"{folder}/p"], check=True, preexec_fn=bound(120))
        native = []
        for name in names:
            with open(name, "rb") as f:
                native.append(subprocess.run(["sh", "-c", limited, f"{folder}/p"], stdin=f, capture_output=True, check=True, preexec_fn=bound(120)).stdout)
        evaluated = subprocess.run(["sh", "-c", limited, f"{BUILT}/test/evaluate.exe", path, *names], capture_output=True, check=True, preexec_fn=bound(120))
        if evaluated.stderr:
            sys.exit(evaluated.stderr.decode())
        return b"".join(native).decode(), evaluated.stdout.decode()


bad = 0


def compare(what, count, wanted, program, inputs, same=lambda a, b: a == b):
    global bad
    for how, got in zip(("native", "evaluator"), answers(program, inputs)):
        got = got.removesuffix("\n").split("\n")
        wrong = [(w, g) for w, g in zip(wanted, got) if not same(w, g)] + [("lines", len(wanted), len(got))] * (len(wanted) != len(got))
        bad += len(wrong)
        print(f"{what}, {how}: {count} compared, {len(wrong)} differ", *wrong[:5], sep="\n  " if wrong else "")


def pieces(values, end="\n"):
    return ["".join(f"{v}{end}" for v in values[i : i + SMALL]) for i in range(0, len(values), SMALL)]


def from_bits(bits):
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def some_number():
    kind = random.randrange(8)
    if kind == 0:
        return from_bits(random.getrandbits(64))
    if kind == 1:
        return random.randrange(-(10**6), 10**6) + 0.5
    if kind == 2:
        return random.randrange(-(10**7), 10**7) / 2 ** random.randrange(12)  # halves behind one or more places
    if kind == 3:
        return round(random.uniform(-1000, 1000), random.randrange(6))
    if kind == 4:
        return random.choice((-1, 1)) * random.choice((2.0**52, 2.0**53, 2.0**51)) + random.randrange(-9, 9) / 2
    if kind == 5:
        return near(random.choice((-1, 1)) * 2.0**63, random.randrange(-5, 5))
    if kind == 6:
        return near(random.randrange(-50, 50) / 2, random.randrange(-3, 4))
    return from_bits(random.getrandbits(52) >> random.randrange(52)) * random.choice((-1, 1))


def near(x, steps):
    for _ in range(abs(steps)):
        x = math.nextafter(x, math.copysign(math.inf, steps))
    return x


EDGES = [0.0, -0.0, 0.5, -0.5, 1.5, 2.5, -2.5, 124.25, 0.49999999999999994, 5e-324, -5e-324, 2.2250738585072014e-308, 1.7976931348623157e308]


def described(x):
    fits = -(2**63) <= x < 2**63
    whole = [str(f(x)) if fits else "-" for f in (math.floor, math.ceil, round, math.trunc)]
    return [x, *whole, "-" if x < 0 else math.sqrt(x), *(f"{x:.{places}f}" for places in (0, 1, 2, 5, 20))]


def same_numbers(wanted, got):
    got = got.split(" ")
    exact = lambda a, b: a == b if isinstance(a, str) else struct.pack("<d", a) == struct.pack("<d", float(b))
    return len(got) == len(wanted) and all(exact(w, g) for w, g in zip(wanted, got))


def written(kind):
    """The text of a number, or something close to one."""
    digits = lambda most: "".join(random.choices("0123456789", k=random.randint(1, most)))
    if kind == 0:  # right between two numbers next to each other, or a little beside
        x = abs(from_bits(random.getrandbits(62)))
        if random.random() < 0.3:
            x = from_bits(random.getrandbits(53))
        middle = (fractions.Fraction(x) + fractions.Fraction(near(x, 1))) / 2
        places = middle.denominator.bit_length() - 1
        text = str(middle.numerator * 5**places).rjust(places + 1, "0")
        text = text[: len(text) - places] + ("." + text[len(text) - places :] if places else "")
        return text + random.choice(("", "", "0001" if places else ".0001"))
    if kind == 1:
        return repr(some_number())
    if kind == 2:
        return random.choice(("", "-", "+")) + digits(30) + random.choice(("", "." + digits(30))) + random.choice(("", f"e{random.choice(('', '-', '+'))}{digits(3)}"))
    if kind == 3:
        return "".join(random.choices("0123456789+-.eE_ xinfa٣", k=random.randrange(7)))
    text = repr(some_number())
    at = random.randrange(len(text) + 1)
    return text[:at] + random.choice(("", ".", "e", "-", " ", "_", "0", "\t", "+", "\r")) + text[at + random.randrange(2) :]


NUMBER = re.compile(r"[+-]?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?")


def parsed(text):
    if not NUMBER.fullmatch(text):
        return "NotANumber"
    x = float(text)
    return "TooLarge" if math.isinf(x) else x


def same_parsed(wanted, got):
    return wanted == got if isinstance(wanted, str) or got[0] in "NT" else struct.pack("<d", wanted) == struct.pack("<d", float(got))


def numbers():
    values = EDGES + [some_number() for _ in range(120_000)]
    values = [x for x in values if math.isfinite(x)]
    compare("numbers", len(values), [described(x) for x in values], NUMBERS, pieces([repr(x) for x in values]), same_numbers)
    texts = ["", "1", "+1", ".5", "5.", "1e5", "1E5", "1e", "1e+", "inf", "nan", "-", "0x10", "1e400", "-1e400", "1e-400", "-0", "1.7976931348623158e308", "1.7976931348623159e308"]
    texts += ["1" + "0" * 5000, "0." + "0" * 5000 + "1", "1" + "0" * 400 + "e-400", "1e99999999999999999999", "0e99999999999999999999", "1e-99999999999999999999"]
    texts += [written(random.choice((0, 1, 2, 2, 3, 4))) for _ in range(120_000)]
    inputs = ["\n".join(texts[i : i + SMALL]) for i in range(0, len(texts), SMALL)]
    print(f"  {sum(isinstance(parsed(t), str) for t in texts)} of the texts are no number or too large")
    compare("F64.parse", len(texts), [parsed(t) for t in texts], PARSE, inputs, same_parsed)


def letters():
    all_of_them = [chr(code) for code in range(0x110000) if not 0xD800 <= code < 0xE000]
    native, evaluated = answers(RUNES, pieces(all_of_them, end=""))
    global bad
    differ = sum(a != b for a, b in zip(native.split("\n"), evaluated.split("\n"))) + (native.count("\n") != evaluated.count("\n"))
    print(f"characters, native and evaluator: {len(all_of_them)} compared, {differ} differ")
    bad += differ
    found = collections.defaultdict(list)
    show = lambda text: str([ord(c) for c in text]).replace("'", "")
    for c, line in zip(all_of_them, native.split("\n")):
        flags, _, forms = line.partition(" ")
        new = " (not in this Python's Unicode)" if unicodedata.category(c) == "Cn" else ""
        if forms != f"{show(c.upper())} {show(c.lower())}":
            found["upper or lower" + new].append(c)
        for name, flag, wanted in zip(("isLetter", "isUpper", "isLower"), flags, (c.isalpha(), c.isupper(), c.islower())):
            if flag != str(int(wanted)):
                found[name + new + (f", category {unicodedata.category(c)}" if name == "isLetter" and not new else "")].append(c)
    print(f"characters against Python with Unicode {unicodedata.unidata_version}:")
    for name, those in sorted(found.items()):
        print(f"  {name}: {len(those)} differ, such as {' '.join(f'U+{ord(c):04X}' for c in those[:8])}")
    known = [c for c in all_of_them if unicodedata.category(c) != "Cn" and c not in found["upper or lower"]]
    odd = "ΣΣΣσςßŉİıǅﬁΐ'.:­\u0301\u0345ʰ Aaé日0-"
    texts = ["".join(random.choice(odd) if random.random() < 0.7 else random.choice(known) for _ in range(random.randrange(12))) for _ in range(120_000)]
    texts = [t.replace("\n", "").replace("\r", "") for t in texts]
    inputs = ["\n".join(texts[i : i + SMALL]) for i in range(0, len(texts), SMALL)]
    wanted = "\n".join(f"{t.upper()}\n{t.lower()}" for t in inputs).split("\n")
    compare("upper and lower of words", len(texts), wanted, WORDS, inputs)


def line_ends():
    texts = ["".join(random.choices("\r\n\r\nab", k=random.randrange(9))) for _ in range(5_000)]

    def as_rust(text):
        parts = text.split("\n")
        ended = [p.removesuffix("\r") for p in parts[:-1]]
        return ended + ([parts[-1]] if parts[-1] else [])

    show = lambda parts: str([[ord(c) for c in p] for p in parts])
    wanted = [show(way) for t in texts for way in (as_rust(t), t.split("\n"))]
    compare("lines and split", len(texts), wanted, LINES, texts)


random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
numbers()
letters()
line_ends()
sys.exit(1 if bad else 0)
