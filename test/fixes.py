"""tessera check --fix on programs that were good: python3 test/fixes.py SEED COUNT, or ./check fixes SEED COUNT

Each round takes a package of programs/ and breaks it in one to six places, in the ways that --fix repairs: a case loses its type, ∧ becomes &&, a function that is neither
pub nor main loses an effect, the errors of a Result become _, and cases move beside ensures. Then:
- --fix must not leave more mistakes than there were, except where the file could not be read before;
- its exit code is that of check afterwards, and what --json marks is what it does;
- lists of errors have to be complete, whatever the order of the functions that call each other;
- if the program is good again, it has to be the old text, but for a case that is as good without its type.
"""

import collections
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = f"{ROOT}/_build/default/bin/main.exe"
PACKAGES = ["stock", "site", "linkcheck", "tstat", "foldiff", "money", "hotspots", "planted"]
MESSAGE = re.compile(r"^\S+\.tes:\d+:\d+: .*$", re.M)
EFFECT = r"(?:args|env|stdin|stdout|stderr|fs\.read|fs\.write|fs\.remove|process|net|time|random|task)"


def decided(text, at):
    """In the signature of a pub function or of main? Those are for somebody to decide."""
    heads = re.findall(r"^(pub \w|main\(|\w)", text[: at + 1], re.M)
    return bool(heads) and len(heads[-1]) > 1


def ways(text):
    """(kind, from, until, what stands there then)"""
    for m in re.finditer(r"(?<![\w.])([A-Z]\w*)\.([A-Z]\w*)", text):
        yield "case", m.start(), m.end(), m[2]
    for m in re.finditer(r" ∧ ", text):
        yield "and", m.start(), m.end(), " && "
    for m in re.finditer(rf"\n  uses {EFFECT}(?:, {EFFECT})*(?=\n)", text):
        if not decided(text, m.start()):
            yield "uses", m.start(), m.end(), ""
    for m in re.finditer(rf"(?<=uses ){EFFECT}, ", text):
        if not decided(text, m.start()):
            yield "one effect", m.start(), m.end(), ""
    for m in re.finditer(r"^\w[^\n]*→ Result (?:\w+|\([^()\n]*\)) (\w+|\([^()\n]*\))(?=\n| ←)", text, re.M):
        yield "errors", m.start(1), m.end(1), "_"
    for m in re.finditer(r"\n( +)ensures\n +(?=Some|None|Ok|Err)", text):
        yield "ensures", m.start(), m.end(), f"\n{m[1]}ensures "


def check(own, *words):
    r = subprocess.run([EXE, "check", *words], cwd=own, capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout, r.stderr


def plain(text):
    """Without the types in front of cases, and without what fmt does about the length of a line then; the effects of a signature in one order."""
    text = re.sub(r"(?<![\w.])[A-Z]\w*\.(?=[A-Z])", "", text)
    text = re.sub(rf"uses {EFFECT}(?:, {EFFECT})*", lambda m: "uses " + ", ".join(sorted(m[0][5:].split(", "))), text)
    return re.sub(r"\s+", "", text)


def one(into, package, count):
    shutil.copytree(f"{ROOT}/programs", into, ignore=lambda d, names: [n for n in names if n == "_build" or (d == f"{ROOT}/programs" and n not in (package, "markdown", "money"))])
    own = f"{into}/{package}"
    main = "src/main.tes" if os.path.exists(f"{own}/src/main.tes") else "src/lib.tes"
    paths = [f"{own}/src/{name}" for name in sorted(os.listdir(f"{own}/src")) if name.endswith(".tes")]
    old = {path: open(path).read() for path in paths}
    new, done, wrong = dict(old), [], []
    for _ in range(count):
        path = random.choice(paths)
        all_ways = list(ways(new[path]))
        if all_ways:
            kind = random.choice(sorted({way[0] for way in all_ways}))
            _, a, b, put = random.choice([way for way in all_ways if way[0] == kind])
            done.append(f"{os.path.basename(path)}:{new[path].count(chr(10), 0, a) + 1} {kind} {new[path][a:b].strip()}")
            new[path] = new[path][:a] + put + new[path][b:]
    for path in paths:
        with open(path, "w") as out:
            out.write(new[path])
    code, _, said = check(own, main)
    if code == 0:
        return "good all the same", done, wrong
    before = MESSAGE.findall(said)
    listed = json.loads(check(own, main, "--json")[1])
    marked = any(place.get("repair", {}).get("fix") for one in listed["mistakes"] for place in one["places"])
    fixed, out, err = check(own, main, "--fix")
    code, _, said = check(own, main)
    left = MESSAGE.findall(said)
    if fixed != code:
        wrong.append(f"--fix ends with {fixed}, and check then with {code}")
    if len(left) > len(before) and "seen only now" not in err:
        wrong.append("more mistakes than before: " + "\n".join(left))
    if marked != (": written\n" in out):
        wrong.append(f"--json marks {'a' if marked else 'no'} repair, and --fix says {out}")
    if code != 0:
        return "not good", done, wrong
    now = {path: open(path).read() for path in paths}
    if any(plain(now[path]) != plain(old[path]) for path in paths):
        wrong.append("another program: " + ", ".join(os.path.basename(path) for path in paths if plain(now[path]) != plain(old[path])))
    return "as it was" if now == old else "good", done, wrong


def lists(path):
    """Functions with a _ for their errors that call each other in any order, and what each of them can really give."""
    count, kinds = random.randint(2, 7), ["String", "E", "F"]
    makes = [set(random.sample(kinds, random.choice([0, 1, 1, 2]))) for _ in range(count)]
    calls = [set(random.sample(range(count), random.choice([0, 1, 1, 2]))) - {i} for i in range(count)]
    fixed = [random.random() < 0.3 for _ in range(count)]
    gives = [set(one) for one in makes]
    while True:
        more = [gives[i].union(*(gives[k] for k in calls[i])) for i in range(count)]
        if more == gives:
            break
        gives = more
    broken = {i for i in range(count) if random.random() < 0.1}
    unknown = {i for i in broken if not (fixed[i] and gives[i])}
    while more := {i for i in range(count) if calls[i] & unknown and not (fixed[i] and gives[i])} - unknown:
        unknown |= more
    value = {"String": '"no"', "E": "E.A", "F": "F.C"}
    text = "type E ← A | B\ntype F ← C | D\n"
    for i in range(count):
        listed = sorted(gives[i])
        said = "_" if not (fixed[i] and listed) else listed[0] if len(listed) == 1 else "(" + " | ".join(listed) + ")"
        body = f'  b ← n + "x"\n' if i in broken else ""
        body += "".join(f"  guard n ≠ {k} else Err({value[one]})\n" for k, one in enumerate(sorted(makes[i])))
        body += "".join(f"  a{k} ← f{k}(n - 1)?\n" for k in sorted(calls[i]))
        text += f"f{i}(n: I64) → Result I64 {said} ←\n{body}  Ok({' + '.join(['n', *(f'a{k}' for k in sorted(calls[i]))])})\n"
    with open(path, "w") as out:
        out.write(text)
    folder, name = os.path.split(path)
    check(folder, name, "--fix")
    now = open(path).read()
    wrong = []
    for i in range(count):
        said = re.search(rf"^f{i}\(n: I64\) → Result I64 (.*) ←$", now, re.M)[1]
        # One that never fails keeps its _: its caller can take it for any type. And a list stays unwritten if it would hide the mistake in another function.
        if i in unknown:
            if said != "_":
                wrong.append(f"f{i} says {said}, and nobody can know that")
        elif said != "_" and set(said.strip("()").split(" | ")) != gives[i] or said == "_" and gives[i] and not broken:
            wrong.append(f"f{i} says {said}, and gives {sorted(gives[i])}")
    return text, wrong


def main():
    seed, rounds = int(sys.argv[1]), int(sys.argv[2])
    random.seed(seed)
    total, failed = collections.Counter(), 0
    with tempfile.TemporaryDirectory(prefix="tessera-fixes-") as folder:
        for n in range(rounds):
            package = random.choice(PACKAGES)
            how, done, wrong = one(f"{folder}/{n}", package, random.choice([1, 1, 2, 3, 6]))
            total[how] += 1
            if wrong:
                failed += 1
                print(f"FAILED seed {seed}, round {n}, {package}: {'; '.join(done)}\n  " + "\n  ".join(wrong))
            shutil.rmtree(f"{folder}/{n}")
        for n in range(rounds * 5):
            text, wrong = lists(f"{folder}/lists.tes")
            if wrong:
                failed += 1
                print(f"FAILED seed {seed}, list {n}: {'; '.join(wrong)}\n{text}")
    print(f"fixes: {rounds} rounds, {failed} wrong; " + ", ".join(f"{n} {how}" for how, n in total.most_common()))
    sys.exit(1 if failed else 0)


main()
