"""The tables of notes/allocations.md: what the checker and other programs make, and the instructions of the ordinary programs.

python3 bench/allocations.py [FOLDER]. Behind ./check made, which builds the runtime that counts. FOLDER keeps the inputs and the whole tables.
"""

import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, f"{ROOT}/test")
from ending import bound  # noqa: E402

S = f"{ROOT}/programs/compiler/src"
folder = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="tessera-allocations-")
env = dict(os.environ, TESSERA_BACKEND=f"{ROOT}/backend/target/release")
os.makedirs(folder, exist_ok=True)


def written(name, text):
    with open(f"{folder}/{name}", "w") as f:
        f.write(text)
    return f"{folder}/{name}"


def function(i):
    """Four sorts, each calls the one of its sort before it."""
    before = max(i % 4, i - 4)
    return [
        f"f{i}(a: I64, b: I64) → I64 ←\n  if a > {i} then b + a × 2 else match a\n    0 → {i}\n    _ if b = 3 → a - b\n    _ → f{before}(a - 1, b)\n",
        f"f{i}(s: State, name: String) → State ← ⟨..s, n: s.n + {i}, names: [..s.names, name, f\"{{s.n}}\"]⟩\n",
        f"f{i}(xs: Array I64) → Array I64 ← map(filter(xs, x ↦ x ≠ {i}), x ↦ x × {i} + 1)\n",
        f"f{i}(n: I64) → Result (I64, I64) String ←\n  guard 0 ≤ n < {i} else Err(\"too large\")\n  (a, b) ← f{before}(n - 1)?\n  Ok((a + b, n))\n",
    ][i % 4]


large = written("large.tes", "\n".join(["type State ← ⟨n: I64, names: Array String⟩\n", *map(function, range(5000)), "main(input: String) → String ← input\n"]))
birds = written("birds.txt", "".join(f"bird{i * 7 % 200} {'desert' if i % 97 == 0 else 'lake'} {1 + i * 13 % 500}\n" for i in range(1_000_000)))
one = lambda i: {"id": i, "title": f"Ticket {i}", "priority": ["low", "normal", "high", "urgent"][i % 4], "state": ["open", "in-progress", "closed"][i % 3],
                 "labels": ["auth"], "opened": f"2026-0{1 + i % 9}-11", "url": "https://example.org/", **({"assignee": "ida"} if i % 2 == 0 else {})}
tickets = written("tickets.json", json.dumps([one(i) for i in range(10_000)]))
numbers = written("numbers.tes", """go(xs: Array F64, n: I64) → Array F64 ← if n = 0 then xs else go(map(filter(xs, x ↦ x > 0.5), x ↦ x × 0.5 + 1.0), n - 1)
main(input: String) → String ← f"{sum(go(Array.repeat(1000, 1.0), 1000 + length(input)))}"
""")
repository = [f"{ROOT}/{p}" for p in subprocess.run(["git", "ls-files", "programs/*.tes", "test/good/*.tes"], cwd=ROOT, capture_output=True, text=True).stdout.split()]
library = f"{ROOT}/lib/prelude.tes"
jobs = {
    "checker, library only": (f"{S}/checker.tes", None, [library]),
    "checker, library and the programs here": (f"{S}/checker.tes", None, [library, *repository]),
    "checker, library and 5,000 made functions": (f"{S}/checker.tes", None, [library, large]),
    "main.tes tokens, those functions": (f"{S}/main.tes", None, ["tokens", large]),
    "main.tes tree, those functions": (f"{S}/main.tes", None, ["tree", large]),
    "birds, a million lines": (f"{ROOT}/programs/birds/program.tes", birds, []),
    "tickets, 10,000": (f"{ROOT}/programs/tickets/program.tes", None, [tickets, "--today", "2026-12-27"]),
    "arrays of numbers": (numbers, None, []),
}
print("in thousands | instructions | new | in place | here | returned | parts | allocations fewer | passed, but taken apart at once")
for name, (program, given, words) in jobs.items():
    made = f"{folder}/program"
    subprocess.run([f"{ROOT}/_build/default/bin/main.exe", "build", program, "-o", made], check=True, env=env)
    with open(given or "/dev/null") as f:
        r = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", made, *words], stdin=f, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, preexec_fn=bound())
    instructions = next(int(line.split(",")[0]) for line in r.stderr.splitlines() if "instructions" in line)
    for more, end in (["--json"], "json"), (["--rows", "40"], "txt"):
        with open(given or "/dev/null") as f:
            r = subprocess.run([f"{ROOT}/_build/default/test/count_made.exe", program, *more, "--", *words], stdin=f, capture_output=True, text=True, env=env, preexec_fn=bound())
        if r.returncode:
            sys.exit(f"{name}: {r.stderr[:500]}")
        text = r.stdout
        written(f"{name.replace(' ', '-').replace(',', '')}.{end}", text)
        if end == "json":
            places = json.loads(text)["places"]
    total = lambda key: sum(p[key] for p in places)
    print(f"{name} | {instructions / 1e6:,.0f} M", *(f"{total(k) / 1e3:,.0f}" for k in ("new", "inPlace", "here", "returned", "parts", "saved", "passedAndTakenApartAtOnce")), sep=" | ", flush=True)
os.remove(f"{folder}/program")
