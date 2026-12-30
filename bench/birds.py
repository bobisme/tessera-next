"""The bird program of the guide on a million lines: this compiler against the first Tessera, in turns.

python3 bench/birds.py [ROUNDS]. The first Tessera takes and gives JSON, since its programs cannot read plain text; that costs it
some time. OLD names its compiler.
"""

import json
import os
import random
import resource
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, f"{ROOT}/test")
from ending import bound  # noqa: E402

NEW = f"{ROOT}/_build/default/bin/main.exe"
OLD = os.environ.get("OLD", "/home/bob/src/tessera/.maw/workspaces/next-form/target/release/tessera")
rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 11


def run(command, path):
    with open(path) as given:
        start = time.time()
        # A compiler with a mistake must not take the machine down.
        ends = bound()

        def limit():
            resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))
            ends()

        process = subprocess.Popen(command, stdin=given, stdout=subprocess.PIPE, preexec_fn=limit)
        out = process.stdout.read()
        _, status, used = os.wait4(process.pid, 0)
        assert status == 0, (command, status)
        return time.time() - start, used.ru_utime + used.ru_stime, used.ru_maxrss / 1024, out


with tempfile.TemporaryDirectory() as folder:
    old, new = f"{folder}/old", f"{folder}/new"
    subprocess.run([OLD, "build", f"{ROOT}/bench/birds_old.tes", "-o", old], check=True, stdout=subprocess.DEVNULL)
    subprocess.run([NEW, "build", f"{ROOT}/programs/birds/program.tes", "-o", new], check=True)
    for lines, birds in ((1_000_000, 200), (1_000_000, 100_000)):
        r = random.Random(7)
        text = "".join(
            f"bird{r.randrange(birds)} {r.choice(['marsh', 'lake', 'forest', 'forest', 'desert' if r.random() < 0.01 else 'lake'])} {r.randrange(1, 501)}\n"
            for _ in range(lines)
        )
        with open(f"{folder}/in.txt", "w") as f:
            f.write(text)
        with open(f"{folder}/in.json", "w") as f:
            json.dump([text], f, ensure_ascii=False)
        found = {"old": [], "new": []}
        for _ in range(rounds):
            found["old"].append(run([old, "--json"], f"{folder}/in.json"))
            found["new"].append(run([new], f"{folder}/in.txt"))
        said = found["old"][0][3].decode().strip()
        same = json.loads(said[len("⟨result: ") : -1]) == found["new"][0][3].decode()
        print(f"{lines:,} lines, {birds:,} birds; same output: {same}")
        for name, runs in found.items():
            wall, cpu, memory = (statistics.median(v[i] for v in runs) for i in range(3))
            print(f"  {name}  {wall:.3f} s ({min(v[0] for v in runs):.3f} to {max(v[0] for v in runs):.3f}), {cpu:.3f} s of CPU, {memory:.0f} MB")
print("load", " ".join(f"{x:.1f}" for x in os.getloadavg()))
