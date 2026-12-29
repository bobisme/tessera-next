"""How long does it take to change a line and run all tests? python3 bench/edits.py [ROUNDS]

Works on a copy, without dune's cache. An edit in a test file, in files.ml, hints.ml, proven.ml, tried.ml, unchanged.ml, places.ml or compare.ml does not run the random programs, since they do not use it.
"""

import os
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 3
env = dict(os.environ, DUNE_CACHE="disabled", PATH=os.path.expanduser("~/.opam/default/bin") + ":" + os.environ["PATH"])


def tests(folder, all_of_them=True):
    before, start = resource.getrusage(resource.RUSAGE_CHILDREN), time.time()
    r = subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=12G", "-p", "MemorySwapMax=0", "dune", "test", "--root", "."], cwd=folder, env=env, capture_output=True, text=True)
    wall, after = time.time() - start, resource.getrusage(resource.RUSAGE_CHILDREN)
    out = r.stdout + r.stderr
    assert r.returncode == 0 and "suite:" in out and ("random programs:" in out or not all_of_them), out[-2000:]
    return wall, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime


with tempfile.TemporaryDirectory() as folder:
    copy = f"{folder}/tessera"
    shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns("_build", ".git", ".maw", ".bones", "deps", "build", ".fingerprint", "incremental"))
    tests(copy)
    files = sorted(f"src/{name}" for name in os.listdir(f"{copy}/src") if name.endswith(".ml")) + ["lib/prelude.tes", "test/good/language.tes"]
    found = {path: [] for path in files}
    for n in range(rounds):
        for path in files:
            with open(f"{copy}/{path}") as f:
                text = f.read()
            line = f'\nlet edit_{n} = "{path} {n}"\n' if path.endswith(".ml") else f"\nedit{n}(x: I64) → I64 ← x + {n}\n"
            with open(f"{copy}/{path}", "w") as f:
                f.write(text + line)
            found[path].append(tests(copy, all_of_them=not path.startswith(("test/", "src/files.ml", "src/hints.ml", "src/proven.ml", "src/tried.ml", "src/unchanged.ml", "src/places.ml", "src/compare.ml"))))
    for path, runs in found.items():
        print(f"{path:20} {statistics.median(w for w, _ in runs):.2f} s, {statistics.median(c for _, c in runs):.1f} s of CPU")
    walls = [w for runs in found.values() for w, _ in runs]
    print(f"median {statistics.median(walls):.2f} s, slowest {max(walls):.2f} s, {len(walls)} edits, load {os.getloadavg()[0]:.1f}")
