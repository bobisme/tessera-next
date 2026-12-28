"""Do the tests find mistakes? Plants those of planted.txt into a copy, one at a time, and runs all tests each time.

./check planted [WORDS]     only mistakes whose name or file has these words

An entry has a name, a file, the lines as they are (--) and the lines with the mistake (++):

== ≤ is <
src/clif.ml
--   | ILessEqual -> Some ("icmp sle", false)
++   | ILessEqual -> Some ("icmp slt", false)

The result has to compile. If the lines are not there any more, the entry is out of date: write it anew for the code of today.
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def entries():
    with open(f"{ROOT}/test/planted.txt") as f:
        for block in f.read().split("\n== "):
            lines = block.removeprefix("== ").rstrip("\n").split("\n")
            old = [l[3:] for l in lines if l.startswith("--")]
            new = [l[3:] for l in lines if l.startswith("++")]
            yield lines[0], lines[1], "\n".join(old), "\n".join(new)


def run(folder, *command):
    r = subprocess.run(command, cwd=folder, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def tests(copy):
    """In a group of their own with little memory, so that only they are killed if they need more, and can be ended together."""
    group = f"tessera-planted-{os.getpid()}"
    limits = ["-p", "MemoryMax=8G", "-p", "MemorySwapMax=0", "-p", "RuntimeMaxSec=90"]
    code, out = run(copy, "systemd-run", "--user", "--scope", "--quiet", "--collect", f"--unit={group}", *limits, "dune", "test", "--root", ".")
    subprocess.run(["systemctl", "--user", "stop", f"{group}.scope"], capture_output=True)
    return code, out


def attempt(copy):
    """(result, what the tests said)"""
    code, out = run(f"{copy}/backend", "cargo", "build", "--release", "--quiet", "--target-dir", "target")
    if code == 0:
        code, out = run(copy, "dune", "build", "--root", ".")
    if code:
        return "BROKEN", out.strip()[-300:]
    # The library is only a text for dune. The compiler reads it.
    # If it does not end, the tests decide.
    limited = 'ulimit -v 2097152 && ulimit -t 5 && exec "$0" "$@"'
    _, out = run(copy, "sh", "-c", limited, "_build/default/bin/main.exe", "check", "programs/birds/program.tes")
    if out.startswith("library:"):
        return "BROKEN", out.strip()[-300:]
    code, out = tests(copy)
    said = [l for l in out.split("\n") if l.startswith(("FAILED", "seed", "Fatal error"))]
    finished = "suite:" in out and "random programs:" in out
    if said:
        return "found", "; ".join(said)[:110]
    if code in (130, 137, 143, -signal.SIGKILL, -signal.SIGTERM) or "got signal" in out:
        return "found", "the tests were ended: too much memory or time"
    if not finished:
        return "NOT RUN", out.strip()[-300:] or "nobody ran the tests"
    return ("ONLY SLOW", "over the limit of CPU time, but no test failed") if code else ("MISSED", "")


def leftovers():
    """Copies of runs that were killed. /tmp is memory on some machines."""
    for name in os.listdir(tempfile.gettempdir()):
        found = re.fullmatch(r"tessera-planted-(\d+)-.*", name)
        if found and not os.path.exists(f"/proc/{found[1]}"):
            shutil.rmtree(f"{tempfile.gettempdir()}/{name}", ignore_errors=True)


signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
leftovers()
words = " ".join(sys.argv[1:])
if subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"]).returncode:
    sys.exit("this needs systemd-run: without limits, a planted mistake can use up all memory of the machine")
wanted = [e for e in entries() if words in e[0] or words in e[1]]
if not wanted:
    sys.exit(f"no planted mistake has '{words}' in its name or file")
bad = 0
with tempfile.TemporaryDirectory(prefix=f"tessera-planted-{os.getpid()}-") as folder:
    copy = f"{folder}/tessera"
    shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns("_build", ".git", ".maw", ".bones", "target"))
    result, said = attempt(copy)
    if result != "MISSED":
        sys.exit(f"without a mistake the tests should run and pass, but: {result}, {said}")
    for name, path, old, new in wanted:
        with open(f"{copy}/{path}") as f:
            text = f.read()
        if text.count(old) != 1:
            result, said = "OUT OF DATE", f"these lines stand {text.count(old)} times in {path}"
        else:
            with open(f"{copy}/{path}", "w") as f:
                f.write(text.replace(old, new))
            result, said = attempt(copy)
            with open(f"{copy}/{path}", "w") as f:
                f.write(text)
        bad += result != "found"
        print(f"{result:12} {name} | {said}", flush=True)
print(f"{len(wanted) - bad} of {len(wanted)} found")
sys.exit(1 if bad else 0)
