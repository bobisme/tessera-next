"""./check cycles A B [PROGRAM...]: do programs need fewer cycles from compiler B than from compiler A? See notes/measuring.md

A and B are commits, or folders of this repository such as `.`; they are built if need be. Without names all programs are measured, those of this
folder. Each is linked in ten layouts, with all its functions in another order each time, and those of A and B run by turns on one core.
A run counts only if the other thread of that core took nearly nothing away, so other work on this PC does not matter much, but takes time.
LAYOUTS=20 for a smaller uncertainty, SECONDS_EACH=300 for a busy machine. KEEP=FILE writes down each run.
"""

import contextlib
import fcntl
import hashlib
import json
import math
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

from ending import bound

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LAYOUTS = int(os.environ.get("LAYOUTS", "10"))
RUNS = int(os.environ.get("RUNS", "3"))
SECONDS_EACH = int(os.environ.get("SECONDS_EACH", "150"))
# In slots, 8 for each cycle: what the other thread of the core took. Each run may lose this part of its slots.
TAKEN, MOST_TAKEN = "de_no_dispatch_per_slot.smt_contention", 0.004
# For 95 %, by the degrees of freedom.
STUDENT = {4: 2.78, 6: 2.45, 8: 2.31, 10: 2.23, 12: 2.18, 14: 2.14, 16: 2.12, 18: 2.10, 28: 2.05, 38: 2.02}


def stop(why):
    sys.exit(f"cycles: {why}")


# On the disk, since /tmp is memory on this PC; a compiler takes 400 MB. Everything goes away at the end.
DISK = os.path.expanduser("~/.cache/tessera-measure")
# In the folder of a run, locked as long as the run lives, also if it is killed.
MARK = "made by check cycles"


@contextlib.contextmanager
def alone(name):
    """Only one run at a time is in here. The file stays, or two could each lock another one."""
    with open(f"{DISK}/{name}.lock", "w") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


@contextlib.contextmanager
def own_folder():
    """For this run. Before that, those of runs that were killed go away; nothing without the mark."""
    os.makedirs(DISK, exist_ok=True)
    with alone("cycles"):
        for entry in list(os.scandir(DISK)):
            mark = f"{entry.path}/{MARK}"
            if entry.name.startswith("cycles-") and entry.is_dir(follow_symlinks=False) and os.path.isfile(mark):
                try:
                    with open(mark) as f:
                        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        shutil.rmtree(entry.path, ignore_errors=True)
                except (BlockingIOError, FileNotFoundError):
                    pass  # it lives, or has just ended
        made = tempfile.TemporaryDirectory(prefix="cycles-", dir=DISK)
        mark = open(f"{made.name}/{MARK}", "w")
        fcntl.flock(mark, fcntl.LOCK_EX)
    with mark, made as at:  # locked until all of it is gone
        yield at


def compiler(name, base, at):
    """The folder of a compiler, built; a commit is built in `at`. What is built in any other folder is copied to `at`, so that nobody changes it meanwhile."""
    folder = os.path.join(base, name)
    if not os.path.isdir(folder):
        found = subprocess.run(["git", "rev-parse", "--verify", "--quiet", name + "^{commit}"], cwd=HERE, capture_output=True, text=True).stdout.strip()
        if not found:
            stop(f"{name} is neither a folder nor a commit")
        folder = f"{at}/{found}"
        if os.path.isdir(folder):
            return folder
        os.makedirs(folder)
        archive = subprocess.Popen(["git", "archive", found], cwd=HERE, stdout=subprocess.PIPE)
        subprocess.run(["tar", "-x", "-C", folder], stdin=archive.stdout, check=True)
    folder = os.path.realpath(folder)
    # dune stops if another one builds in the same folder.
    with alone("build-" + hashlib.sha256(folder.encode()).hexdigest()[:16]):
        for words in (["backend/build"], ["opam", "exec", "--", "dune", "build", "--root", ".", "--no-print-directory", "bin/main.exe"]):
            if subprocess.run(words, cwd=folder).returncode:
                stop(f"{name} cannot be built")
        if folder.startswith(os.path.realpath(at) + "/"):
            return folder
        copy = tempfile.mkdtemp(prefix="copy-", dir=at)
        for file in ("_build/default/bin/main.exe", *(f"backend/target/release/{f}" for f in ("tessera-object", "tessera-runtime.o", "tessera-libc.so"))):
            # Compilers from before 2026-12-30 have no tessera-libc.so.
            if os.path.exists(f"{folder}/{file}"):
                os.makedirs(os.path.dirname(f"{copy}/{file}"), exist_ok=True)
                shutil.copy2(f"{folder}/{file}", f"{copy}/{file}")
        return copy


def inputs(folder):
    def written(name, text):
        with open(f"{folder}/{name}", "w") as f:
            f.write(text)
        return f"{folder}/{name}"

    def function(i):
        """Four sorts, each calls the one of its sort before it. As in bench/allocations.py."""
        before = max(i % 4, i - 4)
        return [
            f"f{i}(a: I64, b: I64) → I64 ←\n  if a > {i} then b + a × 2 else match a\n    0 → {i}\n    _ if b = 3 → a - b\n    _ → f{before}(a - 1, b)\n",
            f"f{i}(s: State, name: String) → State ← ⟨..s, n: s.n + {i}, names: [..s.names, name, f\"{{s.n}}\"]⟩\n",
            f"f{i}(xs: Array I64) → Array I64 ← map(filter(xs, x ↦ x ≠ {i}), x ↦ x × {i} + 1)\n",
            f"f{i}(n: I64) → Result (I64, I64) String ←\n  guard 0 ≤ n < {i} else Err(\"too large\")\n  (a, b) ← f{before}(n - 1)?\n  Ok((a + b, n))\n",
        ][i % 4]

    def ticket(i):
        return {"id": i, "title": f"Ticket {i}", "priority": ["low", "normal", "high", "urgent"][i % 4], "state": ["open", "in-progress", "closed"][i % 3],
                "labels": ["auth"], "opened": f"2026-0{1 + i % 9}-11", "url": "https://example.org/", **({"assignee": "ida"} if i % 2 == 0 else {})}

    large = written("large.tes", "\n".join(["type State ← ⟨n: I64, names: Array String⟩\n", *map(function, range(5000)), "main(input: String) → String ← input\n"]))
    lines = [f"bird{i * 7 % 200} {'desert' if i % 97 == 0 else 'lake'} {1 + i * 13 % 500}\n" for i in range(1_000_000)]
    birds = written("birds.txt", "".join(lines))
    # Where the records of one bird lie decides how well they can be freed: in even steps, side by side, or anywhere.
    by_bird = written("birds_sorted.txt", "".join(sorted(lines, key=lambda line: line.split()[0])))
    random.Random(7).shuffle(lines)
    shuffled = written("birds_shuffled.txt", "".join(lines))
    tickets = written("tickets.json", json.dumps([ticket(i) for i in range(10_000)]))
    files = subprocess.run(["git", "ls-files", "programs/*.tes", "test/good/*.tes"], cwd=HERE, capture_output=True, text=True).stdout.split()
    # Without the compiler in Tessera, with which one run takes 24 G instructions instead of 6.
    found = [p for p in files if not p.startswith("programs/compiler/")]
    source = f"{HERE}/programs/compiler/src"
    # In programs/birds the groups hold the records last, so they are freed far apart; here the list does, and frees them as they lie.
    with open(f"{HERE}/programs/birds/program.tes") as f:
        text, end = f.read(), "..read.problems], "
    if text.count(end) != 1:
        stop("programs/birds is another program now, so the one that keeps its list cannot be made")
    kept = written("birds_kept.tes", text.replace(end, '..read.problems, f"{length(read.good)}"], '))
    # Name: the program, its input, its words.
    jobs = {
        "checker": (f"{source}/checker.tes", None, [f"{HERE}/lib/prelude.tes", *(f"{HERE}/{p}" for p in found)]),
        "tree": (f"{source}/main.tes", None, ["tree", large]),
        "birds": (f"{HERE}/programs/birds/program.tes", birds, []),
        "birds, sorted": (f"{HERE}/programs/birds/program.tes", by_bird, []),
        "birds, shuffled": (f"{HERE}/programs/birds/program.tes", shuffled, []),
        "birds, list kept": (kept, birds, []),
        "tickets": (f"{HERE}/programs/tickets/program.tes", None, [tickets, "--today", "2026-12-27"]),
        "loops": (f"{HERE}/test/cycles/loops.tes", None, []),
        "numbers": (f"{HERE}/test/cycles/numbers.tes", None, []),
    }
    jobs.update(wide(written))
    with open(f"{HERE}/test/cycles/freeing.tes") as f:
        for case in re.findall(r'^  "([a-z ]+)" →', f.read(), re.M):
            jobs["free: " + case] = (f"{HERE}/test/cycles/freeing.tes", written(case.replace(" ", "-") + ".in", case), [])
    return jobs


def wide(written):
    """Small programs of many kinds, each also in Rust: test/cycles/wide.py compares them. Only the input of some is a text that they need."""
    chance = random.Random(7)
    names = ["".join(chance.choices("abcdefghijklmnopqrstuvwxyz", k=chance.randint(2, 10))) for _ in range(30_000)]
    # As in any language: the second word comes half as often as the first one, the third a third as often.
    found = chance.choices(names, [1 / (i + 1) for i in range(len(names))], k=800_000)
    text = written("words.txt", "".join(" ".join([found[i].capitalize(), *found[i + 1 : i + 8]]) + "\n" for i in range(0, len(found), 8)))
    cities = ["Oslo", "Lima", "Cairo", "Quito", "Hanoi"]
    table = written("table.txt", "".join(f"{i},{chance.choice(cities)},{chance.randrange(10**7)}.{chance.randrange(100):02}\n" for i in range(300_000)))
    given = {"words": text, "cipher": text, "split": table}
    at = f"{HERE}/test/cycles/wide"
    return {f"wide {f[:-4]}": (f"{at}/{f}", given.get(f[:-4]), []) for f in sorted(os.listdir(at)) if f.endswith(".tes")}


def counted(events, words, given=None):
    """Runs it once; what perf counts of `events`, in user mode, and what the program has said."""
    r = subprocess.run(["perf", "stat", "-x,", "-e", "{" + ",".join(e + ":u" for e in events) + "}", *words], stdin=open(given or "/dev/null"), capture_output=True, preexec_fn=bound())
    rows = [line.split(",") for line in r.stderr.decode(errors="replace").splitlines()]
    found = {p[2].removesuffix(":u"): int(p[0]) for p in rows if len(p) > 2 and p[0].isdigit()}
    if r.returncode or len(found) != len(events):
        stop(f"{words[0]} ended with {r.returncode}, or perf cannot count {', '.join(events)} here:\n{r.stderr.decode(errors='replace')[-600:]}")
    return found, r.stdout


def layouts(folder, program, at):
    """The program in LAYOUTS files, its functions in another order each time. Also the size as it is built usually, and the instructions of building it."""
    env = dict(os.environ, TESSERA_BACKEND=f"{folder}/backend/target/release")
    main = f"{folder}/_build/default/bin/main.exe"
    r = subprocess.run([main, "clif", program], env=env, capture_output=True, text=True)
    if r.returncode:
        stop(f"{program} cannot be built by {folder}:\n{(r.stdout + r.stderr)[:600]}")
    head, code = r.stdout.split("\ncode\n", 1)
    functions = code.rstrip("\n").split("\n}\n")
    functions = [f + "\n}\n" for f in functions[:-1]] + [functions[-1].removesuffix("\n}") + "\n}\n"]
    files = []
    for seed in range(1, LAYOUTS + 1):
        random.Random(seed).shuffle(functions)
        out = f"{at}-{seed}"
        with open(out + ".clif", "w") as f:
            f.write(head + "\ncode\n" + "".join(functions))
        subprocess.run([f"{env['TESSERA_BACKEND']}/tessera-object", out + ".clif", out + ".o"], check=True)
        # The words of src/build.ml, but mold, since only that can put the functions of the runtime in another order too. Compilers from before
        # 2026-12-30 have no stand-in for libc and linked with cc.
        files_of = [f"{env['TESSERA_BACKEND']}/{name}" for name in ("tessera-runtime.o", "tessera-libc.so")]
        if os.path.exists(files_of[1]):
            words = ["mold", "-s", "--gc-sections", "-pie", "-z", "noexecstack", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "--threads=1", f"--shuffle-sections={seed}", "-o", out, out + ".o", *files_of]
        else:
            words = ["cc", "-s", "-fuse-ld=mold", f"-Wl,--gc-sections,--threads=1,--shuffle-sections={seed}", "-o", out, out + ".o", files_of[0], "-nodefaultlibs", "-lc", "-lgcc"]
        subprocess.run(words, check=True)
        os.remove(out + ".clif")
        os.remove(out + ".o")
        files.append(out)
    os.environ["TESSERA_BACKEND"] = env["TESSERA_BACKEND"]
    work, _ = counted(["instructions"], [main, "build", program, "-o", at])
    return files, os.path.getsize(at), work["instructions"]


def quiet_core():
    """The core with the least work in the last seconds, that of its other thread included."""
    def busy():
        rows = [line.split() for line in open("/proc/stat") if re.match(r"cpu\d", line)]
        return {int(r[0][3:]): sum(map(int, r[1:4])) + sum(map(int, r[6:9])) for r in rows}

    def twins(core):
        with open(f"/sys/devices/system/cpu/cpu{core}/topology/thread_siblings_list") as f:
            return [int(c) for c in re.split("[-,]", f.read().strip())]

    before = busy()
    time.sleep(2)
    after = busy()
    return min(sorted(after)[1:], key=lambda core: sum(after[c] - before[c] for c in twins(core)))


def measure(files, given, words):
    """`files`: (compiler, layout) → file. For each the runs that count, as many as there was time for."""
    everywhere = os.sched_getaffinity(0)
    os.sched_setaffinity(0, {quiet_core()})
    got, said, tries, end = {k: [] for k in files}, None, 0, time.time() + SECONDS_EACH
    left = list(files)
    while left and time.time() < end:
        random.shuffle(left)
        good = 0
        for k in left:
            f, out = counted([TAKEN, "cycles", "instructions"], [files[k], *words], given)
            tries += 1
            if said not in (None, out):
                stop(f"A and B give different results: {files[k]}")
            said = out
            if f[TAKEN] <= MOST_TAKEN * 8 * f["cycles"]:
                got[k].append(f)
                good += 1
        # Somebody else works on this core by now. Never within a round, so that A and B share the good and the bad.
        if good * 2 < len(left):
            os.sched_setaffinity(0, {quiet_core()})
        few = min(map(len, got.values()))
        left = [k for k in files if len(got[k]) < RUNS and len(got[k]) <= few + 1]
    os.sched_setaffinity(0, everywhere)
    return got, tries


def spread(xs):
    return statistics.stdev(xs) / statistics.mean(xs) * 100


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__.strip())
    base = os.environ.get("TESSERA_FROM", os.getcwd())
    with own_folder() as at:
        folders = {"A": compiler(sys.argv[1], base, at), "B": compiler(sys.argv[2], base, at)}
        print(f"A: {sys.argv[1]}, B: {sys.argv[2]}; {LAYOUTS} layouts of each program; load {os.getloadavg()[0]:.0f}")
        print(f"{'M cycles, mean of the layouts':29}{'A':>9}{'B':>9}{'B to A':>9}  95 % sure within    spread A, B   instructions   size, build work", flush=True)
        jobs = inputs(at)
        # Those of test/cycles/wide only by name, or "wide" for all of them: they are as many as the others together.
        wanted = [name for word in sys.argv[3:] for name in ([j for j in jobs if j.startswith("wide ")] if word == "wide" else [word])]
        wanted = wanted or [name for name in jobs if not name.startswith("wide ")]
        for name in wanted:
            if name not in jobs:
                stop(f"there is no program {name}; there are {', '.join(jobs)}")
        kept, built = {}, {}
        for name in wanted:
            program, given, words = jobs[name]
            if program not in built:
                built[program] = {c: layouts(folder, program, f"{at}/{len(built)}-{c}") for c, folder in folders.items()}
            sides = built[program]
            files = {(c, i): f for c in sides for i, f in enumerate(sides[c][0])}
            got, tries = measure(files, given, words)
            means = {c: [statistics.median(f["cycles"] for f in got[c, i]) for i in range(LAYOUTS) if got[c, i]] for c in sides}
            kept[name] = {c: [[f["cycles"] for f in got[c, i]] for i in range(LAYOUTS)] for c in sides}
            if min(map(len, means.values())) < max(3, LAYOUTS // 2):
                print(f"{name:29}too busy: {sum(map(len, got.values()))} of {tries} runs were left alone. Again later, or with SECONDS_EACH={2 * SECONDS_EACH}", flush=True)
                continue
            a, b = (statistics.mean(means[c]) for c in "AB")
            # The layouts are what makes it uncertain; what is left of the noise of single runs is in there too.
            error = b / a * math.hypot(*(spread(means[c]) / 100 / math.sqrt(len(means[c])) for c in "AB"))
            freedom = len(means["A"]) + len(means["B"]) - 2
            within = 100 * error * min(t for f, t in STUDENT.items() if f <= max(freedom, 4))
            change = (b / a - 1) * 100
            word = "" if abs(change) > within else "  says nothing"
            work = [statistics.median(f["instructions"] for (c, _), fs in got.items() if c == side for f in fs) for side in "AB"]
            size, build = ((sides["B"][k] / sides["A"][k] - 1) * 100 for k in (1, 2))
            runs = "" if sum(map(len, got.values())) >= RUNS * len(files) else "  (fewer runs than wanted)"
            print(f"{name:29}{a / 1e6:9,.1f}{b / 1e6:9,.1f}{change:+8.1f} %  ±{within:.1f}{word:14}{spread(means['A']):6.1f}, {spread(means['B']):.1f} %"
                  f"{(work[1] / work[0] - 1) * 100:+11.1f} %   {size:+.1f} %, {build:+.1f} %{runs}", flush=True)
        if "KEEP" in os.environ:
            with open(os.path.join(base, os.environ["KEEP"]), "w") as f:
                json.dump(kept, f)


if __name__ == "__main__":
    main()
