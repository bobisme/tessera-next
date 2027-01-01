"""python3 test/cycles/wide.py [PROGRAM...]: how many times the cycles and the memory of Rust do the programs of test/cycles/wide need? See notes/against-rust.md

Each is written twice, as the guide would have it and as somebody would write it who knows Rust: wide/NAME.tes and wide/rust/src/bin/NAME.rs. They have to say the
same. "checked" is Rust with overflow checks, which Tessera always has. They run by turns on one core, and as in ./check cycles a run counts only if the other thread
of that core took nearly nothing away. Of those the fastest one stands here, since what others do to the shared cache only ever costs cycles: up to twice as many for
dict, search and sort. Cycles are those of the program itself; "kernel" is what that took for it, in seconds. The last column says how far the runs are apart, for each
of the three. The compiler has to be built, and backend/build. RUNS=20 for more runs of each.
"""

import os
import random
import statistics
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import cycles  # noqa: E402

RUNS = int(os.environ.get("RUNS", "9"))
SECONDS_EACH = int(os.environ.get("SECONDS_EACH", "120"))
RUST = f"{cycles.HERE}/test/cycles/wide/rust"


def rust():
    """Where its programs are, without and with overflow checks."""
    at = f"{cycles.DISK}/wide-rust"
    for profile in ("release", "checked"):
        if subprocess.run(["cargo", "build", "-q", "--profile", profile, "--manifest-path", f"{RUST}/Cargo.toml", "--target-dir", at]).returncode:
            cycles.stop("the programs in Rust cannot be built")
    return f"{at}/release", f"{at}/checked"


def memory(words, given):
    """The most memory it had at once, in MB, and the seconds in the kernel. By `time`, since a child of Python would count what Python had."""
    r = subprocess.run(["/usr/bin/time", "-f", "%M %S", *words], stdin=open(given or "/dev/null"), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    most, kernel = r.stderr.split()[-2:]
    return int(most) / 1024, float(kernel)


def measure(files, given):
    everywhere = os.sched_getaffinity(0)
    os.sched_setaffinity(0, {cycles.quiet_core()})
    got, said, end = {k: [] for k in files}, None, time.time() + SECONDS_EACH
    while min(map(len, got.values())) < RUNS and time.time() < end:
        good = 0
        for k in random.sample(list(files), len(files)):
            f, out = cycles.counted([cycles.TAKEN, "cycles", "instructions"], [files[k]], given)
            if said not in (None, out.strip()):
                cycles.stop(f"{files[k]} says something else than the others")
            said = out.strip()
            if f[cycles.TAKEN] <= cycles.MOST_TAKEN * 8 * f["cycles"]:
                got[k].append(f)
                good += 1
        if good * 2 < len(files):
            os.sched_setaffinity(0, {cycles.quiet_core()})
    os.sched_setaffinity(0, everywhere)
    return got


def main():
    with cycles.own_folder() as at:
        jobs = {name.removeprefix("wide "): job for name, job in cycles.inputs(at).items() if name.startswith("wide ")}
        compiler, backend = f"{cycles.HERE}/_build/default/bin/main.exe", f"{cycles.HERE}/backend/target/release"
        plain, checked = rust()
        print(f"{'M cycles, the fastest run':26}{'Tessera':>9}{'Rust':>8}{'checked':>9}{'times':>8}{'checked':>9}   instructions, times    MB, Tessera and Rust    kernel, s     runs; slowest to fastest")
        for name in sys.argv[1:] or jobs:
            program, given, _ = jobs[name]
            subprocess.run([compiler, "build", program, "-o", f"{at}/{name}"], env=dict(os.environ, TESSERA_BACKEND=backend), check=True)
            files = {"T": f"{at}/{name}", "R": f"{plain}/{name}", "C": f"{checked}/{name}"}
            got = measure(files, given)
            if min(map(len, got.values())) < 3:
                print(f"{name:26}too busy", flush=True)
                continue
            best = {k: min(f["cycles"] for f in fs) / 1e6 for k, fs in got.items()}
            work = {k: statistics.median(f["instructions"] for f in fs) for k, fs in got.items()}
            spread = ", ".join(f"{max(f['cycles'] for f in fs) / min(f['cycles'] for f in fs):.2f}" for fs in got.values())
            (mine, mine_kernel), (other, other_kernel) = memory([files["T"]], given), memory([files["R"]], given)
            print(f"{name:26}{best['T']:9.1f}{best['R']:8.1f}{best['C']:9.1f}{best['T'] / best['R']:8.1f}{best['T'] / best['C']:9.1f}{work['T'] / work['R']:12.1f}"
                  f"{mine:19.0f}{other:8.0f}{mine_kernel:15.2f}, {other_kernel:.2f}{min(map(len, got.values())):8}; {spread}", flush=True)


main()
