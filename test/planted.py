"""Do the tests find mistakes? Plants those of planted/*.txt into copies, one at a time in each, and runs the tests each time.

./check planted [WORDS]     only mistakes whose name or file has these words
./check planted --changed main     before a landing: those in files that differ from main (or another commit), and new entries. If a pass in front of
                            memory.ml differs (IN_FRONT), also those of memory.ml (BEHIND). Of all the others it
                            only looks whether their lines are still there. All of them run twice a day on main.
./check planted --changed main --since COMMIT     of those only the ones in files that differ from COMMIT too. ./finish asks for this behind a merge, if
                            the others were found in COMMIT already.
./check planted --again     all of them, also those that were found with exactly these files before

An entry has a name, a file, the lines as they are (--) and the lines with the mistake (++):

== ≤ is <
src/clif.ml
--   | ILessEqual -> Some ("icmp sle", false)
++   | ILessEqual -> Some ("icmp slt", false)

The result has to compile. If the lines are not there any more, the entry is out of date: write it anew for the code of today.

What makes it quick:
- One failed test is enough, so a run ends there. Only a complete run of all tests, in which nothing fails, says MISSED.
- What found a mistake the last time runs first and alone (~/.cache/tessera/planted.json). If it finds nothing now, everything runs. So the file
  decides about the order, never about a result. For that, each of these parts has to pass alone without a mistake too, in every run.
- "found" is kept for a day together with all that it depends on: every file that is copied, the entry, the tools. If one byte of that is
  different, it runs again. So after a repair of one entry the others do not run, and after `git merge main` all do.
- The copies are clones of one that was built and tested without a mistake.

The mistakes of made.txt are for ./check made, and only that runs for them: it needs the runtime that counts. That is built only if one of them runs.
The same for explained.txt and measured.txt: whether tessera explain memory says the truth shows only against that runtime.
Those of one_value.txt have to be found by the examples of one_value.ml, and only these run for them: other tests that ask for a limit at just the right place
would find many of them too, but not the next one.
"""

import concurrent.futures
import fcntl
import glob
import hashlib
import json
import os
import queue
import re
import shlex
import shutil
import signal
import subprocess
import sys
import threading
import time

import own_folder

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CACHE = f"{os.environ.get('XDG_CACHE_HOME') or os.path.expanduser('~/.cache')}/tessera/planted.json"
DAY = 86400
# So many entries are few: ./check gives them a lock of their own.
FEW = 12
COPIES, COPIES_FOR_FEW = 16, 2
# Behind the last merge of a landing, for which others wait. ./check gives it a lock of its own, so it can run beside many.
COPIES_IN_TURN, MEMORY_IN_TURN = 6, 24
# All mistakes, twice a day on main: nobody waits for that, and with a lock of its own no landing waits for it.
COPIES_FOR_ALL, MEMORY_FOR_ALL = 8, 24
# In GB, for all tests that run at the same time: nine complete runs with 5 each. One part of the suite needs far less than 2; if it is
# ended for that, a complete run decides.
MEMORY, WHOLE, PART, FOR_MADE = 48, 5, 2, 1
# For all tests of a few entries together.
CORES_FOR_FEW = 8
# The files whose mistakes only one program of its own has to find.
ALONE = {"made.txt": "made", "one_value.txt": "values", "explained.txt": "explained", "measured.txt": "measured"}
# These need the runtime that counts.
COUNTING = ("made", "explained", "measured")
SKIPPED = ("_build", ".git", ".maw", ".bones", "target", "__pycache__")
# Such a variable, forgotten in a shell, changes what the tests do, and would do so for results that are kept.
# From ./check: the slice with the limit for all copies, and how many there may be.
SLICE, SIZE = os.environ.get("TESSERA_PLANTED_SLICE"), os.environ.get("TESSERA_PLANTED_SIZE") or "6 2"
for name in [name for name in os.environ if name.startswith("TESSERA_")]:
    del os.environ[name]
# These change what the compilers make.
SETTINGS = ("OCAMLRUNPARAM", "OCAMLPARAM", "RUSTFLAGS")
BEGAN = time.time()


def entries():
    for path in sorted(glob.glob(f"{ROOT}/test/planted/*.txt")):
        with open(path) as f:
            yield from entries_of(path, f.read())


def is_asleep(entry):
    """The compiler in Tessera learns nothing new until the language has settled (Bob, 2026-12-30), and only the comparison of the two checkers found
    most of these. They wait for that time with it: TESSERA_COMPARE_CHECKERS in parts/checker.ml."""
    return entry[1].startswith("programs/compiler/") or entry[1] == "test/checked_same.ml" and "checker in Tessera" in entry[0]


def entries_of(path, text):
    for block in text.split("\n== "):
        lines = block.removeprefix("== ").rstrip("\n").split("\n")
        old = [l[3:] for l in lines if l.startswith("--")]
        new = [l[3:] for l in lines if l.startswith("++")]
        yield lines[0], lines[1], "\n".join(old), "\n".join(new), ALONE.get(os.path.basename(path), "tests")


def run(folder, *command, **more):
    r = subprocess.run(command, cwd=folder, capture_output=True, text=True, errors="replace", env=dict(os.environ, **more))
    return r.returncode, r.stdout + r.stderr


def digest(*parts):
    h = hashlib.sha256()
    for part in parts:
        part = part if isinstance(part, bytes) else part.encode()
        h.update(b"%d " % len(part) + part)
    return h.hexdigest()


def read(path):
    with open(path, "rb") as f:
        return f.read()


# ---------------------------------------------------------------- what is kept


def everything(copy):
    """A digest of all that the result of an entry depends on beside the entry itself: the files of the copy, without the entries, and the tools."""
    parts = []
    for folder, folders, names in os.walk(copy):
        folders[:] = sorted(n for n in folders if n not in SKIPPED)
        for name in sorted(names):
            path = os.path.join(folder, name)
            own = os.path.relpath(path, copy)
            if not (own.startswith("test/planted/") and own.endswith(".txt")):
                parts += [own, str(os.stat(path).st_mode), read(path)]
    parts += [f"{name} {os.environ.get(name)}" for name in SETTINGS]
    for tool in ("dune", "ocamlopt.opt", "ocamldep.opt", "cargo", "rustc", "cc", "as", "ld", "git"):
        path = shutil.which(tool)
        found = os.stat(os.path.realpath(path)) if path else None
        parts.append(f"{tool} {path} {found and (found.st_size, found.st_mtime_ns)}")
    for name in ("release/tessera-object", "release/tessera-runtime.o", "release/tessera-libc.so"):
        parts.append(read(f"{copy}/backend/target/{name}"))
    return digest(*parts)


def kept():
    try:
        with open(CACHE) as f:
            return {k: v for k, v in json.load(f).items() if isinstance(v, dict)}
    except (OSError, ValueError, AttributeError):
        return {}


def keep(news):
    """Beside what other runs have written meanwhile."""
    try:
        os.makedirs(os.path.dirname(CACHE), exist_ok=True)
        with open(f"{CACHE}.lock", "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            all_ = kept()
            for name, new in news.items():
                all_[name] = {**all_.get(name, {}), **new}
            all_ = {name: v for name, v in all_.items() if time.time() - v.get("at", 0) < 30 * DAY}
            with open(f"{CACHE}.new", "w") as f:
                json.dump(all_, f, ensure_ascii=False, indent=0)
            os.replace(f"{CACHE}.new", CACHE)
    except OSError as why:
        print(f"nothing is kept for the next time: {why}", file=sys.stderr)


# ---------------------------------------------------------------- the tests


class Memory:
    """Lets tests start only while all that run may take MEMORY together."""

    def __init__(self):
        self.free, self.changed = MEMORY, threading.Condition()

    def take(self, n):
        with self.changed:
            self.changed.wait_for(lambda: self.free >= n)
            self.free -= n

    def give(self, n):
        with self.changed:
            self.free += n
            self.changed.notify_all()


memory = Memory()
SUITE = "ulimit -v 2097152 && ulimit -t 5 && OCAMLRUNPARAM=d=4 exec ./suite.exe"
RANDOM = "ulimit -v 2097152 && ulimit -t 5 && exec ./random_programs.exe {} {}"
KEPT = "ulimit -v 2097152 && ulimit -t 5 && exec ./kept_same.exe 1 60"
MADE = "ulimit -v 2097152 && ulimit -t 5 && exec ./made_same.exe"
VALUES = "ulimit -v 2097152 && ulimit -t 5 && exec ./one_value_says.exe --examples"
EXPLAINED = "ulimit -v 2097152 && ulimit -t 5 && exec ./explained.exe --loops explained"
MEASURED = "ulimit -v 2097152 && ulimit -t 5 && exec ./measured.exe"


def programs(part, same_random):
    """What to start: {name: (command, TESSERA_PLANTED)}. part None: all tests, as `dune test` runs them."""
    if part is None:
        # As dune does it, the random programs do not run if they and all that they use are what passed without a mistake.
        rest = {} if same_random else {"random": (RANDOM.format(1, 60), "all")}
        return {"suite": (SUITE, "all"), **rest, "kept": (KEPT, "all")}
    if part in ALONE.values():
        return {part: ({"made": MADE, "values": VALUES, "explained": EXPLAINED, "measured": MEASURED}[part], "all")}
    if part.startswith("random "):
        return {"random": (RANDOM.format(int(part.split()[1]), 1), "all")}
    return {"kept": (KEPT, "all")} if part == "kept" else {"suite": (SUITE, part)}


def tests(copy, part=None, same_random=False):
    """(what failed first, the part that found it, exit codes, all output, whether something was ended for its memory)

    In a group of their own with little memory, so that only they are killed if they need more, and can be ended together."""
    size = {None: WHOLE, **{one: FOR_MADE for one in COUNTING}}.get(part, PART)
    number = os.path.basename(os.path.dirname(copy))
    group = f"tessera-planted-{os.getpid()}-{number}.scope"
    own = os.path.dirname(copy)
    # Places of their own for what is kept and for other files. What is kept is each time that of the run without a mistake.
    for name in ("cache", "tmp"):
        own_folder.remove(f"{own}/{name}")
    if BASE_IS_TESTED and copy != f"{BASE}/tessera":
        subprocess.run(["cp", "-a", f"{BASE}/cache", f"{own}/cache"], check=True)
    os.makedirs(f"{own}/cache", exist_ok=True)
    os.makedirs(f"{own}/tmp")
    limits = ["-p", f"MemoryMax={size}G", "-p", "CPUWeight=20", "-p", "MemorySwapMax=0", "-p", "RuntimeMaxSec=90", "-p", "OOMPolicy=continue"]
    limits.append(f"--slice={SLICE}")
    if len(wanted) <= FEW:
        # The run without a mistake goes on beside them.
        limits += ["-p", f"CPUQuota={CORES_FOR_FEW // (min(COPIES_FOR_FEW, len(wanted)) + 1)}00%"]
    # TESSERA_PLANTED: no limit of CPU time for all tests together, since many copies on a busy machine would exceed it. Each program keeps its own.
    lines = [f"(export TESSERA_PLANTED={shlex.quote(value)}; {command}); echo \"EXIT {name} $?\"" for name, (command, value) in programs(part, same_random).items()]
    # The first one keeps the group until its count of what was ended for its memory has been read.
    holder = "setsid sh -c '(tail --pid=$1 -f /dev/null; sleep 20) < /dev/null > /dev/null 2>&1 &' sh $$\n"
    script = holder + "\n".join(f"{{ {line}; }} &" for line in lines) + "\nwait\n"
    # No machine code that was kept: this is the run that would find a mistake there which hides another one (notes/kept-code.md).
    env = dict(os.environ, XDG_CACHE_HOME=f"{own}/cache", TMPDIR=f"{own}/tmp", TESSERA_BACKEND="../backend/target/release", TESSERA_KEEP_CODE="0")
    env.pop("TESSERA_TEST_ALL", None)
    memory.take(size)
    try:
        p = subprocess.Popen(
            ["systemd-run", "--user", "--scope", "--quiet", "--collect", "--expand-environment=no", f"--unit={group}", *limits, "sh", "-c", script],
            cwd=f"{copy}/_build/default/test", env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        found, finder, codes, said, starved = None, None, {}, [""], False
        for line in p.stdout:
            line = line.rstrip("\n")
            said.append(line)
            if line.startswith("EXIT "):
                _, name, code = line.split()
                codes[name] = int(code)
            elif line.startswith(("FAILED", "seed", "Fatal error")):
                found = line
                seed = re.match(r"seed (\d+)", line)
                if seed:
                    finder = f"random {seed[1]}"
                elif line.startswith("FAILED"):
                    # The suite says both lines at once.
                    finder = part if part in ALONE.values() else said[-2][5:] if said[-2].startswith("PART ") else "kept"
                break
        at = subprocess.run(["systemctl", "--user", "show", "-P", "ControlGroup", group], capture_output=True, text=True).stdout.strip()
        control = f"/sys/fs/cgroup{at}" if at else f"/sys/fs/cgroup/gone/{group}"
        try:
            starved = "oom_kill 0\n" not in read(f"{control}/memory.events").decode()
        except OSError:
            starved = True  # nobody knows
        end(group, control, p)
        return found, finder, codes, "\n".join(said), starved
    finally:
        memory.give(size)
        own_folder.remove(f"{own}/tmp")


def end(group, control, p):
    """All that still runs in there."""
    try:
        with open(f"{control}/cgroup.kill", "w") as f:
            f.write("1")
    except OSError:
        # Also if nobody could say where the group is.
        for words in (["kill", "-s", "KILL", group], ["stop", group]):
            subprocess.run(["systemctl", "--user", *words], capture_output=True)
    p.stdout.close()
    p.wait()
    # The same name is needed again.
    for _ in range(1000):
        if not os.path.exists(control):
            return
        time.sleep(0.005)
    subprocess.run(["systemctl", "--user", "stop", group], capture_output=True)


def build(copy, with_rust=False, made=False):
    """None, or why it cannot be built. The files for the tests are put in their places too."""
    # For made always both: the mistake before in this copy may have been one in Rust.
    if with_rust or made:
        code, out = run(f"{copy}/backend", "./build", "normal")
        if code:
            return out
    if made:
        code, out = run(f"{copy}/backend", "./build", "count")
        if code:
            return out
    code, out = run(copy, "dune", "build", "--root", ".", "-j", "8" if len(wanted) > FEW else "4", "@default", "@runtest", *(["@made"] if made else []), TESSERA_PLANTED="files")
    if code:
        return out
    # The library is only a text for dune. The compiler reads it.
    # If it does not end, the tests decide.
    limited = 'ulimit -v 2097152 && ulimit -t 5 && exec "$0" "$@"'
    _, out = run(copy, "sh", "-c", limited, "_build/default/bin/main.exe", "check", "programs/birds/program.tes", XDG_CACHE_HOME=f"{os.path.dirname(copy)}/cache")
    return out if out.startswith("library:") else None


def of_random(copy):
    """All that the random programs depend on."""
    names = ("test/random_programs.exe", *(f"backend/target/release/{name}" for name in OF_RUST))
    return digest(*(read(f"{copy}/_build/default/{name}") for name in names))


def by_the_machine(found):
    """No room or no more processes: that says nothing about a mistake."""
    return re.search(r"ENOSPC|EAGAIN|EMFILE|ENFILE|EDQUOT", found) or shutil.disk_usage(FOLDER).free < 1 << 29


def judge(found, codes, out, starved, all_of=("suite", "kept")):
    """(result, what the tests said) of a complete run"""
    if found and by_the_machine(found):
        return "ENDED", f"the machine and not a test: {found[:80]}"
    if found and starved:
        return "ENDED", "too much memory"
    if found:
        return "found", found[:110]
    # Not found: a busy machine ends them too. Each program has a limit of its own, which the tests report.
    if any(code >= 128 for code in codes.values()) or not set(all_of) <= set(codes):
        return "ENDED", "the tests were ended: too much memory or time"
    if f"{all_of[0]}:" not in out:
        return "NOT RUN", out.strip()[-300:] or "nobody ran the tests"
    return ("UNCLEAR", "no test failed, but: " + out.strip()[-300:]) if any(codes.values()) else ("MISSED", "")


def attempt(copy, path, first, kind):
    """(result, what the tests said, the part that found it)"""
    broken = build(copy, path.startswith("backend/"), kind in COUNTING)
    if broken is not None:
        return "BROKEN", broken.strip()[-300:], None
    if kind != "tests":
        found, finder, codes, out, starved = tests(copy, kind)
        return *judge(found, codes, out, starved, [kind]), finder
    if first:
        found, _, _, _, starved = tests(copy, first)
        if found and not starved and not by_the_machine(found):
            return "found", found[:110], first
    # Not beside the one without a mistake, for which the memory of a small run is too little (bn-2k2l). If that one fails, all ends.
    base_test.result()
    # From here on each one begins with what that run has kept.
    global BASE_IS_TESTED
    BASE_IS_TESTED = True
    found, finder, codes, out, starved = tests(copy, same_random=of_random(copy) == BASE_RANDOM)
    return *judge(found, codes, out, starved), finder


# ---------------------------------------------------------------- the copies


def make_base(with_rust):
    """One copy, built and tested without a mistake."""
    copy = f"{BASE}/tessera"
    shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(*SKIPPED))
    os.makedirs(f"{copy}/backend/target/release")
    if with_rust:
        shutil.copytree(f"{ROOT}/backend/target", f"{copy}/backend/target", dirs_exist_ok=True)
    else:
        # ./check has built them a moment ago.
        for name in OF_RUST:
            shutil.copy2(f"{ROOT}/backend/target/release/{name}", f"{copy}/backend/target/release/{name}")
    return copy


def stop(*_):
    """The tests run in groups of their own, which nobody else ends."""
    folder = globals().get("FOLDER")
    subprocess.run(["systemctl", "--user", "kill", "-s", "KILL", f"tessera-planted-{os.getpid()}-*.scope"], capture_output=True)
    if folder:
        own_folder.remove(folder)
    os._exit(143)


ending = threading.Lock()


def need_good(result, said, out=""):
    """`out`: all that the tests said. Its end has what a test wanted and got."""
    if result != "MISSED":
        # Only the first one speaks: the others fail because it ends their tests.
        ending.acquire()
        more = "\n".join(out.strip().split("\n")[-60:])
        print(f"without a mistake the tests should run and pass, but: {result}, {said}\n{more}".rstrip(), file=sys.stderr, flush=True)
        stop()


def build_base(copy, with_rust, made):
    broken = build(copy, with_rust, made)
    if broken is not None:
        need_good("BROKEN", broken.strip()[-300:])


OF_RUST = ("tessera-object", "tessera-runtime.o", "tessera-libc.so")


def stands(copy):
    """`tessera test` keeps what passed only if these files are the same behind the tests as before, with the time of their last change (ctime).
    A link to such a file that is made or removed counts as a change."""
    found = [os.stat(f"{copy}/_build/default/backend/target/release/{name}") for name in OF_RUST]
    return [(s.st_ino, s.st_size, s.st_ctime_ns) for s in found]


def test_base(copy, kinds):
    # The clones get what the last one of these keeps, so it is the one that most of them run.
    for kind in sorted(kinds - {"tests"}):
        found, _, codes, out, starved = tests(copy, kind)
        need_good(*judge(found, codes, out, starved, [kind]), out)
    if "tests" in kinds:
        before = stands(copy)
        found, _, codes, out, starved = tests(copy)
        if stands(copy) != before:
            need_good("DISTURBED", "somebody has changed or linked the Rust parts of the copy while its tests ran", out)
        need_good(*judge(found, codes, out, starved), out)


def test_alone(copies, parts):
    """Without a mistake each of these parts passes by itself, or it would "find" every mistake. In clones in which nothing was planted yet."""
    waiting = queue.Queue()
    for part in parts:
        waiting.put(part)

    def work(copy):
        while True:
            try:
                part = waiting.get_nowait()
            except queue.Empty:
                return
            found, _, codes, out, starved = tests(copy, part)
            if found or starved or any(codes.values()) or not codes:
                need_good("the part alone does not", f"{part}: {found or 'see below'}", out)

    with concurrent.futures.ThreadPoolExecutor(len(copies)) as pool:
        list(pool.map(work, copies))


def clone(number, with_rust):
    """What dune and cargo make are links: both replace such files and never write into them. What is written into is copied, and so are the Rust
    parts: see stands. With links, a clone that was made or built anew while the others ran their tests made some of these fail
    now and then (2026-12-29)."""
    copy = f"{FOLDER}/{number}/tessera"
    os.makedirs(os.path.dirname(copy))
    base = f"{BASE}/tessera"
    shutil.copytree(base, copy, ignore=shutil.ignore_patterns("_build", "target"))

    def link_or_copy(old, new):
        if os.path.dirname(old) == f"{base}/_build" or os.path.basename(old) in OF_RUST:
            shutil.copy2(old, new)
        else:
            os.link(old, new, follow_symlinks=False)

    shutil.copytree(f"{base}/_build", f"{copy}/_build", symlinks=True, copy_function=link_or_copy)
    if with_rust:
        shutil.copytree(f"{base}/backend/target", f"{copy}/backend/target")
    else:
        os.makedirs(f"{copy}/backend/target/release")
        for name in OF_RUST:
            shutil.copy2(f"{base}/backend/target/release/{name}", f"{copy}/backend/target/release/{name}")
    return copy


def plant(entry, free):
    name, path, old, new, kind = entry
    copy = free.get()
    try:
        with open(f"{copy}/{path}") as f:
            text = f.read()
        if text.count(old) != 1:
            return "OUT OF DATE", f"these lines stand {text.count(old)} times in {path}", None
        with open(f"{copy}/{path}", "w") as f:
            f.write(text.replace(old, new))
        try:
            return attempt(copy, path, first_of(entry), kind)
        finally:
            with open(f"{copy}/{path}", "w") as f:
                f.write(text)
    finally:
        free.put(copy)


# What the first ones make of a program is what the others get. 44cad898 put a small function in the place of its call (cases.ml), and a mistake in memory.ml was no longer found by the
# test made for it: nobody was told until somebody changed memory.ml. Not plan_check.ml: its mistakes are found by plans written by hand, which no pass touches (and 25 s more).
IN_FRONT = {"src/cases.ml", "src/flat.ml", "src/joined.ml"}
BEHIND = {"src/memory.ml", "src/opened_as.ml"}


def with_those_behind(files):
    return files | BEHIND if files & IN_FRONT else files


def changed_since(commit, tested=None):
    """The entries in files that differ from what this folder has in common with the commit, and those that are new. `tested`: a commit in which they were
    all found. Then only those whose file, or whose own text, is not as it was there."""
    def git(*words):
        r = subprocess.run(["git", "-C", ROOT, *words], capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"git {' '.join(words)}: {r.stderr.strip()}")
        return r.stdout

    # In a copy inside of another repository Git would speak of that one, and nothing here would seem to have changed.
    if git("rev-parse", "--show-prefix").strip():
        sys.exit(f"{ROOT} is no repository of its own, so nobody knows what has changed there")
    base = git("merge-base", "HEAD", commit).strip()
    names = lambda *words: {name for name in git(*words).split("\0") if name}
    files = names("diff", "-z", "--name-only", "--no-renames", base) | names("ls-files", "-z", "--others", "--exclude-standard")
    asked = with_those_behind(files)
    there = names("ls-tree", "-z", "-r", "--name-only", base, "--", "test/planted/")
    old = {e for path in files & there for e in entries_of(path, git("show", f"{base}:{path}"))}
    found, gone = [], []
    for path in sorted(glob.glob(f"{ROOT}/test/planted/*.txt")):
        with open(path) as f:
            here = [e for e in entries_of(path, f.read()) if not is_asleep(e)]
        short = os.path.relpath(path, ROOT)
        for e in here:
            file = f"{ROOT}/{e[1]}"
            if not os.path.exists(file) or read(file).decode().count(e[2]) != 1:
                gone.append(f"OUT OF DATE  {e[0]} | its lines do not stand exactly once in {e[1]}")
            if e[1] in asked or short in files and e not in old:
                found.append(e)
    if gone:
        sys.exit("\n".join(gone))
    if tested:
        since = names("diff", "-z", "--name-only", "--no-renames", tested)
        there = set(names("ls-tree", "-z", "-r", "--name-only", tested, "--", "test/planted/"))
        old = {e for path in since & there for e in entries_of(path, git("show", f"{tested}:{path}"))}
        # Where an entry stands does not matter, except for the few files whose mistakes only one program has to find: `entries_of` puts that into the entry.
        same = {e for path in there - since for e in entries_of(path, git("show", f"{tested}:{path}"))}
        since = with_those_behind(since)
        found = [e for e in found if e[1] in since or e not in old | same]
    return found


def is_of_rust(entry):
    return entry[1].startswith("backend/") or entry[4] in COUNTING


def first_of(entry):
    """The part that found it the last time, or None. In ALONE there is only one."""
    return None if entry[4] != "tests" else before.get(f"{entry[1]}: {entry[0]}", {}).get("first")


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGINT, stop)
# The terminal was closed. Not with nohup.
if signal.getsignal(signal.SIGHUP) != signal.SIG_IGN:
    signal.signal(signal.SIGHUP, stop)
again = "--again" in sys.argv
rest = [w for w in sys.argv[1:] if w not in ("--again", "--count")]
in_turn = rest[:1] == ["--changed"] and rest[2:3] == ["--since"]
if in_turn:
    MEMORY = MEMORY_IN_TURN
if not rest:
    MEMORY = MEMORY_FOR_ALL
if rest[:1] == ["--changed"]:
    if len(rest) != (4 if in_turn else 2):
        sys.exit("write ./check planted --changed main, or ./check planted --changed main --since COMMIT")
    wanted = changed_since(rest[1], rest[3] if in_turn else None)
    if not wanted:
        print("none" if "--count" in sys.argv else "0 of 0 found: no planted mistake is new or in a file that changed")
        sys.exit()
else:
    words = " ".join(rest)
    wanted = [e for e in entries() if not is_asleep(e) and (words in e[0] or words in e[1] or words == e[4] != "tests")]
if "--count" in sys.argv:
    # For ./check, which chooses the lock.
    print("turn" if in_turn else "all" if not rest else "few" if len(wanted) <= FEW else "many")
    sys.exit()
if not wanted:
    sys.exit(f"no planted mistake has '{words}' in its name or file")
if wanted and not SLICE:
    sys.exit("start it with ./check planted --python, which gives it a limit for its memory")
if subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"]).returncode:
    sys.exit("this needs systemd-run: without limits, a planted mistake can use up all memory of the machine")
BASE_IS_TESTED = False
bad = same = 0
news = {}
before = kept()
with own_folder.folder("planted") as FOLDER:
    BASE = f"{FOLDER}/base"
    rust = [e for e in wanted if is_of_rust(e)]
    base = make_base(bool(rust))
    all_files = everything(base)
    counting = f"{ROOT}/backend/target/count/release/tessera-runtime.o"
    # It is built from files that count already. If somebody has built another one, that counts too.
    counting = digest(read(counting)) if any(e[4] in COUNTING for e in wanted) and os.path.exists(counting) else ""
    key = lambda entry: digest(all_files, *entry, counting if entry[4] in COUNTING else "")
    now = time.time()

    def is_known(entry):
        was = before.get(f"{entry[1]}: {entry[0]}", {})
        return not again and was.get("found") == key(entry) and 0 <= now - was.get("found_at", 0) < DAY

    to_run = [e for e in wanted if not is_known(e)]
    if to_run:
        kinds = {e[4] for e in to_run}
        build_base(base, bool(rust), bool(kinds & set(COUNTING)))
        BASE_RANDOM = of_random(base)
        # For many, what the programs said without a mistake is worth waiting for: most of them do not have to run again. A few run beside it, and
        # say nothing before it has passed.
        base_test = concurrent.futures.ThreadPoolExecutor(1).submit(test_base, base, kinds)
        if len(wanted) > FEW:
            base_test.result()
            BASE_IS_TESTED = True
        copies = min(COPIES_FOR_FEW if len(wanted) <= FEW else COPIES_IN_TURN if in_turn else COPIES_FOR_ALL if not rest else COPIES, len(to_run))
        copies = min(copies, int(SIZE.split()[0]))  # by the memory that is free: room.py
        # Those with Rust need its large folder, so only a few of the copies have it.
        rust = [e for e in to_run if is_of_rust(e)]
        for_rust = min(len(rust), max(1, copies // 4)) if rust else 0
        others = min(copies - for_rust, len(to_run) - len(rust))
        if rust and len(to_run) > len(rust):
            others = max(1, others)
        free = {True: queue.Queue(), False: queue.Queue()}
        clones = [clone(i, i < for_rust) for i in range(for_rust + others)]
        test_alone(clones, sorted({part for part in map(first_of, to_run) if part}))
        for i, copy in enumerate(clones):
            free[i < for_rust].put(copy)
        pools = {True: concurrent.futures.ThreadPoolExecutor(max(1, for_rust)), False: concurrent.futures.ThreadPoolExecutor(max(1, others))}
        # What nothing found the last time takes longest, up to 90 seconds if it never ends. So it begins; but of few it waits for the run without a mistake.
        running = {e: pools[is_of_rust(e)].submit(plant, e, free[is_of_rust(e)]) for e in sorted(to_run, key=lambda e: (first_of(e) is not None) != (len(wanted) <= FEW))}
        base_test.result()
    for entry in wanted:
        name, path = entry[:2]
        if entry not in (running if to_run else {}):
            same += 1
            continue
        result, said, first = running[entry].result()
        bad += result != "found"
        print(f"{result:12} {name} | {said}", flush=True)
        # What was found with these files before and is not now, as with --again, must not count as found the next time.
        news[f"{path}: {name}"] = {"first": first, "at": now, "found": key(entry), "found_at": now} if result == "found" else {"found": None}
    keep(news)
took = time.time() - BEGAN
print(f"{len(wanted) - bad} of {len(wanted)} found, in {took // 60:.0f}:{took % 60:02.0f} minutes" + (f"; {same} of them before, with exactly these files" if same else ""))
sys.exit(1 if bad else 0)
