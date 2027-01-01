"""./check land: does ./land bring into main what was tested, all of it, and nothing else? And do those who use ./finish come one after the other?

Three times in two days a landing took out what another one had just brought in (2026-12-30). So this runs the real ./land in throwaway repositories, whose
`origin` is a folder beside them. Their ./check is a small script: it waits, or changes main, at the moment that a case is about.
"""

import concurrent.futures
import contextlib
import fcntl
import os
import shutil
import re
import signal
import subprocess
import sys
import time

import own_folder

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The name of the folder in which it runs says whether main or a workspace is tested. `work/NAME` runs once, with the root as its $1.
CHECK = """#!/bin/sh
work=$(git rev-parse --path-format=absolute --git-common-dir)/../../work
name=$(basename "$PWD")
echo "$name $*" >> "$work/log"
# These run beside others: one has a script of its own, and what the other one says decides nothing.
if [ "$1" = quick ]; then exit 1; fi
if [ "$1" = beside ]; then [ ! -f "$work/$name.beside" ] || sh "$work/$name.beside" || exit 1; exit 0; fi
if [ -f "$work/$name" ]; then mv "$work/$name" "$work/$name.now"; sh "$work/$name.now" "$work/../repo" || exit 1; fi
[ ! -f broken ]
"""
# In the place of test/planted.py. ./finish asks it whether the entries are up to date.
COUNT = "print('few')\n"
# In the place of test/once.py, which has cases of its own below: ./check runs each time.
ALWAYS = "import os\nos.execv('./check', ['./check'])\n"


class Wrong(Exception):
    pass


class Repository:
    def __init__(self, scripts, top):
        self.top = top
        self.root = os.path.join(self.top, "repo")
        os.makedirs(os.path.join(self.root, ".bones/events"))
        os.mkdir(os.path.join(self.top, "work"))
        self.git("init", "-q", "--bare", "-b", "main", "../origin.git")
        self.git("init", "-q", "-b", "main")
        # Nothing of the user's own settings, and no name of theirs.
        for key, value in [("user.name", "test"), ("user.email", "test@example.invalid"), ("commit.gpgsign", "false"), ("core.hooksPath", "/dev/null")]:
            self.git("config", key, value)
        self.git("remote", "add", "origin", "../origin.git")
        self.started = []
        self.once = scripts["once.py"]
        # What passed in another case must not count here.
        self.env = {**os.environ, "XDG_CACHE_HOME": os.path.join(self.top, "cache"), "TESSERA_FINISH_SAID": os.path.join(self.top, "said")}
        for name in "land", "finish":
            shutil.copy(scripts[name], os.path.join(self.root, name))
        os.mkdir(os.path.join(self.root, "test"))
        for name, text in {"../work/log": "", "check": CHECK, "test/planted.py": COUNT, "test/once.py": ALWAYS, "one": "1\n2\n3\n4\n5\n6\n7\n8\n", "two": "2\n", ".bones/events/1.events": "first\n", ".bones/lock": ""}.items():
            self.write(name, text)
        os.chmod(os.path.join(self.root, "check"), 0o755)
        self.commit("the first")
        # It writes into .gitignore.
        self.run("maw", "init")
        self.commit("maw")
        self.run("maw", "epoch", "sync")
        self.git("push", "-qu", "origin", "main")

    def run(self, *words, at=None, fine=True):
        done = subprocess.run(words, cwd=at or self.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60)
        if fine and done.returncode:
            raise Wrong(f"{' '.join(words)}: {done.stdout}")
        return done.stdout

    def git(self, *words, at=None):
        return self.run("git", *words, at=at).strip()

    def write(self, name, text, at=None):
        path = os.path.join(at or self.root, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as file:
            file.write(text)

    def commit(self, message, at=None):
        self.git("add", "-A", at=at)
        self.git("commit", "-qm", message, at=at)

    def space(self, name):
        return os.path.join(self.root, ".maw/workspaces", name)

    def workspace(self, name, files, start="main"):
        """A new workspace with one commit that writes these files."""
        self.run("maw", "ws", "create", name, "--from", start)
        for file, text in files.items():
            self.write(file, text, at=self.space(name))
        self.commit(name, at=self.space(name))

    def when(self, name, script):
        """What the next ./check does there. `name`: a workspace, or `repo` for main. $1 is the root."""
        self.write(f"../work/{name}", script)

    def start(self, name):
        return subprocess.Popen(["./land", name, f"message of {name}"], cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=self.env)

    def finish(self, name, seconds=60, tested=False):
        words = [os.path.join(self.root, "finish"), *(["--tested"] if tested else []), name, f"message of {name}"]
        env = {**self.env, "TESSERA_TURN_SECONDS": str(seconds)}
        self.started.append(subprocess.Popen(words, cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env, start_new_session=True))
        return self.started[-1]

    def leave(self):
        """Ends all that a case has started, before its folder goes away."""
        for name in "go", "stop":
            self.write(f"../work/{name}", "")
        for one in self.started:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(one.pid, signal.SIGKILL)
        for _ in range(1000):
            if not any(self.is_ours(pid) for pid in os.listdir("/proc") if pid.isdigit()):
                return
            time.sleep(0.01)

    def is_ours(self, pid):
        try:
            return os.readlink(f"/proc/{pid}/cwd").startswith(os.path.realpath(self.top))
        except OSError:
            return False

    def until(self, what, test):
        """Waits until this is so."""
        for _ in range(3000):
            if test():
                return
            time.sleep(0.01)
        raise Wrong(f"it does not come to this: {what}")

    def tickets(self):
        folder = os.path.join(self.root, ".maw/turn")
        return [one[10:] for one in sorted(os.listdir(folder)) if re.match(r"\d{9}-", one)] if os.path.isdir(folder) else []

    def is_there(self, name):
        return os.path.exists(os.path.join(self.top, "work", name))

    def runs(self, words):
        with open(os.path.join(self.top, "work/log")) as file:
            return file.read().split("\n").count(words)

    def log(self, name):
        """What ./check was asked for there."""
        with open(os.path.join(self.top, "work/log")) as file:
            return [line[len(name) + 1:] for line in file.read().split("\n") if line.startswith(f"{name} ")]

    def landed(self):
        """The messages of those that have landed, the first one first."""
        return [one[-1] for one in reversed(self.git("log", "--format=%s", "main").split("\n")) if one.startswith("message of ")]

    def land(self, name):
        return self.end(self.start(name))

    def end(self, landing):
        said, _ = landing.communicate(timeout=60)
        return landing.returncode == 0, said

    def files(self, commit):
        """All files there without the bones, with their texts."""
        names = self.git("ls-tree", "-r", "--name-only", commit).split("\n")
        return {name: self.git("show", f"{commit}:{name}") for name in names if not name.startswith(".bones/")}


def want(what, got, wanted):
    if got != wanted:
        raise Wrong(f"{what}: got {got!r}, wanted {wanted!r}")


def pushed(repo, wanted, said):
    """What GitHub would have now: the first files with these changes, and main has the same. Nothing lies around."""
    repo.git("fetch", "-q")
    files = {**repo.first, **{name: text.strip() for name, text in wanted.items() if text is not None}}
    files = {name: text for name, text in files.items() if name not in wanted or wanted[name] is not None}
    for commit in "origin/main", "main":
        got = repo.files(commit)
        different = sorted(name for name in {*got, *files} if got.get(name) != files.get(name))
        if different:
            raise Wrong(f"other files in {commit} than wanted: {', '.join(different)}\n{said}")
    want("what is not committed", repo.git("status", "--porcelain"), "")


def one(repo):
    """One landing"""
    repo.workspace("a", {"new": "a\n", "two": "changed\n"})
    fine, said = repo.land("a")
    want(said, fine, True)
    pushed(repo, {"new": "a\n", "two": "changed\n"}, said)
    want("the workspace is there", os.path.exists(repo.space("a")), False)
    want("the message", repo.git("log", "--format=%s", "-3").split("\n").count("message of a"), 1)


def moved_while_testing(repo):
    """Main gets a commit while the tests of the workspace run"""
    repo.workspace("a", {"new": "a\n"})
    repo.when("a", 'cd "$1" && echo b > other && git add other && git commit -qm other && git push -q\n')
    fine, said = repo.land("a")
    want(said, fine, False)
    pushed(repo, {"other": "b\n"}, said)
    repo.git("merge", "-q", "--no-edit", "main", at=repo.space("a"))
    fine, said = repo.land("a")
    want(said, fine, True)
    pushed(repo, {"other": "b\n", "new": "a\n"}, said)


# What ./check says if only a cost is too high.
SLOW = [
    'File "test/dune", line 72, characters 0-1808:', "72 | (rule", "suite: 3948 checks passed, 0 failed; 259 of 259 programs unchanged, not run again",
    "suite: 22.6 G instructions, 2.3 of at most 4 s of CPU (few programs had to run again)", "TOO SLOW: by far", "check: FAILED (exit 1; 130 and more: too much memory or time)",
]


def says(lines):
    return "cat <<'END'\n" + "\n".join(lines) + "\nEND\nexit 1\n"


def slow_at_first(repo):
    """Only the first run in main is too slow"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("repo", says(SLOW))
    fine, said = repo.land("a")
    want(said, fine, True)
    first = os.path.join(repo.root, ".maw/check-a-in-main.txt.first")
    want(said, "TOO SLOW: by far" in said and "once more" in said and first in said, True)
    with open(first) as file:
        want("what the first run said", file.read(), "\n".join(SLOW) + "\n")
    pushed(repo, {"new_a": "a\n"}, said)


def slow_twice(repo, name, second):
    repo.workspace(name, {f"new_{name}": "a\n"})
    # The first run writes down what the next one does.
    next_one = "cat > \"$1/../work/repo\" <<'NEXT'\n" + says(second) + "NEXT\n"
    repo.when("repo", next_one + says(SLOW))
    before = repo.git("rev-parse", "origin/main")
    fine, said = repo.land(name)
    want(said, fine, False)
    want(said, ("once more" in said, "NOT pushed" in said), (True, True))
    for file, lines in ("", second), (".first", SLOW):
        with open(os.path.join(repo.root, f".maw/check-{name}-in-main.txt{file}")) as there:
            want(f"what is kept of the {'first' if file else 'second'} run", there.read(), "\n".join(lines) + "\n")
    repo.git("fetch", "-q")
    want("what was pushed", repo.git("rev-parse", "origin/main"), before)


def slow_and_slow(repo):
    """Too slow in main, twice: nothing is pushed, and what both runs said is kept"""
    slow_twice(repo, "a", SLOW)


def slow_and_failed(repo):
    """Too slow in main, and then a test fails: the same"""
    slow_twice(repo, "a", ["FAILED a test", "suite: 3947 checks passed, 1 failed; none"])


def slow_and_wrong(repo):
    """Too slow in main, and something else fails in the same run: there is no second one"""
    others = {
        "a failed test": ["FAILED a test"] + SLOW,
        "a failed test that only the number shows": [line.replace(" 0 failed", " 1 failed") for line in SLOW],
        "random programs": ['File "test/dune", line 90, characters 0-10:', "59 of 60 agree"] + SLOW,
        "a build": ["Error: Unbound value a"] + SLOW,
        "a crash": ["Fatal error: exception Not_found"] + SLOW,
        "a run that was ended": SLOW[:-1] + ["check: FAILED (exit 143; 130 and more: too much memory or time)"],
    }
    repo.workspace("a", {"new": "a\n"})
    for what, lines in others.items():
        repo.when("repo", says(lines))
        before = repo.git("rev-parse", "origin/main")
        fine, said = repo.land("a")
        want(f"{what}: {said}", (fine, "once more" in said), (False, False))
        repo.git("fetch", "-q")
        want("what was pushed", repo.git("rev-parse", "origin/main"), before)
        # As before the landing.
        repo.git("reset", "-q", "--hard", "origin/main")


def two_at_once(repo):
    """Two landings whose tests run at the same time"""
    both = 'cd "$1/../work" && : > %s.ready && while [ ! -f a.ready ] || [ ! -f b.ready ]; do sleep 0.01; done\n'
    ours = {"a": {"new_a": "a\n", "one": "A\n2\n3\n4\n5\n6\n7\n8\n"}, "b": {"new_b": "b\n", "one": "1\n2\n3\n4\n5\n6\n7\nB\n"}}
    for name, files in ours.items():
        repo.workspace(name, files)
        repo.when(name, both % name)
    # Whoever is first is so for a while: the other one has to wait for the push, and look at main again behind it.
    repo.when("repo", "sleep 0.3\n")
    landings = {name: repo.start(name) for name in ours}
    ended = {name: repo.end(landing) for name, landing in landings.items()}
    said = "\n".join(text for _, text in ended.values())
    want(f"how many have landed\n{said}", sorted(fine for fine, _ in ended.values()), [False, True])
    first, second = sorted(ours, key=lambda name: not ended[name][0])
    pushed(repo, ours[first], said)
    repo.git("merge", "-q", "--no-edit", "main", at=repo.space(second))
    fine, said = repo.land(second)
    want(said, fine, True)
    pushed(repo, {"new_a": "a\n", "new_b": "b\n", "one": "A\n2\n3\n4\n5\n6\n7\nB\n"}, said)


def new_land(repo):
    """The landing replaces ./land itself while it runs"""
    with open(os.path.join(repo.root, "land")) as file:
        text = file.read()
    longer = text.replace("#!/bin/sh\n", "#!/bin/sh\n" + "# another line\n" * 300)
    repo.workspace("a", {"land": longer, "new": "a\n"})
    fine, said = repo.land("a")
    want(said, fine, True)
    pushed(repo, {"land": longer, "new": "a\n"}, said)


def on_another_workspace(repo):
    """A workspace made from the commit of another one, which has landed meanwhile"""
    repo.workspace("a", {"new_a": "a\n", "two": "a\n"})
    repo.workspace("b", {"new_b": "b\n"}, start=repo.git("rev-parse", "HEAD", at=repo.space("a")))
    fine, said = repo.land("a")
    want(said, fine, True)
    repo.git("merge", "-q", "--no-edit", "main", at=repo.space("b"))
    fine, said = repo.land("b")
    want(said, fine, True)
    pushed(repo, {"new_a": "a\n", "two": "a\n", "new_b": "b\n"}, said)


def taken_out(repo):
    """What the workspace removes is gone, and what main has removed stays away"""
    repo.workspace("a", {"new": "a\n"})
    repo.git("rm", "-q", "two", at=repo.space("a"))
    repo.commit("without two", at=repo.space("a"))
    fine, said = repo.land("a")
    want(said, fine, True)
    pushed(repo, {"new": "a\n", "two": None}, said)


def kept(repo, said, name, first):
    """`said` shows the line that says what failed, and names the file with all of it."""
    path = os.path.join(repo.root, ".maw", name)
    want(f"{said}: the line and the file", (first in said.split("\n"), path in said), (True, True))
    with open(path) as file:
        want(name, file.read(), f"{first}\nmore of it\n")


def fails(repo):
    """Tests that fail, in the workspace or only in main: nothing is pushed, and what they said is kept"""
    repo.workspace("a", {"broken": "x\n"})
    repo.when("a", "echo FAILED in a; echo more of it >&2; exit 1\n")
    fine, said = repo.land("a")
    want(said, fine, False)
    kept(repo, said, "check-a.txt", "FAILED in a")
    pushed(repo, {}, said)
    repo.workspace("b", {"new": "b\n"})
    repo.when("repo", "echo FAILED in main; echo more of it >&2; exit 1\n")
    fine, said = repo.land("b")
    want(said, fine, False)
    kept(repo, said, "check-b-in-main.txt", "FAILED in main")
    repo.git("fetch", "-q")
    want("what was pushed", repo.files("origin/main"), repo.first)


def bones(repo):
    """Lines about tasks from both sides"""
    repo.workspace("a", {"new": "a\n", ".bones/events/1.events": "first\nfrom a\n"})
    repo.when("a", 'echo "from main" >> "$1/.bones/events/1.events"; cd "$1" && git add .bones && git commit -qm Bones\n')
    fine, said = repo.land("a")
    want(said, fine, True)
    pushed(repo, {"new": "a\n"}, said)
    want("the lines", sorted(repo.git("show", "origin/main:.bones/events/1.events").split("\n")), ["first", "from a", "from main"])


LINES = {"a": "A\n2\n3\n4\n5\n6\n7\n8\n", "b": "1\n2\n3\nB\n5\n6\n7\n8\n", "c": "1\n2\n3\n4\n5\n6\n7\nC\n"}


def three_at_once(repo):
    """Three whose tests run at the same time: each lands with one call, and tests at most once more, in its turn"""
    for name, text in LINES.items():
        repo.workspace(name, {f"new_{name}": f"{name}\n", "one": text})
        repo.when(name, 'cd "$1/../work" && : > %s.ready && while [ ! -f a.ready ] || [ ! -f b.ready ] || [ ! -f c.ready ]; do sleep 0.01; done\n' % name)
    landings = {name: repo.finish(name) for name in LINES}
    ended = {name: repo.end(landing) for name, landing in landings.items()}
    said = "\n".join(text for _, text in ended.values())
    want(said, [fine for fine, _ in ended.values()], [True] * 3)
    pushed(repo, {"new_a": "a\n", "new_b": "b\n", "new_c": "c\n", "one": "A\n2\n3\nB\n5\n6\n7\nC\n"}, said)
    first, *others = repo.landed()
    want("how often the first one was tested", repo.runs(f"{first} all suite"), 1)
    want("how often the others were tested", [repo.runs(f"{name} all suite") for name in others], [2, 2])
    want("the tickets", repo.tickets(), [])


MOVE = 'cd "$1" && mkdir -p src && echo m > src/moved && git add src && git commit -qm moved && git push -q\n'


def later(name, runs, script):
    """`script`, after so many other runs of ./check there."""
    for n in range(runs):
        script = f"cat > \"$1/../work/{name}\" <<'NEXT{n}'\n{script}NEXT{n}\n"
    return script


def then(name, *scripts):
    """These, one for each run of ./check there."""
    script = ""
    for n, one in reversed(list(enumerate(scripts))):
        # First, since `says` ends the run.
        script = f"cat > \"$1/../work/{name}\" <<'THEN{n}'\n{script}THEN{n}\n{one}" if script else one
    return script


def holds(repo, name):
    """This one has the turn, and what it tests there does not come to an end before work/go. Main moved while it was tested the first time."""
    repo.workspace(name, {f"new_{name}": f"{name}\n"})
    # In front of the turn there are two runs, `all` and `planted`.
    repo.when(name, later(name, 2, ': > "$1/../work/%s.in" && while [ ! -f "$1/../work/go" ]; do sleep 0.01; done\n' % name) + MOVE)


def in_order(repo):
    """Who comes first has the turn first"""
    holds(repo, "c")
    landings = [repo.finish("c")]
    repo.until("c has the turn", lambda: repo.is_there("c.in"))
    for name in "b", "a":
        repo.workspace(name, {f"new_{name}": f"{name}\n"})
        landings.append(repo.finish(name))
        repo.until(f"{name} waits", lambda: name in repo.tickets())
    want("nobody goes past it", repo.landed(), [])
    repo.write("../work/go", "")
    ended = [repo.end(landing) for landing in landings]
    want(ended, [fine for fine, _ in ended], [True] * 3)
    want("the order", repo.landed(), ["c", "b", "a"])
    pushed(repo, {"new_a": "a\n", "new_b": "b\n", "new_c": "c\n", "src/moved": "m\n"}, str(ended))


def dies_in_its_turn(repo):
    """Somebody dies in its turn: the next one has it at once"""
    holds(repo, "a")
    dead = repo.finish("a")
    repo.until("a has the turn", lambda: repo.is_there("a.in"))
    repo.workspace("b", {"new_b": "b\n"})
    landing = repo.finish("b")
    repo.until("b waits", lambda: "b" in repo.tickets())
    dead.kill()
    fine, said = repo.end(landing)
    repo.write("../work/go", "")
    dead.communicate(timeout=60)
    want(said, fine, True)
    pushed(repo, {"new_b": "b\n", "src/moved": "m\n"}, said)
    want("the tickets", repo.tickets(), [])


def takes_too_long(repo):
    """Somebody takes too long: the next one has the turn, and the first one does not land any more"""
    holds(repo, "a")
    slow = repo.finish("a", seconds=4)
    repo.until("a has the turn", lambda: repo.is_there("a.in"))
    # It hangs, and does not notice itself how long it takes.
    slow.send_signal(signal.SIGSTOP)
    repo.workspace("b", {"new_b": "b\n"})
    fine, said = repo.end(repo.finish("b", seconds=4))
    want(said, fine, True)
    # Its tests pass now, and it must not land all the same.
    repo.write("../work/go", "")
    slow.send_signal(signal.SIGCONT)
    fine, said = repo.end(slow)
    want(said, (fine, "took more than" in said), (False, True))
    pushed(repo, {"new_b": "b\n", "src/moved": "m\n"}, said)


def fails_in_its_turn(repo):
    """What passed alone fails with what another one has brought: it does not land, and the next one does"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", later("a", 2, "echo FAILED together; exit 1\n") + MOVE)
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, "FAILED together" in said), (False, True))
    repo.workspace("b", {"new_b": "b\n"})
    fine, said = repo.end(repo.finish("b"))
    want(said, fine, True)
    pushed(repo, {"new_b": "b\n", "src/moved": "m\n"}, said)


def past_the_turns(repo):
    """Somebody comes to main without a turn while ./land tests: once more, with that"""
    repo.workspace("a", {"new_a": "a\n"})
    # The first run is `all`, the second one `planted`, the third one that of ./land.
    repo.when("a", later("a", 2, MOVE))
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, "main has moved" in said), (True, True))
    pushed(repo, {"new_a": "a\n", "src/moved": "m\n"}, said)
    want("how often it was tested", repo.runs("a all suite"), 2)


def only_notes(repo):
    """Only notes came meanwhile: no test runs again"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", 'cd "$1" && mkdir -p notes && echo n > notes/n.md && git add notes && git commit -qm notes && git push -q\n')
    fine, said = repo.end(repo.finish("a"))
    want(said, fine, True)
    pushed(repo, {"new_a": "a\n", "notes/n.md": "n\n"}, said)
    want("how often it was tested", repo.runs("a all suite"), 1)


def conflict(repo):
    """The same line from two sides: it stops, and nothing lands"""
    repo.workspace("a", {"two": "a\n"})
    repo.write("two", "main\n")
    repo.commit("main")
    repo.git("push", "-q")
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, "STOP: conflicts: two" in said), (False, True))
    pushed(repo, {"two": "main\n"}, said)


def hangs_in_its_turn(repo):
    """What it tests in its turn never ends: it stops itself"""
    holds(repo, "a")
    fine, said = repo.end(repo.finish("a", seconds=2))
    want(said, (fine, "took more than" in said), (False, True))
    pushed(repo, {"src/moved": "m\n"}, said)


def builds_in_its_turn(repo):
    """What it builds in its turn never ends: the same"""
    repo.workspace("a", {"new_a": "a\n"})
    # Main moves while it tests, so it tests again in its turn, and then this hangs.
    repo.when("a", MOVE)
    # Not for ever: only ./check itself is ended here.
    repo.write("../work/a.beside", "[ -f ../../../src/moved ] || exit 0\nfor n in $(seq 100); do sleep 0.1; done\n")
    begun = time.time()
    fine, said = repo.end(repo.finish("a", seconds=2))
    want(said, (fine, "took more than" in said, time.time() - begun < 8), (False, True, True))


def stopped_while_it_waits(repo):
    """One that waits is stopped with Ctrl-Z: those behind it go past it after a while, and it does not land when it wakes up"""
    holds(repo, "c")
    first = repo.finish("c")
    repo.until("c has the turn", lambda: repo.is_there("c.in"))
    waiting = {}
    for name in "a", "b":
        repo.workspace(name, {f"new_{name}": f"{name}\n"})
        waiting[name] = repo.finish(name, seconds=3)
        repo.until(f"{name} waits", lambda: name in repo.tickets())
    waiting["a"].send_signal(signal.SIGSTOP)
    repo.write("../work/go", "")
    want("c", repo.end(first)[0], True)
    fine, said = repo.end(waiting["b"])
    want(said, fine, True)
    waiting["a"].send_signal(signal.SIGCONT)
    fine, said = repo.end(waiting["a"])
    want(said, (fine, "took more than" in said), (False, True))
    want("who landed", repo.landed(), ["c", "b"])


def what_the_turn_tests(repo):
    """In its turn it asks for all tests, and for the planted mistakes that the merge since the first tests can concern"""
    repo.workspace("a", {"new_a": "a\n"})
    tested = repo.git("rev-parse", "HEAD", at=repo.space("a"))
    repo.when("a", MOVE)
    fine, said = repo.end(repo.finish("a"))
    want(said, fine, True)
    # It has asked for `beside` at the same time as for the suite.
    want("what it asked for", [one for one in repo.log("a") if one not in ("beside", "quick")], ["all suite", "planted --changed main", "all suite", f"planted --changed main --since {tested}", ""])
    want("and beside it", [repo.log("a").count(one) for one in ("beside", "quick")], [2, 2])


def committed_while_it_waits(repo):
    """Somebody commits in the workspace while it waits for its turn: that was never tested, and does not land"""
    holds(repo, "c")
    first = repo.finish("c")
    repo.until("c has the turn", lambda: repo.is_there("c.in"))
    repo.workspace("a", {"new_a": "a\n"})
    landing = repo.finish("a")
    repo.until("a waits", lambda: "a" in repo.tickets())
    repo.write("untested", "x\n", at=repo.space("a"))
    repo.commit("untested", at=repo.space("a"))
    repo.write("../work/go", "")
    want("c", repo.end(first)[0], True)
    fine, said = repo.end(landing)
    want(said, (fine, "was tested" in said), (False, True))
    pushed(repo, {"new_c": "c\n", "src/moved": "m\n"}, said)


def committed_while_it_tests(repo):
    """The same during the tests, in front of the turn and in it"""
    commit = "echo x > untested && git add untested && git commit -qm untested\n"
    for name, script in ("a", later("a", 1, commit)), ("b", later("b", 3, commit) + MOVE):
        repo.workspace(name, {f"new_{name}": f"{name}\n"})
        repo.when(name, script)
        fine, said = repo.end(repo.finish(name))
        want(said, (fine, "was tested" in said), (False, True))
    pushed(repo, {"src/moved": "m\n"}, said)


def two_for_one(repo):
    """A second one for the same workspace stops at once"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", ': > "$1/../work/a.in" && while [ ! -f "$1/../work/go" ]; do sleep 0.01; done\n')
    first = repo.finish("a")
    repo.until("a tests", lambda: repo.is_there("a.in"))
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, "another ./finish" in said), (False, True))
    repo.write("../work/go", "")
    fine, said = repo.end(first)
    want(said, fine, True)
    pushed(repo, {"new_a": "a\n"}, said)


def ctrl_c_in_land(repo):
    """Ctrl-C while ./land tests main: the landing goes on to its end, and nobody else has the turn until then"""
    for name in "a", "b":
        repo.workspace(name, {f"new_{name}": f"{name}\n"})
    repo.when("repo", ': > "$1/../work/repo.in" && while [ ! -f "$1/../work/go" ]; do sleep 0.01; done\n')
    landing = repo.finish("a")
    repo.until("a is in main", lambda: repo.is_there("repo.in"))
    behind = repo.finish("b")
    repo.until("b waits", lambda: "b" in repo.tickets())
    os.killpg(landing.pid, signal.SIGINT)
    # And then somebody ends it for good: ./land still has the turn.
    time.sleep(0.2)
    os.killpg(landing.pid, signal.SIGKILL)
    time.sleep(0.5)
    want("b waits still", (behind.poll(), "b" in repo.tickets(), repo.runs("b ")), (None, True, 0))
    repo.write("../work/go", "")
    fine, said = repo.end(behind)
    want(said, fine, True)
    want("who landed", repo.landed(), ["a", "b"])
    pushed(repo, {"new_a": "a\n", "new_b": "b\n"}, said)


def ctrl_c_alone(repo):
    """Ctrl-C while ./land tests main, and nothing more: it says how that ended"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("repo", ': > "$1/../work/repo.in" && while [ ! -f "$1/../work/go" ]; do sleep 0.01; done\n')
    landing = repo.finish("a")
    repo.until("a is in main", lambda: repo.is_there("repo.in"))
    os.killpg(landing.pid, signal.SIGINT)
    time.sleep(0.2)
    repo.write("../work/go", "")
    fine, said = repo.end(landing)
    want(said, (fine, "goes on to its end" in said, "is in main" in said), (True, True, True))
    pushed(repo, {"new_a": "a\n"}, said)


def stops(repo):
    """All that has to stop it: each says why, ends with 1 and lands nothing"""
    fail = "echo FAILED x; exit 1\n"
    links = {"test/links.sh": "exit 1\n"}
    cases = [
        ("./check all", {}, fail, None),
        ("./check planted", {}, later("a", 1, fail), None),
        ("./check planted", {"test/planted.py": "import sys\nsys.exit('OUT OF DATE')\n"}, None, None),
        ("./check links", links, None, None),
        ("./land ended with 1", {}, later("a", 2, fail), None),
        ("./land ended with 1", {}, later("a", 2, "echo 'land: f does not have all of main, FAILED'; exit 1\n"), None),
        ("changes that are not committed", {}, None, "new_a"),
        ("marks of a conflict", {"new_a": "<<<<<<< a\n"}, None, None),
        ("./check beside", {}, None, None),
    ]
    for number, (why, files, script, dirty) in enumerate(cases):
        name = "abcdefghi"[number]
        if why == "./check beside":
            repo.when(f"{name}.beside", fail)
        repo.workspace(name, {"new_a": "a\n", **files})
        if script:
            repo.when(name, script.replace("work/a", f"work/{name}"))
        if dirty:
            repo.write(dirty, "other\n", at=repo.space(name))
        landing = repo.finish(name)
        _, said = repo.end(landing)
        want(f"{number}: {said}", (landing.returncode, f"STOP: {why}" in said or f"STOP: {name} has {why}" in said), (1, True))
    pushed(repo, {}, said)
    want("the tickets", repo.tickets(), [])
    for name in "", ".", "a/", "none":
        landing = repo.finish(name)
        want("a name of no workspace", ("there is no workspace" in repo.end(landing)[1], landing.returncode), (True, 1))


def costs(repo):
    """What the tests cost, changed on both sides: main's numbers, measured anew. If that fails, it stops"""
    os.makedirs(os.path.join(repo.root, "test/costs"))
    for name in "x", "y":
        repo.write(f"test/costs/{name}.txt", "1\n")
    repo.commit("costs")
    repo.run("maw", "epoch", "sync")
    repo.git("push", "-q")
    for name in "a", "b":
        repo.workspace(name, {"test/costs/x.txt": "2\n", "test/costs/y.txt": "2\n"})
    repo.write("test/costs/x.txt", "3\n")
    repo.git("rm", "-q", "test/costs/y.txt")
    repo.commit("other costs")
    repo.git("push", "-q")
    repo.when("b", "exit 1\n")
    fine, said = repo.end(repo.finish("b"))
    want(said, (fine, "STOP: ./check costs" in said), (False, True))
    repo.when("a", "echo 4 >> test/costs/x.txt\n")
    fine, said = repo.end(repo.finish("a"))
    want(said, fine, True)
    pushed(repo, {"test/costs/x.txt": "3\n4\n"}, said)


def made(repo):
    """What programs make, changed on both sides: made anew, but it stops if that is more than on either side"""
    row = "== birds\n   {}  new in all\n   {}  bytes\n\n== sales\n   {}  new in all\n"
    os.makedirs(os.path.join(repo.root, "test/made"))
    repo.write("test/made/costs.txt", row.format(9, 90, 9))
    repo.commit("made")
    repo.run("maw", "epoch", "sync")
    repo.git("push", "-q")
    for name in "a", "b", "c":
        repo.workspace(name, {"test/made/costs.txt": row.format(7, 70, 7)})
    repo.write("test/made/costs.txt", row.format(8, 80, 9))
    repo.commit("less")
    repo.git("push", "-q")
    write = "printf '%s' '{}' > test/made/costs.txt\n"
    repo.when("b", write.format(row.format(10, 60, 7)))
    fine, said = repo.end(repo.finish("b"))
    want(said, (fine, "STOP: birds makes 10 objects after the merge, and at most 8 before it" in said), (False, True))
    # main never changed sales, so what the workspace saved there counts.
    repo.when("c", write.format(row.format(6, 60, 9)))
    fine, said = repo.end(repo.finish("c"))
    want(said, (fine, "STOP: sales makes 9 objects after the merge, and at most 7 before it" in said), (False, True))
    repo.when("a", write.format(row.format(6, 60, 7)))
    fine, said = repo.end(repo.finish("a"))
    want(said, fine, True)
    pushed(repo, {"test/made/costs.txt": row.format(6, 60, 7)}, said)


COST = "notes/suite-cost.md"


def cost_file(line, **parts):
    total = sum(parts.values()) / 1000
    return f"Line: {line:.1f} G\n\nIn all: {total:.2f} G\n\n" + "".join(f"| {name} | {n} |\n" for name, n in parts.items())


def costs_now(**parts):
    """./check all, and what it costs."""
    return "mkdir -p _build/default/test\nprintf '%s' '" + "".join(f"{n} {name}\n" for name, n in parts.items()) + "' > _build/default/test/cost_of_all.txt\n"


def cost_there(repo):
    text = repo.git("show", f"main:{COST}")
    return re.search("Line: (.*) G", text)[1], dict(re.findall(r"^\| (\w+) \| (\d+) \|$", text, re.M))


def suite_cost(repo):
    """What the suite costs stands in main. A landing adds at most 0.3 G up to the line, 0.1 above, or repairs a wrong result, or the lead allows it; the line only goes down"""
    repo.write(".gitignore", repo.git("show", "main:.gitignore") + "\n_build/\n")
    repo.commit("_build")
    repo.run("maw", "epoch", "sync")
    repo.git("push", "-q")
    number = 0

    def lands(wanted, *runs, message=None, there=None, says=(), before=None):
        nonlocal number
        number += 1
        name = f"w{number}"
        repo.workspace(name, {f"new_{name}": "a\n"})
        repo.when(name, then(name, *runs))
        if before:
            repo.write("_build/default/test/cost_of_all.txt", before, at=repo.space(name))
        said_message = f"message of {name}" + (message or "")
        done = subprocess.run([os.path.join(repo.root, "finish"), name, said_message], cwd=repo.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=repo.env, timeout=60)
        want(f"{name}: {done.stdout}", (done.returncode == 0, repo.runs(f"{name} all suite")), (wanted, len(runs)))
        want(done.stdout, [one in done.stdout for one in says], [True] * len(says))
        if there:
            want(name, cost_there(repo), there)
        return done.stdout

    # The first one writes it down, whatever it is.
    lands(True, costs_now(good=40000, site=15000), there=("54.0", {"good": "40000", "site": "15000"}))
    # Above the line: 0.1 is allowed, more is not. The second run decides.
    lands(True, costs_now(good=40100, site=15000), there=("54.0", {"good": "40100", "site": "15000"}))
    lands(False, *[costs_now(good=40050, site=15160)] * 2, there=("54.0", {"good": "40100", "site": "15000"}), says=["site +160", "the ten dearest, in M: good 40050, site 15160", "STOP: the suite costs too much"])
    lands(True, costs_now(good=48000, site=15000), costs_now(good=40100, site=15000), there=("54.0", {"good": "40100", "site": "15000"}))
    lands(True, *[costs_now(good=42000, site=15000)] * 2, message=", repairs a wrong result", there=("54.0", {"good": "42000", "site": "15000"}))
    # What the lead allows is so much and not more, and has a bone.
    lands(False, *[costs_now(good=42500, site=15000)] * 2, message=", the lead allows 0.48 G more (bn-1abc)", says=["STOP: the suite costs more than that too"])
    lands(False, *[costs_now(good=42500, site=15000)] * 2, message=", the lead allows 0.5 G more (bn-1abc), the lead allows 0.1 G more (bn-2abc)", says=["STOP: the message says more than once"])
    lands(False, *[costs_now(good=42500, site=15000)] * 2, message=", the lead allows 0.5 G more", says=["STOP: the suite costs too much"])
    lands(True, *[costs_now(good=42500, site=15000)] * 2, message=", the lead allows 0.5 G more (bn-1abc)", there=("54.0", {"good": "42500", "site": "15000"}))
    # A repair may cost more than the lead allows.
    lands(True, *[costs_now(good=43000, site=15000)] * 2, message=", repairs a wrong result, the lead allows 0.1 G more (bn-1abc)", there=("54.0", {"good": "43000", "site": "15000"}))
    # Up to the line 0.3; and who comes to 50 takes the line along.
    lands(True, costs_now(good=40000, site=13500), there=("54.0", {"good": "40000", "site": "13500"}))
    lands(True, costs_now(good=40300, site=13500), there=("54.0", {"good": "40300", "site": "13500"}))
    lands(False, *[costs_now(good=40500, site=13500, new=110)] * 2, says=["good +200, new +110"])
    lands(True, costs_now(good=40000, site=10000), there=("50.0", {"good": "40000", "site": "10000"}))
    lands(False, *[costs_now(good=40200, site=10000)] * 2)
    lands(True, costs_now(good=40100, site=10000), there=("50.0", {"good": "40100", "site": "10000"}))
    # A second run that fails is no way around it, and what an earlier run has cost says nothing.
    lands(False, costs_now(good=48000, site=10000), "exit 1\n", says=["STOP: ./check all"])
    lands(True, ":\n", before="40000 good\n", there=("50.0", {"good": "40100", "site": "10000"}), says=["nobody has counted"])
    # Nobody raises the line by hand, not with notes alone and not with --tested.
    for name, tested in ("x", False), ("y", True):
        repo.workspace(name, {COST: cost_file(58, good=40100, site=10000), "notes/x.md": f"{name}\n"})
        fine, said = repo.end(repo.finish(name, tested=tested))
        want(said, (fine, cost_there(repo)), (True, ("50.0", {"good": "40100", "site": "10000"})))
    done = subprocess.run([os.path.join(repo.root, "finish"), "--cost"], cwd=repo.root, capture_output=True, text=True, env=repo.env).stdout
    want("--cost", done, "./check all: 50.10 G, the line is at 50.0\nthe ten dearest, in M: good 40100, site 10000\nwithin a day: -4.90 G; what grew, in M: good +100\n")


def suite_cost_broken(repo):
    """A number that nobody can read stops the landing, and a line above 54 in main counts as 54"""
    repo.write(".gitignore", repo.git("show", "main:.gitignore") + "\n_build/\n")
    repo.write(COST, "nothing\n")
    repo.commit("cost")
    repo.run("maw", "epoch", "sync")
    repo.git("push", "-q")
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", costs_now(good=54000))
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, f"STOP: nobody can read {COST}" in said), (False, True))
    repo.write(COST, cost_file(58, good=55000))
    repo.commit("cost")
    repo.workspace("b", {"new_b": "b\n"})
    repo.when("b", then("b", *[costs_now(good=55200)] * 2))
    fine, said = repo.end(repo.finish("b"))
    want(said, (fine, "STOP: the suite costs too much" in said), (False, True))


def suite_cost_moves(repo):
    """Two at once: the second one is measured against what the first one has made of main, and a file that an earlier try has left is no conflict"""
    repo.write(".gitignore", repo.git("show", "main:.gitignore") + "\n_build/\n")
    repo.write(COST, cost_file(54, good=55000))
    repo.commit("cost")
    repo.run("maw", "epoch", "sync")
    repo.git("push", "-q")
    repo.workspace("a", {"new_a": "a\n", COST: cost_file(54, good=54000)})
    more = f"cd \"$1\"\nprintf '%s' '{cost_file(54, good=55080)}' > {COST}\necho m > moved\ngit add moved {COST}\ngit commit -qm moved\n"
    # all, planted, and in the turn all and planted again.
    repo.when("a", then("a", costs_now(good=55070) + more, ":\n", costs_now(good=55170), ":\n"))
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, cost_there(repo)), (True, ("54.0", {"good": "55170"})))
    want(said, repo.runs("a all suite"), 2)


# What ./check all says if only the cost of the suite is too high, and it had to make machine code anew.
MADE = "suite: 4123 functions got new machine code, kept for the next run"
COSTLY = [
    'File "test/dune", line 72, characters 0-1808:', "72 | (rule", "suite: 4406 checks passed, 0 failed; 0 of 296 programs unchanged, not run again", "suite: 65.5 G instructions, 6.5 of at most 8 s of CPU",
    "TOO SLOW: the suite takes 65.5 G instructions, at most 60. Make something cheaper: only Bob raises that", MADE, "check: FAILED (exit 1; 130 and more: too much memory or time)",
]
CHEAP = "echo 'suite: 58.0 G instructions, 5.8 of at most 8 s of CPU'\n"


def costly_at_first(repo):
    """The suite costs too much since machine code was made anew: once more, both numbers are said, and it lands"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", then("a", says(COSTLY), CHEAP))
    fine, said = repo.end(repo.finish("a"))
    want(said, fine, True)
    want(said, [one in said for one in (COSTLY[3], MADE, "4123 functions got new machine code: once more", "58.0 G")], [True] * 4)
    with open(os.path.join(repo.top, "said/all-a.txt.first")) as file:
        want("what the first run said", file.read(), "\n".join(COSTLY) + "\n")
    want("how often it was tested", repo.runs("a all suite"), 2)
    pushed(repo, {"new_a": "a\n"}, said)


def costly_in_its_turn(repo):
    """The same behind the merge in its turn"""
    repo.workspace("a", {"new_a": "a\n"})
    # all, planted, and in the turn all twice, planted.
    repo.when("a", then("a", MOVE, ":\n", says(COSTLY), CHEAP))
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, "once more" in said, repo.runs("a all suite")), (True, True, 3))
    pushed(repo, {"new_a": "a\n", "src/moved": "m\n"}, said)


def costly_too_often(repo):
    """The second run costs too much as well, or one in the turn after one before it: it does not land"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", then("a", says(COSTLY), says(COSTLY)))
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, "STOP: ./check all" in said, repo.runs("a all suite")), (False, True, 2))
    # Of that, the one that counts most: the second run has to pass like any other.
    for second in ["FAILED a test", "suite: 4405 checks passed, 1 failed; 0 of 296 programs unchanged, not run again"], ["check: FAILED (the Rust part)"]:
        before = repo.runs("a all suite")
        repo.when("a", then("a", says(COSTLY), says(second)))
        fine, said = repo.end(repo.finish("a"))
        want(said, (fine, "STOP: ./check all" in said, repo.runs("a all suite") - before), (False, True, 2))
    repo.workspace("b", {"new_b": "b\n"})
    # all twice, planted, and in the turn all.
    repo.when("b", then("b", says(COSTLY), MOVE, ":\n", says(COSTLY)))
    fine, said = repo.end(repo.finish("b"))
    want(said, (fine, "STOP: ./check all" in said, repo.runs("b all suite")), (False, True, 3))
    pushed(repo, {"src/moved": "m\n"}, said)


def costly_and_hangs(repo):
    """The second run, in its turn, does not come to an end: it stops itself, as any other"""
    repo.workspace("a", {"new_a": "a\n"})
    repo.when("a", then("a", MOVE, ":\n", says(COSTLY), "sleep 60\n"))
    fine, said = repo.end(repo.finish("a", seconds=3))
    want(said, (fine, "once more" in said, "took more than" in said), (False, True, True))
    pushed(repo, {"src/moved": "m\n"}, said)


def costly_for_another_reason(repo):
    """Too much, and no machine code was made anew, or something else went wrong too: there is no second run"""
    others = {
        "nothing made": [line for line in COSTLY if line != MADE],
        "none made": [line.replace("4123", "0") for line in COSTLY],
        "a failed test": ["FAILED a test"] + COSTLY,
        "a failed test that only the number shows": [line.replace(" 0 failed", " 1 failed") for line in COSTLY],
        "another command": ['File "test/dune", line 90, characters 0-10:', "59 of 60 agree"] + COSTLY,
        "a build": ["Error: Unbound value a"] + COSTLY,
        "a crash": ["Fatal error: exception Not_found"] + COSTLY,
        "a run that was ended": COSTLY[:-1] + ["check: FAILED (exit 143; 130 and more: too much memory or time)"],
        "another limit": [line for line in COSTLY if not line.startswith("TOO SLOW")],
    }
    repo.workspace("a", {"new_a": "a\n"})
    for n, (what, lines) in enumerate(others.items()):
        repo.when("a", says(lines))
        fine, said = repo.end(repo.finish("a"))
        want(f"{what}: {said}", (fine, "once more" in said, repo.runs("a all suite")), (False, False, n + 1))
    pushed(repo, {}, said)


def tested_before(repo):
    """--tested: the caller has done the long tests"""
    repo.workspace("a", {"new_a": "a\n"})
    fine, said = repo.end(repo.finish("a", tested=True))
    want(said, fine, True)
    pushed(repo, {"new_a": "a\n"}, said)
    want("what it asked for", repo.log("a"), [""])


def broken_ticket(repo):
    """Something else than a time stands in the ticket of somebody who has it: that counts as the beginning of its turn"""
    folder = os.path.join(repo.root, ".maw/turn")
    os.makedirs(folder)
    with open(os.path.join(folder, "000000001-x"), "w") as ticket:
        fcntl.flock(ticket, fcntl.LOCK_EX)
        ticket.write("17x")
        ticket.flush()
        repo.workspace("a", {"new_a": "a\n"})
        fine, said = repo.end(repo.finish("a", seconds=3))
    want(said, (fine, "behind x" in said), (True, True))
    pushed(repo, {"new_a": "a\n"}, said)


def notes_alone(repo):
    """A landing with nothing but notes: only ./check links, and if that fails it stops"""
    repo.workspace("a", {"notes/a.md": "a\n", "AGENTS.md": "a\n"})
    fine, said = repo.end(repo.finish("a"))
    want(said, (fine, repo.log("a")), (True, ["links", ""]))
    pushed(repo, {"notes/a.md": "a\n", "AGENTS.md": "a\n"}, said)
    repo.workspace("b", {"notes/b.md": "b\n"})
    repo.when("b", "exit 1\n")
    fine, said = repo.end(repo.finish("b"))
    want(said, (fine, "STOP: ./check links" in said), (False, True))
    # A program among the notes is none.
    repo.workspace("c", {"notes/c.tes": "c\n"})
    fine, said = repo.end(repo.finish("c"))
    want(said, (fine, "all suite" in repo.log("c")), (True, True))


def compiler_changed(repo):
    """Only if the compiler has changed it asks for the heavy ones, before its turn and in ./land"""
    for name, file in ("a", "src/a"), ("b", "lib/b"), ("c", "programs/compiler/c"), ("d", "programs/d"), ("e", "test/random_items.ml"):
        repo.workspace(name, {file: "x\n"})
        fine, said = repo.end(repo.finish(name))
        want(said, (fine, [one for one in repo.log(name) if "beside" in one]), (True, ["beside"] if name == "d" else ["beside heavy"] * 2))
        # What is kept counts only if nothing but programs changed.
        want(name, [one for one in repo.log(name) if one.startswith("all")], ["all kept" if name == "d" else "all suite"])
    for name, files in ("f", {"programs/f": "x\n", "test/parts/f": "x\n"}), ("g", {"programs/g": "x\n", "notes/g.md": "x\n"}):
        repo.workspace(name, files)
        fine, said = repo.end(repo.finish(name))
        want(said, (fine, [one for one in repo.log(name) if one.startswith("all")]), (True, ["all kept" if name == "g" else "all suite"]))
    # What fails with what is kept fails only if it does so without, too.
    repo.workspace("h", {"programs/h": "x\n"})
    repo.when("h", "exit 1\n")
    fine, said = repo.end(repo.finish("h"))
    want(said, (fine, [one for one in repo.log("h") if one.startswith("all")]), (True, ["all kept", "all suite"]))
    # Main brings a test meanwhile, or only a program.
    for name, brings, then in ("i", "test/parts/m", "all suite"), ("j", "programs/m", "all kept"):
        repo.workspace(name, {f"programs/{name}": "x\n"})
        repo.when(name, f'cd "$1" && mkdir -p {os.path.dirname(brings)} && echo m > {brings} && git add {brings} && git commit -qm moved && git push -q\n')
        fine, said = repo.end(repo.finish(name))
        want(said, (fine, [one for one in repo.log(name) if one.startswith("all")]), (True, ["all kept", then]))
    repo.workspace("e", {"src/e": "x\n"})
    repo.when("e.beside", "echo FAILED; exit 1\n")
    fine, said = repo.land("e")
    want(said, (fine, "beside heavy fails" in said), (False, True))


# ---- test/once.py

def real(repo):
    """The real one, and no maw in the way."""
    shutil.copy(repo.once, os.path.join(repo.root, "test/once.py"))
    repo.write("../tools/opam", "#!/bin/sh\necho 1\n")
    os.chmod(os.path.join(repo.top, "tools/opam"), 0o755)
    repo.write(".gitignore", ".maw/\nold/\n__pycache__/\n_build/\n")
    repo.write("programs/x/a", "a\n")
    repo.commit("the real one")
    repo.run("maw", "epoch", "sync")
    repo.git("push", "-q")
    repo.env["PATH"] = f"{repo.top}/tools:{repo.env['PATH']}"


def once(repo, name, at=None):
    """Whether it ran, and whether it passed."""
    where = at or repo.root
    folder = os.path.basename(where)
    before = len(repo.log(folder))
    done = subprocess.run([sys.executable, "test/once.py", name], cwd=where, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=repo.env, timeout=60)
    return len(repo.log(folder)) > before, done.returncode == 0


def once_only(repo):
    """What passed for the same files does not run again, also elsewhere; every change that it can see counts"""
    real(repo)
    want("the first", once(repo, "held"), (True, True))
    want("the same", once(repo, "held"), (False, True))
    repo.workspace("a", {"programs/x/a": "b\n", "notes/n.md": "n\n", "test/parts/p": "p\n"})
    want("nothing that it sees", once(repo, "held", repo.space("a")), (False, True))
    want("but for others", once(repo, "values", repo.space("a")), (True, True))
    want("another piece", once(repo, "proven"), (True, True))
    for what, change in {
        "a file that is not committed": lambda: repo.write("src/new", "x\n"),
        "a file that changed": lambda: repo.write("two", "3\n"),
        "a file that Git ignores": lambda: (os.mkdir(os.path.join(repo.root, "old")), repo.write("old/x", "x\n")),
        "a change that Git does not look for": lambda: (repo.git("update-index", "--assume-unchanged", "two"), repo.write("two", "3\n")),
    }.items():
        change()
        want(what, [once(repo, "held"), once(repo, "held")], [(True, True)] * 2)
        repo.git("update-index", "--no-assume-unchanged", "two")
        repo.git("checkout", "-q", "two")
        repo.git("clean", "-qfdx", "src", "old")
        want(f"{what}, and it is gone", once(repo, "held"), (False, True))
    repo.write("two", "3\n")
    repo.commit("three")
    want("another commit", once(repo, "held"), (True, True))
    repo.env["TESSERA_FLAT"] = "0"
    os.symlink("programs/x/a", os.path.join(repo.root, "link"))
    repo.commit("a link")
    want("a link", [once(repo, "held"), once(repo, "held")], [(True, True)] * 2)
    repo.git("rm", "-q", "link")
    repo.commit("no link")
    want("another setting", once(repo, "held"), (True, True))
    repo.env["DUNE_PROFILE"] = "release"
    want("a setting of dune", once(repo, "held"), (True, True))
    repo.write("../tools/opam", "#!/bin/sh\necho 2\n")
    want("another version of a tool", once(repo, "held"), (True, True))


def once_failed(repo):
    """What failed is not kept, nor is what passed before it; and nothing is older than a day"""
    real(repo)
    repo.when("repo", "exit 1\n")
    want("it fails", once(repo, "held"), (True, False))
    want("again", once(repo, "held"), (True, True))
    folder = os.path.join(repo.top, "cache/tessera/landings")
    [kept] = os.listdir(folder)
    os.utime(os.path.join(folder, kept), (0, time.time() - 24 * 3600 - 5))
    repo.when("repo", "exit 1\n")
    want("too old", once(repo, "held"), (True, False))
    want("and gone", os.listdir(folder), [])


# access() does not say from which folder it looks.
ABOVE = "python3 -c 'import os; os.chdir(\"..\"); os.access(\"repo/programs/x/a\", 4)'"
BY_NUMBER = "python3 -c 'import os; os.fchdir(os.open(\"test\", 0)); os.access(\"good/a\", 4)'"


def once_blind(repo):
    """A piece that reads what is said to be invisible to it: nothing is kept"""
    real(repo)
    for script in "cat programs/x/a", "ls programs/x", "cd programs && cat x/a", "cat programs/x/none", "cd programs && cat x/none", "ls programs", "[ -f programs/x/a ]", "[ -f programs/x/none ]", "cd programs && [ -f x/a ]", "programs/x/a", "cd .. && [ -f repo/programs/x/a ]", ABOVE, BY_NUMBER:
        for _ in range(2):
            repo.when("repo", script + " > /dev/null 2>&1; true\n")
            want(script, once(repo, "held"), (True, True))
    # This one may see a part of programs/, so to go there is no surprise yet.
    repo.write("programs/linkcheck/a", "a\n")
    repo.commit("linkcheck")
    for _ in range(2):
        repo.when("repo", "cd programs && [ -f x/none ]; true\n")
        want("what is not there, seen from a folder", once(repo, "web"), (True, True))
    repo.when("repo", "cat two > /dev/null; [ -d test ]\n")
    want("what it may read", [once(repo, "held"), once(repo, "held")], [(True, True), (False, True)])


def once_meanwhile(repo):
    """Files change while it runs, or while it is built, also back to what they were: nothing is kept"""
    real(repo)
    commit = "echo {} > two && git commit -qam {}\n"
    # Not `held`: Git opens files that this one may not see, and that alone would be a reason.
    repo.when("repo", commit.format("x", "x"))
    want("a commit while it runs", [once(repo, "quick"), once(repo, "quick")], [(True, True)] * 2)
    repo.git("reset", "-q", "--hard", "HEAD~1")
    want("and what was there before it", once(repo, "quick"), (True, True))
    repo.when("repo", "echo y > two; echo 2 > two\n")
    want("there and back", [once(repo, "values"), once(repo, "values"), once(repo, "values")], [(True, True)] * 2 + [(False, True)])
    repo.when("repo", "mkdir -p src; : > src/new; rm src/new\n")
    want("one that comes and goes", [once(repo, "json"), once(repo, "json")], [(True, True)] * 2)
    repo.write("../tools/opam", "#!/bin/sh\n[ \"$4\" != build ] || [ -f ../work/done ] || { : > ../work/done; " + commit.strip().format("b", "b") + "; }\n")
    want("a commit while it is built", [once(repo, "proven"), once(repo, "proven")], [(True, True)] * 2)


def main_always(repo):
    """What lies around only in the workspace is in no key: so ./check runs in main, though it has passed for the same files"""
    real(repo)
    repo.workspace("a", {"new_a": "a\n"})
    fine, said = repo.land("a")
    want(said, (fine, repo.log("a"), repo.log("repo")), (True, [""], [""]))
    repo.workspace("b", {"new_b": "b\n"})
    os.makedirs(os.path.join(repo.space("b"), "empty"))
    for name in "b", "repo":
        repo.when(name, "[ -d empty ]\n" if name == "b" else "[ -d empty ] || exit 1\n")
    fine, said = repo.land("b")
    want(said, (fine, "NOT pushed" in said, "new_b" in repo.files("origin/main")), (False, True, False))


OF_ONCE = [once_only, once_failed, once_blind, once_meanwhile, main_always]
OF_FINISH = [
    three_at_once, in_order, dies_in_its_turn, takes_too_long, hangs_in_its_turn, builds_in_its_turn, stopped_while_it_waits, fails_in_its_turn, what_the_turn_tests,
    committed_while_it_waits, committed_while_it_tests, two_for_one, past_the_turns, only_notes, notes_alone, compiler_changed, ctrl_c_in_land, ctrl_c_alone, stops, costs, made, tested_before, broken_ticket, conflict,
    suite_cost, suite_cost_broken, suite_cost_moves, costly_at_first, costly_in_its_turn, costly_too_often, costly_and_hangs, costly_for_another_reason,
]
CASES = [one, moved_while_testing, slow_at_first, slow_and_slow, slow_and_failed, slow_and_wrong, two_at_once, new_land, on_another_workspace, taken_out, fails, bones]
# Would the cases find these mistakes in ./finish? What it is, the lines as they are, and with the mistake.
PLANTED_IN_FINISH = [
    ("nobody waits for its turn", "        self.turn.wait()\n", "        self.turn.take()\n        self.turn.since = now()\n"),
    ("the newest ticket goes first", "            for one in self.tickets():", "            for one in reversed(self.tickets()):"),
    ("the ticket of a dead one counts", "                        os.unlink(path)\n            stop", "                        return one[10:]\n            stop"),
    ("a turn never ends", "now() - self.begun(file) < LONGEST", "True"),
    ("nobody writes down the turn of one that is stopped", "now() - self.begun(file) < LONGEST", "not file.read() or now() - self.begun(file) < LONGEST"),
    ("a broken ticket counts as an old one", "        file.seek(0)\n        file.truncate()\n", "        return 0.0\n"),
    ("a hung test in the turn never ends", "self.turn.left() if self.turn.since else None", "None"),
    ("a commit while it waits lands", "            while True:\n                self.is_as_tested()", "            while True:"),
    ("a commit during the tests in the turn lands", '                    stop("./check links")\n                self.is_as_tested()', '                    stop("./check links")'),
    ("two at a time for one workspace", '            stop(f"another ./finish', '            say(f"another ./finish'),
    ("Ctrl-C ends ./land", ", start_new_session=True", ""),
    ("Ctrl-C ends the one that waits for ./land", "                except KeyboardInterrupt:", "                except ZeroDivisionError:"),
    ("./land does not have the turn", ", pass_fds=[self.turn.file.fileno(), self.turn.mine.fileno()]", ""),
    ("failed planted mistakes land", '        if code:\n            stop("./check planted")\n', ''),
    ("entries that are out of date are noticed late", "        if early.returncode:", "        if False:"),
    ("nothing planted is tried in the turn", 'self.test("--since", before)', 'self.test("--since", "HEAD")'),
    ("source counts as notes", '":!AGENTS.md"]', '":!AGENTS.md", ":!src"]'),
    ("dead links land", '                    stop("./check links")', "                    pass"),
    ("a conflict in the costs stops", "if conflicts and all(", "if False and all("),
    ("costs that cannot be measured land", "            stop(f\"./check {' '.join(words)}\")", "            pass"),
    ("what one side saved is lost", "if side.get(name) != was.get(name)]", "if True]"),
    ("more objects than on either side land", "if n > before.get(", "if False and n > before.get("),
    ("what is not committed is not noticed", '        if self.git("status", "--porcelain").stdout:', "        if False:"),
    ("--tested is not heard", 'tested = words[:1] == ["--tested"]\n    if tested:', 'tested = False\n    if words[:1] == ["--tested"]:'),
    ("whoever quotes that main has moved is believed", ' and self.git("rev-parse", "main").stdout.strip() != self.main:', ":"),
    ("a failed ./land ends well", '            stop(f"./land ended with {code}. All that it said: {path}")', "            sys.exit(0)"),
    ("any name is a workspace", 'not re.fullmatch(r"\\w[\\w.-]*", name) or ', ""),
    ("who took too long lands all the same", "        if seconds <= 0:", "        if False:"),
    ("the tests do not run again behind the last merge", "                if self.differs(before):", "                if False:"),
    ("the tests run again for notes", "                if self.differs(before):", "                if True:"),
    ("a failed test in the turn lands", '            stop("./check all")\n        say(', '            pass\n        say('),
    ("who is overtaken by ./land gives up", "            return True\n        say", "            stop(\"overtaken\")\n        say"),
    ("the ticket stays", "            self.turn.end()\n", "            pass\n"),
    ("a costly run is never tried again", "if code and not self.is_tested_again and (made := only_slow(lines)):", "if False:"),
    ("a costly run is tried again and again", "not self.is_tested_again and ", ""),
    ("a second run though no machine code was made", "    return made[0] if made and is_only_slow", "    made = made or [1]\n    return made[0] if is_only_slow"),
    ("a second run though a test failed", ' and said(r"suite: .* checks passed, 0 failed;")', ""),
    ("a second run though another command failed", 'said("File ") == 1', 'said("File ")'),
    ("a second run though the build failed", ' and not said("FAILED|Error|Fatal error")', ""),
    ("a second run though something crashed", 'said("FAILED|Error|Fatal error")', 'said("FAILED|Error")'),
    ("a second run that fails a test lands", '            code, lines = self.check("all", "all", "suite")\n        return (code, lines), others',
     '            code, lines = self.check("all", "all", "suite")\n            code = code if any(line.startswith("TOO SLOW") for line in lines) else 0\n        return (code, lines), others'),
    ("the second run has as much time as it wants", '            code, lines = self.check("all", "all", "suite")\n        return (code, lines), others',
     '            since, self.turn.since = self.turn.since, None\n            code, lines = self.check("all", "all", "suite")\n            self.turn.since = since\n        return (code, lines), others'),
    ("a second run for a run that was ended", ' and said(r"check: FAILED \\(exit 1;")', ""),
    ("a second run for another limit", 'said("TOO SLOW: the suite takes") and ', ""),
    ("a costly second run lands", '            code, lines = self.check("all", "all", "suite")\n        return (code, lines), others', '            _, lines = self.check("all", "all", "suite")\n            code = 0\n        return (code, lines), others'),
    ("what the costly run said is lost", '            os.replace(self.said("all"), first)\n', '            open(first, "w").close()\n'),
    ("the first number is not said", '            say("\\n".join(line for line in lines if line.startswith("suite:")))\n            say(f"no test', '            say(f"no test'),
]
PLANTED_IN_FINISH += [
    ("a number that nobody can read is no number", "if not was and not there.returncode:", "if False:"),
    ("the line can be raised by hand in main", "        line = min(line, FIRST_LINE)\n", ""),
    ("the line can be raised by hand in a landing with notes", "            text = there.stdout\n", "            return\n"),
    ("nobody looks at the cost", "        self.look_at_cost()\n", ""),
    ("as much above the line as below", "BELOW if total <= line else ABOVE", "BELOW"),
    ("as little below the line as above", "BELOW if total <= line else ABOVE", "ABOVE"),
    ("the first run decides about the cost", "            parts = min(parts, self.cost_now() or parts, key=in_all)\n", ""),
    ("who repairs something may not cost more", "if not allowed and REPAIRS not in self.message:", "if not allowed:"),
    ("what the lead allows is not heard", "if not allowed and REPAIRS not in self.message:", "if REPAIRS not in self.message:"),
    ("what the lead allows is also the most for a repair", "if allowed and REPAIRS not in self.message and ", "if allowed and "),
    ("the lead allows as much as anybody wants", "> float(allowed[0]):", "> 100:"),
    ("a little more than the lead allows", "> float(allowed[0]):", "> float(allowed[0]) + 0.05:"),
    ("what the lead allows needs no bone", r"([0-9]+\.[0-9]+) G more \(bn-[a-z0-9]+\)", r"([0-9]+\.[0-9]+) G more"),
    ("of several amounts the first one counts", "if len(allowed) > 1:", "if False:"),
    ("the line does not go down", "LOWER if in_all(parts) <= LOWER else line, parts", "line, parts"),
    ("the line goes up again", "LOWER if in_all(parts) <= LOWER else line, parts", "LOWER if in_all(parts) <= LOWER else FIRST_LINE, parts"),
    ("the cost is not written down", "                self.write_cost()\n", ""),
    ("the cost of an earlier run counts", 'os.unlink(os.path.join(self.space, "_build', 'os.stat(os.path.join(self.space, "_build'),
    ("the cost is compared with what the workspace says", 'f"{self.main}:{COST}", fine=False)\n        line', 'f"HEAD:{COST}", fine=False)\n        line'),
    ("a cost that both have written stops the landing", "one in (MADE, COST) for", "one == MADE for"),
    ("a second run for the cost may fail", '            if code:\n                say("\\n".join(line[:250] for line in lines if re.search("suite:|TOO SLOW|FAILED|check:", line)))\n                stop', '            if False:\n                stop'),
    ("./check itself is not asked for before the turn", ', ("quick", ["quick"]))', ', ("quick", ["links"]))'),
    ("the time of a turn does not count while the compiler is built", "                    if self.turn.since:\n                        self.turn.left()\n                    time", "                    time"),
    ("what fails beside the suite lands", '            stop("./check beside")', "            pass"),
    ("nothing heavy for the compiler", '["heavy"] if self.differs(self.main, [*HEAVY, *PROVER]) else []', "[]"),
    ("nothing heavy for the tests of the prover", "[*HEAVY, *PROVER]", "HEAVY"),
    ("the library is no part of the compiler", '"programs/compiler", "lib"]', '"programs/compiler"]'),
    ("everything heavy for a program", '["heavy"] if self.differs(self.main, [*HEAVY, *PROVER]) else []', '["heavy"]'),
    ("the compiler in Tessera counts as a program", " and not self.differs(self.main, HEAVY)\n", "\n"),
    ("everything counts as a program", "only_programs = not self.differs(self.main, others) and", "only_programs ="),
    ("a program needs all that is kept anew", '"kept" if only_programs and not is_new else "suite"', '"suite"'),
    ("what is kept counts though main has brought tests", '"kept" if only_programs and not is_new else "suite"', '"kept" if only_programs else "suite"'),
    ("what is kept counts no more once main has moved", "is_new = since and self.differs(since, others)", "is_new = since"),
    ("what fails with what is kept is the end", 'if code and words[-1] == "kept":', "if False:"),
    ("what fails with what is kept passes", '            code, lines = self.check("all", "all", "suite")\n        if code and not', '            code = 0\n        if code and not'),
    ("notes need all tests", "if not tested and self.differs(self.main):", "if not tested:"),
    ("a program counts as notes", "if not tested and self.differs(self.main):", 'if not tested and self.differs(self.main, ["programs", "src", "test", "lib", "new_a", "new_b", "new_c"]):'),
    ("dead links in notes alone", '            if self.check("links", "links")[0]:', "            if False:"),
]
# And for test/once.py.
PLANTED_IN_ONCE = [
    ("what is not committed does not count", "or any(not known", "or False and any(not known"),
    ("what Git ignores does not count", '"--ignored=matching"', '"--ignored=no"'),
    ("what Git does not look for does not count", "if hidden or any(", "if any("),
    ("all pieces have the same key", "parts = [name, *words,", "parts = [*words[:0],"),
    ("the files are not in the key", 'if not unseen.match(one.split("\\t", 1)[1])]', "if False]"),
    ("everything is in the key", 'if not unseen.match(one.split("\\t", 1)[1])]', "if True]"),
    ("the settings are not in the key", "one.startswith(SETTINGS)", "False"),
    ("the settings of dune are not in the key", '"DUNE_", ', ""),
    ("only what is opened is no surprise", '"trace=%file,fchdir"', '"trace=open,openat,openat2"'),
    ("links are followed without a word", 'any(one.startswith("120000 ") for one in there)', "False"),
    ("who goes to a folder by its number is lost", 'if call == "fchdir":', "if False:"),
    ("a file that comes and goes is kept", "[*files, *folders]", "files"),
    ("the tools are not in the key", "    parts += tools()\n", ""),
    ("what passed counts for ever", "0 <= time.time() - at < DAY", "True"),
    ("what failed counts by what passed before", "                forget(this)\n", "                pass\n"),
    ("a failure passes", "            return False, f", "            return True, f"),
    ("a surprise is kept", "if is_blind and (more := surprises(name, trace)):", "if False and (more := surprises(name, trace)):"),
    ("a folder is no surprise", 'or unseen.match(one + "/")', "or False"),
    ("paths from another folder are not understood", "([folder] if folder else bases if", "([ROOT] if folder else [ROOT] if"),
    ("a file that is not there is no surprise", "maybe = [os.path.join(base, path) for", "maybe = [os.path.join(base, path) for path in [] for"),
    ("a commit meanwhile is kept", "elif key(name) == this and not is_touched(began):", "else:"),
    ("a change there and back is kept", " and not is_touched(began):", ":"),
    ("the key is made after the build", "elif key(name) == this and not is_touched(began):", "elif key(name):\n                this = key(name)"),
    ("nothing is ever kept", "                keep(this)\n", "                pass\n"),
]
# The same for ./land.
PLANTED = [
    ("main is not looked at again before the merge", 'flock -w 900 9 || { echo "land: another landing does not come to an end"; exit 1; }\nhas_all_of_main', 'flock -w 900 9 || { echo "land: another landing does not come to an end"; exit 1; }'),
    ("two land at the same time", 'flock -w 900 9 || { echo "land: another landing does not come to an end"; exit 1; }', ''),
    ("what maw has left out stays away", 'if ! git diff --quiet main "$tested" -- . \':!.bones\'; then', 'if false; then'),
    ("it is pushed though the tests fail in main", '  echo "land: NOT pushed, but $name is merged into the main here. If ./check passes now: git push && maw epoch sync"\n  exit 1\n', ''),
    ("what failed in main is thrown away", './check > "$said_in_main" 2>&1 || { only', './check > /dev/null 2>&1 || { only'),
    ("main is not tested if its files have passed", './check > "$said_in_main" 2>&1 || { only', '$quick > "$said_in_main" 2>&1 || { only'),
    ("a failed test in main gets a second chance", ' && said "^suite: .* checks passed, 0 failed;"', ''),
    ("what fails beside the suite gets a second chance", ' && [ "$(grep -ac "^File " "$said_in_main")" = 1 ]', ''),
    ("a build or a crash gets a second chance", '    ! said "^FAILED\\|^Error\\|^Fatal error"', '    true'),
    ("a run that was ended gets a second chance", ' && said "^check: FAILED (exit 1;"', ''),
    ("too slow in main is never tried again", '{ only_slow && again; }', '{ false && again; }'),
    ("a second run that fails is pushed", '{ only_slow && again; }', '{ only_slow && { again || true; }; }'),
    ("what the first run said is lost", 'mv "$said_in_main" "$said_in_main.first"', 'grep -a "^TOO SLOW" "$said_in_main" > "$said_in_main.first"'),
    ("what the second run said is lost", '  ./check > "$said_in_main" 2>&1\n}', '  ./check > /dev/null 2>&1\n}'),
    ("a workspace whose tests fail lands", '(cd "$space" && $quick > "$said_there" 2>&1) || { fails "$name" "$said_there"; exit 1; }', '(cd "$space" && $quick > "$said_there" 2>&1) || true'),
    ("./land does not ask for the heavy ones", 'if ! git diff --quiet main "$tested" -- src programs/compiler lib test/', 'if false && ! git diff --quiet main "$tested" -- src programs/compiler lib test/'),
    ("./land does not ask for them if the tests of the prover change", ' test/proven_random.ml test/random_items.ml test/proven_says.ml; then', '; then'),
    ("./land does not hear that a heavy one failed", 'echo "land: ./check beside heavy fails in $name"; exit 1; }', 'true; }'),
    ("the workspace stays", 'elif ! maw ws destroy --force "$name" >/dev/null 2>&1 || [ -d "$space" ]; then', 'elif [ ! -d "$space" ]; then'),
]


def failures(scripts, cases, say=None):
    """How many of them fail. Without `say`, whether one does: the first one is enough."""
    failed = 0
    for case in cases:
        with own_folder.folder("land") as top:
            repo = Repository(scripts, top)
            start = time.time()
            try:
                repo.first = repo.files("main")
                case(repo)
                if say:
                    say(f"fine    {case.__doc__} ({time.time() - start:.1f} s)")
            except (Wrong, OSError, subprocess.TimeoutExpired) as why:
                failed += 1
                if say:
                    say(f"FAILED  {case.__doc__}\n{why}")
            finally:
                repo.leave()
        if failed and not say:
            break
    return failed


def is_found(scripts, script, cases, planted):
    """None, or why not."""
    what, old, new = planted
    with open(scripts[script]) as file:
        text = file.read()
    if text.count(old) != 1:
        return f"OUT OF DATE  {what}: these lines stand {text.count(old)} times in {script}"
    with own_folder.folder("land") as folder:
        wrong = os.path.join(folder, os.path.basename(script))
        with open(wrong, "w") as file:
            file.write(text.replace(old, new))
        os.chmod(wrong, 0o755)
        return None if failures({**scripts, script: wrong}, cases) else f"MISSED  {what}"


def main():
    if not shutil.which("maw"):
        sys.exit("land: there is no maw here")
    scripts = {name: os.path.join(HERE, "test" if name == "once.py" else "", name) for name in ("land", "finish", "once.py")}
    failed = failures(scripts, CASES + OF_FINISH + OF_ONCE, print)
    print(f"land: {len(CASES + OF_FINISH + OF_ONCE)} cases, {failed} failed")
    if failed:
        sys.exit(1)
    all_planted = [("land", CASES + [compiler_changed, main_always], one) for one in PLANTED] + [("once.py", OF_ONCE, one) for one in PLANTED_IN_ONCE] + [("finish", OF_FINISH, one) for one in PLANTED_IN_FINISH]
    # Most of the time they wait for each other.
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        missed = [why for why in pool.map(lambda one: is_found(scripts, *one), all_planted) if why]
    print("".join(f"{why}\n" for why in missed), end="")
    print(f"land: {len(all_planted) - len(missed)} of {len(all_planted)} planted mistakes found")
    sys.exit(len(missed) > 0)


main()
