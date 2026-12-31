"""./check land: does ./land bring into main what was tested, all of it, and nothing else?

Three times in two days a landing took out what another one had just brought in (2026-12-30). So this runs the real ./land in throwaway repositories, whose
`origin` is a folder beside them. Their ./check is a small script: it waits, or changes main, at the moment that a case is about.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The name of the folder in which it runs says whether main or a workspace is tested. `work/NAME` runs once, with the root as its $1.
CHECK = """#!/bin/sh
work=$(git rev-parse --path-format=absolute --git-common-dir)/../../work
name=$(basename "$PWD")
if [ -f "$work/$name" ]; then mv "$work/$name" "$work/$name.now"; sh "$work/$name.now" "$work/../repo" || exit 1; fi
[ ! -f broken ]
"""


class Wrong(Exception):
    pass


class Repository:
    def __init__(self, land):
        self.top = tempfile.mkdtemp(prefix="tessera-land-")
        self.root = os.path.join(self.top, "repo")
        os.makedirs(os.path.join(self.root, ".bones/events"))
        os.mkdir(os.path.join(self.top, "work"))
        self.git("init", "-q", "--bare", "-b", "main", "../origin.git")
        self.git("init", "-q", "-b", "main")
        # Nothing of the user's own settings, and no name of theirs.
        for key, value in [("user.name", "test"), ("user.email", "test@example.invalid"), ("commit.gpgsign", "false"), ("core.hooksPath", "/dev/null")]:
            self.git("config", key, value)
        self.git("remote", "add", "origin", "../origin.git")
        shutil.copy(land, os.path.join(self.root, "land"))
        for name, text in {"check": CHECK, "one": "1\n2\n3\n4\n5\n6\n7\n8\n", "two": "2\n", ".bones/events/1.events": "first\n", ".bones/lock": ""}.items():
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
        with open(os.path.join(at or self.root, name), "w") as file:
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
        return subprocess.Popen(["./land", name, f"message of {name}"], cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def land(self, name):
        return self.end(self.start(name))

    def end(self, landing):
        said, _ = landing.communicate(timeout=60)
        return landing.returncode == 0, said

    def files(self, commit):
        """All files there without the bones, with their texts."""
        names = self.git("ls-tree", "-r", "--name-only", commit).split("\n")
        return {name: self.git("show", f"{commit}:{name}") for name in names if not name.startswith(".bones/")}

    def remove(self):
        shutil.rmtree(self.top)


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


CASES = [one, moved_while_testing, slow_at_first, slow_and_slow, slow_and_failed, slow_and_wrong, two_at_once, new_land, on_another_workspace, taken_out, fails, bones]
# Would the cases find these mistakes in ./land? What it is, the lines as they are, and with the mistake.
PLANTED = [
    ("main is not looked at again before the merge", 'flock -w 900 9 || { echo "land: another landing does not come to an end"; exit 1; }\nhas_all_of_main', 'flock -w 900 9 || { echo "land: another landing does not come to an end"; exit 1; }'),
    ("two land at the same time", 'flock -w 900 9 || { echo "land: another landing does not come to an end"; exit 1; }', ''),
    ("what maw has left out stays away", 'if ! git diff --quiet main "$tested" -- . \':!.bones\'; then', 'if false; then'),
    ("it is pushed though the tests fail in main", '  echo "land: NOT pushed, but $name is merged into the main here. If ./check passes now: git push && maw epoch sync"\n  exit 1\n', ''),
    ("what failed in main is thrown away", './check > "$said_in_main" 2>&1 || {', './check > /dev/null 2>&1 || {'),
    ("a failed test in main gets a second chance", ' && said "^suite: .* checks passed, 0 failed;"', ''),
    ("what fails beside the suite gets a second chance", ' && [ "$(grep -ac "^File " "$said_in_main")" = 1 ]', ''),
    ("a build or a crash gets a second chance", '    ! said "^FAILED\\|^Error\\|^Fatal error"', '    true'),
    ("a run that was ended gets a second chance", ' && said "^check: FAILED (exit 1;"', ''),
    ("too slow in main is never tried again", '{ only_slow && again; }', '{ false && again; }'),
    ("a second run that fails is pushed", '{ only_slow && again; }', '{ only_slow && { again || true; }; }'),
    ("what the first run said is lost", 'mv "$said_in_main" "$said_in_main.first"', 'grep -a "^TOO SLOW" "$said_in_main" > "$said_in_main.first"'),
    ("what the second run said is lost", '  ./check > "$said_in_main" 2>&1\n}', '  ./check > /dev/null 2>&1\n}'),
    ("a workspace whose tests fail lands", '(cd "$space" && ./check > "$said_there" 2>&1) || { fails "$name" "$said_there"; exit 1; }', '(cd "$space" && ./check > "$said_there" 2>&1) || true'),
    ("the workspace stays", 'elif ! maw ws destroy --force "$name" >/dev/null 2>&1 || [ -d "$space" ]; then', 'elif [ ! -d "$space" ]; then'),
]


def failures(land, say):
    failed = 0
    for case in CASES:
        repo = Repository(land)
        start = time.time()
        try:
            repo.first = repo.files("main")
            case(repo)
            say(f"fine    {case.__doc__} ({time.time() - start:.1f} s)")
        except (Wrong, OSError, subprocess.TimeoutExpired) as why:
            failed += 1
            say(f"FAILED  {case.__doc__}\n{why}")
        finally:
            repo.remove()
    return failed


def main():
    if not shutil.which("maw"):
        sys.exit("land: there is no maw here")
    land = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "land")
    failed = failures(land, print)
    print(f"land: {len(CASES)} cases, {failed} failed")
    if failed:
        sys.exit(1)
    with open(land) as file:
        text = file.read()
    missed = 0
    for what, old, new in PLANTED:
        if text.count(old) != 1:
            missed += 1
            print(f"OUT OF DATE  {what}: these lines stand {text.count(old)} times in land")
            continue
        with tempfile.TemporaryDirectory(prefix="tessera-land-") as folder:
            wrong = os.path.join(folder, "land")
            with open(wrong, "w") as file:
                file.write(text.replace(old, new))
            os.chmod(wrong, 0o755)
            if not failures(wrong, lambda _: None):
                missed += 1
                print(f"MISSED  {what}")
    print(f"land: {len(PLANTED) - missed} of {len(PLANTED)} planted mistakes found")
    sys.exit(missed > 0)


main()
