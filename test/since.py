"""First part of ./check land: which entries does ./check planted --changed main --since COMMIT choose? In small repositories, with programs/planted, and with `changed_since` of planted.py.

The compiler has to be built."""

import os
import shutil
import subprocess
import sys

import own_folder

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "planted.py")) as source:
    # Without what it does when it starts.
    SOURCE = source.read().split("signal.signal(signal.SIGTERM, stop)")[0]

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def entry(name, file, line):
    return f"== {name}\n{file}\n-- {line}\n++ {line} wrong\n"


class Repository:
    """`main`, and a branch `work` where all cases begin. The entries A, B, C and D are for a.ml to d.ml."""

    def __init__(self, top):
        self.top = top
        os.makedirs(f"{top}/test/planted")
        self.git("init", "-q", "-b", "main")
        for key, value in [("user.name", "test"), ("user.email", "test@example.invalid"), ("commit.gpgsign", "false"), ("core.hooksPath", "/dev/null")]:
            self.git("config", key, value)
        for file in "abcd":
            self.write(f"{file}.ml", f"top {file}\n\n\n\n\n\nbottom {file}\n")
        self.write("test/planted/one.txt", entry("A", "a.ml", "top a") + "\n" + entry("B", "b.ml", "top b"))
        self.write("test/planted/two.txt", entry("C", "c.ml", "top c") + "\n" + entry("D", "d.ml", "top d"))
        self.commit()
        self.git("checkout", "-qb", "work")

    def git(self, *words, fine=True):
        done = subprocess.run(["git", *words], cwd=self.top, capture_output=True, text=True)
        if fine and done.returncode:
            sys.exit(f"git {words}: {done.stderr}{done.stdout}")
        return done.stdout.strip()

    def read(self, file):
        with open(f"{self.top}/{file}") as there:
            return there.read()

    def write(self, file, text):
        with open(f"{self.top}/{file}", "w") as there:
            there.write(text)

    def more(self, *files):
        for file in files:
            self.write(file, self.read(file) + "more\n")

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "one")
        return self.git("rev-parse", "HEAD")

    def in_main(self, work):
        self.git("checkout", "-q", "main")
        work()
        self.commit()
        self.git("checkout", "-q", "work")
        self.git("merge", "-q", "--no-edit", "main", fine=False)

    def chosen_in_tessera(self, program, main, tested):
        r = subprocess.run([program, "--names", "--changed", main, "--since", tested], cwd=self.top, capture_output=True, text=True)
        return sorted(r.stdout.split()) if r.returncode == 0 else r.stderr.split(" ")[0]

    def chosen(self, *words):
        inside = {"__file__": f"{self.top}/test/planted.py", "__name__": "planted"}
        exec(compile(SOURCE, "planted.py", "exec"), inside)
        try:
            return sorted(one[0] for one in inside["changed_since"](*words))
        except SystemExit as why:
            return str(why).split(" ")[0]


def both_sides(repo):
    """a changed on both sides, b only here, c only in main"""
    repo.more("a.ml", "b.ml")
    tested = repo.commit()
    repo.in_main(lambda: (repo.write("a.ml", "first\n" + repo.read("a.ml")), repo.more("c.ml")))
    return tested, ["A"]


def new_entry(repo):
    """main brings a new entry for a file that changed only here"""
    repo.more("b.ml")
    tested = repo.commit()
    repo.in_main(lambda: repo.write("test/planted/two.txt", repo.read("test/planted/two.txt") + "\n" + entry("N", "b.ml", "bottom b")))
    return tested, ["N"]


def moved_entry(repo):
    """main moves an entry to another file: it was found before"""
    repo.more("b.ml")
    tested = repo.commit()
    repo.in_main(lambda: (repo.write("test/planted/one.txt", entry("A", "a.ml", "top a")), repo.write("test/planted/new.txt", entry("B", "b.ml", "top b"))))
    return tested, []


def moved_to_another_kind(repo):
    """main moves an entry to made.txt, where only one program has to find it: that is another question"""
    repo.more("b.ml")
    tested = repo.commit()
    repo.in_main(lambda: (repo.write("test/planted/one.txt", entry("A", "a.ml", "top a")), repo.write("test/planted/made.txt", entry("B", "b.ml", "top b"))))
    return tested, ["B"]


def renamed(repo):
    """b has another name here, and main changes it under the old one"""
    repo.git("mv", "b.ml", "e.ml")
    repo.write("test/planted/one.txt", repo.read("test/planted/one.txt").replace("b.ml", "e.ml"))
    tested = repo.commit()
    repo.in_main(lambda: repo.more("b.ml"))
    return tested, ["B"]


def removed(repo):
    """main removes a file and leaves its entry"""
    repo.more("a.ml")
    tested = repo.commit()
    repo.in_main(lambda: os.unlink(f"{repo.top}/d.ml"))
    return tested, "OUT"


def resolved(repo):
    """A conflict that became a third text"""
    repo.write("b.ml", "top b\nhere\n")
    tested = repo.commit()
    repo.in_main(lambda: repo.write("b.ml", "top b\nthere\n"))
    repo.write("b.ml", "top b\nboth\n")
    repo.commit()
    return tested, ["B"]


def with_passes(repo):
    """The passes and their mistakes, in main already: a new entry would be asked for in any case."""
    files = ("cases", "flat", "joined", "memory", "opened_as", "plan_check", "clif")
    repo.git("checkout", "-q", "main")
    os.makedirs(f"{repo.top}/src")
    for file in files:
        repo.write(f"src/{file}.ml", f"top {file}\n\n\n\n\n\n")
    repo.write("test/planted/three.txt", "\n".join(entry(file, f"src/{file}.ml", f"top {file}") for file in files))
    repo.commit()
    repo.git("checkout", "-q", "work")
    repo.git("merge", "-q", "--no-edit", "main")


def in_front(name):
    def case(repo):
        with_passes(repo)
        tested = repo.git("rev-parse", "HEAD")
        repo.more(f"src/{name}.ml")
        repo.commit()
        return tested, sorted([name, "memory", "opened_as"])
    case.__doc__ = f"{name}.ml stands in front of memory.ml: the mistakes there are asked for too, and no others, not those of the checker either"
    return case


def in_front_in_main(repo):
    """a pass in front of memory.ml changed here, was tested, and changes in main too"""
    with_passes(repo)
    repo.more("src/cases.ml")
    tested = repo.commit()
    repo.in_main(lambda: repo.write("src/cases.ml", "first\n" + repo.read("src/cases.ml")))
    return tested, ["cases", "memory", "opened_as"]


def in_front_tested(repo):
    """a pass in front of memory.ml changed here and was tested: main has something else"""
    with_passes(repo)
    repo.more("src/cases.ml")
    tested = repo.commit()
    repo.in_main(lambda: repo.more("c.ml"))
    return tested, []


def nothing_new(repo):
    """main has nothing new"""
    repo.more("a.ml", "b.ml")
    return repo.commit(), []


failed = 0
with own_folder.folder("since-program") as place:
    planted = f"{place}/planted"
    subprocess.run([f"{HERE}/_build/default/bin/main.exe", "build", "programs/planted/src/main.tes", "-o", planted], cwd=HERE, check=True)
    PROGRAM = open(planted, "rb").read()
for case in (both_sides, new_entry, moved_entry, moved_to_another_kind, renamed, removed, resolved, in_front("cases"), in_front("flat"), in_front("joined"), in_front_in_main, in_front_tested, nothing_new):
    with own_folder.folder("since") as top:
        repo = Repository(f"{top}/repo")
        tested, wanted = case(repo)
        with open(f"{top}/planted", "wb") as file:
            file.write(PROGRAM)
        os.chmod(f"{top}/planted", 0o700)
        for who, got in (("planted.py", repo.chosen("main", tested)), ("programs/planted", repo.chosen_in_tessera(f"{top}/planted", "main", tested))):
            if got != wanted:
                failed += 1
                print(f"FAILED  {case.__doc__}, {who}: got {got}, wanted {wanted}")
# By this ./check chooses the lock: no landing may wait for the run of all mistakes.
with own_folder.folder("since") as top:
    repo = Repository(f"{top}/repo")
    repo.write("test/planted/two.txt", "\n".join(entry(f"many {n}", "c.ml", "top c") for n in range(13)))
    repo.more("c.ml")
    repo.commit()
    with open(f"{top}/planted", "wb") as file:
        file.write(PROGRAM)
    os.chmod(f"{top}/planted", 0o700)
    shutil.copy(f"{HERE}/test/planted.py", f"{repo.top}/test/planted.py")
    shutil.copy(f"{HERE}/test/own_folder.py", f"{repo.top}/test/own_folder.py")
    for words, wanted in (([], "all"), (["many"], "many"), (["many 11"], "few"), (["--changed", "main"], "many"), (["--changed", "main", "--since", "HEAD"], "none")):
        for who in ([f"{top}/planted"], [sys.executable, "test/planted.py"]):
            got = subprocess.run([*who, "--count", *words], cwd=repo.top, capture_output=True, text=True).stdout.strip()
            if got != wanted:
                failed += 1
                print(f"FAILED  the size of {words}, {who[-1]}: got {got}, wanted {wanted}")
print(f"since: {36 - failed} of 36 cases as wanted")
sys.exit(failed > 0)
