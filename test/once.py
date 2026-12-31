"""once.py PIECE...: runs these pieces of ./check side by side, and leaves out those that have passed for the same files. ./check beside starts it.
once.py quick: ./check itself, the same way: ./land asks for that in the workspace. In main it runs ./check itself, always: what lies around in
a workspace, in _build and backend/target or as an empty folder, is in no key, and only there it shows that something needs it.

A piece has a key: the names and contents of all files in Git that it can see, the tools of this PC, and the settings. What it cannot see stands below, in `blind`. That is no promise
that somebody has to keep: while a piece runs, strace writes down which files are opened, looked for or started, and if one of them is not in the key, nothing is kept and it says so.

Kept for a day in ~/.cache/tessera/landings, for all workspaces, like what the suite keeps. Nothing is kept or used if a file differs from what is committed, or if one lies here that Git
ignores and nobody knows. ./check web and the like always run.
"""

import concurrent.futures
import functools
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KEPT = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "tessera/landings")
DAY = 24 * 3600
# Asked and not looked for on the disk: rustc can be a link to something that chooses one.
TOOLS = ["opam exec -- ocamlopt -version", "opam exec -- dune --version", "rustc -vV", "cc --version", "ld --version", "objcopy --version", "nm --version", "opam exec -- ocamlfind list", "python3 -VV", "openssl version"]

# What begins like this can change what is built, or what a program does.
SETTINGS = ("TESSERA_", "LD_", "OCAML", "DUNE_", "OPAM", "RUST", "CARGO_", "CC", "CFLAGS", "CPPFLAGS", "CPATH", "C_INCLUDE", "LIBRARY_PATH", "LDFLAGS", "PYTHON", "MALLOC_", "GLIBC_")

# Texts for people, and what only the suite, ./check planted and landings read.
NOTES = r"\.bones/|notes/.*\.md$|AGENTS\.md$"
NOBODY = NOTES + r"|README\.md$|finish$|land$|test/(planted|costs|parts)/|test/(landing|planted|since)\.py$"
# Programs, here and as tests.
PROGRAMS = NOBODY + r"|programs/|test/(good|stops|files|refused|look|kept|made|explained|measured)/"

# What it is, its words for ./check, and what it is blind to.
PIECES = {
    "web": (["web"], NOBODY + r"|programs/(?!(linkcheck|markdown)/)|test/(good|stops|files|refused|look|kept|made|explained|measured)/"),
    "json": (["json", "1", "500"], PROGRAMS),
    "csv": (["csv", "1", "400"], PROGRAMS),
    "links": (["links"], None),
    # The suite has only 8 random programs for what check proves about calls, and only a few where each value is compared with what the prover takes it for.
    "held": (["random", "held", "1", "300"], PROGRAMS),
    "handed": (["random", "handed", "1", "100"], PROGRAMS),
    "nested": (["random", "nested", "1", "100"], PROGRAMS),
    "proven": (["proven", "1", "200"], PROGRAMS),
    "plans": (["plans", "random", "1", "1000"], NOBODY),
    # All programs here, each made in four ways; the suite makes each in one.
    "ours": (["plans"], NOTES),
    "fmt": (["fmt", "1", "200"], NOTES),
    "values": (["values"], NOBODY),
    "quick": ([], NOTES),
}


def git(*words):
    return subprocess.run(["git", *words], cwd=ROOT, capture_output=True, check=True).stdout


@functools.cache
def tools():
    def ask(words):
        try:
            done = subprocess.run(words.split(), cwd=os.path.join(ROOT, "backend") if os.path.isdir(os.path.join(ROOT, "backend")) else ROOT, capture_output=True, text=True, errors="replace")
        except OSError as why:
            return f"{words}: {why.strerror}"
        return f"{words}: {done.returncode} {done.stdout}"

    with concurrent.futures.ThreadPoolExecutor(len(TOOLS)) as pool:
        return list(pool.map(ask, TOOLS))


def key(name):
    """None: nobody can say what is here."""
    words, blind = PIECES[name]
    # strace writes other letters in another way.
    if blind is None or not ROOT.isascii():
        return None
    unseen = re.compile(blind)
    try:
        # Changed files, new ones, and those that Git ignores.
        lies = [os.fsdecode(one) for one in git("status", "--porcelain", "-z", "--no-renames", "--untracked-files=all", "--ignored=matching").split(b"\0") if one]
        # Of these Git would not notice a change.
        hidden = [one for one in git("ls-files", "-v").split(b"\n") if one and not one.startswith(b"H ")]
        there = [os.fsdecode(one) for one in git("ls-tree", "-r", "-z", "HEAD").split(b"\0") if one]
    except (OSError, subprocess.CalledProcessError):
        return None
    known = re.compile(r"!! (_build/|backend/target/|\.maw/|\.manifold/|repo\.git/|(.*/)?__pycache__/)$")
    # Through a link one can look at a file without its name. There is none so far.
    if hidden or any(one.startswith("120000 ") for one in there) or any(not known.match(one) and not unseen.match(one[3:]) for one in lies):
        return None
    parts = [name, *words, os.uname().release]
    parts += [one for one in there if not unseen.match(one.split("\t", 1)[1])]
    parts += tools()
    ours = {"TESSERA_LIMITED", "TESSERA_FROM", "TESSERA_BUILT", "TESSERA_FINISH_SAID", "TESSERA_TURN_SECONDS"}
    parts += [f"{one}={value}" for one, value in sorted(os.environ.items()) if one.startswith(SETTINGS) and one not in ours]
    return hashlib.sha256("\0".join(parts).encode("utf-8", "surrogateescape")).hexdigest()


def passed(this):
    """When, if that is less than a day ago."""
    try:
        at = os.stat(os.path.join(KEPT, this)).st_mtime
    except OSError:
        return None
    return at if 0 <= time.time() - at < DAY else None


def keep(this):
    os.makedirs(KEPT, exist_ok=True)
    for one in os.listdir(KEPT):
        if re.fullmatch("[0-9a-f]{64}", one) and passed(one) is None:
            forget(one)
    with open(os.path.join(KEPT, this), "w"):
        pass


def forget(this):
    try:
        os.unlink(os.path.join(KEPT, this))
    except FileNotFoundError:
        pass


def asked(trace):
    """What it opened, and what it only looked for or started, as paths in the repository. What stands in _build/default is a copy."""
    with open(trace, errors="surrogateescape") as file:
        calls = [found.groups() for line in file if (found := re.match(r"\d+(?:<[^>]*>)? +(\w+)\((.*)", line))]
    # Some calls do not say in which folder they look: then it can be any where a process was.
    bases = {ROOT}
    for call, rest in calls:
        bases.update(re.findall(r"AT_FDCWD<([^>]*)>", rest))
        if call == "chdir" and (to := re.match(r'"([^"]*)"', rest)):
            bases.update([os.path.join(base, to[1]) for base in bases])
        if call == "fchdir":
            bases.update(re.findall(r"^\d+<([^>]*)>", rest))
    bases = {os.path.normpath(base) for base in bases}
    opens, looks = set(), set()
    for call, rest in calls:
        into = opens if call.startswith("open") else looks
        paths = re.findall(r"= \d+<([^>]*)>", rest)
        # What stands behind the first one are the words for the program.
        texts = re.findall(r'(?:(?:AT_FDCWD|\d+)<([^>]*)>, )?"([^"]*)"', rest)[: 1 if call.startswith("exec") else None]
        for folder, path in texts:
            maybe = [os.path.join(base, path) for base in ([folder] if folder else bases if not path.startswith("/") else [ROOT])]
            # One of these went well, and that is a folder.
            paths += [one for one in maybe if os.path.isdir(one)] or maybe if call == "chdir" else maybe
        for path in paths:
            path = os.path.normpath(path)
            if path.startswith(ROOT + "/"):
                into.add(re.sub(r"^_build/default/", "", path[len(ROOT) + 1:]))
    return opens, looks


def above(files):
    """All folders in which these stand, the repository too."""
    folders = {""}
    for one in files:
        while one := os.path.dirname(one):
            folders.add(one)
    return folders


def surprises(name, trace):
    """What it asked for and is said to be blind to. A folder counts if it is opened, since then it can be listed; to look whether it is there says nothing if a file that is
    in the key stands in it."""
    unseen = re.compile(PIECES[name][1])
    folders = above(one for one in git("ls-files", "-z").decode(errors="surrogateescape").split("\0") if one and not unseen.match(one))
    opens, looks = asked(trace)
    return sorted(one for one in opens | (looks - folders) if not one.startswith(("_build", "backend/target")) and (unseen.match(one) or unseen.match(one + "/")))


def is_touched(since):
    """Was a file changed since then, even if it is again as it was? Or did one come or go, which changes its folder? The build or the piece can have seen it."""
    try:
        files = [os.fsdecode(one) for one in git("ls-files", "-z").split(b"\0") if one and not one.startswith(b".bones/")]
        folders = above(files)
        return any(os.lstat(os.path.join(ROOT, one)).st_ctime >= since for one in [*files, *folders])
    except (OSError, subprocess.CalledProcessError):
        return True


def build():
    """What the pieces start. Whether that went well, and what it said."""
    for words in ["backend/build"], ["flock", "-o", "_build/dune.lock", "opam", "exec", "--", "dune", "build", "--root", ".", "--no-print-directory"]:
        if words[0] != "flock" and not os.path.exists(os.path.join(ROOT, words[0])):
            continue
        done = subprocess.run(words, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if done.returncode:
            return False, done.stdout.decode(errors="replace")
    return True, ""


def run(name, this, began):
    """Whether it passed, and what is to be said. `this`: its key from before the build, at the time `began`."""
    words = PIECES[name][0]
    start = time.time()
    is_blind = PIECES[name][1] not in (None, NOTES)
    around = {**os.environ, "TESSERA_BUILT": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    if name == "quick":
        # As if somebody had started it alone: with these it would not build the runtime, and would set no limits.
        around = {one: value for one, value in os.environ.items() if one not in ("TESSERA_BUILT", "TESSERA_LIMITED", "TESSERA_FROM")}
    with tempfile.TemporaryDirectory(prefix="tessera-once-") as folder:
        trace = os.path.join(folder, "trace")
        can_trace = is_blind and this and shutil.which("strace")
        traced = ["strace", "-f", "-y", "--seccomp-bpf", "-qq", "-e", "trace=%file,fchdir", "-e", "signal=none", "-o", trace] if can_trace else []
        done = subprocess.run([*traced, "./check", *words], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=around)
        said = done.stdout.decode(errors="replace")
        if done.returncode:
            if this:
                forget(this)
            return False, f"{said}\n{name}: FAILED ({done.returncode})\n"
        said = "" if name == "quick" else "".join(line + "\n" for line in said.strip().split("\n")[-2:])
        if this and (can_trace or not is_blind):
            if is_blind and (more := surprises(name, trace)):
                said += f"{name}: nothing is kept of this run, since it opened files that test/once.py does not count: {' '.join(more[:5])}\n"
            # Somebody can commit or edit meanwhile.
            elif key(name) == this and not is_touched(began):
                keep(this)
    return True, f"{said}{name}: passed, {time.time() - start:.0f} s\n"


def main():
    names = sys.argv[1:]
    if not names or any(name not in PIECES for name in names):
        sys.exit(__doc__.split("\n\n")[0])
    good = True
    # Before the time is taken: a new folder counts as a change.
    if not os.path.isdir(os.path.join(ROOT, "_build")):
        os.makedirs(os.path.join(ROOT, "_build"), exist_ok=True)
        time.sleep(0.05)
    # First the keys, then the build: a commit in between must not count as tested. The clock of files is a little behind.
    began, todo = time.time() - 0.02, []
    for name in names:
        this = key(name)
        if this and (at := passed(this)):
            print(f"{name}: passed at {time.strftime('%H:%M', time.localtime(at))} for the same files, so not run again", flush=True)
        else:
            todo.append((name, this))
    if not todo:
        return
    if names != ["quick"]:
        good, said = build()
        if not good:
            sys.exit(f"{said}\nthe build: FAILED")
        # ./finish waits for this line before it starts the suite, which keeps dune busy.
        print("built", flush=True)
    with concurrent.futures.ThreadPoolExecutor(len(todo)) as pool:
        for work in concurrent.futures.as_completed([pool.submit(run, name, this, began) for name, this in todo]):
            fine, said = work.result()
            good = good and fine
            print(said, end="", flush=True)
    sys.exit(not good)


if __name__ == "__main__":
    main()
