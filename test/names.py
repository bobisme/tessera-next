"""Names of files that are no UTF-8: python3 test/names.py SEED COUNT, or ./check names SEED COUNT

Python makes COUNT folders with files of random bytes in their names and says with os.listdir(b".") what is in them. What std.fs.list has to give is worked
out here from "surrogateescape". Each file is opened under the name from the list, by std.fs and by another program, and renamed or removed; Python looks what is
left. The same with texts that somebody has made up: those that no name can have are refused. In four ways: native and in the evaluator, on the real disk and on
the one in memory that tests have. There the files are made by their texts, in the order of Python's list.
"""

import json
import os
import random
import subprocess
import sys

from ending import bound

import own_folder

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILT = f"{ROOT}/_build/default"
os.environ["TESSERA_BACKEND"] = f"{ROOT}/backend/target/release"

PROGRAM = """work(folder: String, made_up: Array String) → Result (Array String) IOError
  uses fs.read, fs.write, fs.remove
  ←
  names ← std.fs.list(folder)?
  read ← tryMap(names, name ↦ std.fs.readText(f"{folder}/{name}"))?
  known ← tryMap(names, name ↦ map(std.fs.info(f"{folder}/{name}"), found ↦ isSome(found)))?
  for (i, name) in enumerate(names)
    path ← f"{folder}/{name}"
    if remainder(i, 2) = 0 then std.fs.rename(path, f"{path}.new")? else std.fs.remove(path)?
  tried ← map(made_up, name ↦ f"{std.fs.append(f"{folder}/{name}", name)} {map(std.fs.info(f"{folder}/{name}"), isSome)}")
  left ← std.fs.list(folder)?
  Ok([f"{all(known, one ↦ one)}", ..names, "|", ..read, "|", ..tried, "|", ..left])

shown(folder: String, made_up: Array String) → String
  uses fs.read, fs.write, fs.remove
  ← match work(folder, made_up)
    Ok(said) → join(said, "\\0")
    Err(why) → f"{why}"
"""

MAIN = """
# Another program opens them too.
printed(folder: String) → String
  uses fs.read, process
  ← join(map(getOr(std.fs.list(folder), []), name ↦ f"{std.process.run("cat", [f"{folder}/{name}"])}"), "\\0")

main() → Result Unit IOError
  uses fs.read, fs.write, fs.remove, process, stdout
  ←
  for one in split(std.fs.readText("in")?, "\\0\\0")
    parts ← split(one, "\\0")
    std.io.print(toJson([printed(parts[0]), shown(parts[0], drop(parts, 1))]))?
  Ok(())
"""

FIRST = 0x10FE80


def written(name):
    """The text for the bytes of a name."""
    def one(c):
        if 0xDC80 <= ord(c) <= 0xDCFF:
            return chr(FIRST + ord(c) - 0xDC80)
        return "".join(chr(FIRST + b - 0x80) for b in c.encode()) if FIRST <= ord(c) < FIRST + 128 else c

    return "".join(map(one, name.decode("utf-8", "surrogateescape")))


def meant(text):
    """The bytes that a text means, or None: no name has this text."""
    name = b"".join(bytes([ord(c) - FIRST + 0x80]) if FIRST <= ord(c) < FIRST + 128 else c.encode() for c in text)
    return name if written(name) == text else None


OURS = [chr(FIRST), chr(FIRST + 0x29), chr(FIRST + 0x43), chr(FIRST + 0x69), chr(FIRST + 127)]
PIECES = [b"a", b"b", b"c", b" ", b"\n", b'"', b"\\", b"\xe9", b"\xe8", b"\xff", b"\x80", b"\xc3", b"\xa9", "é".encode(), "\ufffd".encode(), "🙂".encode(), b"\xf0\x9f\x99",
          b"\xed\xa0\x80", b"\xc0\x80", b"\xf4\x90\x80\x80", b"\xf4\x8f", b"\xba", b"\xbb\xbf", chr(FIRST - 1).encode(), chr(FIRST + 128).encode(), *(c.encode() for c in OURS)]


def some_name(r):
    return b"".join(r.choice(PIECES) if r.random() < 0.9 else bytes([r.choice([b for b in range(1, 256) if b != 47])]) for _ in range(r.randrange(1, 7)))


def some_names(r):
    names = {some_name(r) for _ in range(r.randrange(1, 9))} - {b".", b".."}
    # One more that differs only in a byte that is no UTF-8.
    for name in sorted(names):
        at = [i for i, b in enumerate(name) if b >= 128]
        if at and r.random() < 0.5:
            i = r.choice(at)
            names.add(name[:i] + bytes([r.randrange(128, 256)]) + name[i + 1:])
    return sorted(names)


def some_text(r):
    """Often one that no name has."""
    return "".join(r.choice([*OURS, *OURS, "é", "a", chr(FIRST + r.randrange(128))]) for _ in range(r.randrange(1, 5)))


def expected(names, made_up):
    listed = sorted(map(written, names))
    left = {meant(text) + b".new" for text in listed[::2]}
    tried = []
    for text in made_up:
        name = meant(text)
        tried.append("Err(InvalidText) Err(InvalidText)" if name is None else "Ok(()) Ok(true)")
        if name is not None:
            left.add(name)
    read = [meant(text).hex() for text in listed]
    said = ["true", *listed, "|", *read, "|", *tried, "|", *sorted(map(written, left))]
    return ["\0".join(f'Ok("{one}")' for one in read), "\0".join(said)], left


def quoted(text):
    """As a text of the language."""
    for sign, other in (("\\", "\\\\"), ('"', '\\"'), ("\n", "\\n"), ("\r", "\\r"), ("\t", "\\t"), ("\0", "\\0")):
        text = text.replace(sign, other)
    return f'"{text}"'


def in_test(i, names, made_up, want):
    made = "".join(f"  assert isOk(std.fs.writeText({quoted('f/' + written(name))}, \"{name.hex()}\"))\n" for name in names)
    return f'\ntest "{i}"\n  assert isOk(std.fs.createDir("f"))\n{made}  assert shown("f", [{", ".join(map(quoted, made_up))}]) = {quoted(want[1])}\n'


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    all_cases = [(some_names(r), sorted({some_text(r) for _ in range(6)})) for _ in range(count)]
    # A name that stands in the folder already would not be new.
    cases = [(names, [text for text in made_up if meant(text) not in names]) for names, made_up in all_cases]
    wanted = [expected(names, made_up) for names, made_up in cases]
    wrong = 0

    def tell(way, i, why):
        nonlocal wrong
        wrong += 1
        if wrong < 6:
            print(f"{way}, folder {i}: {cases[i]}\n  {why}")

    limits = "ulimit -v 4194304 -t 120; exec \"$@\""

    def run(words):
        return subprocess.run(["sh", "-c", limits, "sh", *words], stdin=subprocess.DEVNULL, capture_output=True, preexec_fn=bound(120), cwd=folder)

    with own_folder.folder("names") as folder:
        path = f"{folder}/p.tes"
        open(path, "w", encoding="utf-8", newline="").write(PROGRAM + MAIN)
        built = run([f"{BUILT}/bin/main.exe", "build", path, "-o", f"{folder}/p"])
        if built.returncode:
            sys.exit(built.stderr.decode())
        for way in ("native", "evaluator"):
            given = []
            for i, (names, made_up) in enumerate(cases):
                os.makedirs(f"{folder}/{way}/{i}")
                for name in names:
                    open(f"{folder}/{way}/{i}/".encode() + name, "w").write(name.hex())
                given.append("\0".join([f"{folder}/{way}/{i}", *made_up]))
                if sorted(os.listdir(f"{folder}/{way}/{i}".encode())) != names:
                    sys.exit("the disk has other names than we gave it")
            open(f"{folder}/in", "w", encoding="utf-8", newline="").write("\0\0".join(given))
            done = run([f"{folder}/p"]) if way == "native" else run([f"{BUILT}/test/evaluate.exe", path, f"{folder}/in"])
            lines = done.stdout.decode().split("\n")[:-1]
            if done.returncode or len(lines) != count:
                sys.exit(f"{way}: code {done.returncode}, {len(lines)} lines: {done.stderr.decode()[:500]}")
            for i, (line, (want, left)) in enumerate(zip(lines, wanted)):
                got = json.loads(line)
                if got != want:
                    tell(way, i, f"wanted {want}\n  got    {got}")
                there = set(os.listdir(f"{folder}/{way}/{i}".encode()))
                if there != left:
                    tell(way, i, f"wanted there {left}\n  but there is {there}")
        tests = f"{folder}/tests.tes"
        open(tests, "w", encoding="utf-8", newline="").write(PROGRAM + "".join(in_test(i, *case, want) for i, (case, (want, _)) in enumerate(zip(cases, wanted))))
        for way, words in (("in memory", [f"{BUILT}/bin/main.exe", "test", tests]), ("in memory, evaluator", [f"{BUILT}/test/evaluate.exe", "--test", tests])):
            done = run(words)
            out = done.stdout.decode()
            if f"{count} tests run, 0 failed" not in out and f"{count} of {count}" not in out:
                wrong += 1
                print(f"{way}: code {done.returncode}\n{out[:1500]}{done.stderr.decode()[:500]}")
    names = [name for case, _ in cases for name in case]
    odd = sum(written(name) != name.decode("utf-8", "replace") for name in names)
    refused = sum(meant(text) is None for _, made_up in cases for text in made_up)
    print(f"{count} folders, {len(names)} names, {odd} of them no UTF-8 or with a character of ours, {refused} texts that no name has; 4 ways, {wrong} wrong")
    sys.exit(wrong > 0 or odd == 0 or refused == 0)


main()
