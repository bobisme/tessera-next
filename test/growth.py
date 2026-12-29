"""./check growth: what do the two type checkers cost for a program of 300 files, against one of 75?

Counts instructions, so that other work on this PC does not matter. Fails if four times as many files cost much more than four times as much. In each shape
something is there often that a careless loop would walk again and again."""

import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECKED = f"{HERE}/_build/default/test/compare_checked.exe"
SMALL, LARGE, UNITS = 75, 300, 9


def usual(f, used):
    """About 200 lines: records, functions below them, cases, constants, calls into other files."""
    text = "".join(f"use self.file{g}\n" for g in sorted(set(used)))
    for u in range(UNITS):
        text += f"""
pub type T{f}x{u} ← ⟨name: String, count: I64, parts: Array I64⟩
  pub weight(x: T{f}x{u}) → I64 ← x.count × 3 + length(x.parts)

pub type K{f}x{u} ← A{f}x{u}(I64) | B{f}x{u} | C{f}x{u}(String, T{f}x{u})

pub limit{u}: I64 ← {u} + 12

pub total{u}(x: T{f}x{u}, n: I64) → I64 ←
  a ← x.count + n
  b ← a × limit{u}
  if b > 10 then b - a else limit{u} + n

pub pick{u}(k: K{f}x{u}, n: I64) → I64 ← match k
  A{f}x{u}(m) → m + n
  B{f}x{u} → limit{u}
  C{f}x{u}(name, x) → total{u}(x, length(name))
"""
        if used:
            g = used[u % len(used)]
            text += f"""
far{u}(x: file{g}.T{g}x{u}, n: I64) → I64 ←
  y: file{g}.T{g}x{u} ← ⟨..x, count: n + file{g}.limit{u}⟩
  file{g}.total{u}(y, 2) + x.count + weight(y)
"""
    return text


def before(f):
    return list(range(max(0, f - 3), f))


def one_for_all(f, last):
    if f == last:
        return "".join(f"use self.file{g}\n" for g in range(1, last)) + usual(f, [0])
    return usual(f, [0] if f else [])


def one_name(f, last):
    """`weight` stands below each type, and is a function of each file too."""
    text = "".join(f"use self.file{g}\n" for g in before(f))
    for u in range(UNITS):
        text += f"pub type T{f}x{u} ← ⟨a{f}x{u}: I64⟩\n  pub weight(x: T{f}x{u}) → I64 ← x.a{f}x{u}\n\nuse{u}(n: I64) → I64 ← weight(n)\n"
    return text + "pub weight(n: I64) → I64 ← n + 1\n"


def records(f, last, field="a"):
    """The last file has records without a type in front of them, and can name those of all others."""
    if f < last:
        return "".join(f"pub type T{f}x{u} ← ⟨a{f}x{u}: I64⟩\n" for u in range(UNITS))
    uses = "".join(f"use self.file{g}\n" for g in range(last))
    return uses + "".join(f"r{i}() → I64\n  ←\n  r ← ⟨{field}{i}x1: {i}⟩\n  r.{field}{i}x1\n" for i in range(last))


def by_name(f, last):
    """Each file imports 100 names from the first one."""
    if f == 0:
        return "".join(f"pub f{u}(n: I64) → I64 ← n + {u}\n" for u in range(100))
    uses = "".join(f"use self.file{g}\n" for g in range(1, last)) if f == last else ""
    return uses + f"use self.file0 ({', '.join(f'f{u}' for u in range(100))})\n" + "".join(f"g{u}(n: I64) → I64 ← f{u}(n)\n" for u in range(20))


def constants(f, last):
    """Each reads one of the file before it."""
    text = f"use self.file{f - 1}\npub c ← file{f - 1}.c + 1\n" if f else "pub c ← 1\n"
    return text + "".join(f"pub d{u} ← c + {u}\nh{u}(n: I64) → I64 ← n + d{u} + c\n" for u in range(UNITS))


# The most that four times as many files may cost. In `records` the last file has four times as many records too, and looks for each among four times as many types.
SHAPES = {
    "each uses the three before it": (lambda f, last: usual(f, before(f)), 5),
    "all use the first": (one_for_all, 5),
    "a chain": (lambda f, last: usual(f, [f - 1] if f else []), 5),
    "one name below each type": (one_name, 6),
    "records without a type": (records, 16),
    "records that fit no type": (lambda f, last: records(f, last, "b"), 16),
    "100 names from the first": (by_name, 5),
    "constants of constants": (constants, 5),
}


def write(folder, shape, files):
    os.makedirs(folder)
    lines = 0
    for f in range(files):
        text = SHAPES[shape][0](f, files - 1)
        lines += text.count("\n")
        with open(f"{folder}/{'main' if f == files - 1 else f'file{f}'}.tes", "w") as file:
            file.write(text)
    return lines


def giga(command):
    done = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", *command], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    if done.returncode:
        sys.exit(f"{command[0]}: {done.stderr}")
    return sum(float(line.split(",")[0]) for line in done.stderr.splitlines() if "instructions" in line and line[0].isdigit()) / 1e9


def main():
    own = tempfile.mkdtemp()
    checker = f"{own}/checker"
    environment = {**os.environ, "TESSERA_BACKEND": f"{HERE}/backend/target/release"}
    subprocess.run([f"{HERE}/_build/default/bin/main.exe", "build", f"{HERE}/programs/compiler/src/checker.tes", "-o", checker], check=True, env=environment, stdout=subprocess.DEVNULL)
    commands = {"Tessera": [checker, f"{HERE}/lib/prelude.tes"], "OCaml": [CHECKED, "cost"]}
    open(f"{own}/none.tes", "w").close()
    library = {name: giga([*command, f"{own}/none.tes"]) for name, command in commands.items()}
    good = True
    print("Giga-instructions without the library, which costs " + ", ".join(f"{name} {n:.2f}" for name, n in library.items()))
    for number, (shape, (_, most)) in enumerate(SHAPES.items()):
        folders = [f"{own}/{number}-{files}" for files in (SMALL, LARGE)]
        lines = [write(folder, shape, files) for folder, files in zip(folders, (SMALL, LARGE))]
        said = []
        for name, command in commands.items():
            small, large = (giga([*command, f"{folder}/main.tes"]) - library[name] for folder in folders)
            slow = large > most * small
            good = good and not slow
            said.append(f"{name} {small:.2f} → {large:.2f}, {large / small:.1f} times{f', MORE THAN {most}' if slow else ''}")
        print(f"{shape}, {lines[0]} → {lines[1]} lines: {'; '.join(said)}")
    shutil.rmtree(own)
    sys.exit(0 if good else 1)


main()
