"""./check growth: what does `tessera check` cost for a program of 300 files, against one of 75?

Counts instructions, so that other work on this PC does not matter. Fails if four times as many files cost much more than four times as much. In each shape
something is there often that a careless loop would walk again and again.

The checker in Tessera sleeps until the language has settled (Bob, 2026-12-30): with TESSERA_COMPARE_CHECKERS=1 it is measured beside this one, as before."""

import os
import re
import shutil
import subprocess
import sys

from ending import bound

import own_folder

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECKED = f"{HERE}/_build/default/test/compare_checked.exe"
COMPILER = f"{HERE}/_build/default/bin/main.exe"
SMALL, LARGE, UNITS = 75, 300, 9
BOTH = "TESSERA_COMPARE_CHECKERS" in os.environ


def usual(f, used):
    """About 200 lines: records, functions below them, cases, constants, calls into other files."""
    text = ""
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
far{u}(x: T{g}x{u}, n: I64) → I64 ←
  y: T{g}x{u} ← ⟨..x, count: n + self.file{g}.limit{u}⟩
  self.file{g}.total{u}(y, 2) + x.count + weight(y)
"""
    return text


def small(f, last):
    """Little in each file, but types: a walk through all of them for each file shows only if there are many files (bn-1uwq)."""
    return "".join(f"pub type T{f}x{u} ← ⟨n: I64⟩\n" for u in range(UNITS)) + f"pub f(n: I64) → I64 ← n + {f}\n"


def before(f):
    return list(range(max(0, f - 3), f))


def one_for_all(f, last):
    if f == last:
        return usual(f, [0])
    return usual(f, [0] if f else [])


def one_name(f, last):
    """`weight` stands below each type, and is a function of each file too."""
    text = ""
    for u in range(UNITS):
        text += f"pub type T{f}x{u} ← ⟨a{f}x{u}: I64⟩\n  pub weight(x: T{f}x{u}) → I64 ← x.a{f}x{u}\n\nuse{u}(n: I64) → I64 ← weight(n)\n"
    return text + "pub weight(n: I64) → I64 ← n + 1\n"


def records(f, last, field="a", named=True):
    """The last file has records with or without the name of a type in front, and can name those of all others."""
    if f < last:
        return "".join(f"pub type T{f}x{u} ← ⟨a{f}x{u}: I64⟩\n" for u in range(UNITS))
    return "".join(f"r{i}() → I64\n  ←\n  r ← {f'T{i}x1' if named else ''}⟨{field}{i}x1: {i}⟩\n  r.{field}{i}x1\n" for i in range(last))


def misspelled(f, last):
    """The same with records that come close to one type, and have two fields in common with all others."""
    if f < last:
        return "".join(f"pub type T{f}x{u} ← ⟨name{f}x{u}: I64, price: I64, at: I64, by: I64⟩\n" for u in range(UNITS))
    return "".join(f"r{i}() → String ← toJson(⟨name{i}x1: 1, pirce: 2, at: 3, by: 4⟩)\n" for i in range(last))


def by_name(f, last):
    """Each file calls 100 functions of the first one."""
    if f == 0:
        return "".join(f"pub f{u}(n: I64) → I64 ← n + {u}\n" for u in range(100))
    return "".join(f"g{u}(n: I64) → I64 ← self.file0.f{u}(n)\n" for u in range(100))


def lambdas(f, last):
    """Functions without a name, in others, before the argument that says their types, and local functions."""
    text = "type Row ← ⟨name: String, count: I64⟩\ncontains(row: Row, n: I64) → Bool ← row.count = n\n"
    for u in range(UNITS):
        there = f"self.file{f - 1}.sums{u}(xs)" if f else "1"
        text += f"""
pub sums{u}(xs: Array I64) → I64 ←
  ys ← map(xs, x ↦ x + {u})
  fold(ys, {there}, (sum, y) ↦ sum + y) + count(ys, y ↦ y > {u})

rows{u}(rows: Array Row) → Array (Array I64) ← map(rows, (⟨name: _, count⟩) ↦ map([1, 2], n ↦ n × count))

steps{u}(n: I64) → Result (Array I64) String ←
  down(k: I64) → I64 ← if k ≤ 0 then n else down(k - 1)
  half ← k ↦ down(k) + 1
  tryMap([n, {u}], k ↦
    guard k > 0 else Err("none")
    Ok(half(k)))

short{u}(rows: Array Row) → I64 ←
  sorted ← sortBy(rows, .count)
  if contains(sorted[0], {u}) ∨ contains(rows[].count, {u}) then sum(map(rows[].count, max(_, {u}))) else length(map(rows[].name, trim))
"""
    return text


def promises(f, last):
    """Conditions, names in results, and a line for each case."""
    text = "type Problem ← Low(I64) | High(I64)\nmost ← 100\n"
    for u in range(UNITS):
        there = f"self.file{f - 1}.left{u}(n, 0)" if f else "Ok(n)"
        text += f"""
pub left{u}(stock: I64, count: I64) → Result (left: I64) String
  requires 0 ≤ stock ∧ stock < most + {u}
  validates count ≤ stock else f"only {{stock}}"
  ensures 0 ≤ left ≤ stock
  ← Ok(stock - count)

place{u}(xs: Array I64, n: I64) → Result (at: I64, seen: Array I64) Problem
  requires length(xs) < most
  validates n > {u} else Problem.Low(n)
  ensures
    Ok((0, _)) → at < length(seen)
    Ok((i, all)) → i < length(all) ∧ all(all, x ↦ x ∈ xs)
    Err(Low(k) | High(k)) → k = n
  ←
  match {there}
    Ok(k) if k < length(xs) → Ok((k, xs))
    _ → Err(Problem.High(n))
"""
    return text


def properties(f, last):
    """Each draws a value of a type with up to 25 others inside of each other. More than 100 are refused."""
    text = ""
    for u in range(UNITS):
        inner = f", a: T{f - 1}x{u}, b: Option T{f - 1}x{u}" if f % 25 else ""
        text += f"""pub type T{f}x{u} ← ⟨n: I64{inner}⟩
property "p{u}"
  for x: T{f}x{u}, n: I64
    assert x = x ∧ n + {u} - n = {u}
"""
    return text


def effects(f, last):
    """One chain of calls through all files, a circle in each, and one function that all of them use."""
    text = "" if f else "pub say(s: String) → Result Unit IOError\n  uses stdout\n  ← std.io.print(s)\n"
    say = "self.file0.say" if f else "say"
    for u in range(UNITS):
        there = f"g{u - 1}" if u else f"self.file{f - 1}.g{UNITS - 1}" if f else "say"
        text += f"""
pub g{u}(s: String) → Result Unit IOError
  uses stdout
  ←
  {there}(s)?
  if length(s) > {u} then g{(u + 1) % UNITS}(f"{{s}}a")? else ()
  all: Array (String → Result Unit IOError) ← [{say}, x ↦ {say}(f"{{x}} {u}")]
  all[0](s)
"""
    return text


def json(f, last):
    """Records with the one before them in two fields, written and read, one with a toJson of its own, and cases with words."""
    text = ""
    for u in range(UNITS):
        inside = f"a: R{f}x{u - 1}, b: Array R{f}x{u - 1}" if u else "a: I64, b: Array String"
        text += f"""
pub type R{f}x{u} ← ⟨{inside}, s: Option S{f}x{u}⟩
pub type S{f}x{u} ← Open as "open" | OnHold as "on-hold" | Closed
pub w{u}(x: R{f}x{u}) → String ← toJson([(x, {u})])
pub r{u}(text: String) → Result (Array R{f}x{u}) JsonError ← (Array R{f}x{u}).fromJson(text)
pub p{u}(text: String) → Bool ← S{f}x{u}.parse(text) = Ok(S{f}x{u}.Closed)
"""
    text += f"""
pub type Own{f} ← Own{f}(I64)
  toJson(Own{f}(n): Own{f}) → String ← if n > 0 then f"{{n}}" else toJson(n)
  fromJson(text: String) → Result Own{f} JsonError ← map(I64.fromJson(text), Own{f})
pub both(x: Own{f}) → String ← toJson([x])
"""
    return text + (f"other(text: String) → Bool ← isOk(self.file{f - 1}.r1(text)) ∧ isOk(Own{f - 1}.fromJson(text))\n" if f else "")


def arrays(f, last):
    """Whole arrays and matrices, a type with lines for its operators, one of them for a whole array, and calls inside of each other beside it."""
    text = ""
    for u in range(UNITS):
        nested = "grid"
        for _ in range(8):
            nested = f"same{u}(p × {nested})"
        text += f"""
pub type P{f}x{u} ← P{f}x{u}(F64)
  P{f}x{u}(a) × (k: Array F64) → Array F64 ← a × k
  P{f}x{u}(a) + P{f}x{u}(b) ← P{f}x{u}.P{f}x{u}(a + b)
same{u}(x: Array (Array F64)) → Array (Array F64) ← x
pub n{u}(p: P{f}x{u}, grid: Array (Array F64)) → Array (Array F64) ← {nested}
pub a{u}(xs: Array F64, ys: Array F64) → F64 ← sum((2 × xs + ys - 1)² ÷ (1 + ys²) × [1, 2, {u}])
pub m{u}(g: Array (Array F64), xs: Array F64) → Array F64 ← -(g @ g) @ xs + [1, {u}]
pub q{u}(ps: Array P{f}x{u}, p: P{f}x{u}) → Array P{f}x{u} ← ps + p + ps
"""
    return text + (f"other(xs: Array F64) → Array F64 ← self.file{f - 1}.m1([xs, xs], xs × 2) - self.file{f - 1}.a2(xs, xs)\n" if f else "")


def constants(f, last):
    """Each reads one of the file before it."""
    text = f"pub c ← self.file{f - 1}.c + 1\n" if f else "pub c ← 1\n"
    return text + "".join(f"pub d{u} ← c + {u}\nh{u}(n: I64) → I64 ← n + d{u} + c\n" for u in range(UNITS))


# The most that four times as many files may cost, and how many files, if not 75 and 300.
SHAPES = {
    "each uses the three before it": (lambda f, last: usual(f, before(f)), 5),
    "all use the first": (one_for_all, 5),
    "a chain": (lambda f, last: usual(f, [f - 1] if f else []), 5),
    "small files with types": (small, 5, 300, 1200),
    "one name below each type": (one_name, 6),
    "records with a name": (records, 6),
    "records without a name": (lambda f, last: records(f, last, named=False), 6),
    "records that fit no type": (lambda f, last: records(f, last, "b"), 6),
    "records with a misspelled field": (misspelled, 6),
    "100 names from the first": (by_name, 5),
    "constants of constants": (constants, 5),
    "lambdas and local functions": (lambdas, 5),
    "promises": (promises, 5),
    "properties": (properties, 5),
    "effects": (effects, 5),
    "JSON and words": (json, 5),
    "whole arrays": (arrays, 5),
}


def write(folder, shape, files):
    os.makedirs(folder)
    with open(f"{os.path.dirname(folder)}/tessera.toml", "w") as file:
        file.write('[package]\nname = "grown"\n')
    lines = 0
    for f in range(files):
        # `check` looks only at the files that main gets to. Without this, half of the shapes measured next to nothing from e7b95ff0 on (bn-3m0r).
        text = SHAPES[shape][0](f, files - 1) + "\npub reached: I64 ← 1\n"
        if f == files - 1:
            text += "\nall_files() → Array I64 ← [\n" + "".join(f"  self.file{other}.reached,\n" for other in range(f)) + "]\n"
        lines += text.count("\n")
        with open(f"{folder}/{'main' if f == files - 1 else f'file{f}'}.tes", "w") as file:
            file.write(text)
    return lines


def giga(command, code=(0,), env=None):
    done = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", *command], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, env=env, preexec_fn=bound())
    if done.returncode not in code:
        sys.exit(f"{command[0]}: {done.stderr}")
    return sum(float(line.split(",")[0]) for line in done.stderr.splitlines() if "instructions" in line and line[0].isdigit()) / 1e9


def need_good(folder, shape):
    """Most of a program with a mistake is not looked at, so it costs little and says nothing. A large one can have a mistake that a small one has not."""
    said = subprocess.run([CHECKED, f"{folder}/main.tes"], capture_output=True, text=True, check=True, preexec_fn=bound()).stdout
    mistakes = re.findall(r"^ *\d+:\d+: .*", said, flags=re.M)
    if mistakes and shape not in ("records without a name", "records that fit no type", "records with a misspelled field"):
        sys.exit(f"{shape}: the program has a mistake, {mistakes[0].strip()}")


TYPES = ("String", "I64", "I64")


def fields(n, one):
    return ", ".join(f"f{i}: {one(i)}" for i in range(n))


def setters(n):
    """A record of n fields, and a line that changes each. Each of them hands on all others, so the code grows with the square."""
    lines = "".join(f'  "f{i}" → ⟨..s, f{i}: ' + ('f"{v}"' if i % 3 == 0 else "v") + "⟩\n" for i in range(n))
    return f"type R ← ⟨{fields(n, lambda i: TYPES[i % 3])}⟩\nset(s: R, name: String, v: I64) → R ← match name\n{lines}  _ → s\nstart: R ← ⟨" + fields(
        n, lambda i: "1" if i % 3 else '"a"') + '⟩\nmain(input: String) → String ← f"{set(start, input, 7).f1}"\n'


def getters(n):
    """The same record, and a line that reads each field."""
    lines = "".join(f'  "f{i}" → f"{{s.f{i}}}"\n' for i in range(n))
    return f"type R ← ⟨{fields(n, lambda i: TYPES[i % 3])}⟩\nget(s: R, name: String) → String ← match name\n{lines}  _ → name\nstart: R ← ⟨" + fields(
        n, lambda i: "1" if i % 3 else '"a"') + "⟩\nmain(input: String) → String ← get(start, input)\n"


def commands(n):
    """A small state and a line for each command."""
    ways = ("⟨..s, a: s.a + {}⟩", "⟨..s, c: [..s.c, {}]⟩", '⟨..s, b: f"{{s.b}}{{s.a + {}}}", d: [..s.d, name]⟩', "⟨..s, a: s.a × {}, f: name⟩")
    lines = "".join(f'  "w{i}" → {ways[i % 4].format(i)}\n' for i in range(n))
    return ("type S ← ⟨a: I64, b: String, c: Array I64, d: Array String, f: String⟩\nstep(s: S, name: String) → S ← match name\n" + lines
        + '  _ → s\nmain(input: String) → String ←\n  s ← fold(split(input, " "), S⟨a: 0, b: "", c: [], d: [], f: ""⟩, step)\n  f"{s}"\n')


def kinds(n):
    """A type with n cases, and a line for each."""
    lines = "".join(f'  K{i}(k, t) → f"{{k + {i}}}{{t}}"\n' for i in range(n))
    return f"type C ← {' | '.join(f'K{i}(I64, String)' for i in range(n))}\nat(c: C) → String ← match c\n{lines}main(input: String) → String ← at(C.K3(length(input), input))\n"


def bindings(n):
    """Texts that are all needed again at the end, and numbers that build on each other."""
    lines = "".join(f'  a{i} ← x × {i} + {f"a{i - 1}" if i else 1}\n  t{i} ← f"{{t}}{{a{i}}}"\n' for i in range(n // 2))
    return f"run(x: I64, t: String) → String ←\n{lines}  join([{', '.join(f't{i}' for i in range(n // 2))}], \",\")\nmain(input: String) → String ← run(length(input), input)\n"


KINDS = ("String", "I64", "Option F64", "std.date.Date", "I64[0..=9]", "Bool")


def table(n):
    """A record as wide as a table, read from it and from JSON, written, compared and shown."""
    return f"type R ← ⟨{fields(n, lambda i: KINDS[i % 6])}⟩\n  requires f1 ≤ f7\n" + '''main(input: String) → String ← match (Array R).fromCsv(input)
  Ok(rows) → f"{rows}{toCsv(rows)}{toJson(rows)}{rows = reverse(rows)}{map(rows, row ↦ ⟨..row, f0: "a"⟩)}{(Array R).fromJson(input)}"
  Err(why) → f"{why}"
'''


def ways_out(n):
    """Each ? drops all texts before it."""
    lines = "".join(f"  x{i} ← one(i + {i})?\n" for i in range(n))
    return f'one(i: I64) → Option String ← if i > 0 then Some(f"{{i}}") else None\nall(i: I64) → Option String\n  ←\n{lines}  Some(join([{", ".join(f"x{i}" for i in range(n))}], ","))\nmain(input: String) → String ← f"{{all(length(input))}}"\n'


# One long function: how large, and the most that four times as much may cost, to check, to make the code for Cranelift and, of some, to build.
LONG = {
    "a line for each field": (setters, 75, 24, 22, 22),
    "a line that reads each field": (getters, 250, 24, 12),
    "a line for each command": (commands, 250, 7, 6),
    "a line for each case": (kinds, 250, 11, 9),
    "bindings": (bindings, 500, 9, 7),
    "a record as wide as a table": (table, 250, 7, 9, 8),
    "a line with ? for each": (ways_out, 125, 7, 17, 14),
}


def long_functions(own, checker, compiler, environment):
    good = True
    for shape, (text, size, *most) in LONG.items():
        files = []
        for n in (size, 4 * size):
            files.append(f"{own}/long{n}.tes")
            with open(files[-1], "w") as file:
                file.write(text(n))
        said = []
        ways = {"check": ([compiler, "check"], most[0]), "code": ([compiler, "clif"], most[1])}
        if len(most) > 2:
            ways["build"] = (["sh", "-c", f'exec "{compiler}" build "$0" -o "{own}/long"'], most[2])
        if BOTH:
            ways["Tessera"] = ([checker, "mistakes", f"{HERE}/lib/prelude.tes"], most[0])
        for name, (command, limit) in ways.items():
            none = giga([*command, f"{own}/small.tes"], env=environment)
            small, large = (giga([*command, file], env=environment) - none for file in files)
            slow = large > limit * small
            good = good and not slow
            said.append(f"{name} {small:.3f} → {large:.3f}, {large / small:.1f} times{f', MORE THAN {limit}' if slow else ''}")
        print(f"{shape}, {size} → {4 * size}: {'; '.join(said)}")
    return good


def main(own):
    checker = f"{own}/checker"
    environment = {**os.environ, "TESSERA_BACKEND": f"{HERE}/backend/target/release", "TESSERA_KEEP_CODE": "0"}
    if BOTH:
        subprocess.run([f"{HERE}/_build/default/bin/main.exe", "build", f"{HERE}/programs/compiler/src/checker.tes", "-o", checker], check=True, env=environment, stdout=subprocess.DEVNULL)
    # The command itself, without what is kept: until 2026-12-30 this asked compare_checked, which looks at all files together where `check` looks at each.
    commands = {"check": [COMPILER, "check", "--all"]}
    messages = {"check": [COMPILER, "check"]}
    if BOTH:
        commands["Tessera"] = [checker, "mistakes", f"{HERE}/lib/prelude.tes"]
        messages["Tessera"] = [checker, "check", f"{HERE}/lib/prelude.tes"]
    open(f"{own}/none.tes", "w").close()
    library = {name: giga([*command, f"{own}/none.tes"]) for name, command in commands.items()}
    good = True
    print("Giga-instructions without the library, which costs " + ", ".join(f"{name} {n:.2f}" for name, n in library.items()))
    for number, (shape, (_, most, *sizes)) in enumerate(SHAPES.items()):
        sizes = sizes or (SMALL, LARGE)
        folders = [f"{own}/{number}-{files}/src" for files in sizes]
        lines = [write(folder, shape, files) for folder, files in zip(folders, sizes)]
        for folder in folders:
            need_good(folder, shape)
        said = []
        for name, command in commands.items():
            small, large = (giga([*command, f"{folder}/main.tes"], code=(0, 1)) - library[name] for folder in folders)
            slow = large > most * small
            good = good and not slow
            said.append(f"{name} {small:.2f} → {large:.2f}, {large / small:.1f} times{f', MORE THAN {most}' if slow else ''}")
        print(f"{shape}, {lines[0]} → {lines[1]} lines: {'; '.join(said)}")
    # One file with a mistake in each line, as the two commands print them: until 2026-12-29 the compiler looked through the whole file for each.
    said = []
    for name, command in messages.items():
        costs = []
        for count in (2000, 8000):
            with open(f"{own}/many.tes", "w") as file:
                file.writelines(f'f{i}(n: I64) → I64 ← n + "a"\n' for i in range(count))
            costs.append(giga([*command, f"{own}/many.tes"], code=(1,)) - giga([*command, f"{own}/none.tes"]))
        slow = costs[1] > 6 * costs[0]
        good = good and not slow
        said.append(f"{name} {costs[0]:.2f} → {costs[1]:.2f}, {costs[1] / costs[0]:.1f} times{', MORE THAN 6' if slow else ''}")
    print(f"messages, 2000 → 8000 mistakes: {'; '.join(said)}")
    with open(f"{own}/small.tes", "w") as file:
        file.write("main(input: String) → String ← input\n")
    good = long_functions(own, checker, COMPILER, environment) and good
    sys.exit(0 if good else 1)


with own_folder.folder("growth") as OWN:
    main(OWN)
