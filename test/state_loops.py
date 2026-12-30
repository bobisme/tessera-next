"""state_loops.py SEED COUNT [--keep FOLDER [--every]]: loops over commands with a state record. Which of them copy an array in each round?

Each program has a record with 2 to 6 arrays, some of them in records below, and one step: a match with guards, arms that bind the state anew, `?`, helpers.
On each way through the step an array is used up at most once, and is not read again behind that: it is written, handed on or replaced. So one holder
is enough, and any copy that comes again with each round is one that the compiler could save. (An array that a guard uses up, while an arm below still
reads the old one, has to be copied. No program here does that.)

Prints how many copy, and the shortest ones. --keep writes these into the folder, with --every all that run: for test/explained.ml."""

import collections
import concurrent.futures
import os
import random
import re
import subprocess
import sys
import tempfile

from ending import bound

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

BEFORE = """seen(xs: Array I64) → I64 ← fold(xs, length(xs), (a, x) ↦ modulo(a × 3 + x, 1003))
seenDown(xs: Array I64, down: I64) → I64 ← if down > 0 then seenDown(xs, down - 1) else seen(xs)
put(xs: Array I64, x: I64) → Array I64 ← update(xs, 0, y ↦ modulo(y + x, 1000))
putDown(xs: Array I64, x: I64, down: I64) → Array I64 ← if down > 0 then putDown(xs, x, down - 1) else put(xs, x)
spent(xs: Array I64, x: I64) → I64 ← if x < 0 then spent(xs, x + 9) else sum(put(xs, x))
maybe(xs: Array I64, x: I64) → Option I64 ←
  if x < 0 then maybe(xs, x + 9)
  else
    all ← sum(put(xs, x))
    if all < 0 then None else Some(all)
tried(xs: Array I64, x: I64) → Result (Array I64) String ← if x < 0 then Err("low") else Ok(putDown(xs, x, 1))
back(xs: Array I64, x: I64) → Result (Array I64) (Array I64) ← if x < 0 then Err(xs) else Ok(putDown(xs, x, 1))
counted(xs: Array I64, x: I64) → (I64, Array I64) ← if x < 0 then counted(xs, x + 9) else (length(xs), put(xs, x))
rowPut(rows: Array (Array I64), x: I64) → Array (Array I64) ← update(rows, modulo(x, 2), row ↦ put(row, x))
need(x: I64) → Result I64 String ← if x < 0 then Err("low") else Ok(x)
"""


class Step:
    def __init__(self, R):
        self.R = R
        self.names = 0
        self.features = set()
        n = R.randint(2, 6)
        places = [("a",), ("b",), ("i", "c"), ("i", "j", "d"), ("i", "e"), ("g",)]
        self.paths = [places[0]] + R.sample(places[1:], n - 1)
        self.deep = any(len(p) > 1 for p in self.paths)
        self.deeper = any(len(p) > 2 for p in self.paths)
        self.option = R.random() < 0.4
        self.more = R.random() < 0.4  # rows and a Dict: never used up without a new one at once
        self.result = R.random() < 0.4
        self.helper = R.random() < 0.3
        self.wide = R.choice([0, 0, 0, 7, 30, 70])  # so many texts beside the arrays

    def fresh(self, what):
        self.names += 1
        return f"{what}{self.names}"

    def types(self):
        def of(prefix):
            return [f"{p[-1]}: Array I64" for p in self.paths if p[:-1] == prefix]

        t = ""
        if self.deeper:
            t += f"type J ← ⟨{', '.join(of(('i', 'j')) + ['k: I64'])}⟩\n"
        if self.deep:
            t += f"type I ← ⟨{', '.join(of(('i',)) + (['j: J'] if self.deeper else []) + ['m: I64'])}⟩\n"
        t += f"type S ← ⟨{', '.join(of(()) + (['i: I'] if self.deep else []) + (['o: Option (Array I64)'] if self.option else []) + (['rows: Array (Array I64)', 'dict: Dict String I64'] if self.more else []) + ['n: I64', 'name: String'] + [f"w{i}: String" for i in range(self.wide)])}⟩\n"
        return t

    def start(self):
        def of(prefix):
            return [f"{p[-1]}: [n, {len(p)}, 3]" for p in self.paths if p[:-1] == prefix]

        j = [f"j: ⟨{', '.join(of(('i', 'j')) + ['k: 1'])}⟩"] if self.deeper else []
        i = [f"i: ⟨{', '.join(of(('i',)) + j + ['m: 1'])}⟩"] if self.deep else []
        return f"start(n: I64) → S ← ⟨{', '.join(of(()) + i + (['o: Some([n, 9])'] if self.option else []) + (['rows: [[n], [n, 2]]', 'dict: Dict.from([("a", n)])'] if self.more else []) + ['n: 0', 'name: ' + chr(34) + 'x' + chr(34)] + [f'w{i}: "{i}"' for i in range(self.wide)])}⟩\n"

    def read(self, p):
        a = "s." + ".".join(p)
        return self.R.choice([f"seen({a})", f"seenDown({a}, 1)", f"length({a})", f"{a}[0]"])

    def write(self, a, x="k"):
        return self.R.choice([f"put({a}, {x})", f"putDown({a}, {x}, 1)", f"update({a}, 0, y ↦ modulo(y + {x}, 99))", f"counted({a}, {x}).1"])

    def number(self, left):
        "a number that uses nothing up"
        R = self.R
        if left and R.random() < 0.5:
            return self.read(R.choice(left))
        return R.choice(["k", "s.n", "k + s.n", "length(s.name)"])

    def end(self, left, held):
        """The new state. `left`: the arrays that are still there; `held`: variables with an array that nobody has yet. What is not left gets a new one."""
        R = self.R
        gone = [p for p in self.paths if p not in left]
        left, held = list(left), list(held)
        if not gone and R.random() < 0.15:
            return "s"
        if not gone and self.helper and self.inside != "helper" and R.random() < 0.3:
            self.features.add("helper")
            return "helper(s, k)"
        new = {}
        changed = list(gone)
        for p in R.sample(self.paths, R.choice([0, 0, 1, 1, 2])):
            if p not in changed:
                changed.append(p)
        # As they are written: those above first.
        order = [p for p in self.paths if len(p) == 1 and p in changed]
        order += [p for p in self.paths if len(p) == 2 and p in changed] + [p for p in self.paths if len(p) == 3 and p in changed]
        order.sort(key=lambda p: len(p))
        for p in order:
            k = R.random()
            if held and k < 0.6:
                v = held.pop(R.randrange(len(held)))
                new[p] = v if R.random() < 0.6 else self.write(v)
            elif p in left and k < 0.95:
                left.remove(p)
                x = self.read(R.choice(left)) if left and R.random() < 0.3 else "k"
                new[p] = self.write("s." + ".".join(p), x)
            elif [q for q in left if q in changed and q not in new] and k < 0.95:
                q = R.choice([q for q in left if q in changed and q not in new])
                left.remove(q)
                self.features.add("exchanged")
                new[p] = "s." + ".".join(q)
            else:
                if p in left:
                    left.remove(p)
                new[p] = "[k, 1]"

        def record(prefix):
            fields = [f"{p[-1]}: {new[p]}" for p in order if p[:-1] == prefix]
            below = prefix + (("i",) if not prefix else ("j",))
            if any(p[: len(below)] == below and len(p) > len(below) for p in new) and len(below) < 3:
                self.features.add("nested")
                fields.append(f"{below[-1]}: {record(below)}")
            return f"⟨..{'.'.join(('s',) + prefix)}, {', '.join(fields)}⟩"

        if not new:
            return f"⟨..s, n: k + s.n{', name: ' + chr(34) + 'y' + chr(34) if R.random() < 0.3 else ''}⟩"
        if any(len(p) > 1 for p in new) and R.random() < 0.5:
            self.features.add("a field of a field")
            text = "⟨..s, " + ", ".join(f"{'.'.join(p)}: {new[p]}" for p in order if p in new) + "⟩"
        else:
            text = record(())
        if R.random() < 0.3:
            text = text[:-1] + ", n: k⟩"
        return text

    def block(self, left, held, depth, ind, result, short=False):
        """Lines behind an arrow or a name."""
        R = self.R
        sp = "\n" + " " * ind
        done = lambda e: f"Ok({e})" if result else e
        k = R.random()
        if depth == 0 or k < 0.2:
            e = done(self.end(left, held))
            return " " + e if short else sp + e
        rest = lambda left, held, d=depth - 1: self.block(left, held, d, ind, result)
        take = lambda: R.choice(left)
        without = lambda p: [q for q in left if q != p]
        if k < 0.27:
            self.features.add("guard reads")
            return f"{sp}guard {self.number(left)} ≠ 3 else {done(self.end(left, held))}" + rest(left, held)
        whole = len(left) == len(self.paths) and not held
        if k < 0.29 and whole:
            self.features.add("all of it is looked at")
            n = self.fresh("n")
            return f"{sp}{n} ← looked(s, k){sp}s ← ⟨..s, n: {n}⟩" + rest(left, held)
        if k < 0.31 and whole and self.more:
            self.features.add("rows or a Dict")
            p = take()
            a = "s." + ".".join(p)
            new = R.choice([f"rows: rowPut(s.rows, seen({a}))", f"rows: update(s.rows, 0, row ↦ put(row, {a}[0]))", f'dict: insert(s.dict, "a", seen({a}))',
                            f'dict: insert(s.dict, "a", getOr(get(s.dict, "a"), 0) + k), rows: update(s.rows, 1, row ↦ {self.write("row")})'])
            return f"{sp}s ← ⟨..s, {new}⟩" + rest(left, held)
        if k < 0.33 and left:
            p = take()
            self.features.add("guard uses up")
            return f"{sp}guard spent(s.{'.'.join(p)}, k) ≠ 3 else {done(self.end(without(p), held))}" + rest(without(p), held)
        if k < 0.45:
            self.features.add("rebinds")
            return f"{sp}s ← {self.end(left, held)}" + rest(self.paths, [])
        if k < 0.52 and left:
            p, v = take(), self.fresh("v")
            self.features.add("named")
            return f"{sp}{v} ← {self.write('s.' + '.'.join(p))}" + rest(without(p), held + [v])
        if k < 0.57 and left:
            p, v = take(), self.fresh("v")
            self.features.add("named first")
            return f"{sp}{v} ← s.{'.'.join(p)}" + rest(without(p), held + [v])
        if k < 0.65 and left and result:
            p, v = take(), self.fresh("v")
            self.features.add("?")
            return f"{sp}{v} ← tried(s.{'.'.join(p)}, k)?" + rest(without(p), held + [v])
        if k < 0.69 and left and result:
            v = self.fresh("n")
            self.features.add("? of a number")
            return f"{sp}{v} ← need({self.number(left)})?{sp}s ← ⟨..s, n: {v}⟩" + rest(left, held)
        if k < 0.76 and left:
            p, v, w = take(), self.fresh("v"), self.fresh("v")
            self.features.add("match on a write")
            arm = lambda v: self.block(without(p), held + [v], depth - 1, ind + 4, result, True)
            return f"{sp}match back(s.{'.'.join(p)}, k){sp}  Ok({v}) →{arm(v)}{sp}  Err({w}) →{arm(w)}"
        if k < 0.775 and left:
            # A function that is given to another one and holds the rest of the state.
            p, v = take(), self.fresh("v")
            self.features.add("a function holds the rest")
            a = "s." + ".".join(p)
            new = v
            if R.random() < 0.5:
                self.features.add("a field of a field")
                new = f"⟨..s, {'.'.join(p)}: {v}⟩"
            for i in range(len(p), 0, -1) if new == v else []:
                new = f"⟨..{'.'.join(('s',) + p[: i - 1])}, {p[i - 1]}: {new}⟩"
            if len(left) == len(self.paths) and not held:
                return f"{sp}s ← must(map(set({a}, 0, k), {v} ↦ {new}))" + rest(left, held)
            return f"{sp}{v} ← getOr(map(set({a}, 0, k), y ↦ update(y, 0, z ↦ z + {self.number(without(p))})), [k])" + rest(without(p), held + [v])
        if k < 0.79 and len(left) == len(self.paths) and not held:
            t = self.fresh("t")
            self.features.add("a local function")
            p = take()
            if len(p) == 1:
                return f"{sp}{t} ← (u: S, x: I64) ↦ ⟨..u, {p[0]}: {self.write('u.' + p[0], 'x')}⟩{sp}s ← {t}({t}(s, k), 2)" + rest(left, held)
        if k < 0.84 and self.option and self.has_option:
            v = self.fresh("o")
            self.features.add("option")
            self.has_option = False
            some = f"⟨..s, o: Some({self.write(v)})⟩"
            arm = self.block(left, held, depth - 1, ind + 4, result, True) if not held else " " + done(self.end(left, held))
            text = f"{sp}match s.o{sp}  Some({v}) if seen({v}) ≠ 7 → {done(some)}{sp}  _ →{arm}" if len(left) == len(self.paths) else rest(left, held)
            self.has_option = True
            return text
        if k < 0.87:
            self.features.add("if")
            inner = lambda: self.block(left, held, depth - 1, ind + 2, result)
            return f"{sp}if modulo({self.number(left)}, 2) = 0 then{inner()}{sp}else{inner()}"
        if k < 0.91 and len(left) == len(self.paths) and not held:
            self.features.add("fold")
            p = take()
            if len(p) == 1 and R.random() < 0.3 and len(self.paths) > 1:
                t, x = self.fresh("t"), self.fresh("k")
                self.features.add("fold with a pair")
                q = R.choice([q for q in self.paths if q != p])
                return f"{sp}({t}, {x}) ← fold(1..=2, (s.{p[0]}, 0), ((xs, z), x) ↦ ({self.write('xs', 'x')}, z + s.{'.'.join(q)}[0])){sp}s ← ⟨..s, {p[0]}: {t}, n: {x}⟩" + rest(left, held)
            if len(p) == 1:
                t, x = self.fresh("t"), self.fresh("k")
                return f"{sp}s ← fold(1..=2, s, ({t}, {x}) ↦ ⟨..{t}, {p[-1]}: {self.write(f'{t}.{p[-1]}', x)}⟩)" + rest(left, held)
        if k < 0.93 and len(left) > 1:
            self.features.add("one of two")
            p, q = R.sample(left, 2)
            v = self.fresh("v")
            both = [r for r in left if r not in (p, q)]
            a, b = "s." + ".".join(p), "s." + ".".join(q)
            return f"{sp}{v} ← if modulo(k, 2) = 0 then {a} else {b}" + rest(both, held + [v])
        if k < 0.95 and len(left) > 1:
            self.features.add("two in one match")
            p, q = R.sample(left, 2)
            v, w = self.fresh("v"), self.fresh("v")
            both = [r for r in left if r not in (p, q)]
            arm = self.block(both, held + [v, w], depth - 1, ind + 4, result, True)
            other = self.block(both, held, depth - 1, ind + 4, result, True)
            return f"{sp}match (tried(s.{'.'.join(p)}, k), tried(s.{'.'.join(q)}, k)){sp}  (Ok({v}), Ok({w})) →{arm}{sp}  _ →{other}"
        self.features.add("match")
        text = f"{sp}match modulo({self.number(left)}, 4)"
        for i in range(R.randint(1, 3)):
            q = R.random()
            if q < 0.25 and left:
                self.features.add("arm's guard reads")
                m = self.fresh("m")
                text += f"{sp}  {m} if {self.read(take())} > {m} × {R.randint(1, 200)} →" + self.block(left, held, depth - 1, ind + 4, result, True)
            elif q < 0.45 and left:
                p, m = take(), self.fresh("m")
                left = without(p)
                self.features.add("arm's guard uses up")
                test = f"spent(s.{'.'.join(p)}, {m}) < {R.randint(0, 900)}"
                if R.random() < 0.4:
                    test = f"maybe(s.{'.'.join(p)}, {m}) is Some({m}all) ∧ {m}all < {R.randint(0, 900)}"
                text += f"{sp}  {m} if {test} →" + self.block(left, held, depth - 1, ind + 4, result, True)
            else:
                text += f"{sp}  {i} →" + self.block(left, held, depth - 1, ind + 4, result, True)
        return text + f"{sp}  _ →" + self.block(left, held, depth - 1, ind + 4, result, True)

    def program(self):
        R = self.R
        self.has_option = True
        self.inside = "helper"
        shown = R.choice(["length(f\"{s.n} {s.a}\") + k", "sum(s.a) + length(s.name) + k", "if k < 0 then looked(s, k + 9) else s.n + length(s.a)"])
        helper = f"looked(s: S, k: I64) → I64 ← {shown}\n"
        helper += "helper(s: S, k: I64) → S ←" + self.block(self.paths, [], 1, 2, False) + "\n" if self.helper else ""
        self.features = set()
        self.inside = "step"
        kind = R.randrange(3)
        gives = "Result S String" if self.result else "S"
        depth = R.choice([1, 1, 2, 2, 3])
        if kind == 0:
            body = self.block(self.paths, [], depth, 2, self.result)
            step = f"step(s: S, k: I64) → {gives} ←{body}\n"
        else:
            arms, left = "", list(self.paths)
            words = ['"add"', '"del"', '"show"', '"end"'] if kind == 1 else ["Add(_)", "Del", "Show(_)", "End"]
            for w in R.sample(words, R.randint(2, 4)):
                k = R.random()
                test = ""
                if k < 0.2 and left:
                    test = f" if {self.read(R.choice(left))} > {R.randint(0, 300)}"
                    self.features.add("arm's guard reads")
                elif k < 0.35 and left:
                    p = R.choice(left)
                    left = [q for q in left if q != p]
                    test = f" if spent(s.{'.'.join(p)}, k) > {R.randint(0, 900)}"
                    self.features.add("arm's guard uses up")
                arms += f"  {w}{test} →" + self.block(left, [], depth - 1, 6, self.result, True) + "\n"
            arms += "  _ →" + self.block(left, [], 0, 6, self.result, True) + "\n"
            what = '["add", "del", "show", "end"][modulo(k, 4)]' if kind == 1 else "command(k)"
            step = f"step(s: S, k: I64) → {gives} ← match {what}\n{arms}"
            if kind == 2:
                step = 'type C ← Add(I64) | Del | Show(String) | End\ncommand(k: I64) → C ← match modulo(k, 4)\n  0 → C.Add(k)\n  1 → C.Del\n  2 → C.Show("t")\n  _ → C.End\n' + step
        loop = R.randrange(3)
        if self.result and loop == 0:
            text = "loop(s: S, k: I64) → Result S String ←\n  if k = 0 then Ok(s)\n  else\n    s ← step(s, k)?\n    loop(s, k - 1)\n"
            run = "must(loop(start(1), n))"
        elif self.result:
            text = "loop(s: S, k: I64) → S ← if k = 0 then s else match step(s, k)\n  Ok(t) → loop(t, k - 1)\n  Err(_) → start(k)\n"
            run = "loop(start(1), n)"
        elif loop == 0:
            text, run = "", "fold(1..=n, start(1), (s, k) ↦ step(s, k))"
        elif loop == 1:
            text, run = "", "fold(1..=n, (start(1), 0), ((s, z), k) ↦ (step(s, k), z + 1)).0"
        else:
            text = "loop(s: S, k: I64) → S ← if k = 0 then s else loop(step(s, k), k - 1)\n"
            run = "loop(start(1), n)"
        main = f'main(input: String) → String ←\n  n ← must(I64.parse(input))\n  f"{{{run}}}"\n'
        return self.types() + self.start() + BEFORE + helper + step + text + main


def run(folder, command, **more):
    env = dict(os.environ, TESSERA_BACKEND=f"{ROOT}/backend/target/release", XDG_CACHE_HOME=f"{folder}/cache")
    r = subprocess.run(command, cwd=folder, env=dict(env, **more.pop("env", {})), capture_output=True, text=True, errors="replace", timeout=120, preexec_fn=bound(120), **more)
    return r.stdout, r.stderr, r.returncode


COMPILER = os.environ.get("TESSERA_LOOPS_COMPILER", f"{ROOT}/_build/default/bin/main.exe")


def compiled(folder, text, base="a"):
    """Why there is no program, or None, and the text without helpers and names that nobody uses."""
    path = f"{folder}/{base}.tes"
    said = ""
    for _ in range(12):
        with open(path, "w") as f:
            f.write(text)
        _, said, code = run(folder, [COMPILER, "build", path, "-o", f"{folder}/{base}.x"])
        if code == 0:
            return None, text
        unused = sorted({(int(a) - 1, int(b) - 1) for a, b in re.findall(r"\.tes:(\d+):(\d+): nobody", said)}, reverse=True)
        if not unused:
            break
        rows = text.split("\n")
        for line, column in unused:
            if column == 0:
                end = line + 1
                while end < len(rows) and rows[end].startswith(" "):
                    end += 1
                del rows[line:end]
            else:
                name = re.match(r"\w*", rows[line][column:])[0]
                rows[line] = rows[line][:column] + "_" + rows[line][column + len(name) :]
        text = "\n".join(rows)
    return said, text


def copies(folder, text, base="a"):
    """How many copies 200 rounds more need. And what it gives, or why there is no program."""
    said, text = compiled(folder, text, base)
    if said:
        return None, said, text
    found, outs = [], ""
    for n in ("200", "400"):
        out, said, code = run(folder, [f"{folder}/{base}.x"], input=n, env={"TESSERA_CHECK": "copies"})
        said = re.fullmatch(r"(\d+) arrays copied\n", said)
        if code or not said:
            return None, f"stopped with {code}: {said}", text
        found.append(int(said[1]))
        outs += out
    return found[1] - found[0], outs, text


def one(seed, keep):
    step = Step(random.Random(seed))
    text = step.program()
    with tempfile.TemporaryDirectory(prefix="loops") as folder:
        more, said, text = copies(folder, text)
    if keep and (more is not None if "--every" in sys.argv else more is None or more > 3):
        with open(f"{keep}/{seed}.tes", "w") as f:
            f.write(text)
    return seed, more, said, text, sorted(step.features)


def main():
    keep = sys.argv[sys.argv.index("--keep") + 1] if "--keep" in sys.argv else None
    if keep:
        os.makedirs(keep, exist_ok=True)
    first, count = int(sys.argv[1]) * 1000000, int(sys.argv[2])
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        all_ = list(pool.map(lambda s: one(s, keep), range(first, first + count)))
    refused = [a for a in all_ if a[1] is None]
    copying = [a for a in all_ if a[1] is not None and a[1] > 3]
    with_, of = collections.Counter(), collections.Counter()
    for a in all_:
        if a[1] is not None:
            of.update(a[4])
    for a in copying:
        with_.update(a[4])
    print(f"{count} loops: {len(copying)} copy an array again and again, {len(refused)} were refused or stopped")
    for why, n in collections.Counter(re.sub(r"\d+", "#", a[2].split("\n")[0].split(": ", 1)[-1])[:110] for a in refused).most_common(6):
        print(f"  not run, {n} times: {why}")
    for name in sorted(of, key=lambda f: -with_[f] / of[f]):
        print(f"  {name:22} {with_[name]:5} of {of[name]}")
    for seed, more, _, text, features in sorted(copying, key=lambda a: len(a[3].split("step(s: S")[1]))[: int(os.environ.get("SHOW", 5))]:
        print(f"\n# {seed}: {more} copies in 200 rounds; {', '.join(features)}")
        print(text[text.index("step(s: S") :].split("\nmain(")[0])
    return 1 if copying or refused else 0


if __name__ == "__main__":
    sys.exit(main())
