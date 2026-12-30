"""shared_programs.py SEED COUNT FOLDER: random programs in which many hold the same arrays, for test/explained.ml.

Functions over arrays, rows, records, pairs, options and function values. Each may use a value as often as it likes, put it into others, hand it on, give it back,
take slices, write to it, and call the others or itself. So most writes copy sometimes, and explain has to say so. No array is ever empty."""

import concurrent.futures
import os
import random
import re
import sys
import tempfile

import state_loops

TYPES = {"A": "Array I64", "W": "Array (Array I64)", "R": "R", "P": "(Array I64, Array I64)", "O": "Option (Array I64)", "F": "I64 → Array I64", "G": "Array I64 → Array I64", "N": "I64", "Q": "Q"}
HEAD = """type R ← ⟨a: Array I64, b: Array I64, w: Array (Array I64), n: I64⟩
type Q ← ⟨r: R, f: I64 → Array I64, o: Option R⟩
fixed ← [1, 2, 3]
fixedRows ← [[1, 2], [3]]
"""


class Program:
    def __init__(self, seed):
        self.R = random.Random(seed)
        self.names = 0
        self.functions = []  # name, types of the parameters, type of the result

    def fresh(self):
        self.names += 1
        return f"v{self.names}"

    def value(self, ty, scope, depth):
        "An expression of this type."
        R = self.R
        own = [name for name, other in scope if other == ty]
        if own and (depth <= 0 or R.random() < 0.35):
            return R.choice(own)
        v = lambda ty, d=depth - 1: self.value(ty, scope, d)
        calls = [f for f in self.functions if f[2] == ty]
        if calls and depth > 0 and R.random() < 0.25:
            f = R.choice(calls)
            return f"{f[0]}({', '.join(v(t) for t in f[1])})"
        if depth > 0 and R.random() < 0.12:
            return f"(if {v('N')} > {R.randint(0, 9)} then {v(ty)} else {v(ty)})"
        x = self.fresh()
        simple = {
            "N": [lambda: str(R.randint(0, 9))],
            "A": [lambda: f"[{R.randint(0, 9)}, {R.randint(0, 9)}]", lambda: "fixed", lambda: f"Array.repeat({R.randint(1, 20)}, {R.randint(0, 9)})"],
            "W": [lambda: f"[[{R.randint(0, 9)}]]", lambda: "fixedRows"],
            "R": [lambda: "R⟨a: [1], b: fixed, w: [[2]], n: 1⟩"],
            "P": [lambda: "([1], [2])"],
            "O": [lambda: "None", lambda: "Some([4])"],
            "F": [lambda: f"({x} ↦ [{x}])"],
            "G": [lambda: f"({x} ↦ {x})", lambda: f"({x} ↦ update({x}, 0, y ↦ y + 1))"],
            "Q": [lambda: f"Q⟨r: R⟨a: [1], b: fixed, w: [[2]], n: 1⟩, f: {x} ↦ [{x}], o: None⟩"],
        }
        if depth <= 0:
            return R.choice(simple[ty])()
        inner = lambda ty, name, of, d=depth - 1: self.value(ty, scope + [(name, of)], d)
        write = lambda: f"update({v('A')}, 0, {x} ↦ modulo({x} + {inner('N', x, 'N')}, 99))"
        choices = {
            "N": [lambda: f"length({v('A')})", lambda: f"sum(take({v('A')}, 2))", lambda: f"{v('A')}[0]", lambda: f"{v('R')}.n", lambda: f"modulo({v('N')} + {v('N')}, 7)", lambda: f"length({v('W')})"],
            "A": [
                write, write, write,
                lambda: f"[..{v('A')}, {v('N')}]", lambda: f"[..{v('A')}, {v('N')}]", lambda: f"[..{v('A')}, ..{v('A')}]", lambda: f"[{v('N')}, ..{v('A')}]",
                lambda: f"{v('R')}.{R.choice('ab')}", lambda: f"{v('P')}.{R.choice('01')}", lambda: f"{v('W')}[0]", lambda: f"getOr({v('O')}, {v('A')})", lambda: f"{v('Q')}.r.a",
                lambda: f"take({v('A')}, 1)", lambda: f"drop([..{v('A')}, 7], 1)", lambda: f"take(Array.repeat({R.choice([3, 17, 40])}, 1), 2)", lambda: f"sort({v('A')})",
                lambda: f"map({v('A')}, {x} ↦ modulo({x} × {inner('N', x, 'N')}, 50))", lambda: f"fold(0..<{R.randint(1, 4)}, {v('A')}, ({x}, _) ↦ {inner('A', x, 'A')})", lambda: f"{v('Q')}.f({v('N')})",
                lambda: f"{v('G')}({v('A')})", lambda: f"{v('G')}({v('A')})", lambda: f"Array.repeat({R.randint(1, 3)}, {v('A')})[0]",
                lambda: f"getOr(set({v('A')}, 0, {v('N')}), fixed)", lambda: f"flatten({v('W')})",
            ],
            "W": [
                lambda: f"[{v('A')}, {v('A')}]", lambda: f"[..{v('W')}, {v('A')}]", lambda: f"update({v('W')}, 0, {x} ↦ {inner('A', x, 'A')})", lambda: f"update({v('W')}, 0, {x} ↦ {inner('A', x, 'A')})",
                lambda: f"{v('R')}.w", lambda: f"map({v('W')}, {x} ↦ {inner('A', x, 'A')})", lambda: f"map({v('A')}, {v('F')})", lambda: f"map({v('W')}, {v('G')})", lambda: f"Array.repeat({R.randint(1, 3)}, {v('A')})",
                lambda: f"fold(0..<{R.randint(1, 3)}, {v('W')}, ({x}, _) ↦ {inner('W', x, 'W')})", lambda: f"[[1], ..drop([..{v('W')}, {v('A')}], 1)]",
            ],
            "R": [
                lambda: f"R⟨a: {v('A')}, b: {v('A')}, w: {v('W')}, n: {v('N')}⟩", lambda: f"⟨..{v('R')}, a: {v('A')}⟩", lambda: f"⟨..{v('R')}, w: {v('W')}⟩", lambda: f"⟨..{v('R')}, n: {v('N')}⟩",
                lambda: f"{v('Q')}.r", lambda: f"fold(0..<{R.randint(1, 4)}, {v('R')}, ({x}, _) ↦ {inner('R', x, 'R')})",
            ],
            "P": [lambda: f"({v('A')}, {v('A')})", lambda: f"({v('A')}, {v('A')})"],
            "O": [lambda: f"Some({v('A')})", lambda: f"map({v('O')}, {x} ↦ {inner('A', x, 'A')})", lambda: f"set({v('A')}, 0, {v('N')})"],
            "F": [lambda: f"({x} ↦ {inner('A', x, 'N')})", lambda: f"({x} ↦ {inner('A', x, 'N')})", lambda: f"{v('Q')}.f"],
            "G": [lambda: f"({x} ↦ {inner('A', x, 'A')})", lambda: f"({x} ↦ {inner('A', x, 'A')})"],
            "Q": [lambda: f"Q⟨r: {v('R')}, f: {v('F')}, o: None⟩", lambda: f"⟨..{v('Q')}, r: {v('R')}⟩", lambda: f"⟨..{v('Q')}, o: Some({v('R')})⟩", lambda: f"⟨..{v('Q')}, f: {v('F')}⟩"],
        }
        return R.choice(choices[ty] + simple[ty][:1])()

    def body(self, ty, scope, lines, ind):
        R = self.R
        text = ""
        sp = "\n" + " " * ind
        for _ in range(lines):
            t = R.choice("AAAAWWRRRPOFGQN")
            k = R.random()
            mine = [name for name, other in scope if other == t]
            if k < 0.1:
                a, b = self.fresh(), self.fresh()
                text += f"{sp}({a}, {b}) ← {self.value('P', scope, 2)}"
                scope = scope + [(a, "A"), (b, "A")]
            elif k < 0.3 and mine:
                # The same name anew, if it is made from the old one.
                name, value = R.choice(mine), self.value(t, scope, 2)
                if not re.search(rf"\b{name}\b", value) or value == name:
                    name = self.fresh()
                    scope = scope + [(name, t)]
                text += f"{sp}{name} ← {value}"
            else:
                name = self.fresh()
                text += f"{sp}{name} ← {self.value(t, scope, 2)}"
                scope = scope + [(name, t)]
        if R.random() < 0.25 and ind < 6:
            some = self.fresh()
            return text + f"{sp}match {self.value('O', scope, 1)}{sp}  Some({some}) →{self.body(ty, scope + [(some, 'A')], 1, ind + 4)}{sp}  None →{self.body(ty, scope, 1, ind + 4)}"
        if R.random() < 0.25 and ind < 6:
            return text + f"{sp}if {self.value('N', scope, 1)} > {R.randint(0, 5)} then{self.body(ty, scope, 1, ind + 2)}{sp}else{self.body(ty, scope, 1, ind + 2)}"
        return text + sp + self.value(ty, scope, 2)

    def text(self):
        R = self.R
        out = HEAD
        for i in range(R.randint(3, 6)):
            types = [R.choice("AAAWWRRRPOFGGQN") for _ in range(R.randint(1, 3))]
            result = R.choice("AAAWRRRPOQ")
            params = [(f"p{j}", t) for j, t in enumerate(types)]
            name = f"f{i}"
            head = ", ".join(f"{p}: {TYPES[t]}" for p, t in params)
            if R.random() < 0.3:
                # It calls itself, with other arguments.
                again = ", ".join(self.value(t, params, 1) for t in types)
                out += f"{name}({head}, down: I64) → {TYPES[result]} ←\n  if down > 0 then\n    {self.fresh()} ← 0\n    {name}({again}, down - 1)\n  else{self.body(result, params, 1, 4)}\n"
                inner = name
                name = f"{name}Down"
                out += f"{name}({head}) → {TYPES[result]} ← {inner}({', '.join(p for p, _ in params)}, {R.randint(1, 3)})\n"
            else:
                out += f"{name}({head}) → {TYPES[result]} ←{self.body(result, params, R.randint(1, 4), 2)}\n"
            self.functions.append((name, types, result))
        start = [("n", "N")]
        shown = []
        lines = ""
        for f in self.functions:
            v = self.fresh()
            lines += f"\n  {v} ← {f[0]}({', '.join(self.value(t, start, 1) for t in f[1])})"
            start.append((v, f[2]))
            shown.append(v if f[2] != "Q" else f"{v}.r")
        out += f"main(input: String) → String ←\n  n ← length(input){lines}\n  f\"{' '.join('{' + v + '}' for v in shown)}\"\n"
        return out


def one(seed, folder):
    text = Program(seed).text()
    with tempfile.TemporaryDirectory(prefix="shared") as scratch:
        said, text = state_loops.compiled(scratch, text)
    if said:
        return said.split("\n")[0]
    with open(f"{folder}/{seed}.tes", "w") as f:
        f.write(text)
    return None


if __name__ == "__main__":
    first, count, folder = int(sys.argv[1]) * 1000000, int(sys.argv[2]), sys.argv[3]
    os.makedirs(folder, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        refused = [why for why in pool.map(lambda seed: one(seed, folder), range(first, first + count)) if why]
    print(f"{count} programs, {len(refused)} were refused")
    for why in refused[: int(os.environ.get("SHOW", 0))]:
        print("  " + why[:300])
    # Else explained.ml has nothing to compare, and says that nothing is wrong.
    sys.exit(1 if 3 * len(refused) > 2 * count else 0)
