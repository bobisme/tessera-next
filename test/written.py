"""./check written [-v]: how many of the 68 programs in test/written/ does check still refuse, though they are right, and for what?

Agents wrote them on 2026-12-30 with nothing but the guide, 34 tasks, each twice (-a and -b), as they came to mind: with every length and limit that a good writer would state.
Only slips about other things are repaired, and what was really wrong in five of them. Nobody makes them fit the compiler. They are no tests: a refused one is no failure, but what is still to be built.

kinds.txt says what each program waits for. That is known from all versions that its writer needed, since one message often hides the next. `built:` in it names the kinds that are done.
What a kind stands for: KINDS below. A new message, or one of a kind that is built, is shown: then kinds.txt or the compiler has a mistake."""
import collections
import glob
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FOLDER = os.path.join(ROOT, 'test', 'written')
KINDS = {
    'property': 'limits behind the `for` of a property',
    'binding': 'limits at a constant or a binding',
    'tolerance': '±',
    'loop': 'a loop hands its state to a function with limits, or gives it back (bn-28wn)',
    'second array': 'limits of the items of the second array of zipWith and table (bn-322p)',
    'library': 'limits lost in partitionPoint, mapFold, toGrid, flatMap, getOr (bn-25j3)',
    'arithmetic': 'part × 100 // whole ≤ 100 and the like',
    'max': 'no item is above max(items)',
    'pattern': 'limits of a field behind a pattern (bn-x982)',
    'must': 'must in map (bn-3xbb)',
    'field': 'limits inside of the type of a field (bn-3nqw)',
    'rule': 'requires below a type (bn-1zy)',
    'shrinks': 'shrinks (bn-2ttt)',
    'grid': 'two lengths, and the rows of transpose and @ (bn-1tnj)',
    'beyond': 'follows from no type: 31 days of December and 335 before are 366, but the types allow 372; or a function promises less than it does. A guard is right there',
}
UNPROVEN = {'loop', 'second array', 'library', 'arithmetic', 'max', 'pattern', 'must', 'grid', 'binding', 'beyond'}


def kinds_of(message, line):
    """The kinds that this message can mean."""
    if 'anywhere else it is not built yet' in message:
        return {'property'} if line.startswith('for ') else {'binding'}
    if 'two lengths' in message or 'nothing says what' in message:
        return {'grid'}
    if 'below a type is not built yet' in message:
        return {'rule'}
    if "'shrinks'" in message:
        return {'shrinks'}
    if message.startswith('± '):
        return {'tolerance'}
    if 'inside of the type of a field' in message:
        return {'field'}
    if 'nothing says' in message or 'too much to work out' in message or 'but one item is' in message:
        return UNPROVEN
    return set()


def run(path):
    def tessera(word):
        r = subprocess.run([ROOT + '/_build/default/bin/main.exe', word, *(['--all'] if word == 'check' else []), path], capture_output=True, text=True,
                           env={**os.environ, 'TESSERA_BACKEND': ROOT + '/backend/target/release'}, cwd=FOLDER)
        return r.returncode, r.stdout + r.stderr
    code, said = tessera('check')
    if code != 0:
        return 'refused', said
    code, said = tessera('test')
    return ('good' if code == 0 else 'fails'), said


waits, built = {}, set()
for line in open(FOLDER + '/kinds.txt'):
    if line.startswith('#') or not line.strip():
        continue
    name, _, words = line.partition(':')
    words = [w.strip() for w in words.split(',') if w.strip()]
    if unknown := [w for w in words if w not in KINDS]:
        sys.exit(f'kinds.txt: {name}: there is no kind {", ".join(unknown)}')
    if name == 'built':
        built = set(words)
    else:
        waits[name] = set(words)
paths = sorted(glob.glob(FOLDER + '/*.tes'))
names = [os.path.basename(p)[:-4] for p in paths]
if set(names) != set(waits):
    sys.exit(f'kinds.txt and the programs differ: {sorted(set(names) ^ set(waits))}')
with ThreadPoolExecutor(4) as pool:
    said = dict(zip(names, pool.map(run, paths)))

refused = [n for n in names if said[n][0] != 'good']
still = {n: waits[n] - built for n in refused}
odd = []
for n in names:
    how, text = said[n]
    if how == 'good':
        if waits[n] - built:
            odd.append(f'{n} is accepted, but kinds.txt says that it waits for {", ".join(sorted(waits[n] - built))}')
        continue
    if how == 'fails':
        odd.append(f'{n} is accepted, but a test fails: {text.strip()[:300]}')
        continue
    source = open(f'{FOLDER}/{n}.tes').read().split('\n')
    found = re.findall(r'\.tes:(\d+):\d+: (.*)', text) or [('1', text.strip()[:200])]
    for at, message in found:
        if not kinds_of(message, source[int(at) - 1].strip()) & still[n]:
            odd.append(f'{n}.tes:{at}: not in kinds.txt: {message[:200]}')
    if '-v' in sys.argv:
        for at, message in found:
            print(f'{n}.tes:{at}: {message[:160]}')

print(f'{len(refused)} of {len(names)} right programs are refused')
count = collections.Counter(k for n in refused for k in still[n])
only = collections.Counter(next(iter(still[n])) for n in refused if len(still[n]) == 1)
if count:
    print('programs  only for this')
for k, c in sorted(count.items(), key=lambda kv: (-kv[1], kv[0])):
    print(f'{c:8} {only[k]:8}       {k}: {KINDS[k]}')
if odd:
    print('to look at:\n  ' + '\n  '.join(odd))
