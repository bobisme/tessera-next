"""test/move.py: gives all programs here names in full instead of `use` lines, and lays out programs/ with tessera fmt (bn-2rhm).

The same text always becomes the same new text, and a second time nothing changes. A workspace that was open when main was moved: test/move_open.py.
Both go away when no old programs are left.

    move.py [FOLDER]     the programs of this checkout; without it, of the one where move.py stands"""
import difflib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(sys.argv[1] if len(sys.argv) > 1 else ROOT)
MOVED = ROOT + '/_build/default/test/moved.exe'
TESSERA = ROOT + '/_build/default/bin/main.exe'
tracked = subprocess.run(['git', 'ls-files', '--cached', '--others', '--exclude-standard', 'programs', 'test', 'bench'], capture_output=True, text=True, check=True).stdout.splitlines()
# Those of look/ are there for their lines, and birds_old.tes is for an old compiler.
tracked = [path for path in tracked if os.path.exists(path) and not path.startswith('test/look/') and path != 'bench/birds_old.tes']
failed = []


def read(path):
    with open(path) as f:
        return f.read()


def write(path, text):
    if read(path) != text:
        with open(path, 'w') as f:
            f.write(text)


def run(words, **more):
    r = subprocess.run(words, capture_output=True, text=True, **more)
    # 1: it has something to say. All else is a crash, and what it leaves is half of the work.
    if r.returncode not in (0, 1):
        print(' '.join(words)[:150] + '\n' + (r.stderr + r.stdout)[-1500:])
        sys.exit(2)
    if r.returncode:
        failed.append(' '.join(words)[:150] + '\n' + (r.stderr + r.stdout)[:1500])
    return r.stdout


def planted_blocks():
    """(file, block as it stands, path of the .tes, its -- lines, its ++ lines)"""
    for path in tracked:
        if path.startswith('test/planted/') and path.endswith('.txt'):
            for block in re.split(r'^(?=== )', read(path), flags=re.M):
                lines = block.rstrip('\n').split('\n')
                if len(lines) > 1 and lines[1].startswith('programs/') and lines[1].endswith('.tes'):
                    yield path, block, lines[1], [l[2:] for l in lines if l.startswith('--')], [l[2:] for l in lines if l.startswith('++')]


def plant(text, old, new):
    old, new = '\n'.join(old), '\n'.join(new)
    return text.replace(old, new) if text.count(old) == 1 else None


def moved_block(one):
    """Plants the mistake in the old program, moves that, and compares it with the moved program."""
    path, block, program, old, new = one
    text = plant(before[program], old, new)
    if text is None or text == before[program]:
        return None
    folder = tempfile.mkdtemp(prefix='moved-')
    try:
        src = os.path.join(folder, os.path.basename(os.path.dirname(program)))
        os.mkdir(src)
        for other, contents in before.items():
            if os.path.dirname(other) == os.path.dirname(program):
                with open(os.path.join(src, os.path.basename(other)), 'w') as f:
                    f.write(text if other == program else contents)
        toml = os.path.join(os.path.dirname(os.path.dirname(program)), 'tessera.toml')
        if os.path.exists(toml):
            shutil.copy(toml, folder)
        name = os.path.basename(program)
        r = subprocess.run([MOVED, 'one', src, name], capture_output=True, text=True)
        with open(os.path.join(src, name), 'w') as f:
            f.write(r.stdout)
        subprocess.run([TESSERA, 'fmt', os.path.join(src, name)], capture_output=True)
        a, b = read(program).split('\n'), read(os.path.join(src, name)).split('\n')
    finally:
        shutil.rmtree(folder)
    changes = [c for c in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes() if c[0] != 'equal']
    if not changes or (r.returncode and 'does not stand' in r.stderr):
        return path, block, None
    a1, a2, b1, b2 = changes[0][1], changes[-1][2], changes[0][3], changes[-1][4]
    # The lines have to stand there exactly once.
    while a1 == a2 or '\n'.join(a).count('\n'.join(a[a1:a2])) != 1:
        if a1 > 0:
            a1, b1 = a1 - 1, b1 - 1
        else:
            a2, b2 = a2 + 1, b2 + 1
    title = block.split('\n')[0]
    end = block[len(block.rstrip('\n')):]
    return path, block, '\n'.join([title, program] + ['--' + l for l in a[a1:a2]] + ['++' + l for l in b[b1:b2]]) + end


programs = [path for path in tracked if path.endswith('.tes')]
before = {path: read(path) for path in programs if path.startswith('programs/')}
planted = list(planted_blocks())

folders = sorted({os.path.dirname(path) for path in programs})
run([MOVED, 'packages', *folders])
lists = [path for path in tracked if path.startswith('test/') and path.endswith('.txt') and not path.startswith('test/planted/') and re.search(r'^== ', read(path), re.M)]
run([MOVED, 'lists', *lists])
for path in before:
    # What is not built yet cannot be laid out either.
    subprocess.run([TESSERA, 'fmt', path], capture_output=True)

with ThreadPoolExecutor(os.cpu_count()) as pool:
    for found in pool.map(moved_block, [one for one in planted if read(one[2]) != before[one[2]]]):
        if found and found[2] is None:
            failed.append(f'{found[0]}: does not say what it did: {found[1].splitlines()[0]}')
        elif found:
            write(found[0], read(found[0]).replace(found[1], found[2]))

left = [path for path in tracked if re.search(r'^ *(pub )?use (self|std)\b', read(path), re.M) and path.endswith(('.tes', '.txt'))]
if left:
    print('these still have use lines, for instance because they cannot be parsed:\n  ' + '\n  '.join(left))
for one in failed:
    print(one)
sys.exit(1 if failed else 0)
