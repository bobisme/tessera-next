"""test/move_open.py WORKSPACE AFTER: brings a workspace that was open when main was moved (bn-2rhm) to the moved main.

AFTER is the commit in main that moved everything, and the one before it still has the old programs. Both sides get the same names from the same tool:

    1. merges the main from before the move, as always
    2. runs the tool on what stands there then, and commits that
    3. merges AFTER. For that, git compares both with the old main as the tool moves it, so only real differences are left: one's own work, and what was
       changed by hand together with the move

Conflicts stay in the files, as after git merge. Start it from the main checkout, with everything committed in the workspace."""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def git(at, *words):
    r = subprocess.run(['git', '-C', at, *words], capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"git {' '.join(words)}: {r.stdout[-1500:]}{r.stderr[-1500:]}")
    return r.stdout.strip()


def move(folder, after_crash=lambda: 'nothing is changed'):
    r = subprocess.run([sys.executable, ROOT + '/test/move.py', folder], capture_output=True, text=True)
    if r.returncode not in (0, 1):
        print(f'The tool did not get to its end. In {folder}:\n{r.stdout[-1500:]}{r.stderr[-1500:]}')
        sys.exit('Stopped: ' + after_crash())
    return r.stdout


def moved_commit(work, commit):
    """This commit as the tool moves it, as a commit on top of it that belongs to no branch."""
    folder = tempfile.mkdtemp(prefix='old-main-')
    try:
        tree = folder + '/tree'
        os.mkdir(tree)
        archive = subprocess.run(['git', '-C', work, 'archive', commit], capture_output=True, check=True)
        subprocess.run(['tar', 'x', '-C', tree], input=archive.stdout, check=True)
        subprocess.run(['git', 'init', '-q', tree], check=True)
        subprocess.run(['git', '-C', tree, 'add', '-A', '-f'], check=True)
        move(tree, lambda: 'the workspace has its own programs with full names, committed, but the moved main is not merged. Start this again when the tool is repaired')
        shutil.rmtree(tree + '/.git')
        env = {**os.environ, 'GIT_INDEX_FILE': folder + '/.index', 'GIT_DIR': git(work, 'rev-parse', '--path-format=absolute', '--git-common-dir'), 'GIT_WORK_TREE': tree}
        subprocess.run(['git', 'read-tree', commit], env=env, check=True, cwd=tree)
        subprocess.run(['git', 'add', '-u', '.'], env=env, check=True, cwd=tree)
        moved = subprocess.run(['git', 'write-tree'], env=env, check=True, cwd=tree, capture_output=True, text=True).stdout.strip()
    finally:
        shutil.rmtree(folder)
    return git(work, 'commit-tree', moved, '-p', commit, '-m', 'Moved by the tool')


def merge(work, base, theirs, parent):
    """Merges `theirs` into what is committed in the workspace, compared with `base`, and writes it down as a merge of `parent`."""
    r = subprocess.run(['git', '-C', work, 'merge-tree', '--write-tree', '--name-only', '--merge-base', base, 'HEAD', theirs], capture_output=True, text=True)
    if r.returncode > 1:
        sys.exit(r.stderr)
    lines = r.stdout.split('\n')
    merged = lines[0]
    conflicts = lines[1:lines.index('')] if r.returncode == 1 else []
    if not conflicts:
        git(work, 'reset', '-q', '--hard', git(work, 'commit-tree', merged, '-p', 'HEAD', '-p', parent, '-m', 'Merge the moved main'))
        print('0 files with conflicts')
        return
    git(work, 'read-tree', '-u', '--reset', merged)
    folder = git(work, 'rev-parse', '--path-format=absolute', '--git-dir')
    with open(folder + '/MERGE_HEAD', 'w') as f:
        f.write(git(work, 'rev-parse', parent) + '\n')
    with open(folder + '/MERGE_MSG', 'w') as f:
        f.write('Merge the moved main\n')
    print(f'{len(conflicts)} files with conflicts. git status says nothing of them, and git says:')
    print('\n'.join('  ' + line for line in lines[lines.index('') + 1:] if line.startswith('CONFLICT')))
    print('Those of contents are marked with <<<<<<< in the text. For a file that one side has deleted there is no mark: it is there again, delete it or keep it. Then commit.')


def main():
    work = os.path.abspath(sys.argv[1])
    after = git(work, 'rev-parse', sys.argv[2])
    before = git(work, 'rev-parse', after + '^')
    if git(work, 'status', '--porcelain'):
        sys.exit('not everything is committed there')
    if subprocess.run(['git', '-C', work, 'merge-base', '--is-ancestor', after, 'HEAD']).returncode == 0:
        sys.exit('it has the move already')
    r = subprocess.run(['git', '-C', work, 'merge', '--no-edit', before], capture_output=True, text=True)
    if r.returncode:
        sys.exit('conflicts with the main from before the move. Resolve them, commit, and start this again:\n' + r.stdout[-1500:])

    def undone():
        git(work, 'reset', '-q', '--hard', 'HEAD')
        return 'the main from before the move is merged, and what the tool had begun is taken back. Start this again when the tool is repaired'

    print(move(work, undone)[-1500:], end='')
    git(work, 'add', '-A')
    if git(work, 'status', '--porcelain'):
        git(work, 'commit', '-qm', 'Names in full, by the tool')
    merge(work, moved_commit(work, before), after, after)


if __name__ == '__main__':
    main()
