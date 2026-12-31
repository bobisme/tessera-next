"""Folders for tests, on the disk: /tmp is memory on some machines, and has room for a million files on this PC. As test/own_folder.ml: whoever makes one
has a lock on it as long as it lives, and removes those without a lock, which were left behind by somebody who was killed.

Started as a program it makes a folder, says how it starts, and removes it: for the test in keys.ml."""

import contextlib
import fcntl
import os
import shutil
import stat
import tempfile

ALL = os.path.expanduser("~/.cache/tessera-tests")


def remove(folder):
    """Tests take the permissions of some folders away, and may be ended before they give them back. Only folders: a file may be a link to one in use."""
    if not os.path.isdir(folder) or os.path.islink(folder):
        return
    os.chmod(folder, 0o700)
    for where, folders, _ in os.walk(folder):
        for name in folders:
            path = os.path.join(where, name)
            if not os.path.islink(path):
                with contextlib.suppress(OSError):
                    os.chmod(path, 0o700)
    shutil.rmtree(folder, ignore_errors=True)


def all_of_them():
    """All that lies in there is removed sooner or later. So it must be a real folder and only ours: a link could lead to the files of the user."""
    if not os.path.isabs(ALL):
        raise SystemExit(f"{ALL} is not a whole path: what is HOME?")
    os.makedirs(ALL, mode=0o700, exist_ok=True)
    found = os.lstat(ALL)
    if not stat.S_ISDIR(found.st_mode) or found.st_uid != os.getuid() or found.st_mode & 0o022:
        raise SystemExit(f"{ALL} is not a folder of our own")
    return ALL


def locked(path):
    """The lock, or None if somebody has it, or the folder is gone, or another one stands there by now."""
    try:
        file = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    except OSError:
        return None
    try:
        fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if os.path.samestat(os.fstat(file), os.lstat(path)):
            return file
    except OSError:
        pass
    os.close(file)
    return None


def clean():
    for name in os.listdir(all_of_them()):
        file = locked(f"{ALL}/{name}")
        if file is not None:
            remove(f"{ALL}/{name}")
            os.close(file)


@contextlib.contextmanager
def folder(name):
    clean()
    # Somebody who cleans up can come between making it and locking it.
    for _ in range(5):
        path = tempfile.mkdtemp(prefix=f"{name}-{os.getpid()}-", dir=ALL)
        file = locked(path)
        if file is not None:
            break
    else:
        raise OSError(f"no folder with a lock in {ALL}")
    try:
        yield path
    finally:
        remove(path)
        os.close(file)


if __name__ == "__main__":
    with folder("probe") as path:
        print(os.path.basename(path).split("-")[0], *sorted(name.split("-")[0] for name in os.listdir(ALL)))
