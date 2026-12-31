"""How much memory ./check planted and ./check may take, whatever runs at the same time. ./check starts this; notes/landing.md says what was measured.

room.py start KIND LOCK...   waits until there is room for a run of planted mistakes of this kind, whose LOCK.lock the caller holds, writes its share into that file, sets the limit
                             of its slice and prints "GB COPIES WHOLE". With little room it gets fewer copies.
room.py goes-on              waits while the PC has so little free memory that no further copy should begin
room.py check                sets the limit for all other ./check together
room.py test                 with made-up sizes

Limits that hold whatever happens, since the kernel keeps them: each run has a slice of its own, all runs of planted mistakes are in one with MOST, and all other ./check in one with CHECKS.
The rest is a look at what is free, because /tmp is memory here and others use the PC too: a run begins only if its share is free beside what was promised to others.
"""

import contextlib
import fcntl
import io
import os
import subprocess
import sys
import tempfile
import time

# For each lock: GB for the run, copies, how many of them can make complete runs. The second one is taken if the first has no room. Few always have two copies.
SHARES = {
    "many": [(14, 16, 6), (8, 5, 2)],
    "beside": [(12, 10, 4), (8, 5, 2)],
    "turn": [(8, 6, 3), (6, 3, 1)],
    "all": [(10, 8, 3), (6, 3, 1)],
    "few-1": [(6, 2, 2)],
    "few-2": [(6, 2, 2)],
    "few-3": [(6, 2, 2)],
}
# What all shares together are, and a hard limit of its own. It may not be above 80.
MOST = 62
# All other ./check together: four of them with 10 each.
CHECKS = 40
# If less than this is free beside what the others may still take, no further copy begins.
SPARE = 6
LONGEST = 1200
GB = 2**30
ABOVE = "tesseraplanted"


def share(kind, available, checks, promised):
    """The first share of this kind for which there is room, or None. All in GB. `available`: what programs could still get. `checks`: what the other ./check take now.
    `promised`: for each other run its share and what it takes now."""
    room = available - max(0, CHECKS - checks) - sum(max(0, most - now) for most, now in promised)
    return next((one for one in SHARES[kind] if one[0] <= room), None)


def goes_on(available, checks):
    return available >= max(0, CHECKS - checks) + SPARE


def slice_of(kind):
    # A - in the name of a slice says that it is in another one.
    return f"{ABOVE}-{kind.replace('-', '')}.slice"


def taken_from(stat):
    """What cannot be taken back, in the words of memory.stat: without files that are on the disk too, which count as available. shmem is /tmp."""
    found = dict(line.split() for line in stat.splitlines())
    return sum(int(found.get(name, 0)) for name in ["anon", "shmem", "kernel_stack", "pagetables", "slab_unreclaimable"]) / GB


def available_from(meminfo):
    return next(int(line.split()[1]) for line in meminfo.splitlines() if line.startswith("MemAvailable:")) * 1024 / GB


class PC:
    """What the tests replace."""

    def taken(self, *slices):
        user = os.getuid()
        try:
            with open("/".join([f"/sys/fs/cgroup/user.slice/user-{user}.slice/user@{user}.service", *slices, "memory.stat"])) as file:
                return taken_from(file.read())
        except (OSError, ValueError):
            return 0.0

    def available(self):
        with open("/proc/meminfo") as file:
            return available_from(file.read())

    def limit(self, name, most):
        subprocess.run(["systemctl", "--user", "set-property", "--runtime", name, f"MemoryMax={most}G", "MemorySwapMax=0"], check=True)

    now = staticmethod(time.monotonic)
    parent = staticmethod(os.getppid)
    sleep = staticmethod(time.sleep)


def held(path, kind):
    """The share in this file, if somebody holds it. 0: that one still waits for its share, or nobody holds it. Nothing in it: a `check` from before 2026-12-31, which has no shares, so the
    largest one."""
    try:
        with open(path) as file:
            try:
                fcntl.flock(file, fcntl.LOCK_SH | fcntl.LOCK_NB)
                return 0
            except BlockingIOError:
                return int(file.read().strip() or SHARES[kind][0][0])
    except (OSError, ValueError):
        return 0


def start(kind, begins, pc):
    """`begins`: how the names of all locks begin. The share, or None if there was no room for LONGEST seconds."""

    def path(one):
        return f"{begins}{'' if one == 'many' else '-' + one}.lock"

    def write(most):
        with open(path(kind), "w") as file:
            file.write(str(most))

    # Whoever still waits has been promised nothing. Else two that wait would wait for each other.
    write(0)
    began, said, parent = pc.now(), False, pc.parent()
    # One after the other, or two would take the same room.
    with open(f"{begins}-room.lock", "a") as turn:
        while True:
            fcntl.flock(turn, fcntl.LOCK_EX)
            others = [(held(path(one), one), pc.taken(f"{ABOVE}.slice", slice_of(one))) for one in SHARES if one != kind]
            found = share(kind, pc.available(), pc.taken("tesseracheck.slice"), others)
            if found:
                pc.limit(f"{ABOVE}.slice", MOST)
                pc.limit(slice_of(kind), found[0])
                write(found[0])
                return found
            fcntl.flock(turn, fcntl.LOCK_UN)
            if pc.now() - began > LONGEST:
                return None
            if not said:
                print("check: waits until there is memory for ./check planted", file=sys.stderr, flush=True)
                said = True
            pc.sleep(1)
            # Whoever ended ./check: nobody wants the share any more, and this would hold its lock.
            if pc.parent() != parent:
                return None


def is_(got, wanted):
    if got != wanted:
        sys.exit(f"FAILED room: got {got}, wanted {wanted}")


def test_start(begins):
    """Whole starts on a made-up PC, with real locks."""

    class Made(PC):
        def __init__(self, free, used={}, freed_after=None, orphan_after=None):
            self.orphan_after = orphan_after
            self.free, self.used, self.freed_after, self.clock, self.limits = free, used, freed_after, 0, []

        def taken(self, *slices):
            return self.used.get("/".join(slices), 0)

        def available(self):
            # Nobody else decides at the same time.
            with open(f"{begins}-room.lock", "a") as turn:
                try:
                    fcntl.flock(turn, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    sys.exit("FAILED room: two can decide at the same time")
                except BlockingIOError:
                    pass
            return self.free if self.freed_after is None or self.clock < self.freed_after else 125

        def limit(self, name, most):
            self.limits.append((name, most))

        def parent(self):
            return 7 if self.orphan_after is None or self.clock < self.orphan_after else 1

        def now(self):
            return self.clock

        def sleep(self, seconds):
            # Nobody may keep the others out while it waits.
            with open(f"{begins}-room.lock", "a") as turn:
                fcntl.flock(turn, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.clock += seconds

    def lock(kind, text):
        file = open(f"{begins}{'' if kind == 'many' else '-' + kind}.lock", "a+")
        fcntl.flock(file, fcntl.LOCK_EX)
        file.truncate(0)
        file.write(text)
        file.flush()
        return file

    def says(kind):
        with open(f"{begins}{'' if kind == 'many' else '-' + kind}.lock") as file:
            return file.read()

    # The limits are set, for both slices, and the others can read the share.
    pc = Made(CHECKS + 14)
    many = lock("many", "")
    is_(start("many", begins, pc), (14, 16, 6))
    is_((pc.limits, says("many")), ([("tesseraplanted.slice", MOST), ("tesseraplanted-many.slice", 14)], "14"))
    # The next one: what that one still may take is promised, and what it has taken is gone already.
    beside = lock("beside", "")
    is_(start("beside", begins, Made(CHECKS + 14 + 12)), (12, 10, 4))
    beside.close()
    beside = lock("beside", "")
    is_(start("beside", begins, Made(CHECKS + 5 + 12, {"tesseraplanted.slice/tesseraplanted-many.slice": 9})), (12, 10, 4))
    beside.close()
    # No room: it waits, sets no limit, and is promised nothing. Its own share from before does not count.
    beside = lock("beside", "12")
    pc = Made(CHECKS + 14 + 7.9)
    is_((start("beside", begins, pc), pc.limits, says("beside"), LONGEST < pc.clock < LONGEST + 3), (None, [], "0", True))
    # Somebody who waits does not keep others from starting: once two of them waited for each other.
    many.close()
    is_(says("many"), "14")
    many = lock("many", "14")
    is_(start("many", begins, Made(CHECKS + 14)), (14, 16, 6))
    many.close()
    beside.close()
    # Its ./check is gone, so it does not hold the lock for LONGEST seconds, and takes no share when there is room.
    many = lock("many", "")
    pc = Made(10, freed_after=5, orphan_after=5)
    is_((start("many", begins, pc), pc.clock, says("many")), (None, 5, "0"))
    many.close()
    # Later there is room.
    many = lock("many", "")
    is_(start("many", begins, Made(10, freed_after=5)), (14, 16, 6))
    many.close()
    # A run of an old `check` has written nothing.
    many = lock("many", "")
    turn = lock("turn", "")
    is_(start("turn", begins, Made(CHECKS + 14 + 6)), (6, 3, 1))
    turn.close()
    many.close()
    # The name of a kind with a - is no slice in another one, and ./check at work has its 40 only once.
    few = lock("few-2", "")
    pc = Made(CHECKS - 30 + 6, {"tesseracheck.slice": 30})
    is_((start("few-2", begins, pc), pc.limits[1]), ((6, 2, 2), ("tesseraplanted-few2.slice", 6)))
    few.close()


def test():
    is_(sum(all_of[0][0] for all_of in SHARES.values()) <= MOST <= 80, True)
    is_(all(least[0] <= first[0] for first, *others in SHARES.values() for least in others), True)
    # No swap, 125 GB, and four ./check at their limit.
    is_(MOST + CHECKS <= 125 - 16, True)
    # Exactly enough, and a little less: fewer copies; and less than that: it waits.
    is_(share("many", 54, 0, []), (14, 16, 6))
    is_(share("many", 53.9, 0, []), (8, 5, 2))
    is_(share("many", 47.9, 0, []), None)
    # What the other ./check have taken already is not kept free for them once more, and never less than nothing.
    is_(share("many", 24, 30, []), (14, 16, 6))
    is_(share("many", 13.9, 45, []), (8, 5, 2))
    is_(share("many", 53.9, 0, [(6, 9)]), (8, 5, 2))
    # In any order, with any use and any size of /tmp: what was promised to all is there.
    for tmp in range(0, 64, 3):
        for own in range(0, 40, 7):
            for first in range(len(SHARES)):
                promised = []
                for kind in list(SHARES)[first:] + list(SHARES)[:first]:
                    found = share(kind, 125 - tmp - own - sum(now for _, now in promised), 0, promised)
                    if found:
                        promised.append((found[0], found[0] * (len(promised) % 3) / 2))
                total = sum(most for most, _ in promised)
                is_(total <= MOST and (total == 0 or total + CHECKS + tmp + own <= 125), True)
    is_((goes_on(46, 0), goes_on(45.9, 0), goes_on(16, 30), goes_on(5.9, 50)), (True, False, True, False))
    is_(taken_from(f"anon {GB}\nfile {9 * GB}\nshmem {2 * GB}\nkernel_stack {GB}\npagetables {GB}\nslab_reclaimable {9 * GB}\nslab_unreclaimable {GB}\n"), 6)
    is_(available_from("MemTotal: 131072000 kB\nMemFree: 1048576 kB\nMemAvailable:   2097152 kB\n"), 2)
    with tempfile.TemporaryDirectory() as folder:
        with contextlib.redirect_stderr(io.StringIO()):
            test_start(f"{folder}/planted")
    print("room: passed")


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["start", kind, begins] if kind in SHARES:
            print(*(start(kind, begins, PC()) or sys.exit("check: for 20 minutes there was too little free memory for ./check planted. df -h /tmp shows how much of it is in there")))
        case ["goes-on"]:
            began = time.monotonic()
            while not goes_on(PC().available(), PC().taken("tesseracheck.slice")):
                if time.monotonic() - began > LONGEST / 2:
                    sys.exit("too little free memory for ten minutes")
                time.sleep(1)
        case ["check"]:
            PC().limit("tesseracheck.slice", CHECKS)
        case ["test"]:
            test()
        case _:
            sys.exit(__doc__)
