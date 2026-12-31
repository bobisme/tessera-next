"""./check explained [COUNT] and ./check explained FILE …: draws the programs and starts explained.ml. See there what a fault is.

The same COUNT draws the same programs, SEED=7 others. What stands in the last lines of each part is worth a look too: how often explain says `unknown`."""

import os
import re
import subprocess
import sys

import own_folder

here, words = sys.argv[1], sys.argv[2:]
judge = f"{here}/_build/default/test/explained.exe"
if words and not words[0].isdigit():
    sys.exit(subprocess.run([judge, *words]).returncode)
count, seed = int(words[0]) if words else 300, os.environ.get("SEED", "1")
bad = 0


def run(title, command, text=None, quiet=False, cwd=None, env=None):
    global bad
    print(title, flush=True)
    done = subprocess.run(command, input=text, text=True, cwd=cwd, stdout=subprocess.DEVNULL if quiet else None, env={**os.environ, **(env or {})})
    bad |= done.returncode != 0


with own_folder.folder("explained") as folder:
    run("programs that share arrays", [sys.executable, f"{here}/test/shared_programs.py", seed, str(count), f"{folder}/shared"])
    run("", [judge, "--loops", f"{folder}/shared"])
    # With copies for known functions some functions count only for main. Without them each one is compared by itself.
    run("the same, no function known", [judge, "--loops", f"{folder}/shared"], env={"TESSERA_KNOWN": "0"})
    os.mkdir(f"{folder}/loops")
    run("loops over commands", [sys.executable, f"{here}/test/state_loops.py", seed, str(max(1, count // 2)), "--keep", f"{folder}/loops", "--every"], quiet=True)
    run("", [judge, "--loops", f"{folder}/loops"])
    run("random programs", [judge, "--random", f"{here}/_build/default/test/random_programs.exe", seed, str(max(1, count // 10))], cwd=f"{here}/test")
    run("random programs about functions that are handed on", [judge, "--random", f"{here}/_build/default/test/random_programs.exe", seed, str(max(1, count // 10)), "handed"], cwd=f"{here}/test")
    birds = "".join(f"bird{i * 7 % 50} {'desert' if i % 97 == 0 else 'lake'} {1 + i * 13 % 500}\n" for i in range(500))
    run("programs/birds", [judge, f"{here}/programs/birds/program.tes", "--"], text=birds)
    ticket = '{"id": %d, "title": "Ticket", "priority": "%s", "state": "%s", "labels": ["auth"], "opened": "2026-0%d-11", "url": "https://example.org/", "assignee": "ida"}'
    with open(f"{folder}/tickets.json", "w") as f:
        f.write("[" + ", ".join(ticket % (i, ("low", "normal", "high", "urgent")[i % 4], ("open", "in-progress", "closed")[i % 3], 1 + i % 9) for i in range(50)) + "]")
    run("programs/tickets", [judge, f"{here}/programs/tickets/program.tes", "--", f"{folder}/tickets.json", "--today", "2026-12-27"], text="")
    with open(f"{here}/test/holders.tes") as f:
        forms = re.findall(r'^    "(\w+)" →', f.read(), re.M)
    run("test/holders.tes", [judge, f"{here}/test/holders.tes", *(f"{form} 5" for form in forms)])
    run("test/explained", [judge, "--loops", "explained"], cwd=f"{here}/test")
sys.exit(1 if bad else 0)
