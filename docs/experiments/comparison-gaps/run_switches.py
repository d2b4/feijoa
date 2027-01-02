#!/usr/bin/env python3
"""Check files with each rule of the comparison switched off, and report the first file that notices.

Usage: run_switches.py FEIJOA FILE...

FEIJOA is the program built from a copy that switches.py has changed. Run this at the root of the repository. Each
file is checked once with every rule on, which tells which rules it reaches and how long it takes. Then each rule
is switched off for the files that reach it, the fastest first, until one is refused or has no answer in time.
Prints for each rule: its number, how many files reach it, and the first file that noticed, or "not noticed", or
"not reached". switches.py prints which rule has which number.
"""

import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

if len(sys.argv) < 3:
    sys.exit(__doc__)
feijoa, files = sys.argv[1], sys.argv[2:]


def check(file, gate=0, counts=None, limit=600):
    env = dict(os.environ, FEIJOA_GATE=str(gate), **({"FEIJOA_COUNTS": counts} if counts else {}))
    command = [feijoa, "check", "--root", "lib", "--root", "examples", file]
    try:
        return subprocess.run(command, env=env, capture_output=True, timeout=limit).returncode
    except subprocess.TimeoutExpired:
        return "no answer"


def baseline(file):
    with tempfile.NamedTemporaryFile() as counts:
        start = time.time()
        if check(file, counts=counts.name) != 0:
            sys.exit(f"{file} is refused with every rule on")
        reached = [int(n) for n in open(counts.name).read().strip("[]").split(",")]
        return time.time() - start, file, reached


def first_to_notice(gate):
    reaching = [(seconds, file) for seconds, file, reached in base if reached[gate]]
    for seconds, file in reaching:
        answer = check(file, gate, limit=max(60, 20 * seconds))
        if answer != 0:
            return f"{gate}\t{len(reaching)}\t{file} ({answer})"
    return f"{gate}\t{len(reaching)}\t{'not noticed' if reaching else 'not reached'}"


with ThreadPoolExecutor(2) as pool:
    base = sorted(pool.map(baseline, files))
    for line in pool.map(first_to_notice, range(1, len(base[0][2]))):
        print(line, flush=True)
