#!/usr/bin/env python3
"""Test the ordered maps and their clients against Python on random inputs, and time them.

Usage: python3 docs/experiments/m12-12-ordered-maps/run.py [test] [time]

Run it from the repository's root after `bash scripts/bazel.sh build //:feijoa`. It takes about two minutes
with four cores, most of it in the C compiler. Times are the best of three runs of a whole process.
"""
import bisect
import concurrent.futures
import json
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FEIJOA = os.environ.get("FEIJOA", ROOT / ".bazel/bin/bin/feijoa")
TMP = pathlib.Path(tempfile.mkdtemp())
LEAN = subprocess.run(["bash", "scripts/bazel.sh", "run", "//:lean_env", "--", "lean", "--print-prefix"],
                      cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip() + "/bin"


def compile_lean(name):
    subprocess.run([f"{LEAN}/lean", "-c", f"{name}.c", f"{name}.lean"], cwd=TMP, check=True)
    subprocess.run([f"{LEAN}/leanc", "-O3", "-o", name, f"{name}.c"], cwd=TMP, check=True)


def programs(names):
    def build(name):
        module, entry = name.split(".")
        start = time.perf_counter()
        subprocess.run([FEIJOA, "extract", "--root", "lib", "--root", "examples/ordered_maps",
                        f"examples/ordered_maps/{module}.fj", "--entry", f"OrderedExamples.{module}.{entry}",
                        "--output", str(TMP / f"{entry}.lean")], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        middle = time.perf_counter()
        compile_lean(entry)
        size = (TMP / f"{entry}.lean").stat().st_size // 1000
        print(f"built {entry}: {size} KB of Lean, extracted in {middle - start:.0f} s, "
              f"compiled in {time.perf_counter() - middle:.0f} s, with {WORKERS} builds at a time", flush=True)
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(build, names))


WORKERS = min(4, os.cpu_count() or 1)


def run(entry, args):
    out = subprocess.run([TMP / entry], input=json.dumps(args), capture_output=True, text=True, check=True, timeout=60)
    return json.loads(out.stdout)


def commands(r, n, space):
    """Random commands for `run_all` of Runs.fj, and the answers of a Python dict, the last one first."""
    held, out, answers = {}, [], []
    for i in range(n):
        # First mostly writing, then mostly deleting.
        weights = [5, 4, 1, 1, 1, 1] if i < 0.6 * n else [2, 6, 1, 1, 1, 1]
        kind, a, b = r.choices(range(6), weights)[0], r.randrange(space), r.randrange(space)
        if kind == 5:
            b = a + r.randrange(space // 3 + 1)
        out.append([kind, [a, b]])
        keys = sorted(held) if kind > 1 else []
        if kind == 0:
            held[a] = b
        elif kind == 1:
            held.pop(a, None)
        else:
            if kind == 2:
                found = [a] if a in held else []
            elif kind == 3:
                found = keys[bisect.bisect_left(keys, a):][:1]
            elif kind == 4:
                found = keys[:bisect.bisect_right(keys, a)][-1:]
            else:
                found = [k for k in keys if a <= k < b]
            answers.append([[k, held[k]] for k in found])
    answers.append([[k, held[k]] for k in sorted(held)])
    return out, answers[::-1]


def schedule(requests):
    held = []
    for s, e in requests:
        if s < e and all(u <= s or e <= t for t, u in held):
            held.append([s, e])
    return sorted(held)


def report(scores, lo, hi):
    held = {}
    for k, v in scores:
        held[k] = held.get(k, 0) + v
    option = lambda ks, pick: {"inl": [pick(ks), held[pick(ks)]]} if ks else {"inr": None}
    return [sum(v for k, v in held.items() if lo <= k <= hi),
            [option(list(held), max), option([k for k in held if k >= lo], min)]]


def random_tests():
    r = random.Random(1)
    programs(["Runs.run_tree", "Runs.run_list", "Bookings.schedule_tree", "Leaderboard.report_tree"])
    for i in range(100):
        n, space = [(30, 10), (300, 40), (3000, 300), (3000, 5000)][i % 4]
        todo, answers = commands(r, n, space)
        for entry in ("run_tree", "run_list"):
            assert run(entry, [todo]) == answers, (entry, todo)
        starts = [r.randrange(space) for _ in range(n // 3)]
        requests = [[s, s + r.randrange(9)] for s in starts]
        assert run("schedule_tree", [requests]) == schedule(requests), requests
        scores, lo = [[r.randrange(space), r.randrange(9)] for _ in range(n // 3)], r.randrange(space)
        hi = r.randrange(space)
        answer = run("report_tree", [scores, lo, hi])
        assert json.dumps(answer) == json.dumps(report(scores, lo, hi)), (scores, lo, hi, answer)
    print("100 random inputs of up to 3,000 commands: both maps and both clients agree with Python")


def best_of_three(command, given):
    best = 1e9
    for _ in range(3):
        start = time.perf_counter()
        p = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        p.stdin.write(given)
        p.stdin.close()
        out = p.stdout.read()
        _, status, used = os.wait4(p.pid, 0)
        assert status == 0
        best = min(best, time.perf_counter() - start)
    return int(out), best, used.ru_maxrss // 1024


def timings():
    (TMP / "Baseline.lean").write_text((HERE / "Baseline.lean").read_text())
    compile_lean("Baseline")
    pairs = ["with_tree", "tree_up", "tree_drop", "tree_near"]
    programs([f"Runs.{e}" for e in [*pairs, "tree_slice", "with_list"]])
    for entry in pairs:
        for n in (10**3, 10**4, 10**5, 10**6 if entry != "tree_drop" else 5 * 10**5):
            ours, mine, memory = best_of_three([TMP / entry], json.dumps([n]))
            theirs, other, their_memory = best_of_three([TMP / "Baseline", entry, str(n)], "")
            assert ours == theirs, (entry, n, ours, theirs)
            print(f"{entry} {n}: {mine:.3f} s, {memory} MB; Std.TreeMap {other:.3f} s, {their_memory} MB", flush=True)
    for entry, sizes in (("tree_slice", (10**3, 10**4, 10**5)), ("with_list", (10**3, 2 * 10**3, 4 * 10**3))):
        for n in sizes:
            print(f"{entry} {n}: {best_of_three([TMP / entry], json.dumps([n]))[1]:.3f} s", flush=True)


for part in sys.argv[1:] or ["test", "time"]:
    {"test": random_tests, "time": timings}[part]()
