#!/usr/bin/env python3
"""Test the clients of the finite maps against Python on random inputs, and time them.

Usage: python3 docs/experiments/m12-10-finite-maps/run.py [test] [time]

Run it from the repository's root after `bash scripts/bazel.sh build //:feijoa`. It takes about a minute.
Times are the best of three runs of a whole process, so they include its start, and reading and
printing where a program has lists.
"""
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
FEIJOA = ROOT / ".bazel/bin/bin/feijoa"
TMP = pathlib.Path(tempfile.mkdtemp())
LEAN = subprocess.run(["bash", "scripts/bazel.sh", "run", "//:lean_env", "--", "lean", "--print-prefix"],
                      cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip() + "/bin"


def compile_lean(name):
    subprocess.run([f"{LEAN}/lean", "-c", f"{name}.c", f"{name}.lean"], cwd=TMP, check=True)
    subprocess.run([f"{LEAN}/leanc", "-O3", "-o", name, f"{name}.c"], cwd=TMP, check=True)
    return [str(TMP / name)]


def program(module, entry):
    subprocess.run([FEIJOA, "extract", "--root", "lib", "--root", "examples/finite_maps",
                    f"examples/finite_maps/{module}.fj", "--entry", f"MapExamples.{module}.{entry}",
                    "--output", str(TMP / f"{entry}.lean")], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    return compile_lean(entry)


def run(command, args):
    """The answer, and the best time of three."""
    best, text = 1e9, json.dumps(args)
    for _ in range(3):
        start = time.perf_counter()
        out = subprocess.run(command, input=text, capture_output=True, text=True, check=True, timeout=120).stdout
        best = min(best, time.perf_counter() - start)
    return json.loads(out), best


def ledger_model(accounts, moves):
    held = {}
    for k, v in accounts:
        held[k] = held.get(k, 0) + v
    for p, (q, a) in moves:
        if a <= held.get(p, 0):
            held[p] = held.get(p, 0) - a
            held[q] = held.get(q, 0) + a
    return sorted(held.items())


def left_model(entries, keys):
    held, keys = dict(reversed(entries)), set(keys)  # the first entry of a key counts
    return sorted((k, v) for k, v in held.items() if k not in keys)


def pairs(answer):
    return sorted((k, v) for k, v in answer)


def random_tests():
    r = random.Random(1)
    ledger, words = program("Ledger", "ledger_nat"), program("Distinct", "distinct_words")
    left = [program("Runs", "left_hash"), program("Runs", "left_list")]
    for i in range(300):
        # Few keys, keys that share a place (1,048,573 is the modulus of the hash), and long ones.
        keys = [k * r.choice([1, 1048573, 2**70]) for k in range(r.randrange(1, 12))]
        entries = [[r.choice(keys), r.randrange(100)] for _ in range(r.randrange(20))]
        gone = [r.choice(keys) for _ in range(r.randrange(6))]
        for command in left:
            assert pairs(run(command, [entries, gone])[0]) == left_model(entries, gone), (entries, gone)
        moves = [[r.choice(keys), [r.choice(keys), r.randrange(80)]] for _ in range(r.randrange(20))]
        assert pairs(run(ledger, [entries, moves])[0]) == ledger_model(entries, moves), (entries, moves)
        text = [[r.randrange(3) for _ in range(r.randrange(4))] for _ in range(r.randrange(30))]
        assert run(words, [text])[0] == [list(w) for w in dict.fromkeys(map(tuple, text))], text
    print("300 random inputs: the ledger, the repeated words and both maps agree with Python")


def timings():
    (TMP / "Baseline.lean").write_text((HERE / "Baseline.lean").read_text())
    rows = [("Std.HashMap", compile_lean("Baseline"), (10**3, 10**4, 10**5, 10**6)),
            ("hash_map", program("Runs", "with_hash"), (10**3, 10**4, 10**5, 10**6)),
            ("list_map_of", program("Runs", "with_list"), (10**3, 2 * 10**3, 4 * 10**3))]
    for name, command, sizes in rows:
        for n in sizes:
            best = 1e9
            for _ in range(3):
                start = time.perf_counter()
                p = subprocess.Popen([*command, str(n) if name == "Std.HashMap" else json.dumps([n])],
                                     stdout=subprocess.PIPE, text=True)
                out = p.stdout.read()
                _, status, used = os.wait4(p.pid, 0)
                best = min(best, time.perf_counter() - start)
            assert status == 0 and int(out) == n * (n - 1) // 2
            print(f"{name}: write and find {n} entries, {best:.3f} s, {used.ru_maxrss // 1024} MB", flush=True)
    r = random.Random(1)
    ledger, words = program("Ledger", "ledger_nat"), program("Distinct", "distinct_words")
    left = program("Runs", "left_hash")
    for n in (10**3, 10**4, 10**5):
        accounts = [[k, 100] for k in range(100)]
        moves = [[r.randrange(100), [r.randrange(100), r.randrange(100)]] for _ in range(n)]
        print(f"ledger: {n} transfers between 100 accounts, {run(ledger, [accounts, moves])[1]:.3f} s", flush=True)
        text = [[r.randrange(97, 123) for _ in range(3)] for _ in range(n)]
        print(f"distinct: {n} words of three letters, {run(words, [text])[1]:.3f} s", flush=True)
        multiples = [[256 * k, k] for k in range(n)]
        print(f"entries: write and list {n} multiples of 256, {run(left, [multiples, []])[1]:.3f} s", flush=True)
        if n <= 10**4:
            clash = [[1048573 * k, k] for k in range(n // 10)]
            print(f"entries: {n // 10} keys that all share a place, {run(left, [clash, []])[1]:.3f} s", flush=True)


for part in sys.argv[1:] or ["test", "time"]:
    {"test": random_tests, "time": timings}[part]()
