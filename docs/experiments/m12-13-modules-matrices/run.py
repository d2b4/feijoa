#!/usr/bin/env python3
"""Time the product of two matrices, and compare it with Python on random inputs.

Usage: python3 docs/experiments/m12-13-modules-matrices/run.py

Run it from the repository's root after `bash scripts/bazel.sh build //:feijoa`. It takes about a minute
and a half. Times are the best of three runs of a whole process, unless the output says otherwise.
"""
import json
import os
import pathlib
import random
import subprocess
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FEIJOA = os.environ.get("FEIJOA", ROOT / ".bazel/bin/bin/feijoa")
TMP = pathlib.Path(tempfile.mkdtemp())
LEAN = subprocess.run(["bash", "scripts/bazel.sh", "run", "//:lean_env", "--", "lean", "--print-prefix"],
                      cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip() + "/bin"


def extract(folder, module, entry, *more):
    return subprocess.run([FEIJOA, "extract", "--root", "lib", "--root", folder, f"{folder}/{module.split('.')[-1]}.fj",
                           "--entry", f"{module}.{entry}", *more], cwd=ROOT, capture_output=True, text=True)


def compile_lean(name):
    subprocess.run([f"{LEAN}/lean", "-c", f"{name}.c", f"{name}.lean"], cwd=TMP, check=True)
    subprocess.run([f"{LEAN}/leanc", "-O3", "-o", name, f"{name}.c"], cwd=TMP, check=True)


def timed(name, args, runs=3, limit=25):
    best, text = limit, None
    for _ in range(runs):
        start = time.perf_counter()
        try:
            out = subprocess.run([TMP / name], input=args, capture_output=True, text=True, check=True, timeout=limit)
        except subprocess.TimeoutExpired:
            return None, None
        best, text = min(best, time.perf_counter() - start), out.stdout
    return best, json.loads(text)


def python_product(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, column)) for column in columns] for row in a]


def matrix(r, n):
    return [[r.randrange(100) for _ in range(n)] for _ in range(n)]


here = str(HERE.relative_to(ROOT))
for folder, module, name in [("examples/matrices", "MatrixExamples.Product", "rows"), (here, "Columns", "columns"),
                             (here, "Lookup", "lookup")]:
    done = extract(folder, module, "product", "--output", str(TMP / f"{name}.lean"))
    if done.returncode != 0:
        raise SystemExit(done.stdout + done.stderr)
    compile_lean(name)
(TMP / "baseline.lean").write_text((HERE / "Baseline.lean").read_text())
compile_lean("baseline")

r = random.Random(1)
for n in (100, 200, 400):
    a, b = matrix(r, n), matrix(r, n)
    whole, answer = timed("rows", json.dumps([n, a, b]))
    # With no rows on the left there is nothing to multiply, so this is the time to read both matrices.
    reading, _ = timed("rows", json.dumps([n, [], a + b]))
    by_columns, other = timed("columns", json.dumps([n, a, b]))
    start = time.perf_counter()
    expected = python_product(a, b)
    python = time.perf_counter() - start
    print(f"{n} by {n}: {whole:.3f} s, of which reading {reading:.3f} s; by columns {by_columns:.3f} s; "
          f"in Python {python:.3f} s; {'equal' if answer == other == expected else 'DIFFERENT'}", flush=True)

a, b = matrix(r, 800), matrix(r, 800)
(whole, answer), (by_columns, other) = [timed(name, json.dumps([800, a, b])) for name in ("rows", "columns")]
print(f"800 by 800: {whole:.2f} s; by columns {by_columns:.2f} s; {'equal' if answer == other else 'DIFFERENT'}", flush=True)

print("Looking up each entry in the lists, one run each:")
for n in (50, 100, 200):
    a, b = matrix(r, n), matrix(r, n)
    spent, answer = timed("lookup", json.dumps([n, a, b]), runs=1)
    if spent is None:
        print(f"  {n} by {n}: stopped after 25 s")
    else:
        print(f"  {n} by {n}: {spent:.2f} s, {'equal' if answer == python_product(a, b) else 'DIFFERENT'}", flush=True)

print("Written by hand in Lean, one run each, without reading:")
print(subprocess.run([TMP / "baseline"], capture_output=True, text=True, check=True).stdout, end="")

print("`matrix_mult` itself, extracted and run by `extract --run`, one run each, with loading the library:")
for entry in ("whole10", "entry100", "whole"):
    start = time.perf_counter()
    done = extract(here, "Sizes", entry, *["--run", "[7]"][: 2 if entry != "whole" else 0])
    lines = (done.stdout + done.stderr).strip().splitlines()
    print(f"  {entry}: {time.perf_counter() - start:.1f} s, exit {done.returncode}, {lines[-1][:120] if lines else ''}", flush=True)
