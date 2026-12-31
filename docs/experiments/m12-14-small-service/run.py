#!/usr/bin/env python3
"""Time the job queue of examples/services beside the same program written by hand in Lean.

Usage: python3 docs/experiments/m12-14-small-service/run.py

Run it from the repository's root after `bash scripts/bazel.sh build //:feijoa`. It takes about half a minute.
Times are the best of three runs of a whole process, with the largest memory of any of them. tests/services.py compares
the results with models in Python.
"""
import concurrent.futures
import os
import pathlib
import subprocess
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FEIJOA = os.environ.get("FEIJOA", ROOT / ".bazel/bin/bin/feijoa")
TMP = pathlib.Path(tempfile.mkdtemp())
LEAN = subprocess.run(["bash", "scripts/bazel.sh", "run", "//:lean_env", "--", "lean", "--print-prefix"],
                      cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip() + "/bin"


def build(entry):
    if entry == "Baseline":
        (TMP / "Baseline.lean").write_text((HERE / "Baseline.lean").read_text())
    else:
        subprocess.run([FEIJOA, "extract", "--root", "lib", "--root", "examples/services", "examples/services/Runs.fj",
                        "--entry", f"ServiceExamples.Runs.{entry}", "--output", str(TMP / f"{entry}.lean")],
                       cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    start = time.perf_counter()
    subprocess.run([f"{LEAN}/lean", "-c", f"{entry}.c", f"{entry}.lean"], cwd=TMP, check=True)
    subprocess.run([f"{LEAN}/leanc", "-O3", "-o", entry, f"{entry}.c"], cwd=TMP, check=True)
    size = (TMP / f"{entry}.lean").stat().st_size
    print(f"{entry}: {size // 1024} KB of Lean, compiled in {time.perf_counter() - start:.0f} s")


def run(entry, n):
    best, memory = 1e9, 0
    for _ in range(3):
        start = time.perf_counter()
        with open(os.devnull, "w") as null:
            p = subprocess.Popen([TMP / entry] + ([str(n)] if entry == "Baseline" else []),
                                 stdin=subprocess.PIPE, stdout=null)
        if entry != "Baseline":
            p.stdin.write(str([n] * (3 if entry == "ticks_tree" else 1)).encode())
        p.stdin.close()
        _, status, usage = os.wait4(p.pid, 0)
        assert status == 0, (entry, n, status)
        best, memory = min(best, time.perf_counter() - start), max(memory, usage.ru_maxrss)
    return f"{best:.3f} s, {memory // 1024} MB"


ENTRIES = ["Baseline", "day_tree", "day_tree_only", "ticks_tree"]
with concurrent.futures.ThreadPoolExecutor() as pool:
    list(pool.map(build, ENTRIES))
for entry in ENTRIES:
    print(entry, *(run(entry, n) for n in (1000, 10000, 100000)), sep=" | ")
