"""Per-file checking time for several feijoa builds; prints the files with the largest slowdown.

Usage, from a feijoa checkout root:
  python3 -I time_files.py <bin dir> <baseline variant> <variant> [<variant> ...]
Time: wall time of `check --json --root lib <file>`, median of 5 runs per file and build.
"""
import pathlib, statistics, subprocess, sys, time

bindir, variants = sys.argv[1], sys.argv[2:]
files = sorted(str(p) for p in pathlib.Path("examples").glob("*.fj")) \
    + sorted(str(p) for p in pathlib.Path("examples/v2").glob("*.fj")) \
    + sorted(str(p) for p in pathlib.Path("lib").rglob("*.fj") if "statements" not in p.parts)


def t(v, f):
    runs = []
    for _ in range(5):
        t0 = time.perf_counter()
        subprocess.run([f"{bindir}/feijoa.{v}", "check", "--json", "--root", "lib", f],
                       capture_output=True, timeout=900)
        runs.append(time.perf_counter() - t0)
    return statistics.median(runs)


rows = [(f, [t(v, f) for v in variants]) for f in files]
rows.sort(key=lambda r: r[1][-1] - r[1][0], reverse=True)
print("file | " + " | ".join(variants) + "  (seconds)")
for f, ts in rows[:10]:
    print(f + " | " + " | ".join(f"{x:.3f}" for x in ts))
print("total | " + " | ".join(f"{sum(r[1][i] for r in rows):.2f}" for i in range(len(variants))))
