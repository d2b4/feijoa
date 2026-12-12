"""Compare feijoa builds on the same-head probes and the corpus, with timings.

Usage, from a feijoa checkout root:
  python3 -I compare.py <bin dir> <probe dir> <variant> [<variant> ...]
Each variant names <bin dir>/feijoa.<variant>. The first variant is the baseline.
Corpus: examples/*.fj, examples/v2/*.fj, lib/**/*.fj without lib/statements/.
Timing: wall time of `check --json --root lib` per file, one variant at a time,
the median of `REPS` runs, summed over the corpus.
"""
import hashlib, json, os, pathlib, statistics, subprocess, sys, time

REPS = 3
bindir, probedir, variants = sys.argv[1], sys.argv[2], sys.argv[3:]
base = variants[0]


def verdict(exe, root, path):
    t0 = time.perf_counter()
    r = subprocess.run([exe, "check", "--json", "--root", root, path],
                       capture_output=True, text=True, timeout=900)
    dt = time.perf_counter() - t0
    try:
        j = json.loads(r.stdout or r.stderr)
    except ValueError:
        return f"?rc{r.returncode}", dt
    if j.get("status") == "ok":
        return "ok", dt
    return f"{j.get('code')}@{(j.get('declaration') or '').split('.')[-1]}", dt


def v1hash(exe, path):
    e = subprocess.run([exe, "check", "--emit-v1", "--root", "lib", path],
                       capture_output=True, text=True, timeout=900)
    return hashlib.sha256(e.stdout.encode()).hexdigest()[:10] if e.returncode == 0 else "-"


exes = {v: os.path.join(bindir, f"feijoa.{v}") for v in variants}

print("## Probes")
probes = sorted(f[:-3] for f in os.listdir(probedir) if f.endswith(".fj") and f != "ShCLib.fj")
print("probe | " + " | ".join(variants))
for p in probes:
    print(p + " | " + " | ".join(verdict(exes[v], probedir, f"{probedir}/{p}.fj")[0] for v in variants))

print("\n## Corpus")
files = sorted(str(p) for p in pathlib.Path("examples").glob("*.fj")) \
    + sorted(str(p) for p in pathlib.Path("examples/v2").glob("*.fj")) \
    + sorted(str(p) for p in pathlib.Path("lib").rglob("*.fj") if "statements" not in p.parts)
res, times = {}, {v: 0.0 for v in variants}
for v in variants:
    for f in files:
        runs = [verdict(exes[v], "lib", f) for _ in range(REPS)]
        res[(v, f)] = (runs[0][0], v1hash(exes[v], f))
        times[v] += statistics.median(dt for _, dt in runs)
accepted = {v: sum(res[(v, f)][0] == "ok" for f in files) for v in variants}
diffs = 0
for f in files:
    b = res[(base, f)]
    marks = []
    for v in variants[1:]:
        x = res[(v, f)]
        if x[0] != b[0]:
            marks.append(f"{v}: {x[0]}")
        elif x[1] != b[1]:
            marks.append(f"{v}: V1 differs")
    if marks:
        diffs += 1
        print(f"{f} | {base} {b[0]} | " + "; ".join(marks))
print(f"files: {len(files)}, files differing from {base}: {diffs}")
for v in variants:
    print(f"{v}: accepts {accepted[v]}/{len(files)}, checking time {times[v]:.2f} s (median of {REPS})")
