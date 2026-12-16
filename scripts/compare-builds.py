"""Compare feijoa builds on the corpus: verdicts, emitted V1 and checking time (#281).

Usage, from the repository root:
  python3 -I scripts/compare-builds.py [--probes DIR] [--reps N] [--jobs N] [LABEL=]BIN [[LABEL=]BIN ...]

Each BIN is a feijoa binary; the first is the baseline (usually `main`). LABEL
defaults to the binary's file name. For each corpus file and build the script
records the verdict of `check --json --root lib`, a hash of `check --emit-v1
--root lib`, and the median wall time of REPS checks. It prints every file whose
verdict or V1 differs from the baseline, the ten files with the largest slowdown
in the last build, and per build the number of accepted files and the total time.
With --probes DIR it first prints the verdict of each DIR/*.fj (checked with
--root DIR) under every build.

Exit status: 0 when every build matches the baseline on every file, 1 when a
verdict or a V1 hash differs, 2 on a usage error.

Corpus (defined only here): examples/*.fj, examples/v2/*.fj and lib/**/*.fj
without lib/statements/, which holds generated V1 that the library gate rechecks.
"""
import argparse, hashlib, json, os, pathlib, statistics, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

TIMEOUT = 900


def corpus():
    return sorted(str(p) for p in pathlib.Path("examples").glob("*.fj")) \
        + sorted(str(p) for p in pathlib.Path("examples/v2").glob("*.fj")) \
        + sorted(str(p) for p in pathlib.Path("lib").rglob("*.fj") if "statements" not in p.parts)


def verdict(exe, root, path):
    t0 = time.perf_counter()
    try:
        r = subprocess.run([exe, "check", "--json", "--root", root, path],
                           capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "timeout", time.perf_counter() - t0
    dt = time.perf_counter() - t0
    try:
        j = json.loads(r.stdout or r.stderr)
    except ValueError:
        return f"?rc{r.returncode}", dt
    if j.get("status") == "ok":
        return "ok", dt
    return f"{j.get('code')}@{(j.get('declaration') or '').split('.')[-1]}", dt


def v1hash(exe, path):
    try:
        e = subprocess.run([exe, "check", "--emit-v1", "--root", "lib", path],
                           capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "timeout"
    return hashlib.sha256(e.stdout.encode()).hexdigest()[:10] if e.returncode == 0 else "-"


def main():
    ap = argparse.ArgumentParser(description="Compare feijoa builds on the corpus; the first build is the baseline.")
    ap.add_argument("builds", nargs="+", metavar="[LABEL=]BIN")
    ap.add_argument("--probes", metavar="DIR", help="also check DIR/*.fj with --root DIR")
    ap.add_argument("--reps", type=int, default=3, help="timed checks per file and build (default 3)")
    ap.add_argument("--jobs", type=int, default=1,
                    help="files checked in parallel per build (default 1; above 1 the times are less reliable)")
    a = ap.parse_args()
    if a.reps < 1 or a.jobs < 1:
        ap.error("--reps and --jobs must be at least 1")
    if not (pathlib.Path("examples").is_dir() and pathlib.Path("lib").is_dir()):
        ap.error("run from the repository root")
    builds = []
    for b in a.builds:
        label, _, path = b.rpartition("=")
        label = label or os.path.basename(path)
        if not (os.path.isfile(path) and os.access(path, os.X_OK)):
            ap.error(f"{path} is not an executable file")
        if label in (l for l, _ in builds):
            ap.error(f"label {label} is used twice; name builds as LABEL=BIN")
        builds.append((label, os.path.abspath(path)))
    if a.probes is not None:
        if not os.path.isdir(a.probes):
            ap.error(f"--probes {a.probes} is not a directory")
        if not any(f.endswith(".fj") for f in os.listdir(a.probes)):
            ap.error(f"--probes {a.probes} holds no .fj file")
    labels = [l for l, _ in builds]
    base = labels[0]
    differs = False

    if a.probes is not None:
        probes = sorted(f for f in os.listdir(a.probes) if f.endswith(".fj"))
        print("## Probes")
        print("probe | " + " | ".join(labels))
        for p in probes:
            vs = [verdict(exe, a.probes, os.path.join(a.probes, p))[0] for _, exe in builds]
            differs |= any(v != vs[0] for v in vs)
            print(p[:-3] + " | " + " | ".join(vs))
        print()

    files = corpus()
    res, times = {}, {}

    def measure(exe, f):
        runs = [verdict(exe, "lib", f) for _ in range(a.reps)]
        return runs[0][0], v1hash(exe, f), statistics.median(dt for _, dt in runs)

    for label, exe in builds:  # one build at a time, so builds do not compete for the machine
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            out = list(ex.map(lambda f: measure(exe, f), files))
        for f, (v, h, t) in zip(files, out):
            res[(label, f)] = (v, h)
            times[(label, f)] = t

    print("## Corpus")
    diffs = 0
    for f in files:
        b = res[(base, f)]
        marks = []
        for label in labels[1:]:
            x = res[(label, f)]
            if x[0] != b[0]:
                marks.append(f"{label}: {x[0]}")
            elif x[1] != b[1]:
                marks.append(f"{label}: V1 differs")
        if marks:
            diffs += 1
            print(f"{f} | {base} {b[0]} | " + "; ".join(marks))
    differs |= diffs > 0
    print(f"files: {len(files)}, files differing from {base}: {diffs}")

    if len(labels) > 1:
        last = labels[-1]
        print(f"\n## Largest slowdown, {last} against {base} (seconds, median of {a.reps})")
        print("file | " + " | ".join(labels))
        for f in sorted(files, key=lambda f: times[(last, f)] - times[(base, f)], reverse=True)[:10]:
            print(f + " | " + " | ".join(f"{times[(l, f)]:.3f}" for l in labels))

    print()
    for label in labels:
        acc = sum(res[(label, f)][0] == "ok" for f in files)
        total = sum(times[(label, f)] for f in files)
        print(f"{label}: accepts {acc}/{len(files)}, checking time {total:.2f} s (median of {a.reps})")
    return 1 if differs else 0


if __name__ == "__main__":
    sys.exit(main())
