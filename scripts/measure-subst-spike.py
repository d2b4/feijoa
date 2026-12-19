"""Measurements for the substitution MonadTick spike (#367).

usage: python3 scripts/measure-subst-spike.py BASE_FEIJOA SPIKE_FEIJOA SCRATCH_DIR [RUNS]

Prints, for each binary, the allocation counts of the [#125] ladders in tests/boundaries.sh (the
same workloads at N, 2N, 4N, and the extraction ladders), then times `check --root lib lib/Lib.fj`
RUNS times (default 7) alternating the two binaries, and checks that both give the same output.
"""
import json, pathlib, statistics, subprocess, sys, time

base, spike, scratch = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
runs = int(sys.argv[4]) if len(sys.argv) > 4 else 7
src = pathlib.Path("tests/boundaries.sh").read_text()
block = src[src.index('feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "u125"'):]
block = block[:block.index("\nPY\n")]
defs = block[:block.index("# 1. Usage:")]
sec3 = block[block.index("import math"):block.index("CASES = [")]
cases_src = block[block.index("CASES = ["):block.index("for name, wl, n, p in CASES:")]
sec5 = block[block.index("def extract_allocations"):block.index("ar = [")]

def ladders(binary):
    g = {}
    sys.argv[1:3] = [binary, str(scratch / pathlib.Path(binary).parent.name)]
    exec("import json, pathlib, subprocess, sys\n" + defs + "\n" + sec3 + "\n" + cases_src + "\n" + sec5, g)
    out = {}
    for name, wl, n, p in g["CASES"]:
        counts = [(n * k, g["allocations"](name, wl, n * k)) for k in (1, 2, 4)]
        out[name] = (counts, g["ladder_failure"](name, counts, p))
    ar = [(n, g["extractor_allocations"](f"XArity{n}", *g["xArity"](n))) for n in (16, 32, 64)]
    out["extract arity (#18)"] = (ar, g["ladder_failure"]("extract arity (#18)", ar, 1))
    qs = [g["extract_allocations"](f"XQ{n}", *g["xQ"](n)) for n in (0, 8, 16, 32)]
    qc = [(n, a - qs[0]) for n, a in zip((8, 16, 32), qs[1:])]
    out["extract Q sum"] = (qc, g["ladder_failure"]("extract Q sum", qc, 2))
    return out

res = {b: ladders(b) for b in (base, spike)}
print("ladder | base allocations at N, 2N, 4N | spike allocations | verdicts")
for name in res[base]:
    (cb, wb), (cs, ws) = res[base][name], res[spike][name]
    print(f"{name} | {[a for _, a in cb]} | {[a for _, a in cs]} | base {'ok' if wb is None else wb}; spike {'ok' if ws is None else ws}")

times = {base: [], spike: []}
outs = {}
for i in range(runs):
    for b in ((base, spike) if i % 2 == 0 else (spike, base)):
        t = time.perf_counter()
        r = subprocess.run([b, "check", "--root", "lib", "lib/Lib.fj"], capture_output=True, text=True)
        times[b].append(time.perf_counter() - t)
        assert r.returncode == 0, (b, r.stderr[-400:])
        outs.setdefault(b, r.stdout)
assert outs[base] == outs[spike], "outputs differ"
for b, label in ((base, "base"), (spike, "spike")):
    ts = times[b]
    print(f"Lib.fj {label}: median {statistics.median(ts):.2f} s ({min(ts):.2f}-{max(ts):.2f} s) over {runs} runs")
for b, label in ((base, "base"), (spike, "spike")):
    r = subprocess.run([b, "check", "--root", "lib", "--json", "--stats", "lib/Lib.fj"], capture_output=True, text=True)
    print(f"Lib.fj {label} allocations: {json.loads(r.stdout)['stats']['allocations']}")
