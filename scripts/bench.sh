#!/usr/bin/env bash
# Reproducible Feijoa v1 (F1-F4) benchmark harness.
# Usage:
#   bash scripts/bench.sh                # default: WARMUP=1 RUNS=5 HOT_ITERS=20000000
#   RUNS=15 HOT_ITERS=50000000 bash scripts/bench.sh
set -euo pipefail

cd "$(dirname "$0")/.."

WARMUP="${WARMUP:-1}"
RUNS="${RUNS:-5}"
HOT_ITERS="${HOT_ITERS:-20000000}"

if [[ ! -x .lake/build/bin/feijoa ]]; then
  echo "==> Building compiled feijoa binary..."
  lake build feijoa >/dev/null
fi

toolchain="$(lean --print-prefix)"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

echo "Feijoa v1 Benchmark Harness"
echo "  commit:    $(git rev-parse --short HEAD)"
echo "  lean:      $(lean --version | head -n 1)"
echo "  host:      $(uname -srm)"
echo "  warmup:    ${WARMUP}, runs: ${RUNS}, hot-loop iters: ${HOT_ITERS}"
echo ""

python3 - "$WARMUP" "$RUNS" "$HOT_ITERS" "$toolchain" "$scratch" <<'PY'
import json
import os
import statistics
import subprocess
import sys
import time

warmup = int(sys.argv[1])
runs = int(sys.argv[2])
hot_iters = int(sys.argv[3])
toolchain = sys.argv[4]
scratch = sys.argv[5]
feijoa = os.path.abspath(".lake/build/bin/feijoa")
lean_bin = os.path.join(toolchain, "bin", "lean")
leanc_bin = os.path.join(toolchain, "bin", "leanc")

clean_env = dict(os.environ)
clean_env.pop("LEAN_PATH", None)
clean_env.pop("LEAN_SRC_PATH", None)

def bench_cmd(cmd, cwd=None, env=None):
    for _ in range(warmup):
        r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True)
        assert r.returncode == 0, (cmd, r.returncode, r.stderr.decode(errors="replace"))
    times = []
    last_out = b""
    for _ in range(runs):
        t0 = time.perf_counter()
        r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True)
        dt = (time.perf_counter() - t0) * 1000.0
        assert r.returncode == 0, (cmd, r.returncode, r.stderr.decode(errors="replace"))
        times.append(dt)
        last_out = r.stdout
    return statistics.median(times), min(times), max(times), last_out

print("==> 1. Compiled CLI `feijoa check --json` (elapsed ms: median, min-max)")
examples = [
    "examples/NatAdd.fj",
    "examples/Funext.fj",
    "examples/NatClient.fj",
    "examples/List.fj",
    "examples/Path.fj",
    "examples/NatPaths.fj",
    "examples/Univalence.fj",
    "examples/BinNat.fj",
    "examples/Circle.fj",
]
print(f"  {'File':<25} {'Mods':>4} {'Decls':>5} {'Median (ms)':>12} {'Range (ms)':>18}")
for ex in examples:
    med, lo, hi, out = bench_cmd([feijoa, "check", "--json", ex])
    d = json.loads(out.decode("utf-8"))
    assert d["status"] == "ok", d
    assert all(decl["assumptions"] == [] for decl in d["declarations"]), d
    print(f"  {ex:<25} {len(d['modules']):>4} {len(d['declarations']):>5} {med:>12.2f} {f'{lo:.2f}-{hi:.2f}':>18}")

print("\n==> 2. Standalone zero-import native C extraction & execution (elapsed ms: median, min-max)")
list_20k = json.dumps([list(range(20000))])
list_20k_path = os.path.join(scratch, "list_20k.json")
with open(list_20k_path, "w") as f:
    f.write(list_20k)

extract_cases = [
    ("examples/BinNat.fj", "Examples.BinNat.natAddViaParity", "[500000, 1]", "500001", False),
    ("examples/List.fj", "Examples.ListOps.certAppend", "[[1,2,3],[4,5]]", "[1,2,3,4,5]", False),
    ("examples/List.fj", "Examples.ListOps.reverseNat", "[[1,2,3,4,5]]", "[5,4,3,2,1]", False),
    ("examples/List.fj", "Examples.ListOps.mapSucc", list_20k_path, "LEN=20000", True),
    ("examples/List.fj", "Examples.ListOps.flattenNat", "[[[1,2],[],[3,4,5]]]", "[1,2,3,4,5]", False),
    ("examples/Circle.fj", "Examples.Circle.windRefl", "[]", '{"inl":0}', False),
    ("examples/Circle.fj", "Examples.Circle.windLoop", "[]", '{"inl":1}', False),
    ("examples/Circle.fj", "Examples.Circle.windInvLoop", "[]", '{"inr":0}', False),
    ("examples/Circle.fj", "Examples.Circle.windLoop2", "[]", '{"inl":2}', False),
    ("examples/Circle.fj", "Examples.Circle.windLoopCancel", "[]", '{"inl":0}', False),
    ("examples/Circle.fj", "Examples.Circle.windChoice", "[false]", '{"inr":0}', False),
]
print(f"  {'Entry':<34} {'Extract (ms)':>13} {'Run med (ms)':>13} {'Run range (ms)':>16}")
for idx, (src, entry, inp, expected, from_file) in enumerate(extract_cases):
    lean_name = f"Bench_{idx}.lean"
    c_name = f"Bench_{idx}.c"
    bin_name = f"bench_{idx}"
    lean_path = os.path.join(scratch, lean_name)
    ext_med, _, _, _ = bench_cmd([feijoa, "extract", src, "--entry", entry, "--output", lean_path])
    subprocess.run([lean_bin, "-c", c_name, lean_name], cwd=scratch, env=clean_env, check=True)
    subprocess.run([leanc_bin, "-o", bin_name, c_name], cwd=scratch, env=clean_env, check=True)
    bin_path = os.path.join(scratch, bin_name)
    if from_file:
        def run_once():
            with open(inp, "rb") as f_in:
                t0 = time.perf_counter()
                r = subprocess.run([bin_path], stdin=f_in, capture_output=True)
                dt = (time.perf_counter() - t0) * 1000.0
                assert r.returncode == 0, r.stderr
                return dt, r.stdout.decode("utf-8").strip()
        for _ in range(warmup):
            run_once()
        times = []
        last_s = ""
        for _ in range(runs):
            dt, last_s = run_once()
            times.append(dt)
        arr = json.loads(last_s)
        assert len(arr) == 20000 and arr[0] == 1 and arr[-1] == 20000
        run_med, run_lo, run_hi = statistics.median(times), min(times), max(times)
    else:
        run_med, run_lo, run_hi, out = bench_cmd([bin_path, inp])
        got = out.decode("utf-8").strip()
        assert got == expected, (entry, got, expected)
    print(f"  {entry:<34} {ext_med:>13.2f} {run_med:>13.2f} {f'{run_lo:.2f}-{run_hi:.2f}':>16}")

print(f"\n==> 3. Hot-loop native C comparison: `negByUA` vs direct `notBool` ({hot_iters} iters/sample, alternating order)")
for tag, entry in [("ua", "Examples.Univalence.negByUA"), ("direct", "Examples.Univalence.notBool")]:
    raw_path = os.path.join(scratch, f"HotRaw_{tag}.lean")
    subprocess.run([feijoa, "extract", "examples/Univalence.fj", "--entry", entry, "--output", raw_path], check=True, capture_output=True)
    with open(raw_path) as f:
        src_text = f.read()
    # Replace the CLI `main` with a deterministic tight-loop timing harness calling `exported` directly.
    cut = src_text.index("def main (args : List String)")
    driver = (
        src_text[:cut]
        + "def hotLoop : Nat → Bool → Bool\n"
        + "  | 0, b => b\n"
        + "  | n + 1, b => hotLoop n (exported b)\n\n"
        + "def main (args : List String) : IO UInt32 := do\n"
        + "  let n := match args with | [s] => s.toNat?.getD 1000000 | _ => 1000000\n"
        + "  let t0 ← IO.monoNanosNow\n"
        + "  let acc := hotLoop n false\n"
        + "  let t1 ← IO.monoNanosNow\n"
        + "  IO.println s!\"{t1 - t0} {acc}\"\n"
        + "  return 0\n"
    )
    hot_lean = f"Hot_{tag}.lean"
    hot_c = f"Hot_{tag}.c"
    hot_bin = f"hot_{tag}"
    with open(os.path.join(scratch, hot_lean), "w") as f:
        f.write(driver)
    subprocess.run([lean_bin, "-c", hot_c, hot_lean], cwd=scratch, env=clean_env, check=True)
    subprocess.run([leanc_bin, "-O3", "-o", hot_bin, hot_c], cwd=scratch, env=clean_env, check=True)

def run_hot(tag):
    r = subprocess.run([os.path.join(scratch, f"hot_{tag}"), str(hot_iters)], capture_output=True, check=True)
    parts = r.stdout.decode("utf-8").strip().split()
    ns = int(parts[0])
    acc = parts[1]
    expected_acc = "false" if (hot_iters % 2 == 0) else "true"
    assert acc == expected_acc, (tag, acc, expected_acc)
    return ns / hot_iters

for _ in range(warmup):
    run_hot("ua")
    run_hot("direct")

ua_ns, direct_ns = [], []
for i in range(runs):
    if i % 2 == 0:
        ua_ns.append(run_hot("ua"))
        direct_ns.append(run_hot("direct"))
    else:
        direct_ns.append(run_hot("direct"))
        ua_ns.append(run_hot("ua"))

ua_med = statistics.median(ua_ns)
dir_med = statistics.median(direct_ns)
ratio = ua_med / dir_med if dir_med > 0 else 0.0
print(f"  notBool (direct):   median {dir_med:.3f} ns/call (range {min(direct_ns):.3f}-{max(direct_ns):.3f})")
print(f"  negByUA (via ua):   median {ua_med:.3f} ns/call (range {min(ua_ns):.3f}-{max(ua_ns):.3f})")
print(f"  ratio (ua/direct):  {ratio:.3f}x")
PY
