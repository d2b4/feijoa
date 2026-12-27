#!/usr/bin/env bash
# Reproducible Feijoa (F1-F5c, V1/V2/V3) benchmark harness.
# Usage:
#   bash scripts/bench.sh                # default: WARMUP=1 RUNS=5 HOT_ITERS=20000000
#   RUNS=15 HOT_ITERS=50000000 bash scripts/bench.sh
#   FEIJOA_BIN_OVERRIDE=/path/to/feijoa bash scripts/bench.sh
set -euo pipefail

cd "$(dirname "$0")/.."

WARMUP="${WARMUP:-1}"
RUNS="${RUNS:-5}"
HOT_ITERS="${HOT_ITERS:-20000000}"

# Without a Lake build here, Bazel builds the program and its Lean is used, so that none has to be
# installed.
use_bazel=0
[[ -e .lake || -L .lake ]] || use_bazel=1

if [[ -n "${FEIJOA_BIN_OVERRIDE:-}" ]]; then
  if [[ ! -x "$FEIJOA_BIN_OVERRIDE" ]]; then
    echo "ERROR: FEIJOA_BIN_OVERRIDE='$FEIJOA_BIN_OVERRIDE' is not an executable binary" >&2
    exit 2
  fi
  feijoa_bin="$FEIJOA_BIN_OVERRIDE"
elif [[ "$use_bazel" == 1 ]]; then
  echo "==> Building compiled feijoa binary..."
  bash scripts/bazel.sh build --remote_download_outputs=toplevel //:feijoa >&2
  feijoa_bin=".bazel/bin/bin/feijoa"
else
  feijoa_bin=".lake/build/bin/feijoa"
  if [[ ! -x "$feijoa_bin" ]]; then
    echo "==> Building compiled feijoa binary..."
    lake build feijoa:exe >/dev/null
  fi
fi

if [[ "$use_bazel" == 1 ]]; then
  # `lean` starts from the runfiles of lean_env, which builds every module first.
  bazel_lean=$(bash scripts/bazel.sh run --noshow_progress --ui_event_filters=-info //:lean_env -- lean --print-prefix)
  export PATH="$bazel_lean/bin:$PATH"
fi

toolchain="$(lean --print-prefix)"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

echo "Feijoa Benchmark Harness (F1-F5c, V1/V2/V3)"
echo "  commit:    $(git rev-parse --short HEAD)"
echo "  binary:    ${feijoa_bin}"
echo "  lean:      $(lean --version | head -n 1)"
echo "  host:      $(uname -srm)"
echo "  warmup:    ${WARMUP}, runs: ${RUNS}, hot-loop iters: ${HOT_ITERS}"
echo ""

python3 - "$WARMUP" "$RUNS" "$HOT_ITERS" "$toolchain" "$scratch" "$feijoa_bin" <<'PY'
import json
import os
import shutil
import statistics
import subprocess
import sys
import time

warmup = int(sys.argv[1])
runs = int(sys.argv[2])
hot_iters = int(sys.argv[3])
toolchain = sys.argv[4]
scratch = sys.argv[5]
feijoa = os.path.abspath(sys.argv[6])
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

print("==> 1. Compiled CLI `feijoa check --json` (V2 default vs. --v1-strict overhead: median ms)")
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
print(f"  {'File':<25} {'Mods':>4} {'Decls':>5} {'V1-strict (ms)':>15} {'V2 (ms)':>10} {'Ratio':>8}")
for ex in examples:
    med1, _, _, out1 = bench_cmd([feijoa, "check", "--v1-strict", "--json", ex])
    med2, _, _, out2 = bench_cmd([feijoa, "check", "--json", ex])
    d1 = json.loads(out1.decode("utf-8"))
    d2 = json.loads(out2.decode("utf-8"))
    assert d1["status"] == "ok" and d2["status"] == "ok", (d1, d2)
    assert len(d1["declarations"]) == len(d2["declarations"]), (ex, d1, d2)
    assert all(decl["assumptions"] == [] for decl in d2["declarations"]), d2
    ratio = med2 / med1 if med1 > 0 else 0.0
    print(f"  {ex:<25} {len(d2['modules']):>4} {len(d2['declarations']):>5} {med1:>15.2f} {med2:>10.2f} {ratio:>7.3f}x")

print("\n==> 1b. V2 Flagship Library (`examples/v2/` + `lib/Foundations/`, 10 unified modules incl. Equiv, Hedberg, Hopf, Ω¹(S¹) ≃ ℤ, Susp, Trunc, UniversePoly & Swan's Id) & --emit-v1 -> --v1-strict")
v2_dir = os.path.join(scratch, "v2_emitted")
os.makedirs(v2_dir, exist_ok=True)
v2_examples = [
    ("lib/Foundations/Prelude.fj", "Prelude.fj"),
    ("examples/v2/NatList.fj", "NatList.fj"),
    ("examples/v2/LoopSpace.fj", "LoopSpace.fj"),
    ("examples/v2/Suspension.fj", "Suspension.fj"),
    ("examples/v2/Truncation.fj", "Truncation.fj"),
    ("examples/v2/UniversePoly.fj", "UniversePoly.fj"),
    ("examples/v2/Identity.fj", "Identity.fj"),
    ("lib/Foundations/Equiv.fj", "Equiv.fj"),
    ("examples/v2/Hedberg.fj", "Hedberg.fj"),
    ("examples/v2/Hopf.fj", "Hopf.fj"),
]
print(f"  {'V2 File':<28} {'Mods':>4} {'Decls':>5} {'V2 med (ms)':>12} {'Emit->V1 (ms)':>14} {'V2/V1':>8}")
for v2_src, emit_name in v2_examples:
    med_v2, _, _, out_v2 = bench_cmd([feijoa, "check", "--json", "--root", "lib", v2_src])
    d_v2 = json.loads(out_v2.decode("utf-8"))
    assert d_v2["status"] == "ok", d_v2
    assert all(decl["assumptions"] == [] for decl in d_v2["declarations"]), d_v2
    r_emit = subprocess.run([feijoa, "check", "--emit-v1", "--root", "lib", v2_src], capture_output=True, check=True)
    emit_path = os.path.join(v2_dir, emit_name)
    with open(emit_path, "wb") as f:
        f.write(r_emit.stdout)
    med_v1, _, _, out_v1 = bench_cmd([feijoa, "check", "--v1-strict", "--json", "--root", v2_dir, emit_path])
    d_v1 = json.loads(out_v1.decode("utf-8"))
    assert d_v1["status"] == "ok" and len(d_v1["declarations"]) == len(d_v2["declarations"]), (v2_src, d_v1, d_v2)
    r_v2v1 = med_v2 / med_v1 if med_v1 > 0 else 0.0
    print(f"  {v2_src:<28} {len(d_v2['modules']):>4} {len(d_v2['declarations']):>5} {med_v2:>12.2f} {med_v1:>14.2f} {r_v2v1:>7.3f}x")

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
    ("examples/v2/NatList.fj", "V2.NatList.certAddComm", "[500000, 1]", "500001", False),
    ("examples/v2/NatList.fj", "V2.NatList.certAppend", "[[1,2,3],[4,5]]", "[1,2,3,4,5]", False),
    ("examples/v2/LoopSpace.fj", "V2.LoopSpace.windDecodePos3", "[]", '{"inl":3}', False),
    ("examples/v2/LoopSpace.fj", "V2.LoopSpace.windDecodeNeg2", "[]", '{"inr":1}', False),
    ("examples/v2/Suspension.fj", "V2.Suspension.certSuspEmptyBit", "[true]", "true", False),
    ("examples/v2/Truncation.fj", "V2.Truncation.certTruncBit", "[true]", "true", False),
    ("examples/v2/Truncation.fj", "V2.Truncation.certTruncTwo", "[]", "2", False),
    ("examples/v2/UniversePoly.fj", "V2.UniversePoly.certPolyUA", "[true]", "false", False),
    ("examples/v2/UniversePoly.fj", "V2.UniversePoly.certPolyLiftNat", "[500000]", "500000", False),
    ("examples/v2/Identity.fj", "V2.Identity.certIdAdd", "[500000, 1]", "500001", False),
    ("examples/v2/Identity.fj", "V2.Identity.certIdNotByUA", "[true]", "false", False),
    ("lib/Foundations/Equiv.fj", "Foundations.Equiv.certCompNeg", "[true]", "true", False),
    ("examples/v2/Hedberg.fj", "V2.Hedberg.certDecEqNat", "[42, 42]", "true", False),
    ("examples/v2/Hedberg.fj", "V2.Hedberg.certDecEqListNat", "[[1,2,3],[1,2,3]]", "true", False),
    ("examples/v2/Hopf.fj", "V2.Hopf.certHopfWinding", "[]", '{"inl":1}', False),
]
print(f"  {'Entry':<34} {'Extract (ms)':>13} {'Run med (ms)':>13} {'Run range (ms)':>16}")
for idx, (src, entry, inp, expected, from_file) in enumerate(extract_cases):
    lean_name = f"Bench_{idx}.lean"
    c_name = f"Bench_{idx}.c"
    bin_name = f"bench_{idx}"
    lean_path = os.path.join(scratch, lean_name)
    ext_med, _, _, _ = bench_cmd([feijoa, "extract", "--root", "lib", src, "--entry", entry, "--output", lean_path])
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

print("\n==> 4. V3 Revalidated `.fjc` Disk Cache & Incremental `feijoa lsp` Tail-Edit Latency")
print("  4a. Batch `feijoa check --cache-dir` (cold populate vs. warm run, which since 2026-12-04 re-checks the sources: median ms)")
print(f"  {'V2 File':<28} {'Cold (ms)':>11} {'Warm .fjc (ms)':>15} {'Speedup':>9}")
for v2_src in ["examples/v2/LoopSpace.fj", "examples/v2/Identity.fj"]:
    tag = os.path.splitext(os.path.basename(v2_src))[0]
    cold_times, warm_times = [], []
    # Warmup once
    cdir_w = os.path.join(scratch, f"cache_warm_{tag}")
    os.makedirs(cdir_w, exist_ok=True)
    subprocess.run([feijoa, "check", "--json", "--root", "lib", "--cache-dir", cdir_w, v2_src], capture_output=True, check=True)
    subprocess.run([feijoa, "check", "--json", "--root", "lib", "--cache-dir", cdir_w, "--strict-cache", v2_src], capture_output=True, check=True)
    for r_idx in range(runs):
        cdir = os.path.join(scratch, f"cache_{tag}_{r_idx}")
        os.makedirs(cdir, exist_ok=True)
        # Seed the checker-identity memo: hashing the binary is paid once per build, not per
        # cold populate, so it is left out of the cold timing (issue #57).
        shutil.copytree(os.path.join(cdir_w, "checkers"), os.path.join(cdir, "checkers"), dirs_exist_ok=True)
        t0 = time.perf_counter()
        rc0 = subprocess.run([feijoa, "check", "--json", "--root", "lib", "--cache-dir", cdir, v2_src], capture_output=True)
        cold_times.append((time.perf_counter() - t0) * 1000.0)
        assert rc0.returncode == 0, rc0.stderr.decode(errors="replace")
        t1 = time.perf_counter()
        rc1 = subprocess.run([feijoa, "check", "--json", "--root", "lib", "--cache-dir", cdir, "--strict-cache", v2_src], capture_output=True)
        warm_times.append((time.perf_counter() - t1) * 1000.0)
        assert rc1.returncode == 0, rc1.stderr.decode(errors="replace")
    c_med = statistics.median(cold_times)
    w_med = statistics.median(warm_times)
    sp = c_med / w_med if w_med > 0 else 0.0
    print(f"  {v2_src:<28} {c_med:>11.2f} {w_med:>15.2f} {sp:>8.2f}x")

print("\n  4b. Stdio `feijoa lsp` Incremental Tail-Edit Latency (didOpen cold vs. tail didChange: median ms)")
print(f"  {'V2 File':<28} {'Open (ms)':>11} {'Tail Edit (ms)':>15} {'Speedup':>9} {'Reused':>12}")

def lsp_send(proc, obj):
    body = json.dumps(obj).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()

def lsp_recv(proc):
    headers = {}
    while True:
        line = proc.stdout.readline()
        assert line, "unexpected EOF from feijoa lsp"
        s = line.decode("utf-8").strip()
        if s == "":
            break
        if ":" in s:
            k, v = s.split(":", 1)
            headers[k.strip().lower()] = v.strip()
    n = int(headers["content-length"])
    return json.loads(proc.stdout.read(n).decode("utf-8"))

lsp_cases = [
    ("examples/v2/LoopSpace.fj",
     "\ntheorem benchTail : windLoop2 = int2 := <i> int2\n",
     "\ntheorem benchTail : windDecodePos3 = inl (succ (succ (succ zero))) := <i> inl (succ (succ (succ zero)))\n"),
    ("examples/v2/Identity.fj",
     "\ntheorem benchTail : Id Nat (addNat zero zero) zero := @reflId.{0} Nat zero\n",
     "\ntheorem benchTail : Id Nat (addNat (succ zero) zero) (succ zero) := @reflId.{0} Nat (succ zero)\n"),
]
v2_abs_root = os.path.abspath("examples/v2")
for v2_src, tail_a, tail_b in lsp_cases:
    abs_path = os.path.abspath(v2_src)
    uri = "file://" + abs_path
    base_src = open(abs_path, "r", encoding="utf-8").read()
    proc = subprocess.Popen(
        [feijoa, "lsp", "--root", v2_abs_root, "--root", os.path.abspath("lib")],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    lsp_send(proc, {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + v2_abs_root}})
    lsp_recv(proc)
    lsp_send(proc, {"jsonrpc": "2.0", "method": "initialized", "params": {}})
    t0 = time.perf_counter()
    lsp_send(proc, {"jsonrpc": "2.0", "method": "textDocument/didOpen",
                    "params": {"textDocument": {"uri": uri, "version": 1, "text": base_src}}})
    n_open = lsp_recv(proc)
    open_ms = (time.perf_counter() - t0) * 1000.0
    assert n_open["params"]["diagnostics"] == [], n_open
    # Warmup tail edits
    ver = 2
    for _ in range(warmup):
        lsp_send(proc, {"jsonrpc": "2.0", "method": "textDocument/didChange",
                        "params": {"textDocument": {"uri": uri, "version": ver},
                                   "contentChanges": [{"text": base_src + tail_a}]}})
        assert lsp_recv(proc)["params"]["diagnostics"] == []
        ver += 1
        lsp_send(proc, {"jsonrpc": "2.0", "method": "textDocument/didChange",
                        "params": {"textDocument": {"uri": uri, "version": ver},
                                   "contentChanges": [{"text": base_src + tail_b}]}})
        assert lsp_recv(proc)["params"]["diagnostics"] == []
        ver += 1
    edit_times = []
    last_stats = None
    for i in range(runs):
        tail = tail_a if (i % 2 == 0) else tail_b
        t1 = time.perf_counter()
        lsp_send(proc, {"jsonrpc": "2.0", "method": "textDocument/didChange",
                        "params": {"textDocument": {"uri": uri, "version": ver},
                                   "contentChanges": [{"text": base_src + tail}]}})
        n_ed = lsp_recv(proc)
        edit_times.append((time.perf_counter() - t1) * 1000.0)
        assert n_ed["params"]["diagnostics"] == [], n_ed
        ver += 1
        lsp_send(proc, {"jsonrpc": "2.0", "id": 100 + i, "method": "feijoa/stats", "params": {}})
        last_stats = lsp_recv(proc)["result"]
        assert last_stats["reusedDepMods"] >= 1 and last_stats["reusedDecls"] >= 40 and last_stats["checkedDecls"] == 1, last_stats
    lsp_send(proc, {"jsonrpc": "2.0", "id": 999, "method": "shutdown", "params": None})
    lsp_recv(proc)
    lsp_send(proc, {"jsonrpc": "2.0", "method": "exit", "params": None})
    assert proc.wait(timeout=10) == 0
    ed_med = statistics.median(edit_times)
    sp = open_ms / ed_med if ed_med > 0 else 0.0
    reused_lbl = f"{last_stats['reusedDecls']}/{last_stats['totalDecls']}+{last_stats['reusedDepMods']}d"
    print(f"  {v2_src:<28} {open_ms:>11.2f} {ed_med:>15.2f} {sp:>8.1f}x {reused_lbl:>12}")
PY

# Adversarial cost workloads (2026-11-26 review, defect D10). Kernel fuel bounds recursion depth,
# not total work, so these grow with the input while staying inside the default fuel. They are
# recorded here so the growth is measured, not only described.
python3 - "$scratch" "$WARMUP" "$RUNS" "$feijoa_bin" <<'PY'
import os
import statistics
import subprocess
import sys
import time

scratch = sys.argv[1]
warmup = int(sys.argv[2])
runs = int(sys.argv[3])
feijoa = os.path.abspath(sys.argv[4])

def numeral(n):
    return "succ (" * n + "zero" + ")" * n

def timed(args):
    t0 = time.perf_counter()
    r = subprocess.run([feijoa, "check", *args], capture_output=True, text=True)
    return r.returncode, (time.perf_counter() - t0) * 1000.0

def bench_cmd(cmd):
    for _ in range(warmup):
        r = subprocess.run(cmd, capture_output=True)
        assert r.returncode == 0, (cmd, r.returncode, r.stderr.decode(errors="replace"))
    times = []
    last_out = b""
    for _ in range(runs):
        t0 = time.perf_counter()
        r = subprocess.run(cmd, capture_output=True)
        dt = (time.perf_counter() - t0) * 1000.0
        assert r.returncode == 0, (cmd, r.returncode, r.stderr.decode(errors="replace"))
        times.append(dt)
        last_out = r.stdout
    return statistics.median(times), min(times), max(times), last_out

print("\n==> 5. Adversarial cost workloads (single runs; depth-bounded fuel does not bound work)")
print("  blow n := andb (blow (n-1)) (blow (n-1)), check `blow n = true` at default --fuel 1024")
for n in (14, 16, 18, 20):
    path = f"{scratch}/Blow{n}.fj"
    open(path, "w").write(f"""module Blow{n}

def andb (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false
  end

def blow (n : Nat) : Bool :=
  match n with
  | zero => true
  | succ k => andb (blow k) (blow k)
  end

theorem t : blow ({numeral(n)}) = true := <i> true
""")
    rc, ms = timed([path])
    assert rc == 0, (n, rc)
    print(f"    n = {n:<3} {ms:>10.1f} ms")
for fuel in ("64", "32"):
    rc, ms = timed(["--fuel", fuel, f"{scratch}/Blow20.fj"])
    outcome = "accepted" if rc == 0 else ("OUT_OF_FUEL" if rc == 3 else f"exit {rc}")
    print(f"    n = 20 with --fuel {fuel}: {outcome} in {ms:.1f} ms")
rc, ms = timed(["--timeout-ms", "200", f"{scratch}/Blow20.fj"])
print(f"    n = 20 with --timeout-ms 200: exit {rc} in {ms:.1f} ms")
print("  unary numeral of depth d as a definition body")
for d, fuel in ((250, None), (500, None), (1000, None), (2000, "8192")):
    path = f"{scratch}/Num{d}.fj"
    open(path, "w").write(f"module Num{d}\n\ndef x : Nat := {numeral(d)}\n")
    rc, ms = timed(([] if fuel is None else ["--fuel", fuel]) + [path])
    assert rc == 0, (d, rc)
    print(f"    d = {d:<5} {ms:>10.1f} ms" + ("" if fuel is None else f"  (--fuel {fuel})"))

print("\n==> 6. Higher-path substitution & conversion probes (D17 / M10.0d; median / best ms)")
pp_path = f"{scratch}/PP.fj"
open(pp_path, "w").write("""module Probe.PP
def idpath.{u} {A : U u} {x : A} : Id A x x := idIn [0 = 0] (<i> x)
def concat.{u} {A : U u} {x y z : A} (p : Id A x y) (q : Id A y z) : Id A x z :=
  (idRec (w _. Pi (z0 : A) -> Id A w z0 -> Id A x z0) _ _
     (fun z0 q0 => idRec (v _. Id A x v) _ _ (@idpath.{u} A x) q0) p) z q
def concat_pp_p.{u} {A : U u} {x y z w : A} (p : Id A x y) (q : Id A y z) (r : Id A z w) :
    Id (Id A x w) (concat (concat p q) r) (concat p (concat q r)) :=
  (idRec (y0 p0. Pi (z0 : A) (q0 : Id A y0 z0) (w0 : A) (r0 : Id A z0 w0) ->
           Id (Id A x w0) (concat (concat p0 q0) r0) (concat p0 (concat q0 r0))) _ _
     (fun z0 q0 =>
        idRec (z1 q1. Pi (w0 : A) (r0 : Id A z1 w0) ->
                Id (Id A x w0) (concat (concat idpath q1) r0) (concat idpath (concat q1 r0))) _ _
          (fun w0 r0 =>
             idRec (w1 r1. Id (Id A x w1) (concat (concat idpath idpath) r1) (concat idpath (concat idpath r1))) _ _
               idpath r0)
          q0)
     p) z q w r
""")
pp_v2_med, pp_v2_min, _, _ = bench_cmd([feijoa, "check", pp_path])
r_emit = subprocess.run([feijoa, "check", "--emit-v1", pp_path], capture_output=True, check=True)
pp_v1 = f"{scratch}/PP.v1.fj"
open(pp_v1, "wb").write(r_emit.stdout)
pp_v1_med, pp_v1_min, _, _ = bench_cmd([feijoa, "check", "--v1-strict", pp_v1])
print(f"  Probe/PP.fj (2-path concat_pp_p)        V2: {pp_v2_med:>7.1f} (best {pp_v2_min:>5.1f}) ms   V1-strict: {pp_v1_med:>7.1f} (best {pp_v1_min:>5.1f}) ms")

eh_v2_med, eh_v2_min, _, _ = bench_cmd([feijoa, "check", "--root", "lib", "lib/SyntheticHomotopy/EckmannHiltonSquares.fj"])
eh_v1_root = os.path.join(scratch, "eh_v1")
os.makedirs(os.path.join(eh_v1_root, "Foundations"), exist_ok=True)
os.makedirs(os.path.join(eh_v1_root, "SyntheticHomotopy"), exist_ok=True)
for mod_name, src_path, dst_path in [
    ("Foundations.Identity", "lib/Foundations/Identity.fj", os.path.join(eh_v1_root, "Foundations", "Identity.fj")),
    ("SyntheticHomotopy.EckmannHiltonSquares", "lib/SyntheticHomotopy/EckmannHiltonSquares.fj",
     os.path.join(eh_v1_root, "SyntheticHomotopy", "EckmannHiltonSquares.fj")),
]:
    em = subprocess.run([feijoa, "check", "--root", "lib", "--emit-v1", src_path],
                        capture_output=True, text=True, check=True)
    marker = f"module {mod_name}\n"
    idx = em.stdout.rfind(marker)
    assert idx >= 0, f"missing {marker} in --emit-v1 output"
    open(dst_path, "w").write(em.stdout[idx:])
eh_v1_med, eh_v1_min, _, _ = bench_cmd([
    feijoa, "check", "--v1-strict", "--root", eh_v1_root,
    os.path.join(eh_v1_root, "SyntheticHomotopy", "EckmannHiltonSquares.fj"),
])
print(f"  EckmannHiltonSquares.fj (34 decls)      V2: {eh_v2_med:>7.1f} (best {eh_v2_min:>5.1f}) ms   V1-strict: {eh_v1_med:>7.1f} (best {eh_v1_min:>5.1f}) ms")
PY
