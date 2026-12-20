#!/usr/bin/env bash
# Boundary and parity tests added after the 2026-11-26 full-repository review.
#
# Each block names the defect it guards (docs/capability-map.md, section 4) and tests a
# *property* that the earlier example-based tests did not state:
#   D4/D5  renaming a bound variable never changes a verdict
#   D7     every entry point that reports acceptance agrees with batch `feijoa check`
#   #414   `check` and `check --goals` exit alike on every corpus file
#   D8     results do not depend on the working directory, the cache, or a bad LSP frame
#   D9     the agent daemon refuses a socket directory it does not own
#   D10    a wall-clock budget bounds what `--fuel` (a depth budget) cannot
#   M10.0n decimal literals compute at the default fuel, keep dimension and level slots, and stop
#          at the literal budget with OUT_OF_FUEL
#   M12.1  with several --root directories, a module two roots offer is refused, never chosen
#          by flag order, and a same-named file that declares another module is not an offer
#   D17    higher-path substitution checks cleanly in both V2 and --v1-strict within 1 s, does not
#          grow with --fuel (32 vs 8192), and still rejects a corrupted higher-path proof
#   #125   `check --stats --json` allocation counts repeat exactly, leave verdicts unchanged, and grow
#          by bounded, non-rising ratios over N, 2N and 4N on the workloads of #97, #98, #152, #249,
#          #258, #301, D17, D18 and #409's instance slots, whose cost a slot also has a ceiling;
#          `extract --stats` counts do the same for #18's arity and a Q sum
set -euo pipefail

cd "$(dirname "$0")/.."

if [[ $# -gt 0 ]]; then
  if [[ $# -eq 1 && "$1" == "--list" ]]; then
    python3 - <<'PY'
import pathlib
lines = pathlib.Path("tests/boundaries.sh").read_text(encoding="utf-8").splitlines()
for ln in lines[:-1]:
    if ln.startswith('echo "  -> '):
        print(ln[len('echo "  -> '):-1])
PY
    exit 0
  elif [[ $# -eq 2 && "$1" == "--filter" && -n "$2" ]]; then
    sliced_script=$(python3 - "$2" <<'PY'
import pathlib, sys
pat = sys.argv[1]
lines = pathlib.Path("tests/boundaries.sh").read_text(encoding="utf-8").splitlines(keepends=True)
hdr_idx = [i for i, ln in enumerate(lines) if ln.startswith('echo "  -> ')]
blocks = []
for k, start in enumerate(hdr_idx[:-1]):
    end = hdr_idx[k + 1]
    if pat in lines[start]:
        blocks.append("".join(lines[start:end]))
if not blocks:
    print(f"ERROR: --filter {pat!r} matched 0 boundary sections. Available sections:", file=sys.stderr)
    for start in hdr_idx[:-1]:
        print("  - " + lines[start].strip()[len('echo "  -> '):-1], file=sys.stderr)
    sys.exit(2)
print("set -euo pipefail\n" +
      "".join(lines[:hdr_idx[0]]).split("# BOUNDARIES_SLICE_PREAMBLE_START\n", 1)[1] +
      "".join(blocks) +
      f'echo "  -> Boundary and parity tests PASSED (filtered: {len(blocks)} section(s))."\n', end="")
PY
    ) || exit $?
    exec bash -c "$sliced_script" tests/boundaries.sh
  else
    echo "usage: bash tests/boundaries.sh [--list | --filter <section-substring>]" >&2
    exit 2
  fi
fi

# BOUNDARIES_SLICE_PREAMBLE_START
feijoa_bin="${FEIJOA_BIN_OVERRIDE:-$PWD/.lake/build/bin/feijoa}"
if [[ "${FEIJOA_SKIP_BUILD:-0}" == "1" ]]; then
  if [[ ! -x "$feijoa_bin" ]]; then
    echo "ERROR: FEIJOA_SKIP_BUILD=1 but $feijoa_bin is not executable" >&2
    exit 2
  fi
else
  lake build feijoa:exe
fi
scratch=$(mktemp -d)
ctl_socks=()
cleanup() {
  for s in "${ctl_socks[@]:-}"; do
    [[ -n "$s" ]] && python3 tools/feijoa-lsp-ctl.py --socket "$s" stop > /dev/null 2>&1 || true
  done
  rm -rf -- "$scratch"
}
trap cleanup EXIT

fail() { echo "ERROR: $*" >&2; exit 1; }

# expect_code <exit> <code> <description> -- <feijoa args...>: run, check exit status and JSON code.
expect_code() {
  local want_rc=$1 want_code=$2 what=$3; shift 4
  local err_file="${mr:-$scratch}/last.err"
  local rc=0
  "$feijoa_bin" "$@" > /dev/null 2> "$err_file" || rc=$?
  [[ "$rc" -eq "$want_rc" ]] || fail "$what: expected exit $want_rc, got $rc: $(cat "$err_file")"
  [[ -z "$want_code" ]] || grep -q "\"code\":\"$want_code\"" "$err_file" \
    || fail "$what: expected $want_code, got: $(cat "$err_file")"
}
# BOUNDARIES_SLICE_PREAMBLE_END

echo "  -> [D4/D5] Renaming invariance of the default pipeline (tests/alpha_invariance.py)"
python3 tests/alpha_invariance.py "$feijoa_bin"
set +e
filter_err=$(python3 tests/alpha_invariance.py "$feijoa_bin" --filter "__no_such_template__" 2>&1)
filter_rc=$?
bfilter_err=$(bash tests/boundaries.sh --filter "__no_such_section__" 2>&1)
bfilter_rc=$?
efilter_err=$(bash tests/extraction.sh --filter "__no_such_section__" 2>&1)
efilter_rc=$?
skip_err=$(FEIJOA_SKIP_BUILD=1 FEIJOA_BIN_OVERRIDE="$scratch/missing_feijoa" bash tests/extraction.sh --filter "F-5" 2>&1)
skip_rc=$?
set -e
[[ "$filter_rc" -eq 2 && "$filter_err" == *"matched 0 templates"* ]] || \
  fail "expected exit 2 ('matched 0 templates') from alpha_invariance.py --filter on unknown label, got rc=$filter_rc: $filter_err"
[[ "$bfilter_rc" -eq 2 && "$bfilter_err" == *"matched 0 boundary sections"* ]] || \
  fail "expected exit 2 ('matched 0 boundary sections') from boundaries.sh --filter on unknown label, got rc=$bfilter_rc: $bfilter_err"
[[ "$efilter_rc" -eq 2 && "$efilter_err" == *"matched 0 extraction sections"* ]] || \
  fail "expected exit 2 ('matched 0 extraction sections') from extraction.sh --filter on unknown label, got rc=$efilter_rc: $efilter_err"
[[ "$skip_rc" -eq 2 && "$skip_err" == *"FEIJOA_SKIP_BUILD=1"* ]] || \
  fail "expected exit 2 from FEIJOA_SKIP_BUILD=1 with missing binary, got rc=$skip_rc: $skip_err"

echo "  -> [D4] NAME_CAPTURE is reported, with exit 1, when a dependent capture cannot be avoided"
mkdir -p "$scratch/cap"
cat > "$scratch/cap/Shadow.fj" <<'FJ'
module Shadow

def f (a : Bool) : Bool -> Path Bool a a := let y := a in fun (a : Bool) => <i> y
FJ
set +e
"$feijoa_bin" check --json "$scratch/cap/Shadow.fj" > "$scratch/cap/out.json" 2> "$scratch/cap/err.json"
rc=$?
set -e
[[ "$rc" -eq 1 ]] || fail "expected exit 1 for an unavoidable capture, got $rc"
python3 - "$scratch/cap/err.json" <<'PY'
import json, sys
d = json.loads(open(sys.argv[1]).read())
assert d["code"] == "NAME_CAPTURE" and d["stage"] == "elab" and d["declaration"] == "Shadow.f", d
PY

echo "  -> [Phase 11.2] Non-dependent shadowing let lowers to beta-redex, computes outer value, and round-trips to --v1-strict"
mkdir -p "$scratch/p112" "$scratch/p112/v1"
cat > "$scratch/p112/ShadowBeta.fj" <<'FJ'
module ShadowBeta

def g : Nat := 2
def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y
def h : Nat -> Nat := let y := g in fun (g : Nat) => y
theorem ok1 : f true false = true := <i> true
theorem ok2 : h 0 = 2 := <i> 2
FJ
"$feijoa_bin" check --json --emit-v1-dir "$scratch/p112/v1" "$scratch/p112/ShadowBeta.fj" > "$scratch/p112/ok.json"
"$feijoa_bin" check --v1-strict "$scratch/p112/v1/ShadowBeta.fj" > /dev/null
cat > "$scratch/p112/ShadowBetaFalse.fj" <<'FJ'
module ShadowBetaFalse

def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y
theorem bogus : f true false = false := <i> false
FJ
set +e
"$feijoa_bin" check --json "$scratch/p112/ShadowBetaFalse.fj" > "$scratch/p112/bad.out" 2> "$scratch/p112/bad.err"
rc=$?
set -e
[[ "$rc" -eq 1 ]] || fail "expected exit 1 for false witness on ShadowBetaFalse, got $rc"
python3 - "$scratch/p112/ok.json" "$scratch/p112/bad.err" <<'PY'
import json, sys
ok = json.loads(open(sys.argv[1]).read())
assert ok["status"] == "ok" and len(ok["declarations"]) == 5, ok
assert all(d["assumptions"] == [] for d in ok["declarations"]), ok
bad = json.loads(open(sys.argv[2]).read())
assert bad["stage"] == "kernel", bad
PY

echo "  -> [D7] Verdict parity: batch check and feijoa-lsp-ctl agree on accepted, rejected and open-goal files"
mkdir -p "$scratch/parity"
cat > "$scratch/parity/Good.fj" <<'FJ'
module Good

def x : Nat := zero
FJ
cat > "$scratch/parity/Bad.fj" <<'FJ'
module Bad

theorem t : zero = succ zero := <i> zero
FJ
cat > "$scratch/parity/Hole.fj" <<'FJ'
module Hole

def x : Nat := ?h
FJ
cat > "$scratch/parity/Unfinished.fj" <<'FJ'
module Unfinished

theorem t (n : Nat) : n = n := by { intro }
FJ
# Instance arguments (#383): a slot the search fills, one it cannot fill, and one with two
# hypotheses to choose from. The goal pass resolves slots as batch check does.
inst_prelude='structure IsMag {A : U 0} (op : A -> A -> A) : U 0 where
  mag_assoc : Pi (x y z : A) -> op x (op y z) = op (op x y) z
end

def useMag {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := x'
printf 'module InstGood\n\n%s\n\ndef viaHyp {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := useMag x\n' \
  "$inst_prelude" > "$scratch/parity/InstGood.fj"
printf 'module InstMissing\n\n%s\n\ndef noHyp {A : U 0} {op : A -> A -> A} (x : A) : A := useMag x\n' \
  "$inst_prelude" > "$scratch/parity/InstMissing.fj"
printf 'module InstAmbiguous\n\n%s\n\ndef two {A : U 0} {op : A -> A -> A} [M : IsMag op] [N : IsMag op] (x : A) : A := useMag x\n' \
  "$inst_prelude" > "$scratch/parity/InstAmbiguous.fj"
# Methods (#384): `mag_assoc` names the projection whose receiver is a slot; `dup` is a field of
# two structures, so it names no method.
printf 'module InstMethod\n\n%s\n\ndef viaMethod {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : op x (op x x) = op (op x x) x := mag_assoc x x x\n' \
  "$inst_prelude" > "$scratch/parity/InstMethod.fj"
printf 'module InstMethodAmbiguous\n\nstructure DupA (n : Nat) : U 0 where\n  dup : Nat\nend\n\nstructure DupB (n : Nat) : U 0 where\n  dup : Nat\nend\n\ndef useDup [D : DupA zero] : Nat := dup\n' \
  > "$scratch/parity/InstMethodAmbiguous.fj"
# Declared instances (#385): tier 3 fills the slot from a premise in scope, and an instance with an
# explicit binder is refused.
printf 'module InstDeclared\n\n%s\n\nstructure IsCo {A : U 0} (op : A -> A -> A) : U 0 where\n  co_assoc : Pi (x y z : A) -> op x (op y z) = op (op x y) z;\n  co_n : Nat\nend\n\ninstance def magOfCo {A : U 0} {op : A -> A -> A} [C : IsCo op] : IsMag op := IsMag_mk C.co_assoc\n\ndef viaInst {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A := useMag x\n' \
  "$inst_prelude" > "$scratch/parity/InstDeclared.fj"
printf 'module InstDeclShape\n\n%s\n\ninstance def bad {A : U 0} {op : A -> A -> A} (M : IsMag op) : IsMag op := M\n' \
  "$inst_prelude" > "$scratch/parity/InstDeclShape.fj"
parity_sock="$scratch/parity.sock"
ctl_socks+=("$parity_sock")
for f in Good Bad Hole Unfinished InstGood InstMissing InstAmbiguous InstMethod InstMethodAmbiguous InstDeclared InstDeclShape; do
  set +e
  "$feijoa_bin" check "$scratch/parity/$f.fj" > /dev/null 2>&1
  rc_batch=$?
  python3 tools/feijoa-lsp-ctl.py --socket "$parity_sock" --root "$scratch/parity" --json check "$scratch/parity/$f.fj" \
    > "$scratch/parity/$f.ctl.json" 2> /dev/null
  rc_ctl=$?
  python3 tools/feijoa-lsp-ctl.py --socket "$parity_sock" --root "$scratch/parity" check "$scratch/parity/$f.fj" \
    > "$scratch/parity/$f.ctl.txt" 2> /dev/null
  rc_ctl_human=$?
  set -e
  [[ "$rc_batch" -eq "$rc_ctl" ]] || fail "$f.fj: batch check exit $rc_batch but feijoa-lsp-ctl --json exit $rc_ctl"
  [[ "$rc_batch" -eq "$rc_ctl_human" ]] || fail "$f.fj: batch check exit $rc_batch but feijoa-lsp-ctl exit $rc_ctl_human"
  python3 - "$scratch/parity/$f.ctl.json" "$rc_batch" "$scratch/parity/$f.ctl.txt" <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); rc = int(sys.argv[2]); human = open(sys.argv[3]).read()
assert d["ok"] is (rc == 0), (d["ok"], rc)
assert human.startswith("ok") == (rc == 0), (human[:40], rc)
PY
done
[[ "$("$feijoa_bin" check "$scratch/parity/Good.fj" > /dev/null 2>&1; echo $?)" -eq 0 ]] || fail "Good.fj must be accepted"
grep -q '^goals' "$scratch/parity/Hole.ctl.txt" || fail "open goal must be tagged 'goals', got: $(head -1 "$scratch/parity/Hole.ctl.txt")"
[[ "$("$feijoa_bin" check "$scratch/parity/InstGood.fj" > /dev/null 2>&1; echo $?)" -eq 0 ]] || fail "InstGood.fj must be accepted"
[[ "$("$feijoa_bin" check "$scratch/parity/InstMethod.fj" > /dev/null 2>&1; echo $?)" -eq 0 ]] || fail "InstMethod.fj must be accepted"
for f in InstGood InstMissing InstAmbiguous InstMethod InstMethodAmbiguous InstDeclared InstDeclShape; do
  set +e
  "$feijoa_bin" check --json "$scratch/parity/$f.fj" > /dev/null 2> "$scratch/parity/$f.batch.json"
  "$feijoa_bin" check --goals --json "$scratch/parity/$f.fj" > "$scratch/parity/$f.goals.json" 2>&1
  set -e
done
python3 - "$scratch/parity" <<'PY' || fail "#383/#384/#385: instance-slot, method and declared-instance verdicts differ from their stated reasons"
import json, sys, pathlib
d = pathlib.Path(sys.argv[1]); ld = lambda n: json.loads((d / n).read_text())
for f in ("InstGood", "InstMethod", "InstDeclared"):
    assert ld(f + ".goals.json")["status"] == "ok", ld(f + ".goals.json")
    assert ld(f + ".ctl.json")["ok"] is True, ld(f + ".ctl.json")
for f, code in (("InstMissing", "INSTANCE_NOT_FOUND"), ("InstAmbiguous", "INSTANCE_AMBIGUOUS"),
                ("InstMethodAmbiguous", "METHOD_AMBIGUOUS"), ("InstDeclShape", "INSTANCE_DECL_SHAPE")):
    assert ld(f + ".batch.json")["code"] == code, ld(f + ".batch.json")
    assert ld(f + ".goals.json")["code"] == code, ld(f + ".goals.json")
    assert ld(f + ".ctl.json")["ok"] is False, ld(f + ".ctl.json")
PY

echo "  -> [#375] check --goals elaborates a recursive root match with trailing parameters as batch check does"
# Batch check generalizes the trailing parameter `m` into the recursor motive (D15), so `g k j`
# is structural; the goal pass used to skip that path and report NON_STRUCTURAL_RECURSION (as on
# lib/Foundations/Naturals.fj `sub`). Both now share `elabV2DeclDrained` (Feijoa/Frontend/V2/Elab.lean).
mkdir -p "$scratch/p375"
g375='match n with | zero => zero | succ k => match m with | zero => succ k | succ j => g k j end end'
printf 'module G\n\ndef g (n m : Nat) : Nat := %s\n' "$g375" > "$scratch/p375/G.fj"
printf 'module GHole\n\ndef g (n m : Nat) : Nat := %s\n' "${g375/zero => zero |/zero => ?z |}" > "$scratch/p375/GHole.fj"
printf 'module GBad\n\ndef g (n m : Nat) : Nat := %s\n' "${g375/g k j/g n j}" > "$scratch/p375/GBad.fj"
for f in G GHole GBad; do
  set +e
  "$feijoa_bin" check --json "$scratch/p375/$f.fj" > /dev/null 2> "$scratch/p375/$f.batch.json"
  rc_batch=$?
  "$feijoa_bin" check --goals --json "$scratch/p375/$f.fj" > "$scratch/p375/$f.goals.json" 2>&1
  rc_goals=$?
  set -e
  [[ "$rc_batch" -eq "$rc_goals" ]] || fail "$f.fj: check exit $rc_batch but check --goals exit $rc_goals: $(head -c 300 "$scratch/p375/$f.goals.json")"
done
python3 - "$scratch/p375" <<'PY' || fail "#375: check --goals verdicts differ from their stated reasons"
import json, sys, pathlib
d = pathlib.Path(sys.argv[1]); ld = lambda n: json.loads((d / n).read_text())
assert ld("G.goals.json")["status"] == "ok", ld("G.goals.json")
hole = ld("GHole.goals.json")
assert hole["status"] == "goals" and [g["hole"] for g in hole["goals"]] == ["z"], hole
assert hole["goals"][0]["target"] == "Nat", hole
assert ld("GHole.batch.json")["code"] == "UNSOLVED_HOLE", ld("GHole.batch.json")
# Negative control: `g n j` does not descend on `n`, so both paths still refuse it for that reason.
assert ld("GBad.batch.json")["code"] == "NON_STRUCTURAL_RECURSION", ld("GBad.batch.json")
assert ld("GBad.goals.json")["code"] == "NON_STRUCTURAL_RECURSION", ld("GBad.goals.json")
PY

echo "  -> [#414] check and check --goals exit alike on every corpus file, and an accepted file has no goal"
# Batch elaboration and the goal pass share `elabV2DeclDrained` (Feijoa/Frontend/V2/Elab.lean);
# this keeps them in step on the whole corpus that scripts/compare-builds.py defines, where #375's
# drift rejected 26 library modules under --goals alone.
python3 - "$feijoa_bin" <<'PY' || fail "#414: check and check --goals disagree on the corpus"
import json, os, runpy, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
exe = sys.argv[1]
files = runpy.run_path("scripts/compare-builds.py")["corpus"]()
assert files, "the corpus is empty"
def run(f):
    b = subprocess.run([exe, "check", "--json", "--root", "lib", f], capture_output=True, text=True)
    g = subprocess.run([exe, "check", "--goals", "--json", "--root", "lib", f], capture_output=True, text=True)
    return f, b, g
bad = []
with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
    for f, b, g in ex.map(run, files):
        out = (g.stdout or g.stderr).strip()
        if b.returncode != g.returncode:
            bad.append(f"{f}: check exit {b.returncode} but check --goals exit {g.returncode}: {out[:300]}")
        elif b.returncode == 0 and json.loads(out.splitlines()[-1]).get("status") != "ok":
            bad.append(f"{f}: check accepts it but check --goals reports: {out[:300]}")
for line in bad:
    print(line, file=sys.stderr)
print(f"     {len(files)} corpus files, {len(bad)} disagreements")
sys.exit(1 if bad else 0)
PY

echo "  -> [#93] A character outside the BMP reaches the LSP intact: the same diagnostic as batch check"
# The agent tools send JSON with Python's default ensure_ascii, so U+1D53D travels as the
# surrogate pair \ud835\udd3d. It used to decode to "??", two holes: EXPECTED_IDENT at 3:17
# instead of batch check's UNEXPECTED_CHAR at 3:16.
mkdir -p "$scratch/parity"
if [[ -z "${parity_sock:-}" ]]; then parity_sock="$scratch/parity.sock"; ctl_socks+=("$parity_sock"); fi
printf 'module AstralErr\n\ndef x : Nat := \xf0\x9d\x94\xbd\n' > "$scratch/parity/AstralErr.fj"
set +e
"$feijoa_bin" check --json "$scratch/parity/AstralErr.fj" > /dev/null 2> "$scratch/parity/AstralErr.batch.json"
python3 tools/feijoa-lsp-ctl.py --socket "$parity_sock" --root "$scratch/parity" --json check "$scratch/parity/AstralErr.fj" \
  > "$scratch/parity/AstralErr.ctl.json" 2> /dev/null
set -e
python3 - "$scratch/parity/AstralErr.batch.json" "$scratch/parity/AstralErr.ctl.json" <<'PY' \
  || fail "AstralErr.fj: feijoa-lsp-ctl and batch check disagree on a character outside the BMP"
import json, sys
b = json.load(open(sys.argv[1])); c = json.load(open(sys.argv[2]))
d = c["diagnostics"][0]
got, want = (d["code"], d["line"], d["column"]), (b["code"], b["span"]["line"], b["span"]["col"])
assert want == ("UNEXPECTED_CHAR", 3, 16), want
assert got == want, (got, want)
PY
python3 tools/feijoa-lsp-ctl.py --socket "$parity_sock" stop > /dev/null 2>&1 || true

echo "  -> [M12.1] Agent tools use the roots they are given; by default the file's directory and lib/"
# Default roots (none given) are the file's directory plus the repository's lib/, the same as batch
# `feijoa check --root lib <file>`; explicit roots are used exactly as given, with no hidden lib/.
roots_sock_default="$scratch/roots-default.sock"; roots_sock_explicit="$scratch/roots-explicit.sock"
ctl_socks+=("$roots_sock_default" "$roots_sock_explicit")
set +e
"$feijoa_bin" check --root lib examples/v2/NatList.fj > /dev/null 2>&1; rc_batch_lib=$?
"$feijoa_bin" check examples/v2/NatList.fj > /dev/null 2>&1; rc_batch_bare=$?
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_default" --json check examples/v2/NatList.fj > /dev/null 2>&1; rc_ctl_default=$?
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_explicit" --root examples/v2 --json check examples/v2/NatList.fj > /dev/null 2>&1; rc_ctl_explicit=$?
set -e
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_default" stop > /dev/null 2>&1 || true
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_explicit" stop > /dev/null 2>&1 || true
[[ "$rc_batch_lib" -eq 0 && "$rc_ctl_default" -eq 0 ]] \
  || fail "default tool roots must match batch --root lib (batch $rc_batch_lib, tool $rc_ctl_default)"
[[ "$rc_batch_bare" -eq 1 && "$rc_ctl_explicit" -eq 1 ]] \
  || fail "explicit tool roots must not add lib/ (batch $rc_batch_bare, tool $rc_ctl_explicit)"
# A file inside lib/ gets lib/ as its only root, so lib/'s subdirectories share one daemon and no
# subdirectory is scanned twice (PR #1 review); a file elsewhere gets lib/ as its root and its
# directory as the fallback, and the MCP server the same default.
python3 - <<'PY' || fail "the agent tools' default roots, fallback and daemon key must match batch with --root lib"
import importlib.util, pathlib
spec = importlib.util.spec_from_file_location("ctl", "tools/feijoa-lsp-ctl.py")
ctl = importlib.util.module_from_spec(spec); spec.loader.exec_module(ctl)
lib = pathlib.Path("lib").resolve()
ex = pathlib.Path("examples/v2").resolve()
for f in ["lib/Combinatorics/Cantor.fj", "lib/Foundations/Prelude.fj", "lib/Lib.fj"]:
    got = ctl.default_roots_and_fallback(None, f)
    assert got == ([lib], None), (f, got)
# Outside lib/, lib/ is the only root and the file's directory the fallback, as in batch.
got = ctl.default_roots_and_fallback(None, "examples/v2/NatList.fj")
assert got == ([lib], ex), got
got = ctl.default_roots_and_fallback(["lib/Combinatorics"], "lib/Combinatorics/Cantor.fj")
assert got == ([pathlib.Path("lib/Combinatorics").resolve()], None), got
# The default for a file in W (root lib, fallback W) and an explicit `--root lib --root W` are
# different configurations, so they get different daemons (PR #1 re-review).
assert ctl.default_socket_path([lib], ex, 1024, "feijoa") != ctl.default_socket_path([lib, ex], None, 1024, "feijoa")
# The MCP server starts with the same default (PR #1 re-review): lib/ the only root, examples/v2
# the fallback, instead of two roots that refuse a copy of a lib/ module in the workspace.
mspec = importlib.util.spec_from_file_location("mcp", "tools/feijoa-mcp.py")
mcp = importlib.util.module_from_spec(mspec); mspec.loader.exec_module(mcp)
seen = {}
mcp.run_mcp_server = lambda root, b, fuel, extra, fallback: seen.update(root=root, extra=extra, fallback=fallback) or 0
assert mcp.main([]) == 0
assert seen == {"root": lib, "extra": [], "fallback": ex}, seen
# --root before and after the subcommand are both kept, in order (PR #1 review).
ns = ctl._build_parser().parse_args(["--root", "a", "check", "--root", "b", "F.fj"])
got = (getattr(ns, "top_root", None) or []) + (getattr(ns, "root", None) or [])
assert got == ["a", "b"], got
PY
roots_sock_lib="$scratch/roots-lib.sock"; ctl_socks+=("$roots_sock_lib")
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_lib" check lib/Combinatorics/NatPow.fj > "$scratch/ctl-lib.txt" 2>&1 \
  || fail "a lib/ file must check through the agent tool with the default roots: $(cat "$scratch/ctl-lib.txt")"
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_lib" stop > /dev/null 2>&1 || true
# A copy of a lib/ module beside the checked file: batch accepts it, so the tool must too, instead of
# the server refusing to start because two roots offer the module (PR #1 self-review).
mkdir -p "$scratch/libcopy"; cp lib/Combinatorics/NatPow.fj "$scratch/libcopy/NatPow.fj"
"$feijoa_bin" check --root lib "$scratch/libcopy/NatPow.fj" > /dev/null || fail "batch must accept a copy of a lib module"
roots_sock_copy="$scratch/roots-copy.sock"; ctl_socks+=("$roots_sock_copy")
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_copy" check "$scratch/libcopy/NatPow.fj" > "$scratch/ctl-copy.txt" 2>&1 \
  || fail "the agent tool must accept what batch accepts (a lib module copied beside the file): $(cat "$scratch/ctl-copy.txt")"
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_copy" stop > /dev/null 2>&1 || true
# Ambiguous modules across two `--root`s are diagnosed per document, matching batch `feijoa check` (#221):
# an importing client receives `AMBIGUOUS_MODULE`, while a file that does not import `Lib.Base` succeeds on the same daemon.
roots_sock_amb="$scratch/roots-amb.sock"; ctl_socks+=("$roots_sock_amb")
mkdir -p "$scratch/amb/a/Lib" "$scratch/amb/b/Lib"
printf 'module Lib.Base\n\ndef v : Nat := zero\n' > "$scratch/amb/a/Lib/Base.fj"; cp "$scratch/amb/a/Lib/Base.fj" "$scratch/amb/b/Lib/Base.fj"
printf 'module C\n\nimport Lib.Base\n\ntheorem t : Lib.Base.v = zero := <i> zero\n' > "$scratch/amb/C.fj"
printf 'module NoImp\n\ndef z : Nat := zero\n' > "$scratch/amb/NoImp.fj"
"$feijoa_bin" check --root "$scratch/amb/a" --root "$scratch/amb/b" "$scratch/amb/NoImp.fj" > /dev/null \
  || fail "batch must accept a file that does not import an ambiguous module (#221)"
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_amb" --root "$scratch/amb/a" --root "$scratch/amb/b" check "$scratch/amb/NoImp.fj" > "$scratch/ctl-amb-ok.txt" 2>&1 \
  || fail "feijoa-lsp-ctl must accept a file that does not import an ambiguous module (#221): $(cat "$scratch/ctl-amb-ok.txt")"
start=$(date +%s); rc_amb=0
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_amb" --root "$scratch/amb/a" --root "$scratch/amb/b" check "$scratch/amb/C.fj" > "$scratch/ctl-amb.txt" 2>&1 || rc_amb=$?
elapsed=$(( $(date +%s) - start ))
[[ "$rc_amb" -ne 0 ]] && grep -q 'AMBIGUOUS_MODULE' "$scratch/ctl-amb.txt" && [[ "$elapsed" -lt 8 ]] \
  || fail "importing an ambiguous module must report AMBIGUOUS_MODULE at once (rc $rc_amb, ${elapsed}s): $(cat "$scratch/ctl-amb.txt")"
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_amb" stop > /dev/null 2>&1 || true
# A server that exits before reading stdin (e.g. CLI flag error `fuel=-1`) when the client's first write
# comes after the server has exited: the order depends on scheduling, so force it, and the reason must still arrive (issue #211).
python3 - "$scratch/amb" "$feijoa_bin" <<'PY' || fail "a server that exits before the client's first write must still report its reason (#211)"
import importlib.util, pathlib, subprocess, sys
amb, binp = pathlib.Path(sys.argv[1]), sys.argv[2]
spec = importlib.util.spec_from_file_location("flc", "tools/feijoa_lsp_client.py")
flc = importlib.util.module_from_spec(spec); spec.loader.exec_module(flc)
class LateClient(subprocess.Popen):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.wait(timeout=60)
flc.subprocess.Popen = LateClient
s = flc.FeijoaLspSession(amb / "a", feijoa_bin=binp, fuel=-1)
try:
    s.ensure_started()
    sys.exit("the server started despite invalid --fuel -1")
except flc.FeijoaLspError as e:
    msg = str(e)
    assert "invalid --fuel" in msg and "rc=2" in msg, msg
finally:
    try:
        s.close()
    except Exception:
        pass
PY
# The MCP server resolves a relative path against every root, not only the first.
python3 - <<'PY' || fail "feijoa-mcp must resolve a relative path against its second root"
import importlib.util, pathlib, sys
sys.path.insert(0, "tools")
spec = importlib.util.spec_from_file_location("mcp", "tools/feijoa-mcp.py")
mcp = importlib.util.module_from_spec(spec); spec.loader.exec_module(mcp)
roots = [pathlib.Path("examples/v2").resolve(), pathlib.Path("lib").resolve()]
got = mcp._resolve_tool_file(roots, "Foundations/Prelude.fj")
assert got == str(pathlib.Path("lib/Foundations/Prelude.fj").resolve()), got
PY

echo "  -> [D8] Imports resolve under --root and beside the file, never from the working directory"
mkdir -p "$scratch/cwd/proj" "$scratch/cwd/elsewhere"
cat > "$scratch/cwd/proj/Client.fj" <<'FJ'
module Client

import Lib

theorem t : Lib.v = zero := <i> zero
FJ
cat > "$scratch/cwd/elsewhere/Lib.fj" <<'FJ'
module Lib

def v : Nat := zero
FJ
set +e
(cd "$scratch/cwd/elsewhere" && "$feijoa_bin" check --json ../proj/Client.fj > /dev/null 2> "$scratch/cwd/err.json")
rc_cwd=$?
(cd "$scratch/cwd/proj" && "$feijoa_bin" check --json Client.fj > /dev/null 2> "$scratch/cwd/err2.json")
rc_home=$?
(cd "$scratch/cwd/elsewhere" && "$feijoa_bin" check --root . ../proj/Client.fj > /dev/null 2>&1)
rc_root=$?
set -e
[[ "$rc_cwd" -eq 1 && "$rc_home" -eq 1 ]] || fail "working directory must not act as an import root (got $rc_cwd / $rc_home)"
grep -q '"code":"MISSING_MODULE"' "$scratch/cwd/err.json" || fail "expected MISSING_MODULE"
[[ "$rc_root" -eq 0 ]] || fail "--root must supply the import root (exit $rc_root)"

echo "  -> [D8] A cache that cannot be written is a warning, not a failed check"
touch "$scratch/not-a-dir"
"$feijoa_bin" check --cache-dir "$scratch/not-a-dir/sub" "$scratch/parity/Good.fj" > "$scratch/cw.out" 2> "$scratch/cw.err" \
  || fail "unwritable --cache-dir turned an accepted check into exit $?"
grep -q '^ok: checked' "$scratch/cw.out" || fail "report missing after cache write failure"
grep -q 'warning\[cache/CACHE_WRITE_FAILED\]' "$scratch/cw.err" || fail "missing CACHE_WRITE_FAILED warning"
"$feijoa_bin" check --json --cache-dir "$scratch/not-a-dir/sub" "$scratch/parity/Good.fj" > "$scratch/cw.json" 2> "$scratch/cw.err.json" \
  || fail "unwritable --cache-dir turned an accepted --json check into exit $?"
python3 - "$scratch/cw.json" "$scratch/cw.err.json" <<'PY'
import json, sys
assert json.load(open(sys.argv[1]))["status"] == "ok"
w = json.loads(open(sys.argv[2]).read())
assert w["severity"] == "warning" and w["code"] == "CACHE_WRITE_FAILED", w
# docs/design/compatibility.md §4.4 (#107): every diagnostic object says "status": "error",
# warnings included; severity, not status, tells a warning apart, and the run exits 0.
assert w["status"] == "error", w
PY
set +e
"$feijoa_bin" check --cache-dir "$scratch/not-a-dir/sub" "$scratch/parity/Bad.fj" > /dev/null 2>&1
rc=$?
set -e
[[ "$rc" -eq 1 ]] || fail "a rejected file must stay rejected when the cache cannot be written (exit $rc)"

echo "  -> [D8] An LSP frame without a usable length ends the session instead of misreading later bytes"
python3 - "$feijoa_bin" <<'PY'
import json, subprocess, sys
feijoa = sys.argv[1]
init = b'{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}'
good = b"Content-Length: %d\r\n\r\n" % len(init) + init

def frames(buf):
    out = []
    while buf:
        head, _, rest = buf.partition(b"\r\n\r\n")
        n = int(head.split(b":")[1])
        out.append(json.loads(rest[:n])); buf = rest[n:]
    return out

r = subprocess.run([feijoa, "lsp"], input=b"Content-Length: abc\r\n\r\n{}" + good, capture_output=True, timeout=30)
msgs = frames(r.stdout)
assert r.returncode == 1, r.returncode
assert len(msgs) == 1 and msgs[0]["error"]["code"] == -32700, msgs
assert "cannot be resynchronized" in msgs[0]["error"]["message"], msgs

r = subprocess.run([feijoa, "lsp"], input=b"X-Other: 1\r\n\r\n" + good, capture_output=True, timeout=30)
assert r.returncode == 1 and len(frames(r.stdout)) == 1, (r.returncode, r.stdout)

# Control: a body that is fully read but is not JSON keeps the session alive.
bad_body = b"Content-Length: 2\r\n\r\n{]"
r = subprocess.run([feijoa, "lsp"], input=bad_body + good, capture_output=True, timeout=30)
msgs = frames(r.stdout)
assert len(msgs) == 2 and msgs[0]["error"]["code"] == -32700 and msgs[1]["id"] == 1, msgs
PY

echo "  -> [D9] feijoa-lsp-ctl refuses a default socket directory it does not own outright"
mkdir -p "$scratch/rt" "$scratch/attacker"
ln -s "$scratch/attacker" "$scratch/rt/feijoa-lsp"
set +e
XDG_RUNTIME_DIR="$scratch/rt" python3 tools/feijoa-lsp-ctl.py --json status > "$scratch/sock.out" 2>&1
rc=$?
set -e
[[ "$rc" -eq 2 ]] || fail "expected exit 2 for a symlinked socket directory, got $rc"
grep -q 'refusing to use socket directory' "$scratch/sock.out" || fail "missing refusal message: $(cat "$scratch/sock.out")"
[[ -z "$(ls -A "$scratch/attacker")" ]] || fail "a socket was created behind the symlink"
rm "$scratch/rt/feijoa-lsp"
mkdir -m 0777 "$scratch/rt/feijoa-lsp"
XDG_RUNTIME_DIR="$scratch/rt" python3 tools/feijoa-lsp-ctl.py --json status > /dev/null 2>&1 || true
[[ "$(stat -c '%a' "$scratch/rt/feijoa-lsp")" == "700" ]] || fail "owned socket directory was not tightened to 0700"

echo "  -> [D10] --fuel bounds depth, --timeout-ms bounds time"
python3 - "$scratch/Blow.fj" <<'PY'
import sys
n = 30
num = "succ (" * n + "zero" + ")" * n
open(sys.argv[1], "w").write(f"""module Blow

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

theorem t : blow ({num}) = true := <i> true
""")
PY
start=$(date +%s)
set +e
"$feijoa_bin" check --json --timeout-ms 500 "$scratch/Blow.fj" > /dev/null 2> "$scratch/to.err"
rc_to=$?
"$feijoa_bin" check --json --fuel 64 "$scratch/Blow.fj" > /dev/null 2> "$scratch/fuel.err"
rc_fuel=$?
"$feijoa_bin" check --timeout-ms nope "$scratch/parity/Good.fj" > /dev/null 2>&1
rc_usage=$?
set -e
elapsed=$(( $(date +%s) - start ))
[[ "$rc_to" -eq 3 ]] || fail "expected exit 3 (TIMEOUT), got $rc_to"
grep -q '"code":"TIMEOUT"' "$scratch/to.err" || fail "missing TIMEOUT diagnostic: $(cat "$scratch/to.err")"
[[ "$rc_fuel" -eq 3 ]] || fail "expected exit 3 (OUT_OF_FUEL), got $rc_fuel"
grep -q '"code":"OUT_OF_FUEL"' "$scratch/fuel.err" || fail "missing OUT_OF_FUEL diagnostic"
[[ "$rc_usage" -eq 2 ]] || fail "expected exit 2 for a malformed --timeout-ms, got $rc_usage"
[[ "$elapsed" -lt 30 ]] || fail "budgeted runs took ${elapsed}s"
"$feijoa_bin" check --timeout-ms 60000 "$scratch/parity/Good.fj" > /dev/null || fail "a generous --timeout-ms must not change an accepted check"
# The process exits when the check finishes, not when the budget runs out, and its report is complete
# (PR #1 review: returning from main waited for the timer, so this took the full 60 s).
start=$(date +%s)
"$feijoa_bin" check --json --timeout-ms 60000 "$scratch/parity/Good.fj" > "$scratch/to-fast.json" \
  || fail "a generous --timeout-ms must not change an accepted check (--json)"
elapsed=$(( $(date +%s) - start ))
[[ "$elapsed" -lt 20 ]] || fail "a fast check under --timeout-ms 60000 took ${elapsed}s: the timer kept the process alive"
python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); assert r["status"] == "ok" and r["declarations"], r' "$scratch/to-fast.json" \
  || fail "the report of a check under --timeout-ms is incomplete: $(cat "$scratch/to-fast.json")"

echo "  -> [M10.0n] Numeric literals: arithmetic on literals at the default fuel, slots, budget, emit-v1"
lit="$scratch/literals"
mkdir -p "$lit"
cat > "$lit/Lit.fj" <<'FJ'
module Lit

import Foundations.Prelude
import Foundations.Naturals

-- Quince's nat_pow_example, which the unary encoding could not check at the default fuel.
theorem pow : ((nat_pow 3 4, nat_pow 2 10) : Nat * Nat) = (81, 1024) := <i> (81, 1024)
-- A literal against a unary chain, against succ of a literal, and above 2^64.
theorem unary : 5 = succ (succ (succ (succ (succ zero)))) := <i> 5
theorem succLit : succ 1023 = 1024 := <i> 1024
theorem big : succ 18446744073709551616 = 18446744073709551617 := <i> 18446744073709551617
-- A step that ignores its recursive result costs one step, not one per unit of the value.
def predS (n : Nat) : Nat := succ (match n with | zero => 0 | succ k => k end)
theorem skip : predS 2000000 = 2000000 := <i> 2000000
-- Transport along a constant family returns a literal whole, whatever its value.
theorem coeLit : PathP (_. Nat) (coe (_. Nat) 0 1 2000) 2000 := <i> 2000
-- Defined functions over literals are unfolded to their recursion, which is then computed: both
-- sides computed, a result of 0 or 1, and add's closed form (its step adds one per unit).
theorem mulZero : mul 500 0 = 0 := <i> 0
theorem powOne : nat_pow 1 300 = 1 := <i> 1
theorem both : mul 32 32 = nat_pow 2 10 := <i> mul 32 32
theorem addBig : add 1500000 1 = 1500001 := <i> 1500001
theorem pow64 : nat_pow 2 64 = 18446744073709551616 := <i> 18446744073709551616
-- A literal argument against an expensive one, where the comparison falls back to unfolding K.
def K (n : Nat) : Nat := 7
theorem kfall (p : Path Nat (K 2) 7) : Path Nat (K (nat_pow 2 21)) 7 := p
-- Digits in dimension and level slots keep their meaning.
theorem ends (p : Path Nat 0 1) : Path Nat (p @ 0) (p @ 1) := <i> p @ i
def idU (A : U 0) : U 0 := A
def constN.{u} (A : U u) (n : Nat) : Nat := n
theorem lvl : constN.{0} Unit 3 = 3 := <i> 3
FJ
"$feijoa_bin" check --json --root lib "$lit/Lit.fj" > "$lit/ok.json" || fail "literal file rejected: $(cat "$lit/ok.json")"
# The strict recheck reads V1 only, so the imported modules are emitted too (as verify-lib.sh does).
mkdir -p "$lit/v1/Foundations"
for m in Prelude Logic Naturals; do
  "$feijoa_bin" check --emit-v1 --root lib "lib/Foundations/$m.fj" > "$lit/v1/Foundations/$m.fj" \
    || fail "--emit-v1 failed on Foundations.$m"
done
"$feijoa_bin" check --emit-v1 --root lib "$lit/Lit.fj" > "$lit/v1/Lit.fj" || fail "--emit-v1 failed on the literal file"
grep -q '(81, 1024)' "$lit/v1/Lit.fj" || fail "--emit-v1 does not print literals in decimal"
"$feijoa_bin" check --v1-strict --root "$lit/v1" "$lit/v1/Lit.fj" > /dev/null || fail "--v1-strict rejected the emitted literal file"
cat > "$lit/Bad.fj" <<'FJ'
module Bad

import Foundations.Naturals

theorem bad : nat_pow 2 10 = 1023 := <i> 1023
FJ
set +e
"$feijoa_bin" check --json --root lib "$lit/Bad.fj" > /dev/null 2> "$lit/bad.err"
rc_bad=$?
set -e
[[ "$rc_bad" -eq 1 ]] || fail "a false literal equation must be rejected with exit 1, got $rc_bad"
grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$lit/bad.err" || fail "unexpected diagnostic for a false literal equation: $(cat "$lit/bad.err")"
# A numeral ends at a token boundary: `2n` is a lexical error, not the two arguments `2` and `n`.
printf 'module Typo\n\nimport Foundations.Naturals\n\ntheorem t : add 2n 3 = 5 := <i> 5\n' > "$lit/Typo.fj"
set +e
"$feijoa_bin" check --json --root lib "$lit/Typo.fj" > /dev/null 2> "$lit/typo.err"
rc_typo=$?
set -e
[[ "$rc_typo" -eq 1 ]] || fail "a digit run followed by a letter must be rejected with exit 1, got $rc_typo"
grep -q '"code":"UNEXPECTED_CHAR"' "$lit/typo.err" || fail "unexpected diagnostic for 2n: $(cat "$lit/typo.err")"
# The literal evaluator's budget is litBudget fuel = fuel * 1024 iterations, for the conversion
# fuel left at that comparison: about 1023 * 1024 = 1,047,552 at a top-level path endpoint under the
# default --fuel 1024, less under nested conversion. inspect's step inspects its recursive result,
# so neither shortcut applies and it is iterated once per unit: 1,500,000 units exceed the default
# budget and fit at --fuel 2048. The verdict is OUT_OF_FUEL, deterministic, never a different answer.
cat > "$lit/Budget.fj" <<'FJ'
module Budget

import Foundations.Naturals

def inspect (n : Nat) : Nat :=
  match n with
  | zero => 0
  | succ k => match inspect k with | zero => 1 | succ j => succ (succ j) end
  end
theorem far : inspect 1500000 = 1500000 := <i> 1500000
FJ
set +e
"$feijoa_bin" check --json --root lib "$lit/Budget.fj" > /dev/null 2> "$lit/budget.err"
rc_budget=$?
set -e
[[ "$rc_budget" -eq 3 ]] || fail "a computation past the literal budget must stop with exit 3, got $rc_budget"
grep -q '"code":"OUT_OF_FUEL"' "$lit/budget.err" || fail "missing OUT_OF_FUEL for the literal budget: $(cat "$lit/budget.err")"
"$feijoa_bin" check --fuel 2048 --root lib "$lit/Budget.fj" > /dev/null || fail "more fuel must raise the literal budget"

echo "  -> [M12.1] Several --root directories: one offer is used, two offers are refused"
mr="$scratch/multiroot"
mkdir -p "$mr/a/Lib" "$mr/b/Lib" "$mr/c/Lib" "$mr/e" "$mr/decoy" "$mr/proj" "$mr/cwd/Lib"
printf 'module Lib.Base\n\ndef v : Nat := zero\n' > "$mr/a/Lib/Base.fj"
printf 'module Lib.Extra\n\ndef w : Nat := succ zero\n' > "$mr/c/Lib/Extra.fj"
cp "$mr/a/Lib/Base.fj" "$mr/b/Lib/Base.fj"
cp "$mr/c/Lib/Extra.fj" "$mr/b/Lib/Extra.fj"
cp "$mr/a/Lib/Base.fj" "$mr/cwd/Lib/Base.fj"
ln -s "$mr/a" "$mr/a-link"
# A flat-name decoy: the loader's `Base.fj` candidate for `Lib.Base`, whose header names another module.
printf 'module Other.Base\n\ndef v : Nat := succ (succ zero)\n' > "$mr/decoy/Base.fj"
cat > "$mr/proj/Client.fj" <<'FJ'
module Client

import Lib.Base
import Lib.Extra

theorem t : Lib.Base.v = zero := <i> zero
theorem u : Lib.Extra.w = succ zero := <i> succ zero
FJ
printf 'module ClientV1\n\nimport Lib.Base\n\ntheorem t : PathP (_. Nat) Lib.Base.v zero := <i> zero\n' > "$mr/proj/ClientV1.fj"
expect_code 0 "" "modules spread over two roots resolve" -- check --json --root "$mr/a" --root "$mr/c" "$mr/proj/Client.fj"
expect_code 1 MISSING_MODULE "a module no root offers" -- check --json --root "$mr/a" --root "$mr/e" "$mr/proj/Client.fj"
expect_code 1 AMBIGUOUS_MODULE "two roots offering Lib.Base" -- check --json --root "$mr/a" --root "$mr/b" "$mr/proj/Client.fj"
grep -q "$mr/a/Lib/Base.fj" "$mr/last.err" && grep -q "$mr/b/Lib/Base.fj" "$mr/last.err" \
  || fail "AMBIGUOUS_MODULE must name both files: $(cat "$mr/last.err")"
expect_code 1 AMBIGUOUS_MODULE "the refusal does not depend on flag order" -- check --json --root "$mr/b" --root "$mr/a" "$mr/proj/Client.fj"
expect_code 0 "" "--v1-strict resolves over two roots" -- check --v1-strict --json --root "$mr/a" --root "$mr/c" "$mr/proj/ClientV1.fj"
expect_code 1 AMBIGUOUS_MODULE "--v1-strict refuses the same ambiguity" -- check --v1-strict --json --root "$mr/a" --root "$mr/b" "$mr/proj/ClientV1.fj"
expect_code 1 AMBIGUOUS_MODULE "extract refuses the same ambiguity" -- extract --json --root "$mr/a" --root "$mr/b" "$mr/proj/Client.fj" --entry Lib.Base.v
expect_code 0 "" "one directory twice (once through a symlink) plus a decoy is not ambiguous" -- check --json --root "$mr/a" --root "$mr/a-link" --root "$mr/decoy" --root "$mr/c" "$mr/proj/Client.fj"
expect_code 0 "" "a same-named file that declares another module is not taken for Lib.Base" -- check --json --root "$mr/decoy" --root "$mr/a" --root "$mr/c" "$mr/proj/Client.fj"
expect_code 1 AMBIGUOUS_MODULE "a decoy root does not hide a real ambiguity" -- check --json --root "$mr/decoy" --root "$mr/a" --root "$mr/b" "$mr/proj/Client.fj"
rc_cwd_mr=0
(cd "$mr/cwd" && "$feijoa_bin" check --json --root "$mr/e" --root "$mr/c" "$mr/proj/Client.fj" > /dev/null 2> "$mr/cwd.err") || rc_cwd_mr=$?
[[ "$rc_cwd_mr" -eq 1 ]] && grep -q '"code":"MISSING_MODULE"' "$mr/cwd.err" \
  || fail "with several roots the working directory must still not be searched (exit $rc_cwd_mr)"
# A copy whose header cannot be read still counts as an offer, so a broken file in one root is
# never passed over silently for another root's copy.
printf 'this is not a module header\n' > "$mr/decoy/Base.fj"
expect_code 1 AMBIGUOUS_MODULE "a headerless copy in one root makes the import ambiguous" -- check --json --root "$mr/decoy" --root "$mr/a" --root "$mr/c" "$mr/proj/Client.fj"
# With no root's offer, the checked file's directory is asked before any root's same-named file for
# another module is taken (PR #1 review: the decoy's Base.fj shadowed proj2/Lib/Base.fj).
mkdir -p "$mr/proj2/Lib" "$mr/proj3" "$mr/decoy2"
printf 'module Other.Base\n\ndef v : Nat := succ (succ zero)\n' > "$mr/decoy2/Base.fj"
cp "$mr/a/Lib/Base.fj" "$mr/proj2/Lib/Base.fj"
printf 'module ClientB\n\nimport Lib.Base\n\ntheorem t : Lib.Base.v = zero := <i> zero\n' > "$mr/proj2/ClientB.fj"
cp "$mr/proj2/ClientB.fj" "$mr/proj3/ClientB.fj"
expect_code 0 "" "a root's decoy does not hide the module beside the checked file" -- check --json --root "$mr/decoy2" "$mr/proj2/ClientB.fj"
expect_code 0 "" "the same with a second root that has no offer" -- check --json --root "$mr/decoy2" --root "$mr/e" "$mr/proj2/ClientB.fj"
expect_code 1 MODULE_NAME_MISMATCH "with no offer anywhere the decoy is still reported" -- check --json --root "$mr/decoy2" "$mr/proj3/ClientB.fj"
# The language server starts on roots that offer one module twice, accepts a file that does not
# import the ambiguous module with an empty diagnostic list, and reports `AMBIGUOUS_MODULE` on a
# file whose imports reach it — matching batch `feijoa check` (#221).
printf 'module Unimported\n\ndef z : Nat := zero\n' > "$mr/proj/Unimported.fj"
expect_code 0 "" "batch accepts a file that does not import Lib.Base" -- check --json --root "$mr/a" --root "$mr/b" "$mr/proj/Unimported.fj"
rc_lsp=0; "$feijoa_bin" lsp --root "$mr/a" --root "$mr/b" < /dev/null > /dev/null 2> "$mr/lsp.err" || rc_lsp=$?
[[ "$rc_lsp" -eq 0 ]] && ! grep -q 'AMBIGUOUS_MODULE' "$mr/lsp.err" \
  || fail "feijoa lsp must start cleanly even when two roots offer an unimported module (#221, exit $rc_lsp): $(cat "$mr/lsp.err")"
python3 - "$feijoa_bin" "$mr/a" "$mr/b" "$mr/proj/Unimported.fj" "$mr/proj/Client.fj" <<'PY' || fail "feijoa lsp must accept Unimported.fj with empty diagnostics and diagnose Client.fj with AMBIGUOUS_MODULE (#221)"
import sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary, r1, r2, unimp, client = sys.argv[1:6]
s = FeijoaLspSession(root_dir=r1, extra_roots=[r2], feijoa_bin=binary)
try:
    r_ok = s.check(unimp)
    assert r_ok["ok"] and r_ok["diagnostics"] == [], r_ok
    r_amb = s.check(client)
    assert not r_amb["ok"], r_amb
    codes = [d.get("code") for d in r_amb["diagnostics"]]
    assert "AMBIGUOUS_MODULE" in codes, r_amb
finally:
    s.close()
PY
rc_lsp_ok=0; "$feijoa_bin" lsp --root "$mr/a" --root "$mr/c" < /dev/null > /dev/null 2> "$mr/lsp-ok.err" || rc_lsp_ok=$?
[[ "$rc_lsp_ok" -eq 0 ]] && ! grep -q 'AMBIGUOUS_MODULE' "$mr/lsp-ok.err" \
  || fail "feijoa lsp must start on disjoint roots (exit $rc_lsp_ok)"
# A header with spaces around its dots names the same module (`module Q . Dep` is `Q.Dep`), so two
# roots offering Q.Dep in the two spellings are ambiguous, in both flag orders and in the server
# (PR #1 review: the quick header reader stopped at the first space).
mkdir -p "$mr/sp1/Q" "$mr/sp2/Q" "$mr/sp3/Q" "$mr/sp4/archive"
printf 'module Q . Dep\n\ndef v : Nat := zero\n' > "$mr/sp1/Q/Dep.fj"
printf 'module Q.Dep\n\ndef v : Nat := succ zero\n' > "$mr/sp2/Q/Dep.fj"
printf 'module SpClient\n\nimport Q.Dep\n\ntheorem t : Q.Dep.v = zero := <i> zero\n' > "$mr/proj/SpClient.fj"
expect_code 1 AMBIGUOUS_MODULE "a spaced header and a compact one for Q.Dep" -- check --json --root "$mr/sp1" --root "$mr/sp2" "$mr/proj/SpClient.fj"
expect_code 1 AMBIGUOUS_MODULE "the same in the other flag order" -- check --json --root "$mr/sp2" --root "$mr/sp1" "$mr/proj/SpClient.fj"
python3 - "$feijoa_bin" "$mr/sp1" "$mr/sp2" "$mr/proj/Unimported.fj" "$mr/proj/SpClient.fj" <<'PY' || fail "feijoa lsp must report AMBIGUOUS_MODULE on spaced vs compact Q.Dep when imported and accept Unimported.fj (#221)"
import sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary, r1, r2, unimp, sp_client = sys.argv[1:6]
s = FeijoaLspSession(root_dir=r1, extra_roots=[r2], feijoa_bin=binary)
try:
    r_ok = s.check(unimp)
    assert r_ok["ok"] and r_ok["diagnostics"] == [], r_ok
    r_amb = s.check(sp_client)
    assert not r_amb["ok"] and any(d.get("code") == "AMBIGUOUS_MODULE" for d in r_amb["diagnostics"]), r_amb
finally:
    s.close()
PY
# A root's file at a path batch never loads for the module (archive/Old.fj declaring Q.Dep) is not an
# offer: batch uses the other root's Q/Dep.fj, and the server must start and use it too (PR #1 review).
cp "$mr/sp1/Q/Dep.fj" "$mr/sp3/Q/Dep.fj"
printf 'module Q.Dep\n\ndef v : Nat := succ zero\n' > "$mr/sp4/archive/Old.fj"
expect_code 0 "" "a stray copy outside the candidate paths is not an offer" -- check --json --root "$mr/sp3" --root "$mr/sp4" "$mr/proj/SpClient.fj"
python3 - "$feijoa_bin" "$mr/sp3" "$mr/sp4" "$mr/proj/SpClient.fj" <<'PY' || fail "feijoa lsp must use the root's candidate file, not a stray copy elsewhere in another root"
import sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary, r1, r2, client = sys.argv[1:5]
s = FeijoaLspSession(root_dir=r1, extra_roots=[r2], feijoa_bin=binary)
try:
    r = s.check(client)
    assert r["ok"], r
finally:
    s.close()
PY
# A root's candidate file without a header is an offer in batch (`mayProvide`), so it conflicts with
# another root's Q.Dep instead of being passed over; the server must diagnose an importing client too.
mkdir -p "$mr/sp5/Q"
printf 'def v : Nat := zero\n' > "$mr/sp5/Q/Dep.fj"
expect_code 1 AMBIGUOUS_MODULE "a headerless candidate and a real Q.Dep" -- check --json --root "$mr/sp5" --root "$mr/sp2" "$mr/proj/SpClient.fj"
python3 - "$feijoa_bin" "$mr/sp5" "$mr/sp2" "$mr/proj/Unimported.fj" "$mr/proj/SpClient.fj" <<'PY' || fail "feijoa lsp must report AMBIGUOUS_MODULE on a headerless candidate against another root's module when imported (#221)"
import sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary, r1, r2, unimp, sp_client = sys.argv[1:6]
s = FeijoaLspSession(root_dir=r1, extra_roots=[r2], feijoa_bin=binary)
try:
    r_ok = s.check(unimp)
    assert r_ok["ok"] and r_ok["diagnostics"] == [], r_ok
    r_amb = s.check(sp_client)
    assert not r_amb["ok"] and any(d.get("code") == "AMBIGUOUS_MODULE" for d in r_amb["diagnostics"]), r_amb
finally:
    s.close()
PY
# A `--` comment right after `module` is still a header (`module--note`, the name on the next line):
# such a file declaring Other.Base is no offer of Lib.Base, so there is no conflict (PR #1 re-review).
mkdir -p "$mr/cm1" "$mr/cm2/Lib"
printf 'module--note\nOther.Base\n\ndef x : Nat := zero\n' > "$mr/cm1/Base.fj"
printf 'module Lib.Base\n\ndef y : Nat := zero\n' > "$mr/cm2/Lib/Base.fj"
printf 'module CmClient\n\nimport Lib.Base\n\ndef z : Nat := Lib.Base.y\n' > "$mr/proj/CmClient.fj"
expect_code 0 "" "a comment right after 'module' in another root's Base.fj" -- check --json --root "$mr/cm1" --root "$mr/cm2" "$mr/proj/CmClient.fj"
rc_cm=0; "$feijoa_bin" lsp --root "$mr/cm1" --root "$mr/cm2" < /dev/null > /dev/null 2> "$mr/lsp-cm.err" || rc_cm=$?
[[ "$rc_cm" -eq 0 ]] || fail "feijoa lsp must start when one root's file has a comment after 'module' (exit $rc_cm): $(cat "$mr/lsp-cm.err")"
# A file at a path batch never loads for its module is not in the server's index either: batch reports
# MISSING_MODULE for `import Q.Dep` with only archive/Old.fj, and so must the agent tools (PR #1 re-review).
mkdir -p "$mr/nc/archive" "$mr/ncw"
printf 'module Q.Dep\n\ndef v : Nat := zero\n' > "$mr/nc/archive/Old.fj"
printf 'module NcClient\n\nimport Q.Dep\n\ndef w : Nat := Q.Dep.v\n' > "$mr/ncw/NcClient.fj"
expect_code 1 MISSING_MODULE "a module only at a non-candidate path" -- check --json --root "$mr/nc" "$mr/ncw/NcClient.fj"
python3 - "$feijoa_bin" "$mr/nc" "$mr/ncw" <<'PY' || fail "the agent tools must report a module only at a non-candidate path as missing, as batch does"
import sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary, root, work = sys.argv[1:4]
s = FeijoaLspSession(root_dir=root, fallback_dir=work, feijoa_bin=binary)
try:
    r = s.check(work + "/NcClient.fj")
    assert not r["ok"] and any(d.get("code") == "MISSING_MODULE" for d in r["diagnostics"]), r
finally:
    s.close()
PY
# An open document at another path never stands in for a root's module (PR #1 re-review).
python3 tests/lsp_open_doc_precedence.py "$feijoa_bin" > "$mr/open-doc.txt" 2>&1 \
  || fail "an open document replaced a module that a --root offers: $(cat "$mr/open-doc.txt")"
# A directory the server scans after startup never replaces a root's module (PR #1 self-review).
python3 tests/lsp_root_precedence.py "$feijoa_bin" > "$mr/precedence.txt" 2>&1 \
  || fail "an opened document's directory replaced a module that a --root offers: $(cat "$mr/precedence.txt")"
# One directory named twice (once through a symlink) is one root, even when it has a duplicate
# inside: that keeps the single-root behaviour instead of a cross-root refusal (PR #1 review).
mkdir -p "$mr/dupA/Sub"
printf 'module Dup.X\n\ndef v : Nat := zero\n' > "$mr/dupA/X.fj"
cp "$mr/dupA/X.fj" "$mr/dupA/Sub/X.fj"
ln -s "$mr/dupA" "$mr/dupA-link"
rc_one=0; "$feijoa_bin" lsp --root "$mr/dupA" < /dev/null > /dev/null 2> "$mr/lsp-one.err" || rc_one=$?
rc_two=0; "$feijoa_bin" lsp --root "$mr/dupA" --root "$mr/dupA-link" < /dev/null > /dev/null 2> "$mr/lsp-two.err" || rc_two=$?
[[ "$rc_two" -eq "$rc_one" ]] && ! grep -q 'AMBIGUOUS_MODULE' "$mr/lsp-two.err" \
  || fail "a root named twice through a symlink must behave as one root (exit $rc_two vs $rc_one): $(cat "$mr/lsp-two.err")"

echo "  -> [D17] Higher-path substitution probe checks fast, is fuel-independent (32 vs 8192), and rejects a corrupted goal"
mkdir -p "$scratch/d17/Probe"
cat > "$scratch/d17/Probe/PP.fj" <<'FJ'
module Probe.PP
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
FJ
cat > "$scratch/d17/Probe/PPBad.fj" <<'FJ'
module Probe.PPBad
def idpath.{u} {A : U u} {x : A} : Id A x x := idIn [0 = 0] (<i> x)
def concat.{u} {A : U u} {x y z : A} (p : Id A x y) (q : Id A y z) : Id A x z :=
  (idRec (w _. Pi (z0 : A) -> Id A w z0 -> Id A x z0) _ _
     (fun z0 q0 => idRec (v _. Id A x v) _ _ (@idpath.{u} A x) q0) p) z q
def concat_bad.{u} {A : U u} {x y : A} (p q : Id A x y) : Id (Id A x y) p q :=
  idpath
FJ
"$feijoa_bin" check --timeout-ms 1000 --json "$scratch/d17/Probe/PP.fj" > "$scratch/d17/pp.v2.json" 2> "$scratch/d17/pp.v2.err" \
  || fail "D17 two-path concat probe failed V2 check within 1s: $(cat "$scratch/d17/pp.v2.err")"
"$feijoa_bin" check --emit-v1 "$scratch/d17/Probe/PP.fj" > "$scratch/d17/PP.v1.fj" 2> "$scratch/d17/pp.emit.err" \
  || fail "D17 probe --emit-v1 failed: $(cat "$scratch/d17/pp.emit.err")"
"$feijoa_bin" check --v1-strict --timeout-ms 1000 --json "$scratch/d17/PP.v1.fj" > "$scratch/d17/pp.v1.json" 2> "$scratch/d17/pp.v1.err" \
  || fail "D17 two-path concat probe failed --v1-strict check within 1s: $(cat "$scratch/d17/pp.v1.err")"
rc_bad=0
"$feijoa_bin" check --timeout-ms 1000 --json "$scratch/d17/Probe/PPBad.fj" > "$scratch/d17/pp.bad.json" 2> "$scratch/d17/pp.bad.err" || rc_bad=$?
[[ "$rc_bad" -eq 1 ]] && grep -q '"code":"TYPE_MISMATCH"' "$scratch/d17/pp.bad.err" \
  || fail "D17 negative control must be rejected with TYPE_MISMATCH (rc=$rc_bad): $(cat "$scratch/d17/pp.bad.err")"
python3 - "$feijoa_bin" "$scratch/d17/PP.v1.fj" "$scratch/d17/pp.v2.json" "$scratch/d17/pp.v1.json" <<'PY' || fail "D17 probe verdict or fuel-independence check failed"
import json, subprocess, sys, time

feijoa, pp_v1, v2_json, v1_json = sys.argv[1:5]
d2, d1 = json.load(open(v2_json)), json.load(open(v1_json))
assert d2["status"] == "ok" and d1["status"] == "ok", (d2, d1)
assert len(d2["declarations"]) == 3 and len(d1["declarations"]) == 3, (d2, d1)
assert all(d["assumptions"] == [] for d in d2["declarations"]), d2
assert all(d["assumptions"] == [] for d in d1["declarations"]), d1

def best_of_3(fuel):
    times = []
    for _ in range(3):
        t0 = time.perf_counter()
        r = subprocess.run([feijoa, "check", "--v1-strict", "--fuel", str(fuel), pp_v1],
                           capture_output=True, text=True)
        dt = time.perf_counter() - t0
        assert r.returncode == 0, (fuel, r.returncode, r.stderr)
        times.append(dt)
    return min(times)

t32 = best_of_3(32)
t8192 = best_of_3(8192)
assert t8192 < 1.0, f"D17 --fuel 8192 exceeded 1s: {t8192:.3f}s (t32={t32:.3f}s)"
assert t8192 <= 3.0 * t32 + 0.05, f"D17 check time grew with fuel: t32={t32:.3f}s, t8192={t8192:.3f}s"
PY

echo "  -> [Issue #23] Explicit --bin or FEIJOA_BIN fails closed naming the path instead of falling back"
missing_bin="$scratch/nonexistent/feijoa"
nonexec_bin="$scratch/not-exec-feijoa"
printf '#!/bin/sh\nexit 0\n' > "$nonexec_bin"
chmod -x "$nonexec_bin"
set +e
python3 tools/feijoa-lsp-ctl.py --bin "$missing_bin" check "$scratch/parity/Good.fj" > "$scratch/bin-missing.out" 2> "$scratch/bin-missing.err"
rc_bin_missing=$?
FEIJOA_BIN="$missing_bin" python3 tools/feijoa-lsp-ctl.py check "$scratch/parity/Good.fj" > "$scratch/env-missing.out" 2> "$scratch/env-missing.err"
rc_env_missing=$?
python3 tools/feijoa-lsp-ctl.py --bin "$nonexec_bin" check "$scratch/parity/Good.fj" > "$scratch/bin-nonexec.out" 2> "$scratch/bin-nonexec.err"
rc_bin_nonexec=$?
python3 tools/feijoa-lsp-ctl.py --bin "" check "$scratch/parity/Good.fj" > "$scratch/bin-empty.out" 2> "$scratch/bin-empty.err"
rc_bin_empty=$?
set -e
[[ "$rc_bin_missing" -eq 2 ]] && grep -qF "$missing_bin" "$scratch/bin-missing.err" \
  || fail "--bin missing path must fail with exit 2 naming the path (rc=$rc_bin_missing): $(cat "$scratch/bin-missing.err")"
[[ "$rc_env_missing" -eq 2 ]] && grep -qF "$missing_bin" "$scratch/env-missing.err" \
  || fail "FEIJOA_BIN missing path must fail with exit 2 naming the path (rc=$rc_env_missing): $(cat "$scratch/env-missing.err")"
[[ "$rc_bin_nonexec" -eq 2 ]] && grep -qF "$nonexec_bin" "$scratch/bin-nonexec.err" \
  || fail "--bin non-executable file must fail with exit 2 naming the path (rc=$rc_bin_nonexec): $(cat "$scratch/bin-nonexec.err")"
[[ "$rc_bin_empty" -eq 2 ]] \
  || fail "--bin empty string must fail closed with exit 2 (rc=$rc_bin_empty): $(cat "$scratch/bin-empty.err")"
# Explicit valid --bin overrides a broken FEIJOA_BIN.
FEIJOA_BIN="$missing_bin" python3 - "$feijoa_bin" <<'PY' || fail "valid explicit --bin must take precedence over broken FEIJOA_BIN"
import os, sys
sys.path.insert(0, "tools")
import feijoa_lsp_client as c
got = c.find_feijoa_binary(sys.argv[1])
assert got == os.path.abspath(sys.argv[1]), got
PY

echo "  -> [Issues #24 & #25] LSP percent-encodes file:// URIs (space, é, %41) and ignores words inside -- comments"
uri_dir="$scratch/sp ace é/pct%41x"
mkdir -p "$uri_dir/root/Lib" "$uri_dir/proj"
printf 'module Lib.Base\n\ndef v : Nat := zero\n' > "$uri_dir/root/Lib/Base.fj"
cat > "$uri_dir/proj/Client.fj" <<'FJ'
module Client

import Lib.Base

-- note: Lib.Base.v is documented here
def w : Nat := Lib.Base.v
FJ
python3 - "$feijoa_bin" "$uri_dir/root" "$uri_dir/proj/Client.fj" "$uri_dir/root/Lib/Base.fj" <<'PY' || fail "LSP URI percent-encoding or comment exclusion failed"
import pathlib, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

binary, root_dir, client_file, base_file = sys.argv[1:5]
expected_uri = pathlib.Path(base_file).resolve().as_uri()
s = FeijoaLspSession(root_dir=root_dir, fallback_dir=str(pathlib.Path(client_file).parent), feijoa_bin=binary)
try:
    chk = s.check(client_file)
    assert chk["ok"], chk
    # Issue #24: go-to-definition on `Lib.Base.v` (1-based line 6, col 25) returns RFC 3986 URI == Path.as_uri()
    defn = s.definition(client_file, 6, 25)
    loc = defn.get("location")
    assert loc is not None and loc.get("uri") == expected_uri, (defn, expected_uri)
    assert loc.get("file") == str(pathlib.Path(base_file).resolve()), (loc, base_file)
    hov_code = s.hover(client_file, 6, 25)
    assert hov_code.get("markdown") and "Lib.Base.v" in hov_code["markdown"], hov_code
    # Issue #25: hover and definition on `Lib.Base.v` inside `--` comment (1-based line 5, col 18) return None
    hov_cmt = s.hover(client_file, 5, 18)
    def_cmt = s.definition(client_file, 5, 18)
    assert hov_cmt.get("markdown") is None, f"expected no hover inside -- comment, got {hov_cmt}"
    assert def_cmt.get("location") is None, f"expected no definition inside -- comment, got {def_cmt}"
finally:
    s.close()
PY

echo "  -> [D16] Kernel normalizes β/projection/δ redexes inside cPi domains & codomains (V2 + --v1-strict + negative control)"
d16_dir="$scratch/d16"
mkdir -p "$d16_dir"
cat > "$d16_dir/Pos.fj" <<'FJ'
module D16Pos

theorem beta_dom :
    PathP (_. U 0)
      (cPi (_ : (fun (A : U 0) => A) (cUnit 0)) -> cEmpty 0)
      (cPi (_ : cUnit 0) -> cEmpty 0) :=
  <i> (cPi (_ : cUnit 0) -> cEmpty 0)

def g : Pi (P : Sigma (A : U 0) * Unit) -> U 0 :=
  fun (P : Sigma (A : U 0) * Unit) => cPi (_ : fst P) -> cEmpty 0

theorem fst_dom :
    PathP (_. U 0)
      (g (cUnit 0, tt))
      (cPi (_ : cUnit 0) -> cEmpty 0) :=
  <i> (cPi (_ : cUnit 0) -> cEmpty 0)

theorem nested_dom_cod :
    PathP (_. U 0)
      (cPi (_ : (fun (A : U 0) => A) (cPi (_ : cBool 0) -> cNat 0)) ->
        (fun (B : U 0) => B) (cEmpty 0))
      (cPi (_ : cPi (_ : cBool 0) -> cNat 0) -> cEmpty 0) :=
  <i> (cPi (_ : cPi (_ : cBool 0) -> cNat 0) -> cEmpty 0)
FJ
cat > "$d16_dir/Neg.fj" <<'FJ'
module D16Neg

theorem bad :
    PathP (_. U 0)
      (cPi (_ : (fun (A : U 0) => A) (cNat 0)) -> cEmpty 0)
      (cPi (_ : cUnit 0) -> cEmpty 0) :=
  <i> (cPi (_ : cUnit 0) -> cEmpty 0)
FJ
"$feijoa_bin" check --json "$d16_dir/Pos.fj" > "$d16_dir/pos.v2.json" 2> "$d16_dir/pos.v2.err" \
  || fail "D16 positive file failed V2 check: $(cat "$d16_dir/pos.v2.err")"
"$feijoa_bin" check --v1-strict --json "$d16_dir/Pos.fj" > "$d16_dir/pos.v1.json" 2> "$d16_dir/pos.v1.err" \
  || fail "D16 positive file failed --v1-strict check: $(cat "$d16_dir/pos.v1.err")"
rc_d16_v2=0
"$feijoa_bin" check --json "$d16_dir/Neg.fj" > /dev/null 2> "$d16_dir/neg.v2.err" || rc_d16_v2=$?
[[ "$rc_d16_v2" -eq 1 ]] && grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$d16_dir/neg.v2.err" \
  || fail "D16 negative control must fail V2 with PATH_BOUNDARY_MISMATCH (rc=$rc_d16_v2): $(cat "$d16_dir/neg.v2.err")"
rc_d16_v1=0
"$feijoa_bin" check --v1-strict --json "$d16_dir/Neg.fj" > /dev/null 2> "$d16_dir/neg.v1.err" || rc_d16_v1=$?
[[ "$rc_d16_v1" -eq 1 ]] && grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$d16_dir/neg.v1.err" \
  || fail "D16 negative control must fail --v1-strict with PATH_BOUNDARY_MISMATCH (rc=$rc_d16_v1): $(cat "$d16_dir/neg.v1.err")"

echo "  -> [D18] Nested transparent mismatch (wrap^30) rejects well under 1s in V2 and --v1-strict (no exponential blowup)"
d18_dir="$scratch/d18"
mkdir -p "$d18_dir"
python3 - "$feijoa_bin" "$d18_dir" <<'PY' || fail "D18 nested transparent mismatch regression failed"
import json, pathlib, subprocess, sys, time

feijoa, out_dir = sys.argv[1], pathlib.Path(sys.argv[2])

def nest(k, base):
    s = base
    for _ in range(k):
        s = f"(wrap {s})"
    return s

k = 30
bad_fj = out_dir / "Bad.fj"
good_fj = out_dir / "Good.fj"
bad_fj.write_text(
    "module D18Bad\n\n"
    "def wrap : Pi (x : Nat) -> Nat := fun (x : Nat) => succ x\n"
    f"theorem bad : Pi (q : PathP (_. Nat) {nest(k, 'zero')} {nest(k, '(succ zero)')}) ->\n"
    f"    PathP (_. Nat) {nest(k, 'zero')} {nest(k, 'zero')} :=\n"
    f"  fun (q : PathP (_. Nat) {nest(k, 'zero')} {nest(k, '(succ zero)')}) => q\n"
)
good_fj.write_text(
    "module D18Good\n\n"
    "def wrap : Pi (x : Nat) -> Nat := fun (x : Nat) => succ x\n"
    f"theorem good : Pi (q : PathP (_. Nat) {nest(k, 'zero')} {nest(k, 'zero')}) ->\n"
    f"    PathP (_. Nat) {nest(k, 'zero')} {nest(k, 'zero')} :=\n"
    f"  fun (q : PathP (_. Nat) {nest(k, 'zero')} {nest(k, 'zero')}) => q\n"
)

for mode_args in ([], ["--v1-strict"]):
    t0 = time.perf_counter()
    r = subprocess.run(
        [feijoa, "check", *mode_args, "--timeout-ms", "1000", "--json", str(bad_fj)],
        capture_output=True, text=True,
    )
    dt = time.perf_counter() - t0
    assert r.returncode == 1, (mode_args, r.returncode, r.stderr)
    err = json.loads(r.stderr)
    assert err.get("code") == "TYPE_MISMATCH", (mode_args, err)
    assert dt < 1.0, (mode_args, dt)

    t0 = time.perf_counter()
    rg = subprocess.run(
        [feijoa, "check", *mode_args, "--timeout-ms", "1000", "--json", str(good_fj)],
        capture_output=True, text=True,
    )
    dtg = time.perf_counter() - t0
    assert rg.returncode == 0, (mode_args, rg.returncode, rg.stderr)
    assert dtg < 1.0, (mode_args, dtg)
PY

echo "  -> [Issue #21] V2 elaborator respects --fuel, reports OUT_OF_FUEL (exit 3) on exhaustion, and handles >128 colliding globals"
i21_dir="$scratch/issue21"
mkdir -p "$i21_dir"
python3 - "$feijoa_bin" "$i21_dir" <<'PY' || fail "Issue #21 V2 budget scaling regression failed"
import json, pathlib, subprocess, sys

feijoa, out_dir = sys.argv[1], pathlib.Path(sys.argv[2])

def write_alias_chain(path: pathlib.Path, mod_name: str, depth: int):
    lines = [
        f"module {mod_name}",
        "",
        "def a0 : U 0 := Nat -> Nat",
    ]
    for i in range(1, depth + 1):
        lines.append(f"def a{i} : U 0 := a{i - 1}")
    lines.append(f"def f (x : El a{depth}) : Nat := x zero")
    path.write_text("\n".join(lines) + "\n")

p14 = out_dir / "P14.fj"
write_alias_chain(p14, "P14", 14)

# 1. Default fuel (1024) succeeds on P14 (previously failed at fixed eWhnf 16 with EXPECTED_PI).
r_def = subprocess.run([feijoa, "check", "--json", str(p14)], capture_output=True, text=True)
assert r_def.returncode == 0, ("P14 default fuel", r_def.returncode, r_def.stderr)

# 2. Small --fuel 10 exhausts budget with exit 3 OUT_OF_FUEL (never a misleading EXPECTED_PI).
r_low = subprocess.run([feijoa, "check", "--fuel", "10", "--json", str(p14)], capture_output=True, text=True)
assert r_low.returncode == 3, ("P14 low fuel exit code", r_low.returncode, r_low.stderr)
err_low = json.loads(r_low.stderr)
assert err_low.get("code") == "OUT_OF_FUEL", ("P14 low fuel code", err_low)
assert err_low.get("stage") == "elab", ("P14 low fuel stage", err_low)

# 3. Raising --fuel to 32 resolves P14 cleanly.
r_hi = subprocess.run([feijoa, "check", "--fuel", "32", "--json", str(p14)], capture_output=True, text=True)
assert r_hi.returncode == 0, ("P14 raised fuel", r_hi.returncode, r_hi.stderr)

# 4. Deeper chain P30 fails with exit 3 OUT_OF_FUEL at --fuel 20 and passes at --fuel 64.
p30 = out_dir / "P30.fj"
write_alias_chain(p30, "P30", 30)
r30_low = subprocess.run([feijoa, "check", "--fuel", "20", "--json", str(p30)], capture_output=True, text=True)
assert r30_low.returncode == 3, ("P30 low fuel exit code", r30_low.returncode, r30_low.stderr)
err30_low = json.loads(r30_low.stderr)
assert err30_low.get("code") == "OUT_OF_FUEL", ("P30 low fuel code", err30_low)

r30_hi = subprocess.run([feijoa, "check", "--fuel", "64", "--json", str(p30)], capture_output=True, text=True)
assert r30_hi.returncode == 0, ("P30 raised fuel", r30_hi.returncode, r30_hi.stderr)

# 5. --fuel 0 fails cleanly with exit 3 OUT_OF_FUEL.
r_zero = subprocess.run([feijoa, "check", "--fuel", "0", "--json", str(p14)], capture_output=True, text=True)
assert r_zero.returncode == 3, ("P14 zero fuel exit code", r_zero.returncode, r_zero.stderr)
err_zero = json.loads(r_zero.stderr)
assert err_zero.get("code") == "OUT_OF_FUEL", ("P14 zero fuel code", err_zero)

# 6. >128 colliding _w0.._w128 globals with wildcard lambda (Issue #21 item 2).
w128 = out_dir / "W128.fj"
wlines = ["module W128", ""] + [f"def _w{i} : Nat := zero" for i in range(129)] + [
    "def useLast : Nat -> Nat := fun _ => _w128"
]
w128.write_text("\n".join(wlines) + "\n")
rw = subprocess.run([feijoa, "check", "--json", str(w128)], capture_output=True, text=True)
assert rw.returncode == 0, ("W128 check", rw.returncode, rw.stderr)
PY

echo "  -> [Issue #30] Unified import resolution: LSP/batch parity on all 3 former differences + feijoa resolve"
u30="$scratch/u30"
mkdir -p "$u30/dirA" "$u30/dirB" "$u30/root_hdrless/Q" "$u30/root_decoy" "$u30/root_a/Q" "$u30/root_b/Q" "$u30/work_hdrless" "$u30/work_decoy"
printf 'module Helper\n\ndef val : Nat := zero\n' > "$u30/dirA/Helper.fj"
printf 'module ClientA\n\nimport Helper\n\ndef x : Nat := Helper.val\n' > "$u30/dirA/ClientA.fj"
printf 'module ClientB\n\nimport Helper\n\ndef y : Nat := Helper.val\n' > "$u30/dirB/ClientB.fj"
printf 'def broken_no_header : Nat := zero\n' > "$u30/root_hdrless/Q/Broken.fj"
printf 'module UseBroken\n\nimport Q.Broken\n\ndef z : Nat := zero\n' > "$u30/work_hdrless/UseBroken.fj"
printf 'module Other.Base\n\ndef v : Nat := zero\n' > "$u30/root_decoy/Base.fj"
printf 'module UseDecoy\n\nimport Lib.Base\n\ndef z : Nat := zero\n' > "$u30/work_decoy/UseDecoy.fj"
printf 'module Q.Dep\n\ndef v : Nat := zero\n' > "$u30/root_a/Q/Dep.fj"
printf 'module Q.Dep\n\ndef v : Nat := succ zero\n' > "$u30/root_b/Q/Dep.fj"

# Difference 1: batch rejects dirB/ClientB with MISSING_MODULE; LSP must too even after opening dirA/Helper + dirA/ClientA.
expect_code 1 MISSING_MODULE "Issue #30 diff 1 batch baseline" -- check --json "$u30/dirB/ClientB.fj"
# Difference 2: batch reports parse error on headerless root candidate Q/Broken.fj (NOT MISSING_MODULE).
expect_code 1 SYNTAX_ERROR "Issue #30 diff 2 batch baseline" -- check --json --root "$u30/root_hdrless" "$u30/work_hdrless/UseBroken.fj"
# Difference 3: batch reports MODULE_NAME_MISMATCH on root decoy Base.fj (NOT MISSING_MODULE).
expect_code 1 MODULE_NAME_MISMATCH "Issue #30 diff 3 batch baseline" -- check --json --root "$u30/root_decoy" "$u30/work_decoy/UseDecoy.fj"

python3 - "$feijoa_bin" "$u30" <<'PY' || fail "Issue #30 LSP/batch parity or feijoa resolve failed"
import json, pathlib, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, u30_str = sys.argv[1], sys.argv[2]
u30 = pathlib.Path(u30_str)

# 1. Former difference #1 eliminated: Helper beside dirA/ClientA MUST NOT leak to dirB/ClientB in one LSP session.
empty_root = u30 / "empty_root"
empty_root.mkdir()
s1 = FeijoaLspSession(root_dir=empty_root, feijoa_bin=feijoa)
try:
    r_helper = s1.check(str(u30 / "dirA" / "Helper.fj"))
    assert r_helper["ok"], ("Helper.fj", r_helper)
    r_a = s1.check(str(u30 / "dirA" / "ClientA.fj"))
    assert r_a["ok"], ("ClientA.fj", r_a)
    r_b = s1.check(str(u30 / "dirB" / "ClientB.fj"))
    assert not r_b["ok"], ("ClientB.fj must fail", r_b)
    codes_b = [d.get("code") for d in r_b["diagnostics"]]
    assert "MISSING_MODULE" in codes_b, ("ClientB must get MISSING_MODULE, not dirA's Helper", r_b)
finally:
    s1.close()

# 2. Former difference #2 eliminated: headerless root candidate Q/Broken.fj gives SYNTAX_ERROR in LSP (not MISSING_MODULE).
s2 = FeijoaLspSession(root_dir=u30 / "root_hdrless", feijoa_bin=feijoa)
try:
    r_brk = s2.check(str(u30 / "work_hdrless" / "UseBroken.fj"))
    assert not r_brk["ok"], ("UseBroken must fail", r_brk)
    codes_brk = [d.get("code") for d in r_brk["diagnostics"]]
    assert "SYNTAX_ERROR" in codes_brk, ("UseBroken must report SYNTAX_ERROR like batch", r_brk)
finally:
    s2.close()

# 3. Former difference #3 eliminated: wrong-header root decoy Base.fj gives MODULE_NAME_MISMATCH in LSP (not MISSING_MODULE).
s3 = FeijoaLspSession(root_dir=u30 / "root_decoy", feijoa_bin=feijoa)
try:
    r_dec = s3.check(str(u30 / "work_decoy" / "UseDecoy.fj"))
    assert not r_dec["ok"], ("UseDecoy must fail", r_dec)
    codes_dec = [d.get("code") for d in r_dec["diagnostics"]]
    assert "MODULE_NAME_MISMATCH" in codes_dec, ("UseDecoy must report MODULE_NAME_MISMATCH like batch", r_dec)
finally:
    s3.close()

# 4. `feijoa resolve` CLI: offered, non_offer_fallback, missing, ambiguous, --defaults, and usage errors.
r_off = subprocess.run(
    [feijoa, "resolve", "--root", str(u30 / "root_a"), "--module", "Q.Dep", "--json"],
    capture_output=True, text=True,
)
assert r_off.returncode == 0, (r_off.returncode, r_off.stdout, r_off.stderr)
d_off = json.loads(r_off.stdout)
assert d_off["status"] == "offered" and d_off["path"].endswith("root_a/Q/Dep.fj") and d_off["readable"] is True, d_off

r_nof = subprocess.run(
    [feijoa, "resolve", "--root", str(u30 / "root_decoy"), "--module", "Lib.Base", "--json"],
    capture_output=True, text=True,
)
assert r_nof.returncode == 0, (r_nof.returncode, r_nof.stdout, r_nof.stderr)
d_nof = json.loads(r_nof.stdout)
assert d_nof["status"] == "non_offer_fallback" and d_nof["path"].endswith("root_decoy/Base.fj"), d_nof

r_miss = subprocess.run(
    [feijoa, "resolve", "--root", str(empty_root), "--module", "No.Such", "--json"],
    capture_output=True, text=True,
)
assert r_miss.returncode == 1, (r_miss.returncode, r_miss.stdout, r_miss.stderr)
d_miss = json.loads(r_miss.stdout)
assert d_miss["status"] == "missing", d_miss

r_amb = subprocess.run(
    [feijoa, "resolve", "--root", str(u30 / "root_a"), "--root", str(u30 / "root_b"), "--module", "Q.Dep", "--json"],
    capture_output=True, text=True,
)
assert r_amb.returncode == 1, (r_amb.returncode, r_amb.stdout, r_amb.stderr)
d_amb = json.loads(r_amb.stderr)
assert d_amb.get("code") == "AMBIGUOUS_MODULE", d_amb

r_def = subprocess.run(
    [feijoa, "resolve", "--defaults", "--file", "examples/v2/NatList.fj", "--json"],
    capture_output=True, text=True,
)
assert r_def.returncode == 0, (r_def.returncode, r_def.stdout, r_def.stderr)
d_def = json.loads(r_def.stdout)
assert d_def["roots"] == [str(pathlib.Path("lib").resolve())], d_def
assert d_def["fallbackDir"] == str(pathlib.Path("examples/v2").resolve()), d_def

r_bad = subprocess.run([feijoa, "resolve", "--defaults", "--module", "Q.Dep", "--json"], capture_output=True, text=True)
assert r_bad.returncode == 2 and json.loads(r_bad.stderr).get("code") == "USAGE_ERROR", (r_bad.returncode, r_bad.stderr)

# Issue #92: --module takes a module name as an `import` writes it, so `..`, a path or an empty
# segment is a usage error. `../Escaped` used to resolve to a file outside --root, with exit 0.
(u30 / "Escaped.fj").write_text("module Escaped\n\ndef x : Nat := zero\n")
for bad_mod in ["../Escaped", str(u30 / "Escaped"), "", ".Foo", "Foo.", "A/B", "Foo..Bar", "Foo bar", "Foo-1"]:
    r_inv = subprocess.run(
        [feijoa, "resolve", "--root", str(u30 / "root_a"), "--module", bad_mod, "--json"],
        capture_output=True, text=True,
    )
    assert r_inv.returncode == 2 and json.loads(r_inv.stderr).get("code") == "USAGE_ERROR", \
        (bad_mod, r_inv.returncode, r_inv.stdout, r_inv.stderr)
# A segment V2 reserves is still a name: `--v1-strict` imports `A.with`.
(u30 / "kw_root" / "A").mkdir(parents=True)
(u30 / "kw_root" / "A" / "with.fj").write_text("module A.with\n\ndef x : Nat := zero\n")
r_kw = subprocess.run(
    [feijoa, "resolve", "--root", str(u30 / "kw_root"), "--module", "A.with", "--json"],
    capture_output=True, text=True,
)
assert r_kw.returncode == 0 and json.loads(r_kw.stdout)["status"] == "offered", (r_kw.returncode, r_kw.stdout, r_kw.stderr)
PY

# ---------------------------------------------------------------------------
# [Issue #14] Literal-vs-unary differential test (check & extract parity)
# ---------------------------------------------------------------------------
echo "  -> [Issue #14] Literal-vs-unary differential test (add, mul, nat_pow, match, K, Tup type family)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Issue #14 literal-vs-unary differential test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d14 = pathlib.Path(scratch_str) / "issue14_diff"
d14.mkdir()

def unary(n: int) -> str:
    s = "zero"
    for _ in range(n):
        s = f"(succ {s})"
    return s

def render(template: str, nums: dict[str, int], use_lit: bool) -> str:
    out = template
    for k, v in nums.items():
        out = out.replace(f"{{{k}}}", str(v) if use_lit else unary(v))
    return out

SHARED_PRELUDE = """
import Foundations.Naturals

def K (n : Nat) : Nat := {7}
def constZero (n : Nat) : Nat :=
  match n with
  | zero => {0}
  | succ _ => {0}
  end
def pred1 (n : Nat) : Nat :=
  match n with
  | zero => {0}
  | succ k => k
  end
def Tup (n : Nat) : U 0 :=
  match n with
  | zero => cUnit 0
  | succ k => cSigma (_ : cNat 0) * Tup k
  end
"""

# (label, nums, decl_template, expected_ok, extract_entry_or_none)
CASES = [
    ("add_eq", {"a": 3, "b": 4, "c": 7},
     "theorem eq : Path Nat (add {a} {b}) {c} := <i> {c}\ndef run (u : Unit) : Nat := add {a} {b}",
     True, "run"),
    ("add_neq", {"a": 3, "b": 4, "c": 8},
     "theorem eq : Path Nat (add {a} {b}) {c} := <i> {c}",
     False, None),
    ("mul_eq", {"a": 3, "b": 4, "c": 12},
     "theorem eq : Path Nat (mul {a} {b}) {c} := <i> {c}\ndef run (u : Unit) : Nat := mul {a} {b}",
     True, "run"),
    ("mul_zero", {"a": 5, "b": 0},
     "theorem eq : Path Nat (mul {a} {b}) {b} := <i> {b}\ndef run (u : Unit) : Nat := mul {a} {b}",
     True, "run"),
    ("mul_neq", {"a": 3, "b": 4, "c": 11},
     "theorem eq : Path Nat (mul {a} {b}) {c} := <i> {c}",
     False, None),
    ("pow_eq", {"a": 2, "b": 4, "c": 16},
     "theorem eq : Path Nat (nat_pow {a} {b}) {c} := <i> {c}\ndef run (u : Unit) : Nat := nat_pow {a} {b}",
     True, "run"),
    ("pow_eq_mul", {"a": 2, "b": 4, "c": 4, "d": 4},
     "theorem eq : Path Nat (mul {c} {d}) (nat_pow {a} {b}) := <i> (mul {c} {d})",
     True, None),
    ("pow_neq", {"a": 2, "b": 3, "c": 9},
     "theorem eq : Path Nat (nat_pow {a} {b}) {c} := <i> {c}",
     False, None),
    ("match_constZero", {"a": 6, "z": 0},
     "theorem eq : Path Nat (constZero {a}) {z} := <i> {z}\ndef run (u : Unit) : Nat := constZero {a}",
     True, "run"),
    ("match_pred", {"a": 5, "b": 4},
     "theorem eq : Path Nat (pred1 {a}) {b} := <i> {b}\ndef run (u : Unit) : Nat := pred1 {a}",
     True, "run"),
    ("K_zero_eq", {"a": 0, "v": 7},
     "theorem eq : Path Nat (K {a}) {v} := <i> {v}\ndef run (u : Unit) : Nat := K {a}",
     True, "run"),
    ("K_five_eq", {"a": 5, "v": 7},
     "theorem eq : Path Nat (K {a}) {v} := <i> {v}\ndef run (u : Unit) : Nat := K {a}",
     True, "run"),
    ("K_neq", {"a": 0, "v": 6},
     "theorem eq : Path Nat (K {a}) {v} := <i> {v}",
     False, None),
    ("Tup_2_ok", {"n": 2, "a": 1, "b": 2},
     "def p : Tup {n} := ({a}, ({b}, tt))\ndef run (u : Unit) : Tup {n} := p",
     True, "run"),
    ("Tup_2_bad", {"n": 2, "a": 1},
     "def p : Tup {n} := ({a}, tt)",
     False, None),
    ("nested_arith", {"a": 2, "b": 3, "c": 1, "r": 9},
     "theorem eq : Path Nat (add (mul {a} {b}) (nat_pow {b} {c})) {r} := <i> {r}\ndef run (u : Unit) : Nat := add (mul {a} {b}) (nat_pow {b} {c})",
     True, "run"),
]

base_nums = {"0": 0, "7": 7}

def run_check(path: pathlib.Path):
    r = subprocess.run(
        [feijoa, "check", "--root", "lib", "--json", str(path)],
        capture_output=True, text=True,
    )
    if r.returncode == 0:
        d = json.loads(r.stdout)
        assert d["status"] == "ok", d
        return (0, "ok")
    d = json.loads(r.stderr)
    return (r.returncode, d.get("code"))

def run_extract(path: pathlib.Path, mod: str, entry: str, out_path: pathlib.Path):
    r = subprocess.run(
        [feijoa, "extract", "--root", "lib", "--verify", "--entry", f"{mod}.{entry}",
         str(path), "--output", str(out_path)],
        capture_output=True, text=True,
    )
    return r.returncode, r.stderr

for idx, (label, nums, body_tmpl, expected_ok, extract_entry) in enumerate(CASES):
    all_nums = {**base_nums, **nums}
    verdicts = {}
    ext_verdicts = {}
    for kind, use_lit in [("lit", True), ("unary", False)]:
        mod = f"Diff14_{idx}_{kind}"
        src = f"module {mod}\n" + render(SHARED_PRELUDE, all_nums, use_lit) + "\n" + render(body_tmpl, all_nums, use_lit) + "\n"
        fj = d14 / f"{mod}.fj"
        fj.write_text(src)
        verdicts[kind] = run_check(fj)
        if extract_entry is not None:
            out_lean = d14 / f"Verify_{mod}.lean"
            ext_verdicts[kind] = run_extract(fj, mod, extract_entry, out_lean)
    assert verdicts["lit"] == verdicts["unary"], (
        f"Case {label}: check verdict mismatch lit={verdicts['lit']} vs unary={verdicts['unary']}"
    )
    if expected_ok:
        assert verdicts["lit"] == (0, "ok"), f"Case {label}: expected ok, got {verdicts['lit']}"
    else:
        assert verdicts["lit"][0] == 1, f"Case {label}: expected rejection, got {verdicts['lit']}"
    if extract_entry is not None:
        assert ext_verdicts["lit"][0] == ext_verdicts["unary"][0] == 0, (
            f"Case {label}: extract verdict mismatch lit={ext_verdicts['lit']} vs unary={ext_verdicts['unary']}"
        )
PY

echo "  -> [Issue #35] Structural recursion diagnostics & top-level let above root match"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Issue #35 CLI diagnostic or root-let round-trip check failed"
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
d35 = scratch / "issue35"
d35.mkdir(parents=True, exist_ok=True)

# Positive round-trip: zeta-expanded and beta-shared top-level `let` above root recursive `match`.
pos = d35 / "RootLetOk.fj"
pos.write_text(
    "module RootLetOk\n"
    "def add (m n : Nat) : Nat := match n with | zero => m | succ k => succ (add m k) end\n"
    "def q (n : Nat) : Nat := let z := zero in match n with | zero => z | succ k => q k end\n"
    "def q2 (n : Nat) : Nat := let z := 1 in match n with | zero => z | succ k => add z (q2 k) end\n"
    "theorem t1 : q 3 = 0 := <i> 0\n"
    "theorem t2 : q2 2 = 3 := <i> 3\n"
)
r = subprocess.run([feijoa, "check", "--emit-v1", str(pos)], capture_output=True, text=True)
assert r.returncode == 0, (r.returncode, r.stderr)
v1 = d35 / "RootLetOk.v1.fj"
v1.write_text(r.stdout)
r_v1 = subprocess.run([feijoa, "check", "--v1-strict", "--json", str(v1)], capture_output=True, text=True)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep = json.loads(r_v1.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# Specific diagnostics for every blocked structural-recursion cause.
cases = [
    ("notAtBodyRoot", "NON_STRUCTURAL_RECURSION", "at the root",
     "module T\ndef h (n : Nat) : Nat := succ (match n with | zero => zero | succ k => h k end)\n"),
    ("patternShadowsParam", "NAME_CAPTURE", "shadows a parameter",
     "module T\ndef f (n m : Nat) : Nat := match n with | zero => m | succ m => f m m end\n"),
    ("implicitScrutinee", "NON_STRUCTURAL_RECURSION", "@f",
     "module T\ndef f {n : Nat} (m : Nat) : Nat := match n with | zero => m | succ k => f m end\n"),
    ("outerLetUsesScrutinee", "NON_STRUCTURAL_RECURSION", "mentions the matched variable",
     "module T\ndef q (n : Nat) : Nat := let z := n in match n with | zero => z | succ k => q k end\n"),
    ("outerLetShadows", "NAME_CAPTURE", "shadows a parameter",
     "module T\ndef q (n : Nat) : Nat := let n := zero in match n with | zero => zero | succ k => q k end\n"),
    ("scrutineeInMotive", "NON_STRUCTURAL_RECURSION", "return",
     "module T\ndef m (n : Nat) : Path Nat n n := match n return (x. Path Nat n x) with | zero => <i> zero | succ k => m k end\n"),
    ("binderShadowedInCall", "NAME_CAPTURE", "shadows a parameter",
     "module T\ndef s (n m : Nat) : Nat := match n with | zero => m | succ k => (fun (m : Nat) => s k m) zero end\n"),
    ("notPredecessor", "NON_STRUCTURAL_RECURSION", "immediate predecessor",
     "module T\ndef b (n : Nat) : Nat := match n with | zero => zero | succ k => b n end\n"),
]
p = d35 / "T.fj"
for label, exp_code, exp_sub, src in cases:
    p.write_text(src)
    r = subprocess.run([feijoa, "check", "--json", str(p)], capture_output=True, text=True)
    assert r.returncode == 1, (label, r.returncode, r.stderr)
    d = json.loads(r.stderr.strip().splitlines()[-1])
    assert d["code"] == exp_code, (label, d)
    assert exp_sub in d["message"], (label, d["message"])
PY

echo "  -> [D15] Trailing-parameter structural recursion round-trip, evalNatLit preservation, extraction & negative controls"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "D15 CLI round-trip, evalNatLit, extraction, or negative control failed"
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
d15 = scratch / "d15"
d15.mkdir(parents=True, exist_ok=True)

# 1. Positive round-trip (`--emit-v1` -> `--v1-strict`) + agreement with `Pi` workaround +
#    `evalNatLit` (`M10.0n`) preservation (`add 1500000 1 = 1500001` stays fast!).
pos = d15 / "D15Pos.fj"
pos.write_text(
    "module D15Pos\n"
    "def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n"
    "def accAdd (n m : Nat) : Nat := match n with | zero => m | succ k => accAdd k (succ m) end\n"
    "def accAddPi (n : Nat) : Nat -> Nat := match n with | zero => fun m => m | succ k => fun m => accAddPi k (succ m) end\n"
    "def revAcc.{u} {A : U u} (xs acc : List A) : List A :=\n"
    "  match xs with | nil => acc | cons h t => revAcc.{u} t (cons h acc) end\n"
    "theorem tFastLit : add 1500000 1 = 1500001 := <i> 1500001\n"
    "theorem tAcc : accAdd 3 4 = 7 := <i> 7\n"
    "theorem tEq (n m : Nat) : accAdd n m = accAddPi n m := <i> accAdd n m\n"
    "theorem tRev : revAcc.{0} (cons 1 (cons 2 nil)) nil = cons 2 (cons 1 nil) := <i> cons 2 (cons 1 nil)\n"
)
r = subprocess.run([feijoa, "check", "--emit-v1", str(pos)], capture_output=True, text=True)
assert r.returncode == 0, (r.returncode, r.stderr)
v1 = d15 / "D15Pos.v1.fj"
v1.write_text(r.stdout)
r_v1 = subprocess.run([feijoa, "check", "--v1-strict", "--json", str(v1)], capture_output=True, text=True)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep = json.loads(r_v1.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# 2. Verified extraction of a D15 varying-accumulator function.
ext_out = d15 / "VerifyD15Acc.lean"
r_ext = subprocess.run([feijoa, "extract", "--verify", str(pos), "--entry", "D15Pos.accAdd", "--output", str(ext_out)],
                       capture_output=True, text=True)
assert r_ext.returncode == 0 and ext_out.exists(), (r_ext.returncode, r_ext.stderr)

# 3. Negative controls.
neg_cases = [
    ("origInput", "NON_STRUCTURAL_RECURSION",
     "module Neg\ndef bad (n m : Nat) : Nat := match n with | zero => m | succ k => bad n (succ m) end\n"),
    ("varyPrefix", "NON_STRUCTURAL_RECURSION",
     "module Neg\ndef bad (a n m : Nat) : Nat := match n with | zero => m | succ k => bad (succ a) k (succ m) end\n"),
    ("patShadowSuf", "NAME_CAPTURE",
     "module Neg\ndef bad (n m : Nat) : Nat := match n with | zero => m | succ m => bad m (succ m) end\n"),
]
neg_f = d15 / "Neg.fj"
for label, exp_code, src in neg_cases:
    neg_f.write_text(src)
    rn = subprocess.run([feijoa, "check", "--json", str(neg_f)], capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stderr)
    d = json.loads(rn.stderr.strip().splitlines()[-1])
    assert d["code"] == exp_code, (label, d)
PY

echo "  -> [Issue #50] Indirect-import type-alias unfolding (Pi/Sigma/Path, hprop_not, --emit-v1, cache, negative controls)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Issue #50 indirect-import type-alias checks failed"
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
d50 = scratch / "issue50"
d50.mkdir(parents=True, exist_ok=True)

(d50 / "TA.fj").write_text(
    "module TA\n"
    "def MyNat : U 0 := Nat\n"
    "def Fn : U 0 := MyNat -> MyNat\n"
    "def Pt : U 0 := Path MyNat zero zero\n"
    "def Pr : U 0 := Sigma (n : MyNat) * MyNat\n"
    "def mkPr : Pr := (zero, succ zero)\n"
)
(d50 / "TB.fj").write_text(
    "module TB\n"
    "import TA\n"
    "def applyF (f : TA.Fn) : Nat := f zero\n"
    "def applyFUnqual (f : Fn) : Nat := f zero\n"
    "def usePt (p : TA.Pt) : Nat := zero\n"
    "def usePr (p : TA.Pr) : Nat := fst p\n"
    "def makePr : TA.Pr := TA.mkPr\n"
)
client = d50 / "Client.fj"
client.write_text(
    "module Client\n"
    "import TB\n"
    "def MyNat : U 0 := Bool\n"
    "def Fn : U 0 := Bool\n"
    "def t1 : Nat := TB.applyF (fun x => x)\n"
    "def t1u : Nat := TB.applyFUnqual (fun x => x)\n"
    "def t2 : Nat := TB.usePt (<i> zero)\n"
    "def t3 : Nat := TB.usePr (zero, zero)\n"
    "def t4 : Nat := let p := TB.makePr in fst p\n"
)

# 1. Default V2 check + --emit-v1 → --v1-strict round-trip on all 3 modules.
v1dir = d50 / "v1"
v1dir.mkdir(parents=True, exist_ok=True)
for mod in ("TA", "TB", "Client"):
    r = subprocess.run([feijoa, "check", "--root", str(d50), "--emit-v1", str(d50 / f"{mod}.fj")],
                       capture_output=True, text=True)
    assert r.returncode == 0, (mod, r.returncode, r.stderr)
    (v1dir / f"{mod}.fj").write_text(r.stdout)
r_v1 = subprocess.run([feijoa, "check", "--v1-strict", "--json", "--root", str(v1dir), str(v1dir / "Client.fj")],
                      capture_output=True, text=True)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep = json.loads(r_v1.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# 2. Cached .fjc hint round-trip with --strict-cache.
cdir = d50 / "cache"
cdir.mkdir(parents=True, exist_ok=True)
r_warm = subprocess.run([feijoa, "check", "--root", str(d50), "--cache-dir", str(cdir), str(d50 / "TB.fj")],
                        capture_output=True, text=True)
assert r_warm.returncode == 0, (r_warm.returncode, r_warm.stderr)
r_hit = subprocess.run([feijoa, "check", "--root", str(d50), "--cache-dir", str(cdir), "--strict-cache", str(client)],
                       capture_output=True, text=True)
assert r_hit.returncode == 0, (r_hit.returncode, r_hit.stderr)

# 3. Real lib/ shape: Combinatorics.Cantor.hprop_not without directly importing Foundations.Equiv.
cantor_c = d50 / "CantorClient.fj"
cantor_c.write_text(
    "module CantorClient\n"
    "import Combinatorics.Cantor\n"
    "def isPropUnit (x y : Unit) : Path Unit x y := <i> tt\n"
    "def t : U 0 := fst (Combinatorics.Cantor.hprop_not.{0} (Unit, isPropUnit))\n"
    "def tInline : U 0 := fst (Combinatorics.Cantor.hprop_not.{0} (Unit, fun x y => <i> tt))\n"
)
r_cantor = subprocess.run([feijoa, "check", "--root", "lib", "--json", str(cantor_c)],
                          capture_output=True, text=True)
assert r_cantor.returncode == 0, (r_cantor.returncode, r_cantor.stderr)
rep_c = json.loads(r_cantor.stdout)
assert rep_c["status"] == "ok" and all(d["assumptions"] == [] for d in rep_c["declarations"]), rep_c

# 4. Negative controls: direct visibility still rejects TA.Fn; false witnesses fail for their exact reason.
neg_cases = [
    ("directQual", "UNKNOWN_QUAL_NAME", "def bad : TA.Fn := fun x => x\n"),
    ("badLam", "TYPE_MISMATCH", "def bad : Nat := TB.applyF (fun x => true)\n"),
    ("badPath", "PATH_BOUNDARY_MISMATCH", "def bad : Nat := TB.usePt (<i> succ zero)\n"),
    ("badPair", "TYPE_MISMATCH", "def bad : Nat := TB.usePr (true, zero)\n"),
]
for label, exp_code, body in neg_cases:
    nf = d50 / f"Neg_{label}.fj"
    nf.write_text(f"module Neg_{label}\nimport TB\n{body}")
    rn = subprocess.run([feijoa, "check", "--root", str(d50), "--json", str(nf)],
                        capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stderr)
    d = json.loads(rn.stderr.strip().splitlines()[-1])
    assert d["code"] == exp_code, (label, d)
PY

# ---------------------------------------------------------------------------
# [Issue #52] --emit-v1-dir batch emission, parity with --emit-v1 & adversarial controls
# ---------------------------------------------------------------------------
echo "  -> [Issue #52] --emit-v1-dir hierarchical emission, --json compatibility & CLI error controls"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Issue #52 --emit-v1-dir boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d52 = pathlib.Path(scratch_str) / "issue52_emit_dir"
(d52 / "src" / "Sub").mkdir(parents=True)

(d52 / "src" / "Sub" / "Base.fj").write_text(
    "module Sub.Base\n"
    "def double (n : Nat) : Nat :=\n"
    "  match n with\n"
    "  | zero => zero\n"
    "  | succ k => succ (succ (double k))\n"
    "  end\n",
    encoding="utf-8",
)
(d52 / "src" / "Top.fj").write_text(
    "module Top\n"
    "import Sub.Base\n"
    "theorem double_one : Path Nat (Sub.Base.double (succ zero)) (succ (succ zero)) := <i> succ (succ zero)\n",
    encoding="utf-8",
)

# 1. Positive: --emit-v1-dir + --json emits every module in the graph matching --emit-v1 byte-for-byte
#    and rechecks cleanly under --v1-strict.
out_dir = d52 / "emitted"
r_dir = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(out_dir), "--root", str(d52 / "src"), str(d52 / "src" / "Top.fj")],
    capture_output=True, text=True,
)
assert r_dir.returncode == 0, (r_dir.returncode, r_dir.stdout, r_dir.stderr)
rep = json.loads(r_dir.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

for rel in ("Sub/Base.fj", "Top.fj"):
    emitted_file = out_dir / rel
    assert emitted_file.is_file(), f"missing emitted V1 file {emitted_file}"
    r_one = subprocess.run(
        [feijoa, "check", "--emit-v1", "--root", str(d52 / "src"), str(d52 / "src" / rel)],
        capture_output=True, text=True,
    )
    assert r_one.returncode == 0, (rel, r_one.returncode, r_one.stderr)
    assert emitted_file.read_text(encoding="utf-8") == r_one.stdout, f"mismatch between --emit-v1-dir and --emit-v1 on {rel}"

r_v1 = subprocess.run(
    [feijoa, "check", "--v1-strict", "--json", "--root", str(out_dir), str(out_dir / "Top.fj")],
    capture_output=True, text=True,
)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep_v1 = json.loads(r_v1.stdout)
assert rep_v1["status"] == "ok" and all(d["assumptions"] == [] for d in rep_v1["declarations"]), rep_v1

# 2. Negative controls: conflicting flags, missing dir arg, unwritable target, failing source.
for label, args, exp_rc, exp_code in [
    ("conflict_emit_v1", ["check", "--json", "--emit-v1", "--emit-v1-dir", str(out_dir), str(d52 / "src" / "Top.fj")], 2, "USAGE_ERROR"),
    ("conflict_goals", ["check", "--json", "--goals", "--emit-v1-dir", str(out_dir), str(d52 / "src" / "Top.fj")], 2, "USAGE_ERROR"),
    ("missing_dir_arg", ["check", "--json", "--emit-v1-dir"], 2, "USAGE_ERROR"),
]:
    rn = subprocess.run([feijoa, *args], capture_output=True, text=True)
    assert rn.returncode == exp_rc, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)

# Unwritable target: regular file where a directory is expected -> IO_ERROR (exit 2).
blocking_file = d52 / "not_a_dir"
blocking_file.write_text("file", encoding="utf-8")
r_io = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(blocking_file), "--root", str(d52 / "src"), str(d52 / "src" / "Top.fj")],
    capture_output=True, text=True,
)
assert r_io.returncode == 2, (r_io.returncode, r_io.stdout, r_io.stderr)
assert json.loads(r_io.stderr.strip().splitlines()[-1])["code"] == "IO_ERROR", r_io.stderr

# Failing source: must exit 1 and must NOT write any files to --emit-v1-dir.
bad_src = d52 / "src" / "Bad.fj"
bad_src.write_text("module Bad\ndef nope : Nat := true\n", encoding="utf-8")
bad_out = d52 / "bad_out"
r_bad = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(bad_out), "--root", str(d52 / "src"), str(bad_src)],
    capture_output=True, text=True,
)
assert r_bad.returncode == 1, (r_bad.returncode, r_bad.stdout, r_bad.stderr)
assert not bad_out.exists(), f"--emit-v1-dir should not be created on rejected check: {list(bad_out.rglob('*'))}"
PY

# ---------------------------------------------------------------------------
# [M10.2] F6a Set Quotients (`Quot A R`) round-trip & negative CLI controls
# ---------------------------------------------------------------------------
echo "  -> [M10.2] F6a Set Quotients (--emit-v1-dir -> --v1-strict round-trip & negative diagnostics)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.2 Set Quotients boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_q = pathlib.Path(scratch_str) / "m102_quot"
out_v1 = d_q / "v1"
d_q.mkdir(parents=True)

# 1. Batch --emit-v1-dir -> --v1-strict round-trip for examples/v2/Quotient.fj
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(out_v1), "--root", "lib", "examples/v2/Quotient.fj"],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

r_v1 = subprocess.run(
    [feijoa, "check", "--v1-strict", "--json", "--root", str(out_v1), str(out_v1 / "V2" / "Quotient.fj")],
    capture_output=True, text=True,
)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep_v1 = json.loads(r_v1.stdout)
assert rep_v1["status"] == "ok" and all(d["assumptions"] == [] for d in rep_v1["declarations"]), rep_v1

# 2. Negative controls: NOT_QUOT, boundary mismatch, NAME_CAPTURE under Quot/quotRec/coeQuot
neg_cases = [
    ("not_quot_in", "NOT_QUOT", "def bad : Nat := quotIn zero\n"),
    ("not_quot_eq", "NOT_QUOT", "def bad : Nat := quotEq zero zero tt 0\n"),
    ("bad_bdry", "PATH_BOUNDARY_MISMATCH",
     "def bad : Path (Quot Bool (x y. Unit)) (quotIn true) (quotIn true) := <i> quotEq true false tt i\n"),
    ("let_cap_quot", "NAME_CAPTURE",
     "def bad (a : Nat) : U 0 := let v := a in Quot Nat (x a. Path Nat x v)\n"),
    ("let_cap_coequot", "NAME_CAPTURE",
     "def bad (a : Nat) (q : Quot Nat (x a. Path Nat x a)) : Quot Nat (x a. Path Nat x a) :=\n"
     "  let v := a in coeQuot (i. Nat, (x a. Path Nat x v)) 0 0 q\n"),
]
for label, exp_code, body in neg_cases:
    nf = d_q / f"QNeg_{label}.fj"
    nf.write_text(f"module QNeg_{label}\n{body}", encoding="utf-8")
    rn = subprocess.run([feijoa, "check", "--json", str(nf)], capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)
PY

# ---------------------------------------------------------------------------
# [M10.3] Named Structures (`structure` / `extends` / `.field`) round-trip,
#         strict hint-cache revalidation, and negative CLI diagnostics
# ---------------------------------------------------------------------------
echo "  -> [M10.3] Named Structures (--emit-v1-dir -> --v1-strict, --cache-dir, negative diagnostics)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.3 Named Structures boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_s = pathlib.Path(scratch_str) / "m103_struct"
out_v1 = d_s / "v1"
cache_dir = d_s / "cache"
d_s.mkdir(parents=True)

# 1. Batch --emit-v1-dir -> --v1-strict round-trip for examples/v2/Algebra.fj
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(out_v1), "--root", "lib", "examples/v2/Algebra.fj"],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

r_v1 = subprocess.run(
    [feijoa, "check", "--v1-strict", "--json", "--root", str(out_v1), str(out_v1 / "V2" / "Algebra.fj")],
    capture_output=True, text=True,
)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep_v1 = json.loads(r_v1.stdout)
assert rep_v1["status"] == "ok" and all(d["assumptions"] == [] for d in rep_v1["declarations"]), rep_v1

# 2. Warm --cache-dir + --strict-cache round-trip on examples/v2/Algebra.fj
for extra in ([], ["--strict-cache"]):
    rc = subprocess.run(
        [feijoa, "check", "--json", "--cache-dir", str(cache_dir), *extra, "--root", "lib", "examples/v2/Algebra.fj"],
        capture_output=True, text=True,
    )
    assert rc.returncode == 0, (extra, rc.returncode, rc.stderr)
    rep_c = json.loads(rc.stdout)
    assert rep_c["status"] == "ok" and all(d["assumptions"] == [] for d in rep_c["declarations"]), rep_c

# 3. Negative controls: NOT_STRUCT, UNKNOWN_FIELD, AMBIGUOUS_FIELD, UNKNOWN_QUAL_NAME, NAME_CAPTURE
neg_cases = [
    ("not_struct", "NOT_STRUCT", "def bad (n : Nat) : Nat := n.x\n"),
    ("plain_sigma", "NOT_STRUCT", "def P : U 0 := Sigma (x : Nat) * Nat\ndef bad (p : P) : Nat := p.x\n"),
    ("unknown_field", "UNKNOWN_FIELD", "structure P : U 0 where a : Nat end\ndef bad (p : P) : Nat := p.nope\n"),
    ("ambiguous_diamond", "AMBIGUOUS_FIELD",
     "structure Base : U 0 where x : Nat end\n"
     "structure L : U 0 extends Base where l : Bool end\n"
     "structure R : U 0 extends Base where r : Bool end\n"
     "structure D : U 0 extends L, R where d : Nat end\n"
     "def bad (d : D) : Nat := d.x\n"),
    ("unknown_qual", "UNKNOWN_QUAL_NAME", "def bad : Nat := NoSuchMod.Fn\n"),
    ("let_cap_proj", "NAME_CAPTURE",
     "structure P : U 0 where a : Nat end\n"
     "def bad (p : P) : P -> Path Nat p.a p.a := let v := p in fun (p : P) => <i> v.a\n"),
]
for label, exp_code, body in neg_cases:
    nf = d_s / f"SNeg_{label}.fj"
    nf.write_text(f"module SNeg_{label}\n{body}", encoding="utf-8")
    rn = subprocess.run([feijoa, "check", "--json", str(nf)], capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)
PY

# ---------------------------------------------------------------------------
# [#154, #225] The verified --cache-dir check reads no hints, so a forged .fjc
#              cannot choose what is checked. Each forgery below passes the
#              validator and the kernel when given as a hint.
# ---------------------------------------------------------------------------
echo "  -> [#154, #225] Forged cache objects do not change the verified --cache-dir verdict"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "#154/#225 forged cache object test failed"
import hashlib, json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
base = pathlib.Path(scratch_str) / "cache_forgery"
base.mkdir(parents=True)
PAIRS = ("structure Pair1 : U 0 where val : Nat; other1 : Nat end\n"
         "structure Pair2 : U 0 where other2 : Nat; val : Nat end\n")

def sha(b):
    return hashlib.sha256(b).hexdigest()

def render(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False)

def payload_hash(obj):
    return sha(render({k: v for k, v in obj.items() if k != "payloadHash"}).encode("utf-8"))

def module_key(a):
    lines = [f"schema={a['schemaVersion']}", f"mode={a['mode']}", f"fuel={a['fuel']}", f"checker={a['checkerId']}",
             f"module={a['moduleName']}", f"source={a['sourceHash']}"] + [f"import={i['module']}:{i['key']}" for i in a["imports"]]
    return sha("".join(l + "\n" for l in lines).encode("utf-8"))

def check(d, f, *extra):
    r = subprocess.run([feijoa, "check", "--json", "--root", str(d), *extra, str(d / f)], capture_output=True, text=True)
    diag = json.loads(r.stderr.strip().splitlines()[-1]) if r.stderr.strip() else None
    return r.returncode, diag

def objects(cache):
    return {json.loads(p.read_text(encoding="utf-8"))["moduleName"]: p for p in (cache / "objects").rglob("*.fjc")}

def edit(path, old, new):
    art = json.loads(path.read_text(encoding="utf-8"))
    assert payload_hash(art) == art["payloadHash"], "this test's renderer no longer matches the cache's"
    assert art["v1Source"].count(old) == 1, art["v1Source"]
    art["v1Source"] = art["v1Source"].replace(old, new)
    art["payloadHash"] = payload_hash(art)
    path.write_text(render(art), encoding="utf-8")

def expect_same_rejection(d, root, cache):
    honest = check(d, root)
    assert honest[0] == 1, honest
    for extra in ([], ["--strict-cache"]):
        got = check(d, root, "--cache-dir", str(cache), *extra)
        assert got[0] == 1 and got[1]["code"] == honest[1]["code"] and got[1]["module"] == honest[1]["module"], (root, extra, honest, got)

# 1. #154: P154.steal forged to call Pair2_val. The false `lie` stays rejected.
d = base / "swap"; d.mkdir(); cache = d / "cache"
(d / "P154.fj").write_text("module P154\n" + PAIRS + "def steal (p : Pair1) : Nat := p.val\n", encoding="utf-8")
(d / "C154.fj").write_text("module C154\nimport P154\n"
                           "theorem lie : Path Nat (P154.steal (P154.Pair1_mk zero (succ zero))) (succ zero) := <i> succ zero\n",
                           encoding="utf-8")
assert check(d, "P154.fj", "--cache-dir", str(cache))[0] == 0
edit(objects(cache)["P154"], "P154.Pair1_val p\n", "P154.Pair2_val p\n")
expect_same_rejection(d, "C154.fj", cache)

# 2. The import steers the projection: P has no projection, and its object types `mk` as a Pair2,
#    so `mk.val` in C would elaborate to Pair2_val (review of #154).
d = base / "steer"; d.mkdir(); cache = d / "cache"
(d / "P.fj").write_text("module P\n" + PAIRS + "def mk : _ := Pair1_mk zero (succ zero)\n", encoding="utf-8")
(d / "C.fj").write_text("module C\nimport P\ntheorem lie : Path Nat mk.val (succ zero) := <i> succ zero\n", encoding="utf-8")
assert check(d, "P.fj", "--cache-dir", str(cache))[0] == 0
edit(objects(cache)["P"], "def mk : El P.Pair1 :=", "def mk : El P.Pair2 :=")
expect_same_rejection(d, "C.fj", cache)

# 3. #225: the source does not determine the implicit `n`, so batch rejects `t1`; a forged object
#    for this exact source supplies `n = 1`. Its key is computed here, as the checker would.
d = base / "implicit"; d.mkdir(); cache = d / "cache"
head = ("module W\n"
        "def small (n : Nat) : Bool := match n with | zero => true | succ k => match k with | zero => true | succ j => false end end\n"
        "def k {n : Nat} (p : Path Bool (small n) true) : Nat := n\n")
(d / "W.fj").write_text(head, encoding="utf-8")
assert check(d, "W.fj", "--cache-dir", str(cache))[0] == 0
template = objects(cache)["W"]
src = head + "theorem t1 : Path Nat (k (<i> true)) (succ zero) := <i> succ zero\n"
(d / "W.fj").write_text(src, encoding="utf-8")
art = json.loads(template.read_text(encoding="utf-8"))
art["sourceHash"] = sha(src.encode("utf-8"))
art["key"] = module_key(art)
art["v1Source"] += "\ntheorem t1 : PathP (_. Nat) ((k (succ zero)) (<i> true)) (succ zero) :=\n  <i> succ zero\n"
art["payloadHash"] = payload_hash(art)
forged = cache / "objects" / art["key"][:2] / (art["key"] + ".fjc")
forged.parent.mkdir(parents=True, exist_ok=True)
forged.write_text(render(art), encoding="utf-8")
expect_same_rejection(d, "W.fj", cache)

# 4. An object whose V1 differs from what an accepted check verified: --strict-cache reports it,
#    and a default run accepts from the sources and writes the honest object back.
d = base / "swap"; cache = d / "cache"
obj = objects(cache)["P154"]
assert "P154.Pair2_val p\n" in json.loads(obj.read_text(encoding="utf-8"))["v1Source"]
rc, diag = check(d, "P154.fj", "--cache-dir", str(cache), "--strict-cache")
assert rc == 1 and diag["code"] == "CACHE_TAMPERED" and diag["module"] == "P154" and "differs" in diag["message"], diag
assert check(d, "P154.fj", "--cache-dir", str(cache))[0] == 0
healed = json.loads(objects(cache)["P154"].read_text(encoding="utf-8"))["v1Source"]
assert "P154.Pair1_val p\n" in healed and "Pair2_val p\n" not in healed, healed
assert check(d, "P154.fj", "--cache-dir", str(cache), "--strict-cache")[0] == 0

# 5. --trust-cache passes cached objects only for the modules it trusts. W's import B has no object,
#    so W is not trusted, and W's forged object (#225's `n = 1`) must not be read: W is elaborated
#    from its source and rejected as without a cache (second review of #154).
d = base / "trust"; d.mkdir(); cache = d / "cache"
(d / "A.fj").write_text("module A\ndef a : Nat := zero\n", encoding="utf-8")
(d / "B.fj").write_text("module B\ndef b : Nat := zero\n", encoding="utf-8")
whead = "module W\nimport A\nimport B\n" + head.split("\n", 1)[1]
(d / "W.fj").write_text(whead, encoding="utf-8")
assert check(d, "W.fj", "--cache-dir", str(cache))[0] == 0
objs = objects(cache)
art = json.loads(objs["W"].read_text(encoding="utf-8"))
objs["B"].unlink()
wsrc = whead + "theorem t1 : Path Nat (k (<i> true)) (succ zero) := <i> succ zero\n"
(d / "W.fj").write_text(wsrc, encoding="utf-8")
art["sourceHash"] = sha(wsrc.encode("utf-8"))
art["key"] = module_key(art)
art["v1Source"] += "\ntheorem t1 : PathP (_. Nat) ((k (succ zero)) (<i> true)) (succ zero) :=\n  <i> succ zero\n"
art["payloadHash"] = payload_hash(art)
forged = cache / "objects" / art["key"][:2] / (art["key"] + ".fjc")
forged.parent.mkdir(parents=True, exist_ok=True)
forged.write_text(render(art), encoding="utf-8")
honest = check(d, "W.fj")
got = check(d, "W.fj", "--cache-dir", str(cache), "--trust-cache")
assert honest[0] == 1 and got[0] == 1 and got[1]["code"] == honest[1]["code"], (honest, got)
PY

# ---------------------------------------------------------------------------
# [M10.3s] V2 Sections (`section` / `universe` / `variable` / `include` / `end`)
#          round-trip, `--v1-strict` isolation, and proof-cannot-change-statement controls
# ---------------------------------------------------------------------------
echo "  -> [M10.3s] V2 Sections (--emit-v1-dir -> --v1-strict, --cache-dir, proof-cannot-change-statement controls)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.3s Sections boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_sec = pathlib.Path(scratch_str) / "m103s_sec"
out_v1 = d_sec / "v1"
cache_dir = d_sec / "cache"
d_sec.mkdir(parents=True)

sec_file = d_sec / "SecDemo.fj"
sec_file.write_text(
    "module SecDemo\n"
    "section Mono\n"
    "  universe u\n"
    "  variable {A : U u} (op : A -> A -> A) (e : A)\n"
    "  structure MiniMon : U u where\n"
    "    id_l : Pi (x : A) -> op e x = x\n"
    "  end\n"
    "  section Laws\n"
    "    variable (m : MiniMon.{u} op e)\n"
    "    include m\n"
    "    theorem left_id (x : A) : op e x = x := m.id_l x\n"
    "  end Laws\n"
    "end Mono\n"
    "def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n"
    "def natM : MiniMon.{0} add zero := MiniMon_mk (fun x => <i> x)\n"
    "theorem check_it (n : Nat) : add zero n = n := left_id.{0} add zero natM n\n",
    encoding="utf-8",
)

# 1. --v1-strict must reject section syntax
r_strict = subprocess.run([feijoa, "check", "--v1-strict", "--json", str(sec_file)], capture_output=True, text=True)
assert r_strict.returncode == 1, (r_strict.returncode, r_strict.stdout, r_strict.stderr)

# 2. --emit-v1-dir -> --v1-strict round-trip
r_emit = subprocess.run([feijoa, "check", "--json", "--emit-v1-dir", str(out_v1), str(sec_file)], capture_output=True, text=True)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

r_v1 = subprocess.run([feijoa, "check", "--v1-strict", "--json", "--root", str(out_v1), str(out_v1 / "SecDemo.fj")], capture_output=True, text=True)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)

# 3. Warm --cache-dir + --strict-cache round-trip
for extra in ([], ["--strict-cache"]):
    rc = subprocess.run([feijoa, "check", "--json", "--cache-dir", str(cache_dir), *extra, str(sec_file)], capture_output=True, text=True)
    assert rc.returncode == 0, (extra, rc.returncode, rc.stderr)

# 4. Adversarial negative controls: proof cannot silently pull un-included variable or universe
neg_cases = [
    ("proof_cannot_pull_var", "UNKNOWN_NAME",
     "section S\n  variable (boom : Empty)\n  theorem bad : Empty := boom\nend S\n"),
    ("proof_cannot_pull_univ", "UNKNOWN_LEVEL_VAR",
     "def idU.{u} (A : U u) (x : A) : A := x\n"
     "section S\n  universe u\n  theorem bad : zero = zero := <i> idU.{u} Nat zero\nend S\n"),
    ("include_does_not_leak", "UNKNOWN_NAME",
     "section S\n  variable (boom : Empty)\n"
     "  section Inner\n    include boom\n    theorem ok : Empty := boom\n  end Inner\n"
     "  theorem bad : Empty := boom\nend S\n"),
    ("mismatched_end_name", "SECTION_NAME_MISMATCH",
     "section Foo\ndef x : Nat := zero\nend Bar\n"),
]
for label, exp_code, body in neg_cases:
    nf = d_sec / f"SecNeg_{label}.fj"
    nf.write_text(f"module SecNeg_{label}\n{body}", encoding="utf-8")
    rn = subprocess.run([feijoa, "check", "--json", str(nf)], capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)
PY

# ---------------------------------------------------------------------------
# [M10.4b] F6b Homotopy Pushouts (`Pushout A B C f g`) round-trip & negative CLI controls
# ---------------------------------------------------------------------------
echo "  -> [M10.4b] F6b Homotopy Pushouts (--emit-v1-dir -> --v1-strict round-trip, --cache-dir & negative diagnostics)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.4b Homotopy Pushouts boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_p = pathlib.Path(scratch_str) / "m104b_pushout"
out_v1 = d_p / "v1"
cache_dir = d_p / "cache"
d_p.mkdir(parents=True)

# 1. Batch --emit-v1-dir -> --v1-strict round-trip for examples/v2/Pushout.fj
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(out_v1), "--root", "lib", "examples/v2/Pushout.fj"],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

r_v1 = subprocess.run(
    [feijoa, "check", "--v1-strict", "--json", "--root", str(out_v1), str(out_v1 / "V2" / "Pushouts.fj")],
    capture_output=True, text=True,
)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stderr)
rep_v1 = json.loads(r_v1.stdout)
assert rep_v1["status"] == "ok" and all(d["assumptions"] == [] for d in rep_v1["declarations"]), rep_v1

# 2. Warm --cache-dir + --strict-cache round-trip
for extra in ([], ["--strict-cache"]):
    rc = subprocess.run(
        [feijoa, "check", "--json", "--root", "lib", "--cache-dir", str(cache_dir), *extra, "examples/v2/Pushout.fj"],
        capture_output=True, text=True,
    )
    assert rc.returncode == 0, (extra, rc.returncode, rc.stderr)

# 3. Negative controls: NOT_PUSHOUT, boundary mismatch, NAME_CAPTURE under pushoutRec & coePushout
neg_cases = [
    ("not_pushout_inl", "NOT_PUSHOUT", "def bad : Nat := inlP zero\n"),
    ("not_pushout_inr", "NOT_PUSHOUT", "def bad : Nat := inrP zero\n"),
    ("not_pushout_glue", "NOT_PUSHOUT", "def bad : Nat := glueP zero 0\n"),
    ("not_pushout_rec", "NOT_PUSHOUT", "def bad (n : Nat) : Nat := pushoutRec (_. Nat) (a. a) (b. b) (_ _. zero) n\n"),
    ("bad_bdry", "PATH_BOUNDARY_MISMATCH",
     "def bad : Path (Pushout Bool Bool Unit (fun _ => true) (fun _ => false)) (inlP true) (inrP true) := <i> glueP tt i\n"),
    ("let_cap_pushoutrec", "NAME_CAPTURE",
     "def c0 : Bool -> Nat := fun _ => zero\n"
     "def P : U 0 := Pushout Nat Nat Bool c0 c0\n"
     "def bad (a : Nat) (x : P) : Nat := let v := a in pushoutRec (_. Nat) (a. v) (b. v) (c i. v) x\n"),
    ("let_cap_coepushout", "NAME_CAPTURE",
     "def bad (p : Path (U 0) Nat Nat)\n"
     "  (x : Pushout Nat Nat Empty (fun e => emptyRec _ e) (fun e => emptyRec _ e)) :\n"
     "  Path (Pushout (p @ 0) (p @ 0) Empty (fun e => emptyRec _ e) (fun e => emptyRec _ e)) x x :=\n"
     "  <i> let T := p @ i in\n"
     "    coePushout (i. El T, El T, Empty, fun e => emptyRec _ e, fun e => emptyRec _ e) 0 0 x\n"),
]
for label, exp_code, body in neg_cases:
    nf = d_p / f"PNeg_{label}.fj"
    nf.write_text(f"module PNeg_{label}\n{body}", encoding="utf-8")
    rn = subprocess.run([feijoa, "check", "--json", str(nf)], capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)
PY

# ---------------------------------------------------------------------------
# [Phase 11.4] Selective, hiding, qualified & aliased import controls
# ---------------------------------------------------------------------------
echo "  -> [Phase 11.4] V2 import controls (--emit-v1-dir -> --v1-strict, --cache-dir, LSP alias hover/def/parity, negatives)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Phase 11.4 import controls boundary test failed"
import json, os, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_imp = pathlib.Path(scratch_str) / "p114_imports"
out_v1 = d_imp / "v1"
cache_dir = d_imp / "cache"
d_imp.mkdir(parents=True)

(d_imp / "ModA.fj").write_text(
    "module ModA\n"
    "def shared : Nat := 1\n"
    "def onlyA : Nat := 10\n"
    "def poly.{u} {A : U u} (x : A) : A := x\n",
    encoding="utf-8",
)
(d_imp / "ModB.fj").write_text(
    "module ModB\n"
    "def shared : Nat := 2\n"
    "def onlyB : Nat := 20\n",
    encoding="utf-8",
)
client = d_imp / "Client.fj"
client.write_text(
    "module Client\n"
    "import ModA as MA (shared, poly)\n"
    "import ModB as MB hiding (shared)\n"
    "def r1 : Nat := shared\n"
    "def r2 : Nat := onlyB\n"
    "def r3 : Nat := poly 7\n"
    "def r4 : Nat := MA.onlyA\n"
    "def r5 : Nat := MB.shared\n"
    "theorem ok1 : r1 = 1 := <i> 1\n"
    "theorem ok2 : r2 = 20 := <i> 20\n"
    "theorem ok3 : r3 = 7 := <i> 7\n"
    "theorem ok4 : r4 = 10 := <i> 10\n"
    "theorem ok5 : r5 = 2 := <i> 2\n",
    encoding="utf-8",
)

# 1. Batch --emit-v1-dir -> --v1-strict round-trip
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-v1-dir", str(out_v1), str(client)],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
r_v1 = subprocess.run(
    [feijoa, "check", "--v1-strict", "--json", "--root", str(out_v1), str(out_v1 / "Client.fj")],
    capture_output=True, text=True,
)
assert r_v1.returncode == 0, (r_v1.returncode, r_v1.stdout, r_v1.stderr)

# 2. Warm --cache-dir + --strict-cache round-trip
for extra in ([], ["--strict-cache"]):
    rc = subprocess.run(
        [feijoa, "check", "--json", "--cache-dir", str(cache_dir), *extra, str(client)],
        capture_output=True, text=True,
    )
    assert rc.returncode == 0, (extra, rc.returncode, rc.stderr)

# 3. Negative diagnostics: UNKNOWN_IMPORT_NAME, UNKNOWN_NAME (hidden/qualified), AMBIGUOUS_NAME
neg_cases = [
    ("ghost_only", "UNKNOWN_IMPORT_NAME", "import ModA (ghost)\ndef x : Nat := 0\n"),
    ("ghost_hide", "UNKNOWN_IMPORT_NAME", "import ModA hiding (ghost)\ndef x : Nat := 0\n"),
    ("hidden_use", "UNKNOWN_NAME", "import ModA hiding (onlyA)\ndef x : Nat := onlyA\n"),
    ("qual_use", "UNKNOWN_NAME", "import qualified ModA as QA\ndef x : Nat := onlyA\n"),
    ("ambig_sel", "AMBIGUOUS_NAME", "import ModA (shared)\nimport ModB (shared)\ndef x : Nat := shared\n"),
]
for label, exp_code, body in neg_cases:
    nf = d_imp / f"Neg_{label}.fj"
    nf.write_text(f"module Neg_{label}\n{body}", encoding="utf-8")
    rn = subprocess.run([feijoa, "check", "--json", str(nf)], capture_output=True, text=True)
    assert rn.returncode == 1, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)

# 4. LSP parity & alias hover/definition + cache invalidation on import filter edit
sock = d_imp / "lsp.sock"
ctl = ["python3", "tools/feijoa-lsp-ctl.py", "--bin", feijoa, "--socket", str(sock), "--root", str(d_imp)]
try:
    r_ok = subprocess.run(ctl + ["check", str(client)], capture_output=True, text=True)
    assert r_ok.returncode == 0 and "ok" in r_ok.stdout, (r_ok.returncode, r_ok.stdout, r_ok.stderr)

    # Hover & definition on `MA.onlyA` (line 7, col 20 = `onlyA`) resolves alias `MA` -> `ModA.onlyA`!
    r_hov = subprocess.run(ctl + ["hover", str(client), "7", "20"], capture_output=True, text=True)
    assert r_hov.returncode == 0 and "ModA.onlyA" in r_hov.stdout, (r_hov.returncode, r_hov.stdout, r_hov.stderr)
    r_def = subprocess.run(ctl + ["def", str(client), "7", "20"], capture_output=True, text=True)
    assert r_def.returncode == 0 and "ModA.fj" in r_def.stdout, (r_def.returncode, r_def.stdout, r_def.stderr)

    # Batch/LSP parity on UNKNOWN_IMPORT_NAME and on changing import filter to qualified
    r_bad_imp = subprocess.run(ctl + ["check", str(d_imp / "Neg_ghost_only.fj")], capture_output=True, text=True)
    assert r_bad_imp.returncode == 1 and "UNKNOWN_IMPORT_NAME" in (r_bad_imp.stdout + r_bad_imp.stderr), (
        r_bad_imp.returncode, r_bad_imp.stdout, r_bad_imp.stderr
    )
    r_try = subprocess.run(
        ctl + ["try", str(client),
               "--replace-old", "import ModA as MA (shared, poly)",
               "--replace-new", "import qualified ModA as MA"],
        capture_output=True, text=True,
    )
    assert r_try.returncode == 0 and "try[error]:" in r_try.stdout and "reused 0/" in r_try.stdout and "UNKNOWN_NAME" in r_try.stdout, (
        r_try.returncode, r_try.stdout, r_try.stderr
    )
finally:
    subprocess.run(ctl + ["stop"], capture_output=True, text=True)
PY

# ---------------------------------------------------------------------------
# [Phase 11.5] Module provenance (`sources`) in `feijoa check --json`
# ---------------------------------------------------------------------------
echo "  -> [Phase 11.5] Module provenance (sources) in check --json (V2, --v1-strict, --cache-dir, symlinks, space/UTF-8)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Phase 11.5 module provenance test failed"
import json, os, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_src = pathlib.Path(scratch_str) / "p115 café dir"
root_dir = d_src / "root dir"
cache_dir = d_src / "cache"
d_src.mkdir(parents=True)
root_dir.mkdir(parents=True)

dep = root_dir / "DepMod.fj"
dep.write_text("module DepMod\ndef answer : Nat := succ zero\n", encoding="utf-8")
main_real = d_src / "MainMod.fj"
main_real.write_text(
    "module MainMod\n"
    "import DepMod\n"
    "def mainVal : Nat := answer\n",
    encoding="utf-8",
)
main_link = d_src / "MainLink.fj"
os.symlink(main_real, main_link)

exp_sources = {
    "DepMod": os.path.realpath(dep),
    "MainMod": os.path.realpath(main_real),
}

# 1. Default V2 via symlink, --v1-strict, --cache-dir (cold), --cache-dir --strict-cache (warm), --goals (0 goals)
combos = [
    ("v2_symlink", ["--root", str(root_dir), str(main_link)]),
    ("v1_strict", ["--v1-strict", "--root", str(root_dir), str(main_real)]),
    ("cache_cold", ["--cache-dir", str(cache_dir), "--root", str(root_dir), str(main_real)]),
    ("cache_warm", ["--cache-dir", str(cache_dir), "--strict-cache", "--root", str(root_dir), str(main_real)]),
    ("goals_zero", ["--goals", "--root", str(root_dir), str(main_real)]),
]
for label, args in combos:
    r = subprocess.run([feijoa, "check", "--json", *args], capture_output=True, text=True)
    assert r.returncode == 0, (label, r.returncode, r.stdout, r.stderr)
    obj = json.loads(r.stdout.strip())
    assert obj["status"] == "ok", (label, obj)
    assert obj["modules"] == ["DepMod", "MainMod"], (label, obj["modules"])
    assert list(obj["sources"].keys()) == obj["modules"], (label, obj["sources"])
    assert obj["sources"] == exp_sources, (label, obj["sources"], exp_sources)
PY

# ---------------------------------------------------------------------------
# [LSP dep invalidation] Warm daemon parity across upstream fix, semantic edit, break, and line shift
# ---------------------------------------------------------------------------
echo "  -> [LSP dep invalidation] Warm daemon agrees with batch after upstream fix, semantic change, break, and line shift"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "LSP dependency invalidation regression test failed"
import json, pathlib, subprocess, sys, time

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_inv = pathlib.Path(scratch_str) / "lsp_dep_inv"
d_inv.mkdir(parents=True)
sock = d_inv / "dep.sock"
ctl = ["python3", "tools/feijoa-lsp-ctl.py", "--bin", feijoa, "--socket", str(sock), "--root", str(d_inv)]

up = d_inv / "Up.fj"
down = d_inv / "Down.fj"

up_broken_type = "module Up\n\ndef v : Nat := true\n"
up_good_one = "module Up\n\ndef v : Nat := succ zero\n"
up_good_zero = "module Up\n\ndef v : Nat := zero\n"
up_broken_syntax = "module Up\n\ndef v : Nat := ) (\n"
up_shifted = "module Up\n\n\n\n\ndef v : Nat := succ zero\n"
down_src = "module Down\n\nimport Up\n\ntheorem ok : Up.v = succ zero := <i> succ zero\n"

def check_ctl(path):
    r = subprocess.run(ctl + ["--json", "check", str(path)], capture_output=True, text=True)
    return r.returncode, json.loads(r.stdout)

def check_batch(path):
    r = subprocess.run([feijoa, "check", "--root", str(d_inv), str(path)], capture_output=True, text=True)
    return r.returncode

try:
    # 1. Start broken: check Up (fails), check Down (fails), fix Up, check Up (passes), check Down (MUST pass!)
    up.write_text(up_broken_type, encoding="utf-8")
    down.write_text(down_src, encoding="utf-8")
    rc_u1, j_u1 = check_ctl(up)
    rc_d1, j_d1 = check_ctl(down)
    assert rc_u1 == 1 and not j_u1["ok"], (rc_u1, j_u1)
    assert rc_d1 == 1 and not j_d1["ok"], (rc_d1, j_d1)

    time.sleep(0.02)
    up.write_text(up_good_one, encoding="utf-8")
    rc_u2, j_u2 = check_ctl(up)
    assert rc_u2 == 0 and j_u2["ok"], (rc_u2, j_u2)
    rc_d2, j_d2 = check_ctl(down)
    assert rc_d2 == 0 and j_d2["ok"], f"stale error persisted in Down after fixing and checking Up: {j_d2}"
    assert check_batch(down) == rc_d2

    # 2. Semantic change in Up (still valid on its own!): check Up (passes), check Down (MUST fail, not cachedNoOp!)
    time.sleep(0.02)
    up.write_text(up_good_zero, encoding="utf-8")
    rc_u3, j_u3 = check_ctl(up)
    assert rc_u3 == 0 and j_u3["ok"], (rc_u3, j_u3)
    rc_d3, j_d3 = check_ctl(down)
    assert rc_d3 == 1 and not j_d3["ok"] and not j_d3.get("cachedNoOp"), (
        f"stale ok persisted in Down after semantic edit + check on Up: {j_d3}"
    )
    assert check_batch(down) == rc_d3

    # 3. Restore Up -> check Up + Down (populates goodByReal if open), then break Up on disk -> Down MUST fail!
    time.sleep(0.02)
    up.write_text(up_good_one, encoding="utf-8")
    assert check_ctl(up)[0] == 0
    assert check_ctl(down)[0] == 0

    time.sleep(0.02)
    up.write_text(up_broken_syntax, encoding="utf-8")
    assert check_ctl(up)[0] == 1
    rc_d4, j_d4 = check_ctl(down)
    assert rc_d4 == 1 and not j_d4["ok"], (
        f"goodByReal masked broken Up on disk when checking Down: {j_d4}"
    )
    assert check_batch(down) == rc_d4

    # 4. Line-number shift in Up -> cross-module `def` from Down returns the NEW line number (6), not stale line 3!
    time.sleep(0.02)
    up.write_text(up_shifted, encoding="utf-8")
    assert check_ctl(down)[0] == 0
    r_def = subprocess.run(ctl + ["--json", "def", str(down), "5", "15"], capture_output=True, text=True)
    assert r_def.returncode == 0, (r_def.returncode, r_def.stdout, r_def.stderr)
    loc = json.loads(r_def.stdout)["location"]
    assert loc is not None and loc["file"].endswith("Up.fj") and loc["line"] == 6, loc
finally:
    subprocess.run(ctl + ["stop"], capture_output=True, text=True)
PY

echo "  -> [#94] Section, structure and import-alias errors name the conflict at a 1-based span"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #94 diagnostics"
import json, pathlib, subprocess, sys

feijoa, d = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue94"
(d / "lib").mkdir(parents=True)
(d / "lib" / "A.fj").write_text("module A\n\ndef a : Nat := zero\n")
(d / "lib" / "B.fj").write_text("module B\n\ndef b : Nat := zero\n")
cases = {
    # name: (source after the header, code, line, message fragment)
    "DupField": ("structure Dup : U 0 where\n  x : Nat;\n  x : Bool\nend\n", "DUPLICATE_PARAM", 3, "'x'"),
    "DupParam": ("structure P (A : U 0) (A : U 0) : U 0 where\n  x : A\nend\n", "DUPLICATE_PARAM", 3, "'A'"),
    "DupVar": ("section S\nvariable (n : Nat) (n : Nat)\ndef f : Nat := n\nend S\n", "DUPLICATE_PARAM", 4, "'n'"),
    "IncClash": ("section S\nvariable (n : Nat)\ninclude n\ndef f (n : Nat) : Nat := n\nend S\n", "DUPLICATE_PARAM", 6, "'n'"),
    "Unclosed": ("section Sec1\ndef f : Nat := zero\n", "UNCLOSED_SECTION", 3, "'Sec1'"),
    "Mismatch": ("section Sec1\ndef f : Nat := zero\nend Sec2\n", "SECTION_NAME_MISMATCH", 5, "'section Sec1'"),
    "UnnamedEnd": ("section\ndef f : Nat := zero\nend Sec2\n", "SECTION_NAME_MISMATCH", 5, "unnamed"),
    "AliasClash": ("import A as X\nimport B as X\n\ndef f : Nat := zero\n", "CONFLICTING_IMPORT_ALIAS", 4, "'X'"),
}
for name, (body, code, line, frag) in cases.items():
    f = d / f"{name}.fj"
    f.write_text(f"module {name}\n\n{body}")
    r = subprocess.run([feijoa, "check", "--json", "--root", str(d / "lib"), str(f)], capture_output=True, text=True)
    diag = json.loads(r.stderr)
    assert r.returncode == 1, (name, r.returncode, r.stderr)
    assert diag["code"] == code and diag["span"] == {"line": line, "col": 1}, (name, diag)
    # The module that failed to parse (#103); never the old "" and ".x".
    assert diag["module"] == name and diag["declaration"] is None, (name, diag)
    assert frag in diag["message"], (name, diag["message"])
PY

echo "  -> [#103] A parse error names the module it is in, and end of file is a real position"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #103 parse-error module and span"
import json, pathlib, subprocess, sys

feijoa, d = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue103"
(d / "lib").mkdir(parents=True)
(d / "lib" / "Dep.fj").write_text("module Dep\n\ndef x : Nat := (zero\n")              # ends inside ( at EOF
(d / "lib" / "Mid.fj").write_text("module Mid\n\ndef x : Nat := zero\n\ndef y : Nat := ( zero zero\n\ndef z : Nat := zero\n")
(d / "lib" / "NoNl.fj").write_text("module NoNl\n\ndef x : Nat := (zero")                # no final newline
(d / "User.fj").write_text("module User\n\nimport Dep\n\ndef y : Nat := zero\n")
(d / "User2.fj").write_text("module User2\n\nimport Mid\n")
(d / "User3.fj").write_text("module User3\n\nimport NoNl\n")
(d / "Solo.fj").write_text("module Solo\n\ndef x : Nat := (zero\n")
(d / "lib" / "D1.fj").write_text("module D1\n\ndef x : Nat :=\n")                       # V1 runs out of tokens
(d / "UD1.fj").write_text("module UD1\n\nimport D1\n")

def check(f, *extra):
    r = subprocess.run([feijoa, "check", "--json", *extra, "--root", str(d / "lib"), str(d / f)],
                       capture_output=True, text=True)
    assert r.returncode == 1, (f, r.returncode, r.stderr)
    return json.loads(r.stderr)

cases = [
    # file, module, line, col: an import's error names the import, at the line after its last one
    ("User.fj", "Dep", 4, 1),
    ("User2.fj", "Mid", 7, 1),          # an error before EOF keeps its own position
    ("User3.fj", "NoNl", 3, 21),        # no final newline: just past the last character
    ("Solo.fj", "Solo", 4, 1),          # the checked file itself is named too
]
for f, mod, line, col in cases:
    diag = check(f)
    assert diag["stage"] == "parse" and diag["module"] == mod, (f, diag)
    assert diag["span"] == {"line": line, "col": col}, (f, diag)
human = subprocess.run([feijoa, "check", "--root", str(d / "lib"), str(d / "User.fj")], capture_output=True, text=True)
assert human.returncode == 1 and human.stderr.startswith("Dep:4:1: error[parse/"), human.stderr
v1 = check("User.fj", "--v1-strict")
assert v1["stage"] == "parse" and v1["module"] == "Dep" and v1["span"] == {"line": 3, "col": 16}, v1
v1 = check("UD1.fj", "--v1-strict")    # V1's parser also raises 0:0 when it runs out of tokens
assert v1["stage"] == "parse" and v1["module"] == "D1" and v1["span"] == {"line": 4, "col": 1}, v1
# The LSP's own parse of the open document puts an end-of-file error at the end, not on line 1.
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
s = FeijoaLspSession(root_dir=str(d), extra_roots=[str(d / "lib")], fallback_dir=str(d), feijoa_bin=feijoa)
try:
    r = s.check(str(d / "Solo.fj"))
    eof = [x for x in r["diagnostics"] if x["code"] == "SYNTAX_ERROR"]
    assert len(eof) == 1 and (eof[0]["line"], eof[0]["column"]) == (4, 1), r["diagnostics"]
    # An import's error is shown on the line that imports it, naming the module and its position.
    r = s.check(str(d / "User.fj"))
    imp = [x for x in r["diagnostics"] if x["code"] == "SYNTAX_ERROR"]
    assert len(imp) == 1 and imp[0]["line"] == 3 and "in module Dep at 4:1" in imp[0]["message"], r["diagnostics"]
finally:
    s.close()

# Issue #131: when the root file's stem differs from its declared module (Foo/Bar.fj or my-file.fj),
# parse/lex errors report the declared module name, or null when the module header itself does not parse.
(d / "Foo").mkdir(parents=True, exist_ok=True)
(d / "Foo" / "Bar.fj").write_text("module Foo.Bar\n\ndef a : Nat := (\n")
(d / "my-file.fj").write_text("module Foo.Bar\n\ndef a : Nat := (\n")
(d / "my-lex-body.fj").write_text("module Foo.Bar\n\ndef a : Nat := $\n")
(d / "my-headerless.fj").write_text("def a : Nat := (\n")
(d / "my-bad-hdr.fj").write_text("module (\ndef a : Nat := zero\n")
(d / "my-lex-hdr.fj").write_text("module $\ndef a : Nat := zero\n")

for rel, exp_stage in (("Foo/Bar.fj", "parse"), ("my-file.fj", "parse"), ("my-lex-body.fj", "lex")):
    for flags in ([], ["--v1-strict"], ["--goals"], ["--cache-dir", str(d / "cache131")]):
        diag = check(rel, *flags)
        assert diag["stage"] == exp_stage and diag["module"] == "Foo.Bar", (rel, flags, diag)
        assert diag["span"]["line"] in (3, 4), (rel, flags, diag)
    r_ext = subprocess.run([feijoa, "extract", "--json", "--entry", "Foo.Bar.a", str(d / rel)],
                           capture_output=True, text=True)
    assert r_ext.returncode == 1 and json.loads(r_ext.stderr)["module"] == "Foo.Bar", r_ext.stderr
human_bar = subprocess.run([feijoa, "check", str(d / "Foo" / "Bar.fj")], capture_output=True, text=True)
assert human_bar.returncode == 1 and human_bar.stderr.startswith("Foo.Bar:4:1: error[parse/"), human_bar.stderr

for rel, exp_stage in (("my-headerless.fj", "parse"), ("my-bad-hdr.fj", "parse"), ("my-lex-hdr.fj", "lex")):
    for flags in ([], ["--v1-strict"], ["--goals"], ["--cache-dir", str(d / "cache131")]):
        diag = check(rel, *flags)
        assert diag["stage"] == exp_stage and diag["module"] is None, (rel, flags, diag)
        assert diag["span"]["line"] >= 1, (rel, flags, diag)
human_hdr = subprocess.run([feijoa, "check", str(d / "my-headerless.fj")], capture_output=True, text=True)
assert human_hdr.returncode == 1 and human_hdr.stderr.startswith("1:1: error[parse/"), human_hdr.stderr
PY

echo "  -> [#109] Projection hover picks the declaration by position and stops at section items"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #109 projection hover scope"
import pathlib, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue109"
w.mkdir(parents=True)
(w / "Other.fj").write_text("module Other\nstructure P : U 0 where\n  v : Nat\nend\n")
(w / "Other2.fj").write_text("module Other2\nstructure Q : U 0 where\n  v : Nat\nend\n")
files = {
    "Sec": ["module Sec", "import Other", "import Other2",
            "def a (q : Q) : Nat := q.v",                                   # 4
            "section S",
            "variable (p : P) (h : Path Nat p.v p.v)",                      # 6
            "include h",
            "def b : Nat := zero",
            "end S",
            "def c (p : P) : Nat := p.v"],                                  # 10
    "Same": ["module Same", "import Other", "import Other2",
             "def a (q : Q) : Nat := q.v  def b (p : P) : Nat := p.v"],     # 4
    "Tail": ["module Tail", "import Other", "import Other2",
             "def a (q : Q) : Nat :=",
             "  q.v  def b (p : P) : Nat := p.v",                           # 5
             "section T",
             "variable (p : P)",
             "  (h : Path Nat p.v p.v) def d (r : Q) : Nat := r.v",         # 8
             "end T"],
    "Struct": ["module Struct", "import Other",
               "structure R (p : P) (e : Path Nat p.v p.v) : U 0 where",    # 3
               "  y : Path Nat p.v p.v",                                    # 4
               "end",
               "structure R1 (p : P) : U 0 where x : Path Nat p.v p.v end"],  # 6
}
for name, lines in files.items():
    (w / f"{name}.fj").write_text("\n".join(lines) + "\n")
    r = subprocess.run([feijoa, "check", "--root", str(w), str(w / f"{name}.fj")], capture_output=True, text=True)
    assert r.returncode == 0, (name, r.stdout, r.stderr)

def col(name, line, needle, nth=0):
    """1-based column of the last character of the nth `needle` on `line` of file `name`."""
    text, i = files[name][line - 1], -1
    for _ in range(nth + 1):
        i = text.index(needle, i + 1)
    return i + len(needle)

def ask(s, name, line, needle, nth=0):
    f, c = str(w / f"{name}.fj"), col(name, line, needle, nth)
    return s.hover(f, line, c)["markdown"], s.definition(f, line, c)["location"]

def expect(s, name, line, needle, want, nth=0):
    h, d = ask(s, name, line, needle, nth)
    if want is None:
        assert h is None and d is None, (name, line, needle, "expected no answer", h, d)
    else:
        mod, proj = want
        assert h and proj in h and d and d["file"].endswith(mod + ".fj"), (name, line, needle, want, h, d)

s = FeijoaLspSession(root_dir=str(w), fallback_dir=str(w), feijoa_bin=feijoa)
try:
    for name in files:
        assert s.check(str(w / f"{name}.fj"))["ok"], name
    # Inside a declaration's own text the projection resolves.
    expect(s, "Sec", 4, "q.v", ("Other2", "Q_v"))
    expect(s, "Sec", 10, "p.v", ("Other", "P_v"))
    expect(s, "Struct", 3, "p.v", ("Other", "P_v"))          # a structure's own line
    expect(s, "Struct", 4, "p.v", ("Other", "P_v"))          # a field line
    expect(s, "Struct", 6, "p.v", ("Other", "P_v"))          # a one-line structure
    # Two declarations on one line, and a tail on the next declaration's line: by position (#109).
    expect(s, "Same", 4, "q.v", ("Other2", "Q_v"))
    expect(s, "Same", 4, "p.v", ("Other", "P_v"))
    expect(s, "Tail", 5, "q.v", ("Other2", "Q_v"))
    expect(s, "Tail", 5, "p.v", ("Other", "P_v"))
    expect(s, "Tail", 8, "r.v", ("Other2", "Q_v"))
    # A section item is not part of the declaration before it: no answer, never Q_v (#109).
    expect(s, "Sec", 6, "p.v", None)
    expect(s, "Tail", 8, "p.v", None)
finally:
    s.close()
PY

echo "  -> [#155] A named hole inside refine is rejected by feijoa check, and reported as itself"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #155 named holes in refine"
import json, pathlib, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue155"
w.mkdir(parents=True)
(w / "Sym.fj").write_text("module Sym\n"
                          "theorem symT (x y : Nat) (p : Path Nat x y) : Path Nat y x := by { sym; exact p }\n")
sub = "theorem r (x y : Nat) (p : Path Nat x y) : Path Nat y x := by { refine symT _ _ ?sub; exact p }\n"
(w / "Sub.fj").write_text("module Sub\nimport Sym\n" + sub)
(w / "Wild.fj").write_text("module Wild\nimport Sym\n" + sub.replace("?sub", "_"))
(w / "Later.fj").write_text("module Later\nimport Sym\n" + sub +
                            "theorem b : Sigma (a : Unit) * Unit := by { refine (?first, ?second); exact tt }\n")

def check(f, *extra):
    r = subprocess.run([feijoa, "check", "--json", "--root", str(w), *extra, str(w / f)],
                       capture_output=True, text=True)
    return r.returncode, (json.loads(r.stderr.splitlines()[-1]) if r.stderr.strip() else None)

# `_` checks; `?sub`, closed by the later `exact p`, is rejected as a named hole (#155).
assert check("Wild.fj")[0] == 0
rc, d = check("Sub.fj")
assert rc == 1 and d["code"] == "UNSOLVED_HOLE" and d["stage"] == "validate" and d["declaration"] == "Sub.r", d
# With its dependency cached, --strict-cache still reports the source's own named hole, never
# CACHE_TAMPERED: the hole does not depend on any cached object.
cache = w / "cache"
assert check("Wild.fj", "--cache-dir", str(cache))[0] == 0
rc, d = check("Sub.fj", "--cache-dir", str(cache), "--strict-cache")
assert rc == 1 and d["code"] == "UNSOLVED_HOLE" and d["stage"] == "validate", d

s = FeijoaLspSession(root_dir=str(w), fallback_dir=str(w), feijoa_bin=feijoa)
try:
    # Alone, the closed named hole is the error feijoa check gives.
    r = s.check(str(w / "Sub.fj"))
    assert not r["ok"] and [d["code"] for d in r["diagnostics"]] == ["UNSOLVED_HOLE"], r["diagnostics"]
    # Before a declaration with an open goal, that goal is still shown.
    r = s.check(str(w / "Later.fj"))
    msgs = [d["message"] for d in r["diagnostics"]]
    assert not r["ok"] and any("?second" in m for m in msgs), r["diagnostics"]
finally:
    s.close()
PY

echo "  -> [#119] Projection hover on (e).field and on every segment of x.a.b"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #119 postfix projection hover"
import pathlib, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue119"
(w / "Lib").mkdir(parents=True)
(w / "Other.fj").write_text("module Other\nstructure P : U 0 where\n  val : Nat\nend\n"
                            "structure S : U 0 extends P where\n  extra : Nat\nend\n"
                            "def pz : P := P_mk zero\n")
# `Lib` declares `Base`, and `Lib.Base` is also a module: the checker reads `Lib.Base.b` with the
# longest module prefix.
(w / "Lib.fj").write_text("module Lib\nimport Other\ndef Base : P := P_mk zero\n")
(w / "Lib" / "Base.fj").write_text("module Lib.Base\nimport Other\ndef b : P := P_mk zero\n")
files = {
    "Test": ["module Test", "import Other", "import Lib", "import Lib.Base",
             "def val : Nat := zero",
             "def T : U 0 := Nat",
             "def mkP (n : Nat) : P := P_mk n",
             "def parenNoShadow (n : Nat) : Nat := (S_mk (P_mk n) n).extra",   # 8
             "def parenShadow (n : Nat) : Nat := (mkP n).val",                 # 9
             "def chainTest (s : S) : Nat := s.toP.val",                       # 10
             "def qualChain : Nat := Other.pz.val",                            # 11
             "def dotted : P := Lib.Base.b",                                   # 12
             "def deep : Nat := Lib.Base.b.val",                               # 13
             "def parenNl (n : Nat) : Nat := (mkP n)",
             "  .val",                                                         # 15
             "def bindA : PathP (i. T) zero zero := <i> zero",                 # 16
             "def bindB : PathP (i .T) zero zero := <i> zero"],                # 17
    "AliasT": ["module AliasT", "import Other as R",
               "def ra : Nat := R.pz.val"],                                    # 3
    "Broken": ["module Broken", "import Other",
               "def val : Nat := zero",
               "def mkP (n : Nat) : P := P_mk n",
               "def bad (n : Nat) : Bool := (mkP n).val"],                     # 5
}
for name, lines in files.items():
    (w / f"{name}.fj").write_text("\n".join(lines) + "\n")
for name in ("Test", "AliasT"):
    r = subprocess.run([feijoa, "check", "--root", str(w), str(w / f"{name}.fj")], capture_output=True, text=True)
    assert r.returncode == 0, (name, r.stdout, r.stderr)

def ask(s, name, line, needle):
    """Hover and definition at the last character of `needle` on `line` of file `name`."""
    f, c = str(w / f"{name}.fj"), files[name][line - 1].index(needle) + len(needle)
    return s.hover(f, line, c)["markdown"], s.definition(f, line, c)["location"]

def selected_text(loc):
    tlines = pathlib.Path(loc["file"]).read_text().splitlines()
    assert loc["line"] == loc["endLine"], loc
    return tlines[loc["line"] - 1][loc["column"] - 1 : loc["endColumn"] - 1]

expected_sel = {
    "Other.S_extra": "extra",
    "Other.P_val": "val",
    "Other.S_toP": "P",
    "Other.pz": "pz",
    "Lib.Base.b": "b",
    "Test.T": "T",
}

def expect(s, name, line, needle, want):
    h, d = ask(s, name, line, needle)
    if want is None:
        assert h is None and d is None, (name, line, needle, "expected no answer", h, d)
    else:
        mod, decl = want
        assert h and f"{decl} :" in h and d and d["file"].endswith(mod + ".fj"), (name, line, needle, want, h, d)
        sel = selected_text(d)
        assert sel == expected_sel[decl], (name, line, needle, decl, sel, d)

s = FeijoaLspSession(root_dir=str(w), fallback_dir=str(w), feijoa_bin=feijoa)
try:
    assert s.check(str(w / "Test.fj"))["ok"] and s.check(str(w / "AliasT.fj"))["ok"]
    # `(e).field`: a projection, never a declaration that shares the field's name.
    expect(s, "Test", 8, ").extra", ("Other", "Other.S_extra"))
    expect(s, "Test", 9, ").val", ("Other", "Other.P_val"))
    # Every segment of a chain after the first is a projection, not only the last.
    expect(s, "Test", 10, "s.toP", ("Other", "Other.S_toP"))
    expect(s, "Test", 10, "toP.val", ("Other", "Other.P_val"))
    # A qualified name followed by a projection, through a module or an alias.
    expect(s, "Test", 11, "Other.pz", ("Other", "Other.pz"))
    expect(s, "Test", 11, "pz.val", ("Other", "Other.P_val"))
    expect(s, "AliasT", 3, "R.pz", ("Other", "Other.pz"))
    # The longest module prefix, as the checker reads it: `Base` is part of `Lib.Base`, never `Lib.Base`
    # the declaration in `Lib`.
    expect(s, "Test", 12, "Lib.Base", ("Base", "Lib.Base.b"))
    expect(s, "Test", 13, "Lib.Base", None)
    expect(s, "Test", 13, "Base.b", ("Base", "Lib.Base.b"))
    expect(s, "Test", 13, "b.val", ("Other", "Other.P_val"))
    # `)` then `.` across a line break is still `(e).field`. A `.` after a binder variable is not:
    # `T` is the declaration, as before.
    expect(s, "Test", 15, ".val", ("Other", "Other.P_val"))
    expect(s, "Test", 16, " T", ("Test", "Test.T"))
    expect(s, "Test", 17, ".T", ("Test", "Test.T"))
    # A declaration that does not check: no answer, never the local `val`.
    assert not s.check(str(w / "Broken.fj"))["ok"]
    expect(s, "Broken", 5, ").val", None)
    # Issue #160: in an editing session where `Test.fj` checked (populating `fallbackDecls` with
    # `Test.val` and `Test.T`), adding a lex error (`2n`) after or before `(mkP n).val` / `  .val`
    # keeps `Test.T` resolving while `(mkP n).val` and `  .val` give no answer (never `Test.val`).
    orig_test = list(files["Test"])
    assert s.check(str(w / "Test.fj"))["ok"]
    files["Test"] = orig_test + ["def badLex : Nat := 2n"]
    (w / "Test.fj").write_text("\n".join(files["Test"]) + "\n")
    assert not s.check(str(w / "Test.fj"))["ok"]
    expect(s, "Test", 9, ").val", None)
    expect(s, "Test", 15, ".val", None)
    expect(s, "Test", 16, " T", ("Test", "Test.T"))
    files["Test"] = orig_test[:6] + ["def earlyLex : Nat := 2n"] + orig_test[6:]
    (w / "Test.fj").write_text("\n".join(files["Test"]) + "\n")
    assert not s.check(str(w / "Test.fj"))["ok"]
    expect(s, "Test", 10, ").val", None)
    expect(s, "Test", 16, ".val", None)
    expect(s, "Test", 6, "Nat", None)
finally:
    s.close()
PY

echo "  -> [#105] LSP error paths honor the document's import filters and aliases"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #105 LSP error-path import specs"
import pathlib, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue105"
w.mkdir(parents=True)
(w / "Other2.fj").write_text("module Other2\ndef visible : Nat := zero\ndef hidden : Nat := zero\n")
(w / "RecMod.fj").write_text("module RecMod\ndef two : Nat := succ (succ zero)\n")
(w / "Broken.fj").write_text("module Broken\ndef bad : Nat := true\n")
(w / "Good.fj").write_text("module Good\ndef ok : Nat := zero\n")
(w / "Extra.fj").write_text("module Extra\ndef e : Nat := zero\n")
HEAD = "import Other2 (visible)\nimport RecMod as R\n"      # lines 2-3
BODY = "import {dep}\ndef a : Nat := hidden\ndef b : Nat := R.two\n"   # 4: dep, 5: hidden, 6: R.two
BROKEN_PARSE = "def c : Nat := (\n"
BROKEN_LEX = "def c : Nat := 2n\n"

def write(f, head, dep, broken=""):
    f.write_text(f"module {f.stem}\n" + head + BODY.format(dep=dep) + broken)

def at(s, f, line, col):
    return s.hover(str(f), line, col)["markdown"], s.definition(str(f), line, col)["location"]

def expect_filters(s, f, why):
    h, d = at(s, f, 5, 17)
    assert h is None and d is None, (why, "a filtered-out name got a hover or definition", h, d)
    h, d = at(s, f, 6, 19)
    assert h is not None and "RecMod.two" in h and d is not None and d["file"].endswith("RecMod.fj"), \
        (why, "the alias was not resolved", h, d)

s = FeijoaLspSession(root_dir=str(w), fallback_dir=str(w), feijoa_bin=feijoa)
try:
    # An analysis that loads the imports first, as in an editing session: it indexes RecMod,
    # Other2, and Extra in modPrefixCache, so the hovers below depend only on the snapshot's
    # import list and specs.
    (w / "WarmExtra.fj").write_text("module WarmExtra\nimport Extra\n")
    s.check(str(w / "WarmExtra.fj"))
    f = w / "ClientGood.fj"
    write(f, HEAD, "Good")
    s.check(str(f))
    expect_filters(s, f, "document that loads")
    # Each error path honors the document's import filters and aliases (issues #105, #130, #143).
    for dep, code, why in [("Broken", "TYPE_MISMATCH", "dependency check error"),
                           ("Missing", "MISSING_MODULE", "module graph load error")]:
        f = w / f"Client{dep}.fj"
        write(f, HEAD, dep)
        assert code in [x["code"] for x in s.check(str(f))["diagnostics"]], why
        expect_filters(s, f, why)
    for tag, tail in [("parse", BROKEN_PARSE), ("lex", BROKEN_LEX)]:
        f = w / f"ClientEdit_{tag}.fj"
        write(f, HEAD, "Good")
        s.check(str(f))
        write(f, HEAD, "Good", broken=tail)
        assert s.check(str(f))["diagnostics"], f"{tag} error"
        expect_filters(s, f, f"{tag} error")
        # Editing imports alongside a parse/lex error updates both impSpecs and impMods (#130, #143).
        f_al = w / f"ClientAlias_{tag}.fj"
        write(f_al, HEAD, "Good")
        s.check(str(f_al))
        f_al.write_text(f"module {f_al.stem}\nimport Other2 (visible)\nimport Other2 as R\nimport Good\n"
                        f"def a : Nat := R.hidden\ndef b : Nat := R.two\n" + tail)
        s.check(str(f_al))
        h_rh, d_rh = at(s, f_al, 5, 19)
        assert h_rh is not None and "Other2.hidden" in h_rh and d_rh is not None and d_rh["file"].endswith("Other2.fj"), \
            (tag, "moved alias did not resolve R.hidden (rules out impSpecs=[])", h_rh, d_rh)
        h_rt, d_rt = at(s, f_al, 6, 19)
        assert (h_rt is None or "RecMod.two" not in h_rt) and (d_rt is None or not d_rt["file"].endswith("RecMod.fj")), \
            (tag, "moved alias still resolved R.two to RecMod", h_rt, d_rt)
        f_op = w / f"ClientOpen_{tag}.fj"
        write(f_op, HEAD, "Good")
        s.check(str(f_op))
        write(f_op, "import Other2\nimport RecMod as R\n", "Good", broken=tail)
        s.check(str(f_op))
        h_hid, _ = at(s, f_op, 5, 17)
        h_two, _ = at(s, f_op, 6, 19)
        assert h_hid is not None and "Other2.hidden" in h_hid and h_two is not None and "RecMod.two" in h_two, \
            (tag, "relaxed filter must resolve both hidden and R.two (rules out impSpecs=[])", h_hid, h_two)
        # Adding a new import (`Extra`) in an edit with a parse/lex error updates `impMods` (#143).
        f_add = w / f"ClientAddImp_{tag}.fj"
        write(f_add, HEAD, "Good")
        s.check(str(f_add))
        f_add.write_text(f"module {f_add.stem}\n" + HEAD + "import Extra\ndef useE : Nat := e\n" + tail)
        s.check(str(f_add))
        h_e, d_e = at(s, f_add, 5, 19)
        assert h_e is not None and "Extra.e" in h_e and d_e is not None and d_e["file"].endswith("Extra.fj"), \
            (tag, "added import Extra not visible in impMods on error path", h_e, d_e)
        # Opening a fresh file (`prevSnap? = none`) with a parse/lex error populates `impMods` (#143).
        f_fresh = w / f"ClientFresh_{tag}.fj"
        f_fresh.write_text(f"module {f_fresh.stem}\n" + HEAD + "import Extra\ndef a : Nat := hidden\ndef b : Nat := R.two\ndef u : Nat := e\n" + tail)
        s.check(str(f_fresh))
        expect_filters(s, f_fresh, f"fresh {tag} error")
        h_fe, _ = at(s, f_fresh, 7, 16)
        assert h_fe is not None and "Extra.e" in h_fe, (tag, "fresh error snapshot missed Extra.e", h_fe)
finally:
    s.close()

# The pre-check path (here IMPORT_LIMIT_EXCEEDED) honors them too, including newly added imports (#143).
s = FeijoaLspSession(root_dir=str(w), fallback_dir=str(w), feijoa_bin=feijoa, max_imports=2)
try:
    (w / "WarmExtra2.fj").write_text("module WarmExtra2\nimport Extra\n")
    s.check(str(w / "WarmExtra2.fj"))
    f = w / "LimitGood.fj"
    f.write_text("module LimitGood\n" + HEAD + "def a : Nat := hidden\ndef b : Nat := R.two\n")
    s.check(str(f))
    f = w / "LimitOver.fj"
    f.write_text("module LimitOver\n" + HEAD + "import Extra\ndef a : Nat := hidden\ndef b : Nat := R.two\ndef u : Nat := e\n")
    assert "IMPORT_LIMIT_EXCEEDED" in [x["code"] for x in s.check(str(f))["diagnostics"]], "import limit"
    expect_filters(s, f, "import limit (pre-check)")
    h_le, _ = at(s, f, 7, 16)
    assert h_le is not None and "Extra.e" in h_le, ("import limit missed Extra.e", h_le)
finally:
    s.close()
PY

echo "  -> [#95] LSP hover and definition on a postfix field projection r.field (from the check report)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #95 field-projection hover/definition"
import pathlib, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue95"
w.mkdir()
(w / "RecMod.fj").write_text("module RecMod\nstructure MyRec : U 0 where\n  fieldA : Nat;\n  fieldB : Bool\nend\n"
                             "def two : Nat := succ (succ zero)\n"
                             "def MyRec_dbl (r : MyRec) : Nat := r.fieldA\n")
(w / "Other.fj").write_text("module Other\nstructure P : U 0 where\n  v : Nat\nend\n")
(w / "Other2.fj").write_text("module Other2\nstructure Q : U 0 where\n  v : Nat\nend\n")

good = [
    "module UseRec",
    "import RecMod",
    "import RecMod as R",
    "import Other (P)",
    "import Other2",
    "def k2 (a : Nat) (b : Nat) : Nat := a",
    "def getA (r : MyRec) : Nat := r.fieldA",          # 7
    "structure Local : U 0 where",
    "  fieldL : Nat",                                   # 9
    "end",
    "def getL (l : Local) : Nat := l.fieldL",          # 11
    "def getV (p : P) : Nat := p.v",                    # 12
    "def getW (q : Q) : Nat := q.v",                    # 13
    "def getR (r : R.MyRec) : Bool := r.fieldB",        # 14
    "def sh (p : P) : Q -> Nat := fun p => p.v",        # 15: the inner p : Q
    "def dp (x : P) (x : Q) : Nat := x.v",              # 16: the later x : Q
    "def both (p : P) (q : Q) : Nat := k2 p.v q.v",     # 17: P_v and Q_v in one declaration
    "def useDbl (r : MyRec) : Nat := k2 (MyRec_dbl r) r.fieldA",  # 18
    "def t : Nat := RecMod.two",                        # 19
    "structure B : U 0 where",
    "  v : Nat",
    "end",
    "structure T : U 0 extends B where",
    "  w : Nat",
    "end",
    "def ft (t : T) : Nat := t.v",                      # 26: inherited, B_v (T_toB t)
    "def fp (t : T) : B := t.toB",                      # 27: the parent projection
]
f = w / "UseRec.fj"
f.write_text("\n".join(good) + "\n")
assert subprocess.run([feijoa, "check", "--root", str(w), str(f)], capture_output=True).returncode == 0

def expect(s, path, lines, cases):
    """cases: (line, needle, offset into needle, expected substring of the hover, or None)."""
    for ln, needle, k, want in cases:
        c = lines[ln - 1].index(needle) + 1 + k
        h = s.hover(str(path), ln, c)["markdown"]
        loc = s.definition(str(path), ln, c)["location"]
        if want is None:
            assert h is None and loc is None, (path.name, ln, needle, h, loc)
        else:
            assert h and want in h and loc is not None, (path.name, ln, needle, h, loc)

s = FeijoaLspSession(root_dir=str(w), feijoa_bin=feijoa)
try:
    assert s.check(str(f))["ok"] is True
    expect(s, f, good, [
        (7, "r.fieldA", 3, "RecMod.MyRec_fieldA"),
        (7, "r.fieldA", 0, None),                       # on the receiver, not the field
        (11, "l.fieldL", 3, "UseRec.Local_fieldL"),
        (12, "p.v", 2, "Other.P_v"),
        (13, "q.v", 2, "Other2.Q_v"),
        (14, "r.fieldB", 3, "RecMod.MyRec_fieldB"),
        (15, "p.v", 2, "Other2.Q_v"),
        (16, "x.v", 2, "Other2.Q_v"),
        (17, "p.v", 2, None),                           # two projections named _v: no guess
        (18, "r.fieldA", 3, "RecMod.MyRec_fieldA"),
        (19, "RecMod.two", 8, "RecMod.two"),
        (26, "t.v", 2, "UseRec.B_v"),
        (27, "t.toB", 3, "UseRec.T_toB"),
    ])
    def sel_at(loc):
        tlines = pathlib.Path(loc["file"]).read_text().splitlines()
        assert loc["line"] == loc["endLine"], loc
        return tlines[loc["line"] - 1][loc["column"] - 1 : loc["endColumn"] - 1]

    c = good[6].index("r.fieldA") + 1 + 3
    loc = s.definition(str(f), 7, c)["location"]
    assert loc["file"].endswith("RecMod.fj") and loc["line"] == 3 and sel_at(loc) == "fieldA", loc
    loc = s.definition(str(f), 11, good[10].index("l.fieldL") + 4)["location"]
    assert loc["file"].endswith("UseRec.fj") and loc["line"] == 9 and sel_at(loc) == "fieldL", loc
    loc_two = s.definition(str(f), 19, good[18].index("RecMod.two") + 9)["location"]
    assert loc_two["file"].endswith("RecMod.fj") and loc_two["line"] == 6 and sel_at(loc_two) == "two", loc_two
    loc_dbl = s.definition(str(f), 18, good[17].index("MyRec_dbl") + 4)["location"]
    assert loc_dbl["file"].endswith("RecMod.fj") and loc_dbl["line"] == 7 and sel_at(loc_dbl) == "MyRec_dbl", loc_dbl
    loc_tob = s.definition(str(f), 27, good[26].index("t.toB") + 4)["location"]
    assert loc_tob["file"].endswith("UseRec.fj") and loc_tob["line"] == 23 and sel_at(loc_tob) == "B", loc_tob

    # An open hole in a later declaration: the declarations before it checked, and still resolve.
    # A qualified name in the document's own module is never read as a projection, even when the
    # older index it is looked up in lacks it.
    holed = good + ["def vv : Nat := zero", "def h (p : P) : Nat := k2 p.v UseRec.vv", "def later : Nat := ?h"]
    f.write_text("\n".join(holed) + "\n")
    s.check(str(f))
    expect(s, f, holed, [(7, "r.fieldA", 3, "RecMod.MyRec_fieldA"), (29, "p.v", 2, "Other.P_v")])
    c = holed[28].index("UseRec.vv") + 1 + 7
    h = s.hover(str(f), 29, c)["markdown"] or ""
    assert "P_v" not in h, h

    # An imported module's index is newer than this document's check: P's field is renamed, so
    # the reference Other.P_v is gone from it. `both` must not now resolve `p.v` to Q_v.
    f.write_text("\n".join(good) + "\n")
    assert s.check(str(f))["ok"] is True
    other = w / "Other.fj"
    other.write_text("module Other\nstructure P : U 0 where\n  w : Nat\nend\n")
    s.check(str(other))
    expect(s, f, good, [(17, "p.v", 2, None)])

    # A parse error: the index is the older text's, which need not match this one, so nothing
    # resolves (here line 7 is unchanged, and the older index would still name MyRec_fieldA).
    broken = good + ["def y : Nat := ("]
    f.write_text("\n".join(broken) + "\n")
    s.check(str(f))
    expect(s, f, broken, [(7, "r.fieldA", 3, None)])
finally:
    s.close()

# Code the checker rejects gets nothing: no declaration here checks.
bad = [
    "module BadUse",
    "import RecMod",
    "import RecMod as R",
    "def a : Nat := RecMod.fieldA",
    "def b (r : MyRec) : Nat := r.dbl",
    "def c (r : MyRec) : MyRec := r.mk",
    "def d : Nat := R.fieldA",
    "def e (z : Nat) : Nat := qq.fieldA",
    "def g (n : Nat) : Nat := n.fieldA",
]
fb = w / "BadUse.fj"
fb.write_text("\n".join(bad) + "\n")
s = FeijoaLspSession(root_dir=str(w), feijoa_bin=feijoa)
try:
    expect(s, fb, bad, [(4, "RecMod.fieldA", 8, None), (5, "r.dbl", 3, None), (6, "r.mk", 3, None),
                        (7, "R.fieldA", 3, None), (8, "qq.fieldA", 4, None), (9, "n.fieldA", 3, None)])
finally:
    s.close()
PY

echo "  -> [#399] LSP hover and definition on a method name; no answer where a binder or a global could own the name"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #399 method hover/definition"
import pathlib, re, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue399"
w.mkdir()
(w / "Cls.fj").write_text("module Cls\nstructure HasPt (A : U 0) : U 0 where\n  pt : A;\n  qt : A\nend\n"
                          "structure HasH (A : U 0) : U 0 where\n  h : A\nend\n")
good = [
    "module UseCls",
    "import Cls",
    "def k {A : U 0} (x : A) (y : A) : A := x",
    "def m1 {A : U 0} [H : HasPt A] : A := pt",                    # 4: a method
    "def m2 {A : U 0} [H : HasPt A] (pt : A) : A := pt",           # 5: a parameter named pt
    "def m3 {A : U 0} [H : HasPt A] : A -> A := fun pt => pt",     # 6: a lambda binder named pt
    "def m4 {A : U 0} [H : HasPt A] : A := k (let pt := qt in pt) pt",  # 7: bound in one scope
    "def qt2 : Nat := zero",
    "def m5 : Nat := qt2",                                         # 9: a global
    "theorem m6 {A : U 0} [H : HasPt A] : Path A qt qt := by { rfl }",  # 10: a method, in a theorem
    "theorem m7 {A : U 0} [H : HasH A] : Path A h h := by { rfl }",      # 11: a method named h
    "theorem m8 {A : U 0} [H : HasH A] (b : Bool) : Path A h h := by { cases b; rfl; rfl }",  # 12
    "structure Loc : U 0 where",
    "  lf : Nat",                                                  # 14: a field declaration
    "end",
    "def m9 [L : Loc] : Nat := lf",                                # 16: a local structure's method
    "def m10 {A : U 0} [H : HasPt A] : A := k pt qt",              # 17: two methods
]
f = w / "UseCls.fj"
f.write_text("\n".join(good) + "\n")
r = subprocess.run([feijoa, "check", "--root", str(w), str(f)], capture_output=True, text=True)
assert r.returncode == 0, r.stdout + r.stderr

def expect(s, path, lines, cases):
    """cases: (line, name, which occurrence of it as a whole word, expected substring of the hover, or None)."""
    for ln, needle, occ, want in cases:
        c = [m.start() for m in re.finditer(r"(?<![\w.])" + re.escape(needle) + r"(?![\w.])", lines[ln - 1])][occ] + 1
        h = s.hover(str(path), ln, c)["markdown"]
        loc = s.definition(str(path), ln, c)["location"]
        if want is None:
            assert h is None and loc is None, (path.name, ln, needle, occ, h, loc)
        else:
            assert h and want in h and loc is not None, (path.name, ln, needle, occ, h, loc)
    return loc

s = FeijoaLspSession(root_dir=str(w), feijoa_bin=feijoa)
try:
    assert s.check(str(f))["ok"] is True
    expect(s, f, good, [
        (4, "pt", 0, "Cls.HasPt_pt"),
        (5, "pt", 0, None), (5, "pt", 1, None),       # the parameter and its use
        (6, "pt", 0, None), (6, "pt", 1, None),       # the binder and its use
        (7, "pt", 0, None), (7, "pt", 1, None), (7, "pt", 2, None),  # bound somewhere: no guess
        (7, "qt", 0, "Cls.HasPt_qt"),                 # an unbound method beside them
        (9, "qt2", 0, "UseCls.qt2"),                  # a global named like no field
        (10, "qt", 0, "Cls.HasPt_qt"), (10, "qt", 1, "Cls.HasPt_qt"),
        (11, "h", 0, "Cls.HasH_h"), (11, "h", 1, "Cls.HasH_h"),
        (12, "h", 0, None),                         # `cases` may name a hypothesis h
        (14, "lf", 0, None),                          # the field's own declaration
        (16, "lf", 0, "UseCls.Loc_lf"),
        (17, "pt", 0, "Cls.HasPt_pt"), (17, "qt", 0, "Cls.HasPt_qt"),
        (4, "HasPt", 0, "Cls.HasPt"), (4, "H", 0, None),
    ])
    def sel_at(loc):
        tlines = pathlib.Path(loc["file"]).read_text().splitlines()
        assert loc["line"] == loc["endLine"], loc
        return tlines[loc["line"] - 1][loc["column"] - 1 : loc["endColumn"] - 1]
    loc = s.definition(str(f), 4, good[3].rindex("pt") + 1)["location"]
    assert loc["file"].endswith("Cls.fj") and loc["line"] == 3 and sel_at(loc) == "pt", loc
    loc = s.definition(str(f), 16, good[15].rindex("lf") + 1)["location"]
    assert loc["file"].endswith("UseCls.fj") and loc["line"] == 14 and sel_at(loc) == "lf", loc

    # A global named like the field: the global answers, and the method is not read.
    shadow = good + ["def pt : Nat := zero", "def m11 : Nat := pt"]
    f.write_text("\n".join(shadow) + "\n")
    s.check(str(f))
    expect(s, f, shadow, [(18, "pt", 0, "UseCls.pt")])
    assert "UseCls.pt" in s.hover(str(f), 19, len(shadow[18]))["markdown"]

    # A second structure with the field pt: the method is ambiguous, nothing checks, no answer.
    amb = good + ["structure Other : U 0 where", "  pt : Nat", "end"]
    f.write_text("\n".join(amb) + "\n")
    s.check(str(f))
    expect(s, f, amb, [(4, "pt", 0, None)])
finally:
    s.close()
PY

echo "  -> [#415] LSP hover and definition give no global for a one-segment name the declaration binds"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "issue #415 shadowed-global hover/definition"
import pathlib, re, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue415"
w.mkdir()
src = [
    "module Shadow",
    "",
    "def twice (n : Nat) : Nat := n",
    "def shadow (twice : Nat) : Nat := twice",                        # 4: a parameter
    "def viaFun : Nat -> Nat := fun (twice : Nat) => twice",          # 5: a fun binder
    "def viaLet : Nat := let twice : Nat := zero in twice",           # 6: a let binder
    "def ctrl : Nat := twice zero",                                   # 7: binds no twice
    "def qual (twice : Nat) : Nat := Shadow.twice twice",             # 8: qualified beside a binder
    "structure Pt : U 0 where",
    "  px : Nat",
    "end",
    "def px : Nat := zero",
    "def usePx (px : Nat) (p : Pt) : Nat := (p).px",                  # 13: a field after (e).
]
f = w / "Shadow.fj"
f.write_text("\n".join(src) + "\n")
r = subprocess.run([feijoa, "check", "--root", str(w), str(f)], capture_output=True, text=True)
assert r.returncode == 0, r.stdout + r.stderr

def expect(s, cases):
    """cases: (line, name, which occurrence of it as a whole word, expected substring of the hover, or None)."""
    for ln, needle, occ, want in cases:
        c = [m.start() for m in re.finditer(r"(?<![\w.])" + re.escape(needle) + r"(?![\w])", src[ln - 1])][occ] + 1
        h = s.hover(str(f), ln, c)["markdown"]
        loc = s.definition(str(f), ln, c)["location"]
        if want is None:
            assert h is None and loc is None, (ln, needle, occ, h, loc)
        else:
            assert h and want in h and loc is not None, (ln, needle, occ, h, loc)

s = FeijoaLspSession(root_dir=str(w), feijoa_bin=feijoa)
try:
    assert s.check(str(f))["ok"] is True
    expect(s, [
        (4, "twice", 0, None), (4, "twice", 1, None),     # the parameter and its use
        (5, "twice", 0, None), (5, "twice", 1, None),     # the fun binder and its use
        (6, "twice", 0, None), (6, "twice", 1, None),     # the let binder and its use
        (8, "twice", 0, None), (8, "twice", 1, None),     # bound in qual: no guess
        (7, "twice", 0, "Shadow.twice"),                  # control: no binder named twice
        (13, "px", 0, None),                              # the parameter px
        (13, "Pt", 0, "Shadow.Pt"),                       # an unbound global beside it
    ])
    # Control: the qualified name answers inside a declaration that binds twice.
    c = src[7].index("Shadow.twice") + len("Shadow.") + 1
    h = s.hover(str(f), 8, c)["markdown"] or ""
    loc = s.definition(str(f), 8, c)["location"]
    assert "Shadow.twice" in h and loc is not None and loc["line"] == 3, (h, loc)
    # Control: the field of (p).px is a projection, not the parameter px or the global px.
    c = src[12].rindex("px") + 1
    h = s.hover(str(f), 13, c)["markdown"] or ""
    assert "Shadow.Pt_px" in h, h
finally:
    s.close()
PY

echo "  -> [#146] feijoa lsp accepts RFC 8259 fractional and exponent numbers in client frames and rejects malformed numbers"
python3 - "$feijoa_bin" <<'PY'
import json, subprocess, sys

feijoa = sys.argv[1]

def frame(raw: str) -> bytes:
    b = raw.encode("utf-8")
    return f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b

def read_frames(data: bytes):
    out = []
    idx = 0
    while idx < len(data):
        hdr_end = data.index(b"\r\n\r\n", idx)
        hdr = data[idx:hdr_end].decode("ascii")
        length = int(hdr.split(":", 1)[1].strip())
        body_start = hdr_end + 4
        out.append(json.loads(data[body_start:body_start + length].decode("utf-8")))
        idx = body_start + length
    return out

payload = b"".join([
    frame('{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"initializationOptions":{"debounceSec":0.5,"maxMs":1e3,"bias":-1.25,"scale":2.5E-3,"zero":0.0}}}'),
    frame('{"jsonrpc":"2.0","method":"initialized","params":{}}'),
    frame('{"jsonrpc":"2.0","method":"workspace/didChangeConfiguration","params":{"settings":{"pollSec":1.0,"alpha":1e+2}}}'),
    frame('{"jsonrpc":"2.0","id":2,"method":"feijoa/stats","params":{}}'),
    frame('{"jsonrpc":"2.0","id":3,"method":"feijoa/stats","params":{"bad":01}}'),
    frame('{"jsonrpc":"2.0","id":4,"method":"feijoa/stats","params":{"bad":1.}}'),
    frame('{"jsonrpc":"2.0","id":5,"method":"feijoa/stats","params":{"bad":1e+}}'),
    frame('{"jsonrpc":"2.0","id":6,"method":"shutdown","params":null}'),
    frame('{"jsonrpc":"2.0","method":"exit"}'),
])
r = subprocess.run([feijoa, "lsp"], input=payload, capture_output=True, timeout=15)
assert r.returncode == 0, f"expected clean exit 0, got {r.returncode}: {r.stderr!r}"
msgs = read_frames(r.stdout)
assert len(msgs) == 6, f"expected 6 JSON-RPC responses, got {len(msgs)}: {msgs}"
assert msgs[0].get("id") == 1 and "result" in msgs[0], f"initialize failed: {msgs[0]}"
assert msgs[1].get("id") == 2 and "result" in msgs[1], f"feijoa/stats failed after float init: {msgs[1]}"
for m, label in zip(msgs[2:5], ("01", "1.", "1e+")):
    err = m.get("error", {})
    assert err.get("code") == -32700, f"expected -32700 on malformed JSON number {label}, got {m}"
assert msgs[5].get("id") == 6 and msgs[5].get("result") is None, f"shutdown failed: {msgs[5]}"
PY

echo "  -> [#132] Errors from checking an imported module land on its import line (or line 1 when indirect) and name the module"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import pathlib, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue132"
w.mkdir(parents=True)
(w / "Good.fj").write_text("module Good\ndef ok : Nat := zero\n")
(w / "Broken.fj").write_text("module Broken\ndef bad : Nat := true\n")
(w / "BrokenElab.fj").write_text("module BrokenElab\ndef bad : Nat := unknownIdent\n")
(w / "Mid.fj").write_text("module Mid\nimport Broken\ndef m : Nat := zero\n")
(w / "C3.fj").write_text("module C3\nimport Good\nimport Broken\ndef z : Nat := zero\n")
(w / "CElab.fj").write_text("module CElab\nimport Good\nimport BrokenElab\ndef z : Nat := zero\n")
(w / "CIndirect.fj").write_text("module CIndirect\nimport Good\nimport Mid\ndef z : Nat := zero\n")
(w / "CMissing.fj").write_text("module CMissing\nimport Good\nimport Missing\ndef z : Nat := zero\n")

s = FeijoaLspSession(root_dir=str(w), fallback_dir=str(w), feijoa_bin=feijoa)
try:
    r_c3 = s.check(str(w / "C3.fj"))
    assert not r_c3["ok"] and len(r_c3["diagnostics"]) == 1, r_c3
    d_c3 = r_c3["diagnostics"][0]
    assert d_c3["line"] == 3 and d_c3["code"] == "TYPE_MISMATCH" and "in module Broken at 2:1:" in d_c3["message"], d_c3

    r_el = s.check(str(w / "CElab.fj"))
    assert not r_el["ok"] and len(r_el["diagnostics"]) == 1, r_el
    d_el = r_el["diagnostics"][0]
    assert d_el["line"] == 3 and d_el["code"] == "UNKNOWN_NAME" and "in module BrokenElab at 2:1:" in d_el["message"], d_el

    r_ind = s.check(str(w / "CIndirect.fj"))
    assert not r_ind["ok"] and len(r_ind["diagnostics"]) == 1, r_ind
    d_ind = r_ind["diagnostics"][0]
    assert d_ind["line"] == 1 and d_ind["code"] == "TYPE_MISMATCH" and "in module Broken at 2:1:" in d_ind["message"], d_ind

    r_miss = s.check(str(w / "CMissing.fj"))
    assert not r_miss["ok"] and len(r_miss["diagnostics"]) == 1, r_miss
    d_miss = r_miss["diagnostics"][0]
    assert d_miss["line"] == 3 and d_miss["code"] == "MISSING_MODULE" and "Missing" in d_miss["message"], d_miss
finally:
    s.close()
PY

echo "  -> [#142/#158] LSP hover, definition, and completion obey self-module live parse, import visibility, root isolation, and unqualified ambiguity refusal"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import pathlib, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession, path_to_uri

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue142_158"
(w / "root" / "Q").mkdir(parents=True)
(w / "stray" / "Q").mkdir(parents=True)
(w / "proj").mkdir(parents=True)
(w / "wt1" / "Q").mkdir(parents=True)
(w / "wt2" / "Q").mkdir(parents=True)

# 1. #142 Bug 1 (`SelfMod.newDef` when `!checkedOk` after prior `lastGood`) & Bug 2 (unimported `Secret.secretVal`)
self_fj = w / "proj" / "SelfMod.fj"
self_fj.write_text("module SelfMod\ndef oldDef : Nat := zero\n")
secret_fj = w / "proj" / "Secret.fj"
secret_fj.write_text("module Secret\ndef secretVal : Nat := zero\n")
noimp_fj = w / "proj" / "NoImp.fj"
noimp_fj.write_text("module NoImp\ndef bad : Nat := Secret.secretVal\n")

# 2. #158 Part 1a: stray open `stray/Q/Dep.fj` vs `root/Q/Dep.fj`
root_dep = w / "root" / "Q" / "Dep.fj"
root_dep.write_text("module Q.Dep\ndef val : Nat := zero\n")
stray_dep = w / "stray" / "Q" / "Dep.fj"
stray_dep.write_text("module Q.Dep\ndef val : Bool := true\ndef strayOnly : Nat := zero\n")
client_fj = w / "proj" / "Client.fj"
client_fj.write_text("module Client\nimport Q.Dep\ndef use : Nat := val\ndef useQ : Nat := Q.Dep.val\n")
broken_client_fj = w / "proj" / "BrokenClient.fj"
broken_client_fj.write_text("module BrokenClient\nimport Q.Dep\ndef use : Nat := val\ndef brk : Nat := 2n\n")

# 3. #158 Part 2: ambiguous `M1` + `M2` vs repeated `import M1` + `import M1 as A`
(w / "root" / "M1.fj").write_text("module M1\ndef dup : Nat := zero\n")
(w / "root" / "M2.fj").write_text("module M2\ndef dup : Bool := true\n")
amb_fj = w / "proj" / "Amb.fj"
amb_fj.write_text("module Amb\nimport M1\nimport M2\ndef bad : Nat := dup\ndef q1 : Nat := M1.dup\ndef q2 : Bool := M2.dup\n")
dup_imp_fj = w / "proj" / "DupImp.fj"
dup_imp_fj.write_text("module DupImp\nimport M1\nimport M1 as A\ndef ok : Nat := dup\ndef okA : Nat := A.dup\n")

s = FeijoaLspSession(root_dir=str(w / "root"), fallback_dir=str(w / "proj"), feijoa_bin=feijoa)
try:
    # #142 Bug 1: populate `lastGood` for `SelfMod`, then edit to add `newDef` + `?h`
    assert s.check(str(self_fj))["ok"]
    self_fj.write_text(
        "module SelfMod\n"
        "def oldDef : Nat := zero\n"
        "def newDef : Nat := zero\n"
        "def useUnqual : Nat := newDef\n"
        "def useQual : Nat := SelfMod.newDef\n"
        "def wip : Nat := ?h\n"
    )
    assert not s.check(str(self_fj), force=True)["ok"]
    hov_q = s.hover(str(self_fj), 5, 31)["markdown"] or ""
    assert "SelfMod.newDef" in hov_q, hov_q
    def_q = s.definition(str(self_fj), 5, 31)["location"]
    assert def_q and pathlib.Path(def_q["file"]).resolve() == self_fj.resolve() and def_q["line"] == 3, def_q

    # #142 Bug 2: keep `Secret.fj` open simultaneously; `NoImp.fj` must get None on `Secret.secretVal`
    s._send_doc_and_wait_diags(path_to_uri(secret_fj), str(secret_fj.resolve()), secret_fj.read_text(), speculative=False)
    r_noimp = s.check(str(noimp_fj))
    assert not r_noimp["ok"] and any(d.get("code") == "UNKNOWN_QUAL_NAME" for d in r_noimp["diagnostics"]), r_noimp
    assert s.hover(str(noimp_fj), 2, 26)["markdown"] is None
    assert s.definition(str(noimp_fj), 2, 26)["location"] is None

    # #158 Part 1a: keep `stray/Q/Dep.fj` open simultaneously; `Client.fj` & `BrokenClient.fj` must resolve to `root/Q/Dep.fj`
    s._send_doc_and_wait_diags(path_to_uri(stray_dep), str(stray_dep.resolve()), stray_dep.read_text(), speculative=False)
    assert s.check(str(client_fj))["ok"]
    hov_v = s.hover(str(client_fj), 3, 19)["markdown"] or ""
    assert "Nat" in hov_v and "Bool" not in hov_v, hov_v
    def_v = s.definition(str(client_fj), 3, 19)["location"]
    assert def_v and pathlib.Path(def_v["file"]).resolve() == root_dep.resolve(), def_v
    comp_v = [it["label"] for it in s.complete(str(client_fj), 3, 19)["items"]]
    assert "val" in comp_v and "strayOnly" not in comp_v, comp_v

    assert not s.check(str(broken_client_fj))["ok"]
    def_brk = s.definition(str(broken_client_fj), 3, 19)["location"]
    assert def_brk and pathlib.Path(def_brk["file"]).resolve() == root_dep.resolve(), def_brk
    comp_brk = [it["label"] for it in s.complete(str(broken_client_fj), 3, 19)["items"]]
    assert "val" in comp_brk and "strayOnly" not in comp_brk, comp_brk

    # #158 Part 2: ambiguous unqualified `dup` returns None while `M1.dup`/`M2.dup` and `import M1` + `import M1 as A` resolve
    r_amb = s.check(str(amb_fj))
    assert not r_amb["ok"] and any(d.get("code") == "AMBIGUOUS_NAME" for d in r_amb["diagnostics"]), r_amb
    assert s.hover(str(amb_fj), 4, 19)["markdown"] is None
    assert s.definition(str(amb_fj), 4, 19)["location"] is None
    def_m1 = s.definition(str(amb_fj), 5, 21)["location"]
    def_m2 = s.definition(str(amb_fj), 6, 22)["location"]
    assert def_m1 and pathlib.Path(def_m1["file"]).resolve() == (w / "root" / "M1.fj").resolve(), def_m1
    assert def_m2 and pathlib.Path(def_m2["file"]).resolve() == (w / "root" / "M2.fj").resolve(), def_m2

    assert s.check(str(dup_imp_fj))["ok"]
    def_dup1 = s.definition(str(dup_imp_fj), 4, 18)["location"]
    def_dupA = s.definition(str(dup_imp_fj), 5, 20)["location"]
    assert def_dup1 and pathlib.Path(def_dup1["file"]).resolve() == (w / "root" / "M1.fj").resolve(), def_dup1
    assert def_dupA and pathlib.Path(def_dupA["file"]).resolve() == (w / "root" / "M1.fj").resolve(), def_dupA
finally:
    s.close()

# 4. #158 Part 1b: two directories `wt1` and `wt2` with byte-identical `Q/Dep.fj` (`modPrefixCache` hit)
#    must return `wt2/Q/Dep.fj` (never `wt1/Q/Dep.fj`) when jumping to definition from `wt2/Client.fj`!
empty_root = w / "empty_root"
empty_root.mkdir()
for wt in (w / "wt1", w / "wt2"):
    (wt / "Q" / "Dep.fj").write_text("module Q.Dep\ndef val : Nat := zero\n")
    (wt / "Client.fj").write_text("module Client\nimport Q.Dep\ndef use : Nat := val\n")

s_wt = FeijoaLspSession(root_dir=str(empty_root), feijoa_bin=feijoa)
try:
    assert s_wt.check(str(w / "wt1" / "Client.fj"))["ok"]
    assert s_wt.check(str(w / "wt2" / "Client.fj"))["ok"]
    loc_wt2 = s_wt.definition(str(w / "wt2" / "Client.fj"), 3, 19)["location"]
    assert loc_wt2 and pathlib.Path(loc_wt2["file"]).resolve() == (w / "wt2" / "Q" / "Dep.fj").resolve(), loc_wt2
finally:
    s_wt.close()
PY

echo "  -> [#185] feijoa check --v1-strict attributes elabDecl resolve errors to their defining module (both root and imported)"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, subprocess, sys

feijoa, w = sys.argv[1], pathlib.Path(sys.argv[2]) / "issue185"
w.mkdir(parents=True)
(w / "A.fj").write_text("module A\ndef dup : Nat := zero\n")
(w / "B.fj").write_text("module B\ndef dup : Nat := succ zero\n")

cases = [
    ("UnknownName", "def bad : Nat := unknownIdent\n", "UNKNOWN_NAME"),
    ("UnknownQual", "import A\ndef bad : Nat := A.missing\n", "UNKNOWN_QUAL_NAME"),
    ("Ambig", "import A\nimport B\ndef bad : Nat := dup\n", "AMBIGUOUS_NAME"),
    ("UnknownDim", "def bad : S1 := loop i\n", "UNKNOWN_DIM_VAR"),
    ("UnknownLvl", "def bad : U u := cBool 0\n", "UNKNOWN_LEVEL_VAR"),
    ("DupLvl", "def bad.{u, u} : U u := cBool u\n", "DUPLICATE_LEVEL_PARAM"),
    ("ExpType", "def bad : zero := zero\n", "EXPECTED_TYPE"),
    ("ExpTerm", "def bad : Nat := Nat\n", "EXPECTED_TERM"),
]

for mod_name, body, want_code in cases:
    dep = w / f"{mod_name}.fj"
    dep.write_text(f"module {mod_name}\n" + body)
    # 1. Direct root check under --v1-strict reports module == mod_name
    r_root = subprocess.run([feijoa, "check", "--json", "--v1-strict", str(dep)], capture_output=True, text=True)
    assert r_root.returncode == 1, (mod_name, r_root.returncode, r_root.stderr)
    d_root = json.loads(r_root.stderr)
    assert d_root.get("stage") == "resolve" and d_root.get("code") == want_code and d_root.get("module") == mod_name, (mod_name, d_root)
    # 2. Imported check under --v1-strict reports module == mod_name (never null or the importer!)
    client = w / f"Client_{mod_name}.fj"
    client.write_text(f"module Client_{mod_name}\nimport {mod_name}\ndef z : Nat := zero\n")
    r_imp = subprocess.run([feijoa, "check", "--json", "--v1-strict", str(client)], capture_output=True, text=True)
    assert r_imp.returncode == 1, (mod_name, r_imp.returncode, r_imp.stderr)
    d_imp = json.loads(r_imp.stderr)
    assert d_imp.get("stage") == "resolve" and d_imp.get("code") == want_code and d_imp.get("module") == mod_name, (mod_name, d_imp)
PY

echo "  -> [#136] CLI.Json and Extract.Runtime nested-list codecs scale linearly without inner List.length scans"
i136="$scratch/issue136"
mkdir -p "$i136"
cat > "$i136/NestedLen.fj" <<'FJ'
module NestedLen
def listLen (xs : List (List Nat)) : Nat :=
  match xs with
  | nil => 0
  | cons _ rest => succ (listLen rest)
  end
FJ
"$feijoa_bin" extract "$i136/NestedLen.fj" --entry NestedLen.listLen --output "$i136/NestedLen.lean" > /dev/null
toolchain_136=$(lean --print-prefix)
(cd "$i136" && unset LEAN_PATH LEAN_SRC_PATH && "$toolchain_136/bin/lean" -c NestedLen.c NestedLen.lean && "$toolchain_136/bin/leanc" -o nested_len NestedLen.c)
python3 - "$feijoa_bin" "$i136/nested_len" <<'PY'
import json, statistics, subprocess, sys, time

feijoa, nested_bin = sys.argv[1], sys.argv[2]

def frame(raw: str) -> bytes:
    b = raw.encode("utf-8")
    return f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b

# 1. Native extracted binary with standalone Runtime.lean decodes 4,000 nested lists cleanly and linearly,
#    and rejects malformed nested lists.
bad_r = subprocess.run([nested_bin], input="[[[1,2,]]]", text=True, capture_output=True)
assert bad_r.returncode != 0, ("malformed nested list must fail", bad_r.stdout, bad_r.stderr)

def time_codec(n: int) -> float:
    arg = "[[" + ",".join(["[1,2,3]"] * n) + "]]"
    samples = []
    for _ in range(3):
        t0 = time.perf_counter()
        r = subprocess.run([nested_bin], input=arg, text=True, capture_output=True, timeout=15)
        dt = time.perf_counter() - t0
        assert r.returncode == 0 and r.stdout.strip() == str(n), (n, r.returncode, r.stdout, r.stderr)
        samples.append(dt)
    return statistics.median(samples)

t500 = time_codec(500)
t4000 = time_codec(4000)
assert t4000 < 2.0, f"expected n=4000 nested list decode well under 2.0s, got {t4000:.3f}s (n=500: {t500:.3f}s)"

# 2. CLI.Json parses 4,000 strings + object keys in feijoa lsp well under 2.0s and rejects unescaped control chars.
items = ",".join(f'"k_{i}":"item_{i}_padding_1234567890"' for i in range(4000))
big_init = '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"initializationOptions":{' + items + '}}}'
bad_str = '{"jsonrpc":"2.0","id":2,"method":"feijoa/stats","params":{"s":"bad\x01ctrl"}}'
payload = b"".join([
    frame(big_init),
    frame('{"jsonrpc":"2.0","method":"initialized","params":{}}'),
    frame(bad_str),
    frame('{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}'),
    frame('{"jsonrpc":"2.0","method":"exit"}'),
])
t0 = time.perf_counter()
r_lsp = subprocess.run([feijoa, "lsp"], input=payload, capture_output=True, timeout=15)
dt_lsp = time.perf_counter() - t0
assert r_lsp.returncode == 0 and dt_lsp < 2.0, (r_lsp.returncode, dt_lsp, r_lsp.stderr)
assert b'"code":-32700' in r_lsp.stdout, r_lsp.stdout[:400]
PY

echo "  -> [test-runner] --list, 0-match section hints, and bench.sh FEIJOA_BIN_OVERRIDE fail-closed controls"
python3 - <<'PY'
import os, subprocess

for runner in ("tests/boundaries.sh", "tests/extraction.sh"):
    r_list = subprocess.run(["bash", runner, "--list"], capture_output=True, text=True)
    assert r_list.returncode == 0 and len(r_list.stdout.strip().splitlines()) >= 10, (runner, r_list)
    assert "PASSED" not in r_list.stdout, (runner, r_list.stdout)

    r_miss = subprocess.run(["bash", runner, "--filter", "__NO_SUCH_SECTION_XYZ__"], capture_output=True, text=True)
    assert r_miss.returncode == 2, (runner, r_miss.returncode)
    assert "Available sections:" in r_miss.stderr and "  - " in r_miss.stderr, (runner, r_miss.stderr)

env = dict(os.environ, FEIJOA_BIN_OVERRIDE="/nonexistent/feijoa-missing-bin")
r_bench = subprocess.run(["bash", "scripts/bench.sh"], env=env, capture_output=True, text=True)
assert r_bench.returncode == 2 and "FEIJOA_BIN_OVERRIDE" in r_bench.stderr, (r_bench.returncode, r_bench.stderr)
PY

echo "  -> [#249] Nested checked lambdas scale linearly (k=20 vs k=40 < 0.5s, not 2^k) and reject a bad inner annotation"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, statistics, subprocess, sys, time
feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "u249"
scratch.mkdir(parents=True, exist_ok=True)

def mk_chain(n: int, bad: bool = False) -> str:
    hdr = (
        "module LamChain\n"
        "def trans.{u} : Pi (A : U u) -> Pi (x : El A) -> Pi (y : El A) -> Pi (z : El A) -> "
        "Pi (p : PathP (_. El A) x y) -> Pi (q : PathP (_. El A) y z) -> PathP (_. El A) x z :=\n"
        "  fun (A : U u) => fun (x : El A) => fun (y : El A) => fun (z : El A) => "
        "fun (p : PathP (_. El A) x y) => fun (q : PathP (_. El A) y z) => "
        "<i> hcom (El A) 0 1 [(i = 0 \\/ i = 1) -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n"
        "theorem t : Pi (x : Nat) -> Pi (p : PathP (_. Nat) x x) -> PathP (_. Nat) x x :=\n"
        "  fun (x : Nat) => fun (p : PathP (_. Nat) x x) => "
    )
    def go(i: int, prev: str) -> str:
        if i == 0:
            if bad:
                return "zero"
            return f"(((((trans.{{0}} (cNat 0)) x) x) x) {prev}) {prev}"
        nm = f"a{n - i}"
        inner = go(i - 1, nm)
        return (f"(fun ({nm} : PathP (_. El (cNat 0)) x x) => {inner} "
                f": Pi (_m{n - i} : PathP (_. El (cNat 0)) x x) -> PathP (_. Nat) x x) "
                f"((((((trans.{{0}} (cNat 0)) x) x) x) {prev}) {prev})")
    return hdr + go(n - 1, "p") + "\n"

def bench_k(n: int) -> float:
    fp = scratch / f"Chain{n}.fj"
    fp.write_text(mk_chain(n))
    samples = []
    for _ in range(3):
        t0 = time.perf_counter()
        r = subprocess.run([feijoa, "check", "--v1-strict", str(fp)], capture_output=True, text=True, timeout=10)
        dt = time.perf_counter() - t0
        assert r.returncode == 0, (n, r.returncode, r.stderr)
        samples.append(dt)
    return statistics.median(samples)

t20 = bench_k(20)
t40 = bench_k(40)
ratio = t40 / max(t20, 0.005)
assert t40 < 0.5 and ratio < 6.0, f"expected linear O(k) checking on k=20 vs k=40, got t20={t20:.3f}s t40={t40:.3f}s ratio={ratio:.2f}"

bad_fp = scratch / "ChainBad.fj"
bad_fp.write_text(mk_chain(20, bad=True))
r_bad = subprocess.run([feijoa, "check", "--v1-strict", "--json", str(bad_fp)], capture_output=True, text=True, timeout=10)
assert r_bad.returncode == 1 and json.loads(r_bad.stderr).get("code") == "TYPE_MISMATCH", (r_bad.returncode, r_bad.stderr)
PY

echo "  -> [#98] Twice-used V2 let chains with implicits emit O(n) shared V1 (<15 KB at n=36 vs 10.2 MB at n=18 before) and round-trip --v1-strict & LSP"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, statistics, subprocess, sys, time
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "u98"
scratch.mkdir(parents=True, exist_ok=True)

def mk_let_chain(n: int, explicit_lvl: bool = False) -> str:
    tr = "trans.{0}" if explicit_lvl else "trans"
    lines = [
        f"module LetShare{n}",
        "def trans.{u} {A : U u} {x y z : A} (p : x = y) (q : y = z) : x = z :=",
        "  <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)",
        "theorem t (x : Nat) (p : x = x) : x = x :=",
        f"  let a1 := {tr} p p in",
    ]
    for i in range(1, n):
        lines.append(f"  let a{i + 1} := {tr} a{i} a{i} in")
    lines.append(f"  {tr} a{n} a{n}\n")
    return "\n".join(lines)

for explicit_lvl in (True, False):
    tag = "lvl0" if explicit_lvl else "poly"
    f18 = scratch / f"LetShare18_{tag}.fj"
    f36 = scratch / f"LetShare36_{tag}.fj"
    f18.write_text(mk_let_chain(18, explicit_lvl))
    f36.write_text(mk_let_chain(36, explicit_lvl))

    e18 = subprocess.run([feijoa, "check", "--emit-v1", str(f18)], capture_output=True, text=True, timeout=10)
    e36 = subprocess.run([feijoa, "check", "--emit-v1", str(f36)], capture_output=True, text=True, timeout=10)
    assert e18.returncode == 0, (tag, e18.returncode, e18.stderr)
    assert e36.returncode == 0, (tag, e36.returncode, e36.stderr)
    sz18, sz36 = len(e18.stdout.encode()), len(e36.stdout.encode())
    assert sz18 < 10_000 and sz36 < 15_000 and sz36 < 2.5 * sz18, (tag, sz18, sz36)
    assert e36.stdout.count("(fun (a") >= 36, (tag, e36.stdout.count("(fun (a"))

    v1_36 = scratch / f"LetShare{36}V1_{tag}.fj"
    v1_36.write_text(e36.stdout.replace("module LetShare36", f"module LetShare36V1_{tag}", 1))
    r_v1 = subprocess.run([feijoa, "check", "--v1-strict", str(v1_36)], capture_output=True, text=True, timeout=10)
    assert r_v1.returncode == 0, (tag, r_v1.returncode, r_v1.stderr)

    def bench_v2(fp: pathlib.Path) -> float:
        samples = []
        for _ in range(3):
            t0 = time.perf_counter()
            r = subprocess.run([feijoa, "check", str(fp)], capture_output=True, text=True, timeout=10)
            dt = time.perf_counter() - t0
            assert r.returncode == 0, (fp, r.returncode, r.stderr)
            samples.append(dt)
        return statistics.median(samples)

    t18, t36 = bench_v2(f18), bench_v2(f36)
    ratio = t36 / max(t18, 0.005)
    assert t36 < 0.5 and ratio < 6.0, f"expected linear O(n) let checking ({tag}), got t18={t18:.3f}s t36={t36:.3f}s ratio={ratio:.2f}"

# Dependent-type `let` chain (where later `let` annotations depend on earlier `let` values) falls back
# to zeta-expansion cleanly, agrees between batch and LSP, and rejects a false endpoint.
dep_ok = scratch / "DepLetOk.fj"
dep_ok.write_text(
    "module DepLetOk\n"
    "def refl.{u} {A : U u} {x : A} : x = x := <i> x\n"
    "def trans.{u} {A : U u} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n"
    "  <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n"
    "theorem depChain (x : Nat) : Path Nat (succ (succ x)) (succ (succ x)) :=\n"
    "  let a : Nat := succ x in\n"
    "  let b : Nat := succ a in\n"
    "  let p1 : Path Nat b (succ a) := refl in\n"
    "  let p2 : Path Nat (succ a) b := refl in\n"
    "  trans (trans p1 p2) (trans p1 p2)\n"
)
e_dep = subprocess.run([feijoa, "check", "--emit-v1", str(dep_ok)], capture_output=True, text=True, timeout=10)
assert e_dep.returncode == 0, (e_dep.returncode, e_dep.stderr)
v1_dep = scratch / "DepLetOkV1.fj"
v1_dep.write_text(e_dep.stdout.replace("module DepLetOk", "module DepLetOkV1", 1))
r_dep_v1 = subprocess.run([feijoa, "check", "--v1-strict", str(v1_dep)], capture_output=True, text=True, timeout=10)
assert r_dep_v1.returncode == 0, (r_dep_v1.returncode, r_dep_v1.stderr)

sess = FeijoaLspSession(root_dir=scratch, feijoa_bin=feijoa)
try:
    assert sess.check(str(scratch / "LetShare36_poly.fj"))["ok"]
    assert sess.check(str(dep_ok))["ok"]
finally:
    sess.close()

dep_bad = scratch / "DepLetBad.fj"
dep_bad.write_text(
    "module DepLetBad\n"
    "def trans.{u} {A : U u} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n"
    "  <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n"
    "theorem bad (x : Nat) (p : x = succ x) : x = x :=\n"
    "  let a := p in\n"
    "  trans a a\n"
)
r_dep_bad = subprocess.run([feijoa, "check", "--json", str(dep_bad)], capture_output=True, text=True, timeout=10)
assert r_dep_bad.returncode == 1, (r_dep_bad.returncode, r_dep_bad.stderr)
PY

echo "  -> [#125] check --stats --json: deterministic allocation counts that leave verdicts unchanged, N/2N/4N ladders for #97, #98, #152, #249, #258, #301, #412, D17, D18, #409 (with a ceiling a slot), and extract --stats ladders for arity and Q"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "u125"
scratch.mkdir(parents=True, exist_ok=True)

def check(path, *args):
    return subprocess.run([feijoa, "check", *args, str(path)], capture_output=True, text=True, timeout=60)

def stats_of(path, *args, expect=0):
    r = check(path, "--json", "--stats", *args)
    assert r.returncode == expect, (path, args, r.returncode, r.stderr[-500:])
    out = json.loads(r.stdout if expect == 0 else r.stderr)
    st = out["stats"]
    assert set(st) == {"allocations", "loadedModules", "sourceBytes"}, st
    assert all(isinstance(v, int) and v >= 0 for v in st.values()), st
    return out

def write(name, src):
    p = scratch / f"{name}.fj"
    p.write_text(src)
    return p

TRANS = ("def trans.{u} {A : U u} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n"
         "  <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n")

# --- workloads: name -> (n -> (source, extra args, expected exit)) ---
def w97(n):   # once-used let chain with implicits (#97: exponential zeta substitution)
    body = "".join(f"  let a{i} := trans {'p' if i == 1 else f'a{i-1}'} p in\n" for i in range(1, n + 1))
    return (f"module R97x{n}\n{TRANS}theorem t (x : Nat) (p : x = x) : x = x :=\n{body}  a{n}\n", [], 0)

def w98(n):   # twice-used let chain (#98: a zeta-expanded let copied per use)
    body = "".join(f"  let a{i} := trans {'p' if i == 1 else f'a{i-1}'} {'p' if i == 1 else f'a{i-1}'} in\n"
                   for i in range(1, n + 1))
    return (f"module R98x{n}\n{TRANS}theorem t (x : Nat) (p : x = x) : x = x :=\n{body}  a{n}\n", [], 0)

def w249(n):  # n nested checked lambdas, --v1-strict (#249: kNone evaluated eagerly, 2^n)
    hdr = ("module R249x%d\n"
           "def trans.{u} : Pi (A : U u) -> Pi (x : El A) -> Pi (y : El A) -> Pi (z : El A) -> "
           "Pi (p : PathP (_. El A) x y) -> Pi (q : PathP (_. El A) y z) -> PathP (_. El A) x z :=\n"
           "  fun (A : U u) => fun (x : El A) => fun (y : El A) => fun (z : El A) => "
           "fun (p : PathP (_. El A) x y) => fun (q : PathP (_. El A) y z) => "
           "<i> hcom (El A) 0 1 [(i = 0 \\/ i = 1) -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n"
           "theorem t : Pi (x : Nat) -> Pi (p : PathP (_. Nat) x x) -> PathP (_. Nat) x x :=\n"
           "  fun (x : Nat) => fun (p : PathP (_. Nat) x x) => ") % n
    def go(i, prev):
        if i == 0:
            return f"(((((trans.{{0}} (cNat 0)) x) x) x) {prev}) {prev}"
        nm = f"a{n - i}"
        return (f"(fun ({nm} : PathP (_. El (cNat 0)) x x) => {go(i - 1, nm)} "
                f": Pi (_m{n - i} : PathP (_. El (cNat 0)) x x) -> PathP (_. Nat) x x) "
                f"((((((trans.{{0}} (cNat 0)) x) x) x) {prev}) {prev})")
    return (hdr + go(n - 1, "p") + "\n", ["--v1-strict"], 0)

D17_SRC = """module R17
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
"""
def wD17(n):  # the D17 higher-path probe at --fuel n (D17: work grew with fuel)
    return (D17_SRC, ["--fuel", str(n)], 0)

def wD18(n):  # wrap^n transparent mismatch, rejected (D18: exponential unfolding on mismatch)
    def nest(base):
        s = base
        for _ in range(n):
            s = f"(wrap {s})"
        return s
    return (f"module R18x{n}\n"
            "def wrap : Pi (x : Nat) -> Nat := fun (x : Nat) => succ x\n"
            f"theorem bad : Pi (q : PathP (_. Nat) {nest('zero')} {nest('(succ zero)')}) ->\n"
            f"    PathP (_. Nat) {nest('zero')} {nest('zero')} :=\n"
            f"  fun (q : PathP (_. Nat) {nest('zero')} {nest('(succ zero)')}) => q\n", [], 1)

def w258(n):  # a self-call under n applications of an explicit-only global, accepted (#258: noImpApp retry, 2^n)
    body = "f k"
    for _ in range(n):
        body = f"w ({body})"
    return (f"module R258x{n}\ndef w (x : Nat) : Nat := x\ndef f (n : Nat) : Nat :=\n"
            f"  match n with\n  | zero => zero\n  | succ k => {body}\n  end\n", [], 0)

def motive412(n):  # Pi (n : Nat) -> Pi (p0 : Path Nat n n) -> ... -> Unit, with its lambdas and spine
    ty = "Pi (n : Nat) -> " + "".join(f"Pi (p{i} : Path Nat n n) -> " for i in range(n)) + "Unit"
    lams = "fun (n : Nat) => " + "".join(f"fun (p{i} : Path Nat n n) => " for i in range(n))
    return ty, lams, "n" + "".join(f" p{i}" for i in range(n))

def w412t(n):  # a truncRec whose motive has n path binders (#412: closure-built truncSqTy, ~1.9^n)
    ty, lams, args = motive412(n)
    return (f"module R412t{n}\n"
            "def isPropUnit : Pi (x : Unit) -> Pi (y : Unit) -> Path Unit x y := fun x y => <i> tt\n"
            f"def deep {{A : U 0}} (x : Trunc A) : {ty} :=\n"
            f"  truncRec (_. {ty}) (a. {lams}tt)\n"
            f"    (fun x0 y0 u v => <i> {lams}isPropUnit (u {args}) (v {args}) @ i) x\n", [], 0)

def w412q(n):  # the same motive under a quotRec (#412: closure-built quotEqTy and quotSetTy)
    ty, lams, args = motive412(n)
    return (f"module R412q{n}\n"
            "def isSetUnit : Pi (x : Unit) -> Pi (y : Unit) -> Pi (p : Path Unit x y) -> Pi (q : Path Unit x y) ->\n"
            "    Path (Path Unit x y) p q := fun x y p q => <i> <j> tt\n"
            f"def deep {{A : U 0}} {{R : A -> A -> U 0}} (x : Quot A (a b. R a b)) : {ty} :=\n"
            f"  quotRec (_. {ty}) (a. {lams}tt) (fun a0 a1 r => <i> {lams}tt)\n"
            f"    (fun x0 y0 p q u v hp hq => <i> <j> {lams}\n"
            f"      isSetUnit (u {args}) (v {args}) (<k> (hp @ k) {args}) (<k> (hq @ k) {args}) @ i @ j) x\n", [], 0)

BLOW = """module RBlow{n}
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
theorem t : blow ({num}) = true := <i> true
"""
def wBlow(n):  # negative control: D10's blow n does 2^n work at any fuel
    return (BLOW.replace("{n}", str(n)).replace("{num}", "succ (" * n + "zero" + ")" * n), [], 0)

def w301h(n):  # n nested hcom systems on the disjunctive face i = 0 \/ i = 1 (#301: 2^n DNF branches)
    body = "x"
    for k in range(n):
        body = f"hcom Nat 0 1 [i = 0 \\/ i = 1 -> j{k}. {body}] x"
    return (f"module R301h{n}\ntheorem t (x : Nat) : x = x :=\n  <i> hcom Nat 0 1 [i = 0 \\/ i = 1 -> j. {body}] x\n",
            [], 0)

def w301s(n):  # n nested splits on i = 0 \/ i = 1 inside one such hcom (#301; #152: each split's cover check)
    body = "x"
    for _ in range(n):
        body = f"split [i = 0 \\/ i = 1 -> {body} | 0 = 1 -> x]"
    return (f"module R301s{n}\ntheorem t (x : Nat) : x = x :=\n  <i> hcom Nat 0 1 [i = 0 \\/ i = 1 -> j. {body}] x\n",
            [], 0)

# 1. Usage: --stats needs --json and refuses runs whose work a cache hit or goal listing changes.
good = write("StatsGood", f"module StatsGood\n{TRANS}theorem t (x : Nat) (p : x = x) : x = x := trans p p\n")
bad = write("StatsBad", "module StatsBad\ntheorem t (x : Nat) (p : x = succ x) : x = x := p\n")
missing = write("StatsImp", "module StatsImp\nimport Nope\ntheorem t (x : Nat) (p : x = x) : x = x := p\n")
for extra in ([], ["--json", "--goals"], ["--json", "--cache-dir", str(scratch / "c")],
              ["--json", "--emit-v1-dir", str(scratch / "e")], ["--emit-v1"]):
    r = check(good, "--stats", *extra)
    assert r.returncode == 2 and "USAGE_ERROR" in r.stderr, (extra, r.returncode, r.stderr)
assert not (scratch / "c").exists() and not (scratch / "e").exists()

# 2. Verdicts: the report or diagnostic with --stats is the one without it plus a "stats" field, in
# V2 and --v1-strict, on acceptance and rejection, and on a missing import (MISSING_MODULE comes from
# the check function, so it carries "stats" too); the counts repeat exactly, also under --timeout-ms.
v1_good = write("StatsGoodV1", check(good, "--emit-v1").stdout.replace("module StatsGood", "module StatsGoodV1", 1))
for path, mode, expect in ((good, [], 0), (bad, [], 1), (missing, [], 1), (v1_good, ["--v1-strict"], 0)):
    plain = check(path, "--json", *mode)
    assert plain.returncode == expect, (path, plain.returncode, plain.stderr)
    with_stats = stats_of(path, *mode, expect=expect)
    st = with_stats.pop("stats")
    assert with_stats == json.loads(plain.stdout if expect == 0 else plain.stderr), (path, with_stats)
    assert st["loadedModules"] == 1 and st["sourceBytes"] == len(path.read_bytes()) and st["allocations"] > 0, st
    again = stats_of(path, *mode, expect=expect)["stats"]
    timed = stats_of(path, *mode, "--timeout-ms", "20000", expect=expect)["stats"]
    assert again == st == timed, (path, st, again, timed)
assert stats_of(bad, expect=1)["code"] == "TYPE_MISMATCH"
assert stats_of(missing, expect=1)["code"] == "MISSING_MODULE"

# 3. Ladders. Each workload runs at N, 2N and 4N (issue #365). It fails if either doubling ratio
# exceeds 1.25 * 2^p, or if the exponent rises: log2 of the second ratio exceeds log2 of the first by
# more than RISE. A polynomial's ratio climbs towards 2^degree from below as lower-order terms fade
# (by at most 0.40 in log2 on these workloads at the pinned N), while a 2^n term doubles its log2 at
# every doubling, so a point at 4N exposes growth that a ratio bound at N alone hides. The bounds are
# empirical ceilings at the pinned N, not the workloads' degrees: #97 and #98 grow at least cubically
# and #249 superlinearly over larger N (docs/design/compatibility.md §4.9, research log). They still
# catch the exponential growth each issue's defect caused. #301's nested disjunctive faces grow about
# quadratically now that conversion lists only consistent face branches. The nested splits also guard
# #152: each split's cover check decides entailment under n copies of i = 0 \/ i = 1, and with the
# full DNF enumeration (entailsSpec) in place of entailsFast the count went from 13,144 at n = 8 to
# 4,464,355 at n = 16 (research log). #412's eliminators grow about quadratically, as checking their
# motive's type alone does (each Path Nat n n looks n up through the context); while the checker built
# truncSqTy, quotEqTy and quotSetTy with closures, n = 10 to 20 went 31,314 -> 2,169,758 (truncRec)
# and 75,405 -> 8,551,956 (quotRec).
import math
from concurrent.futures import ThreadPoolExecutor

RISE = 0.5

def allocations(name, wl, n):
    src, args, expect = wl(n)
    out = stats_of(write(f"{name.strip('#').replace('/#', '_')}_{n}", src), *args, expect=expect)
    if expect == 1:
        assert out["code"] == "TYPE_MISMATCH", out
    return out["stats"]["allocations"]

def ladder_failure(name, counts, p):
    """Why the counts at N, 2N, 4N break the case's bound 1.25 * 2^p or rise in exponent, or None."""
    (n, a1), (_, a2), (_, a4) = counts
    bound = 1.25 * 2 ** p
    for lo, hi, x, y in ((f"N={n}", "2N", a1, a2), ("2N", "4N", a2, a4)):
        if y > bound * x:
            return f"{name}: ratio {y / x:.2f} from {lo} to {hi} exceeds the bound {bound} ({x} -> {y})"
    rise = math.log2(a4 / a2) - math.log2(a2 / a1)
    if rise > RISE:
        return (f"{name}: rising exponent, log2 of the ratio grew by {rise:.2f} > {RISE} "
                f"({a2 / a1:.2f} then {a4 / a2:.2f}; {a1} -> {a2} -> {a4})")
    return None

def ladder(name, wl, n, p):
    return ladder_failure(name, [(n * k, allocations(name, wl, n * k)) for k in (1, 2, 4)], p)

CASES = [("#97", w97, 16, 2), ("#98", w98, 16, 2), ("#249", w249, 10, 1), ("D17", wD17, 4096, 0),
         ("D18", wD18, 15, 2), ("#301h", w301h, 8, 2), ("#301s/#152", w301s, 16, 2),
         ("#258", w258, 10, 1), ("#412t", w412t, 5, 2), ("#412q", w412q, 5, 2)]
for name, wl, n, p in CASES:
    why = ladder(name, wl, n, p)
    assert why is None, why

# 4. Negative controls. D10's blow n does 2^n work, and the counter must see it. A planted quadratic,
# declared linear (p = 1), passes the N-vs-2N check this block ran before #365 at N = 32 but fails the
# ladder on its 2N-to-4N ratio. blow declared with a loose bound (p = 5) stays under the ratio bound
# from 3 to 12, and fails only for its rising exponent.
b1, b2 = allocations("Blow", wBlow, 8), allocations("Blow", wBlow, 16)
assert b2 > 50 * b1, f"blow control: the counter missed 2^n work ({b1} -> {b2})"

def wQuad(n):  # planted: quad n calls lin k for every k <= n, so n^2/2 steps
    lit = "succ (" * n + "zero" + ")" * n
    return (f"module RQuad{n}\n"
            "def andb (a b : Bool) : Bool :=\n  match a with\n  | true => b\n  | false => false\n  end\n"
            "def lin (n : Nat) : Bool :=\n  match n with\n  | zero => true\n  | succ k => lin k\n  end\n"
            "def quad (n : Nat) : Bool :=\n  match n with\n  | zero => true\n"
            "  | succ k => andb (lin (succ k)) (quad k)\n  end\n"
            f"theorem t : quad ({lit}) = true := <i> true\n", [], 0)

q = [(n, allocations("Quad", wQuad, n)) for n in (32, 64, 128)]
assert q[1][1] <= 2.5 * q[0][1], f"planted quadratic: the old N-vs-2N check should pass at N = 32: {q}"
why = ladder_failure("Quad", q, 1)
assert why is not None and why.startswith("Quad: ratio ") and "from 2N to 4N exceeds the bound 2.5" in why, (why, q)
why = ladder("Blow", wBlow, 3, 5)
assert why is not None and why.startswith("Blow: rising exponent"), why

# 5. Extraction ladders (`extract --stats`, issue #365). The arity workload is #18's: a type family
# T with n parameters, applied to n arguments in an entry's type, which the extractor normalizes
# (exponential in n before #18). Checking the file is about 98% of that entry's count, which would hide
# polynomial growth in the extractor, so its ladder counts extract minus check on the same file. The Q
# entry compares a sum of n rationals; the library it imports costs ~19.5M allocations to check
# whatever n is, so its ladder counts allocations above n = 0 (the growth above that is extraction's:
# check alone grows by under 0.1M from n = 0 to 32).
def extract_allocations(name, src, entry, args):
    path = write(name, src)
    r = subprocess.run([feijoa, "extract", "--json", "--stats", *args, str(path), "--entry", entry,
                        "--output", str(scratch / f"{name}.lean")], capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, (name, r.returncode, r.stderr[-500:])
    out = json.loads(r.stdout)
    assert out["status"] == "ok" and out["assumptions"] == [], out
    return out["stats"]["allocations"]

def xArity(n):
    ps = " ".join(f"(a{i} : U 0)" for i in range(1, n + 1))
    args = " ".join(["(cNat 0)"] * n)
    return (f"module XArity{n}\ndef T {ps} : U 0 := a1\ndef e (n : T {args}) : T {args} := n\n",
            f"XArity{n}.e", [])

def xQ(n):
    body = "q_of a b"
    for _ in range(n):
        body = f"plus_Q (q_of a b) ({body})"
    return (f"module XQ{n}\nimport Foundations.Integers\nimport Numbers.Int\nimport Numbers.Rationals\n"
            "import Numbers.RationalsOrder\ndef q_of (n : Int) (d : Nat) : Q := frac n (posS d) tt\n"
            f"def e (a : Int) (b : Nat) : Bool := Q_leb ({body}) (q_of a b)\n", f"XQ{n}.e", ["--root", "lib"])

def extractor_allocations(name, src, entry, args):
    x = extract_allocations(name, src, entry, args)
    c = stats_of(scratch / f"{name}.fj", *args)["stats"]["allocations"]  # the file extract read
    assert x > c, (name, x, c)
    return x - c

ar = [(n, extractor_allocations(f"XArity{n}", *xArity(n))) for n in (16, 32, 64)]
why = ladder_failure("extract arity (#18)", ar, 1)
assert why is None, why
# Control: a planted extractor cost of a(N) * (n/N)^2 on top must fail the ladder; without the
# subtraction, the check's share hid even a quartic one.
planted = [(n, a + ar[0][1] * (n // 16) ** 2) for n, a in ar]
why = ladder_failure("planted", planted, 1)
assert why is not None and why.startswith("planted: ratio "), (why, planted)
with ThreadPoolExecutor(4) as pool:  # the counter counts per thread, so parallel runs count the same
    qs = list(pool.map(lambda n: extract_allocations(f"XQ{n}", *xQ(n)), (0, 8, 16, 32)))
why = ladder_failure("extract Q sum", [(n, a - qs[0]) for n, a in zip((8, 16, 32), qs[1:])], 2)
assert why is None, why

# 6. Instance slots (#409): one declaration with n nested calls of a function with an instance
# binder, so n slots, each filled from a hypothesis of a three-level structure hierarchy whose
# structures have seven axiom fields each. The search's cost is linear in the slots, with a constant
# that grew with every field it elaborated: about 62,700 allocations a slot on a65c856 and 44,400
# after #407, against about 7,200 once it skips fields whose type is a Pi. So besides the ladder
# (counted above n = 0), the cost of a slot from 16 to 64 slots has a ceiling between the two.
INST_SLOT_CEILING = 15000
def wInst(n):
    ax = lambda p: "".join(f"  {p}_ax{i} : Pi (x y : A) -> op x y = op y x;\n" for i in range(6))
    return (f"module RInst{n}\n"
            f"structure IsMag {{A : U 0}} (op : A -> A -> A) : U 0 where\n{ax('mag')}"
            "  mag_assoc : Pi (x y z : A) -> op x (op y z) = op (op x y) z\nend\n"
            f"structure IsMon {{A : U 0}} (op : A -> A -> A) (e : A) : U 0 extends IsMag op where\n{ax('mon')}"
            "  mon_unit : Pi (x : A) -> op e x = x\nend\n"
            f"structure IsGrp {{A : U 0}} (op : A -> A -> A) (e : A) : U 0 extends IsMon op e where\n{ax('grp')}"
            "  grp_unit : Pi (x : A) -> op x e = x\nend\n"
            "def useMag {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := x\n"
            "def t {A : U 0} {op : A -> A -> A} {e : A} [G : IsGrp op e] (x : A) : A :=\n"
            f"  {'useMag (' * n}x{')' * n}\n", [], 0)

with ThreadPoolExecutor(4) as pool:
    inst = list(pool.map(lambda n: allocations("#409", wInst, n), (0, 16, 32, 64)))
why = ladder_failure("instance slots (#409)", [(n, a - inst[0]) for n, a in zip((16, 32, 64), inst[1:])], 1)
assert why is None, why
per_slot = (inst[3] - inst[1]) / 48
assert per_slot <= INST_SLOT_CEILING, \
    f"instance slots (#409): {per_slot:.0f} allocations a slot from 16 to 64 slots exceeds {INST_SLOT_CEILING} ({inst})"
PY

echo "  -> [#412] A Glue type over a 24-binder Pi type checks within 2 s (its old cost did not allocate, so no ladder sees it)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "#412 Glue time bound failed"
import pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "u412"
scratch.mkdir(parents=True, exist_ok=True)
n = 24
ty = "Pi (n : Nat) -> " + "".join(f"Pi (p{i} : Path Nat n n) -> " for i in range(n)) + "Unit"
src = (f"module R412g\nimport Foundations.Prelude\n\n"
       f"def deep : Path (U 0) ({ty}) ({ty}) :=\n"
       f"  <i> cGlue [i = 0 \\/ i = 1 -> ({ty}, idEquiv.{{0}} ({ty}))] ({ty})\n")
path = scratch / "R412g.fj"
path.write_text(src)
# The checker built equivTy with closures, ~2x per binder: 18 s on main at 1261d2f, 0.02 s since.
r = subprocess.run([feijoa, "check", "--root", "lib", "--timeout-ms", "2000", "--json", str(path)],
                   capture_output=True, text=True, timeout=120)
assert r.returncode == 0 and '"status":"ok"' in r.stdout, (r.returncode, r.stdout[-300:], r.stderr[-500:])
PY

echo "  -> Boundary and parity tests PASSED."
