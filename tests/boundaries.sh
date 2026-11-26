#!/usr/bin/env bash
# Boundary and parity tests added after the 2026-11-26 full-repository review.
#
# Each block names the defect it guards (docs/capability-map.md, section 4) and tests a
# *property* that the earlier example-based tests did not state:
#   D4/D5  renaming a bound variable never changes a verdict
set -euo pipefail

cd "$(dirname "$0")/.."
lake build feijoa
feijoa_bin="$PWD/.lake/build/bin/feijoa"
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

echo "  -> [D4/D5] Renaming invariance of the default pipeline (tests/alpha_invariance.py)"
python3 tests/alpha_invariance.py "$feijoa_bin"

echo "  -> [D4] NAME_CAPTURE is reported, with exit 1, when a capture cannot be avoided"
mkdir -p "$scratch/cap"
cat > "$scratch/cap/Shadow.fj" <<'FJ'
module Shadow

def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y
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

echo "  -> Boundary and parity tests PASSED."
