#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
toolchain=$(lean --print-prefix)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

lake build feijoa Feijoa.Extract

echo "  -> Checking all checked V1 example modules via feijoa check"
lake exe feijoa check examples/NatAdd.fj
lake exe feijoa check --json examples/NatAdd.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.NatAdd"], d
assert len(d["declarations"]) == 3, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
lake exe feijoa check examples/Funext.fj
lake exe feijoa check examples/NatClient.fj

echo "  -> Verifying negative CLI exit codes (1=error, 2=usage/IO, 3=out-of-fuel)"
cat > "$scratch/BadLast.fj" <<'FJ'
module Examples.BadLast
def ok : Nat := zero
def bad : Nat := true
FJ
set +e
lake exe feijoa check "$scratch/BadLast.fj" > /dev/null 2>&1
rc_bad=$?
lake exe feijoa check --json "$scratch/BadLast.fj" 2> "$scratch/bad.json" > /dev/null
rc_bad_json=$?
lake exe feijoa check --fuel 1 examples/NatAdd.fj > /dev/null 2>&1
rc_fuel=$?
lake exe feijoa check "$scratch/DoesNotExist.fj" > /dev/null 2>&1
rc_io=$?
set -e
if [[ "$rc_bad" -ne 1 || "$rc_bad_json" -ne 1 ]]; then
  echo "ERROR: expected exit code 1 for ill-typed file, got $rc_bad / $rc_bad_json" >&2
  exit 1
fi
python3 - "$scratch/bad.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error", d
assert d["stage"] == "kernel", d
assert d["code"] == "TYPE_MISMATCH", d
assert d["declaration"] == "Examples.BadLast.bad", d
PY
if [[ "$rc_fuel" -ne 3 ]]; then
  echo "ERROR: expected exit code 3 for fuel exhaustion, got $rc_fuel" >&2
  exit 1
fi
if [[ "$rc_io" -ne 2 ]]; then
  echo "ERROR: expected exit code 2 for missing file, got $rc_io" >&2
  exit 1
fi

echo "  -> Self-certifying extraction (--verify) checked by Lean kernel (rfl)"
lake exe feijoa extract --verify examples/NatAdd.fj \
  --entry Examples.NatAdd.add --output "$scratch/VerifyAdd.lean"
lake env lean "$scratch/VerifyAdd.lean"

lake exe feijoa extract --verify examples/NatAdd.fj \
  --entry Examples.NatAdd.certAdd --output "$scratch/VerifyCertAdd.lean"
lake env lean "$scratch/VerifyCertAdd.lean"

echo "  -> Standalone zero-import native C compilation & unbounded Nat execution"
lake exe feijoa extract examples/NatAdd.fj \
  --entry Examples.NatAdd.add --output "$scratch/ExtractedAdd.lean"
lake exe feijoa extract examples/NatAdd.fj \
  --entry Examples.NatAdd.certAdd --output "$scratch/ExtractedCertAdd.lean"
lake exe feijoa extract examples/NatClient.fj \
  --entry Examples.NatClient.sumDemo --output "$scratch/ExtractedSumDemo.lean"

(
  cd "$scratch"
  unset LEAN_PATH LEAN_SRC_PATH
  "$toolchain/bin/lean" -c ExtractedAdd.c ExtractedAdd.lean
  "$toolchain/bin/leanc" -o extracted_add ExtractedAdd.c
  out_big=$(./extracted_add '[500000, 1]')
  if [[ "$out_big" != "500001" ]]; then
    echo "ERROR: expected 500001 from extracted_add '[500000, 1]', got '$out_big'" >&2
    exit 1
  fi
  out_stdin=$(printf '[17, 25]' | ./extracted_add)
  if [[ "$out_stdin" != "42" ]]; then
    echo "ERROR: expected 42 from stdin '[17, 25]', got '$out_stdin'" >&2
    exit 1
  fi
  set +e
  ./extracted_add '[1, "bad"]' > /dev/null 2>&1
  rc_json_err=$?
  set -e
  if [[ "$rc_json_err" -ne 1 ]]; then
    echo "ERROR: expected exit 1 on invalid runtime JSON, got $rc_json_err" >&2
    exit 1
  fi

  "$toolchain/bin/lean" -c ExtractedCertAdd.c ExtractedCertAdd.lean
  "$toolchain/bin/leanc" -o extracted_cert_add ExtractedCertAdd.c
  out_cert=$(./extracted_cert_add '[500000, 1]')
  if [[ "$out_cert" != "500001" ]]; then
    echo "ERROR: expected 500001 from proof-erased certAdd, got '$out_cert'" >&2
    exit 1
  fi

  "$toolchain/bin/lean" -c ExtractedSumDemo.c ExtractedSumDemo.lean
  "$toolchain/bin/leanc" -o extracted_sum_demo ExtractedSumDemo.c
  out_sum_l=$(./extracted_sum_demo '[{"inl": 99}]')
  out_sum_r=$(./extracted_sum_demo '[{"inr": true}]')
  if [[ "$out_sum_l" != "99" || "$out_sum_r" != "1" ]]; then
    echo "ERROR: unexpected sumDemo outputs: '$out_sum_l' / '$out_sum_r'" >&2
    exit 1
  fi
)

echo "  -> Rejecting axiom-dependent export via CLI"
cat > "$scratch/AxExport.fj" <<'FJ'
module Examples.AxExport
axiom secret : Nat
def bad : Nat := succ secret
FJ
set +e
lake exe feijoa extract --json "$scratch/AxExport.fj" --entry Examples.AxExport.bad 2> "$scratch/ax.json" > /dev/null
rc_ax=$?
set -e
if [[ "$rc_ax" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for axiom-dependent export, got $rc_ax" >&2
  exit 1
fi
python3 - "$scratch/ax.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error", d
assert d["stage"] == "extract", d
assert d["code"] == "DEPENDS_ON_AXIOM", d
PY

echo "  -> Extraction & CLI integration tests PASSED."
