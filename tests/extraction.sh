#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

# Without a build in .lake, Bazel builds what this needs and runs this script again on it.
if [[ "${1:-}" != "--list" && ! -e .lake && ! -L .lake ]]; then
  if [[ -n "${FEIJOA_BIN_OVERRIDE:-}" ]]; then
    echo "ERROR: FEIJOA_BIN_OVERRIDE needs a build in .lake; without one this tests the program that Bazel builds" >&2
    exit 2
  fi
  exec bash scripts/bazel.sh test --test_output=streamed "${@/#/--test_arg=}" //:extraction_test
fi

if [[ $# -gt 0 ]]; then
  if [[ $# -eq 1 && "$1" == "--list" ]]; then
    python3 - <<'PY'
import pathlib
lines = pathlib.Path("tests/extraction.sh").read_text(encoding="utf-8").splitlines()
for ln in lines[:-1]:
    if ln.startswith('echo "  -> '):
        print(ln[len('echo "  -> '):-1])
PY
    exit 0
  elif [[ $# -eq 2 && "$1" == "--filter" && -n "$2" ]]; then
    sliced_script=$(python3 - "$2" <<'PY'
import pathlib, sys
pat = sys.argv[1]
lines = pathlib.Path("tests/extraction.sh").read_text(encoding="utf-8").splitlines(keepends=True)
hdr_idx = [i for i, ln in enumerate(lines) if ln.startswith('echo "  -> ')]
blocks = []
for k, start in enumerate(hdr_idx[:-1]):
    end = hdr_idx[k + 1]
    if pat in lines[start]:
        blocks.append("".join(lines[start:end]))
if not blocks:
    print(f"ERROR: --filter {pat!r} matched 0 extraction sections. Available sections:", file=sys.stderr)
    for start in hdr_idx[:-1]:
        print("  - " + lines[start].strip()[len('echo "  -> '):-1], file=sys.stderr)
    sys.exit(2)
print("set -euo pipefail\n" +
      "".join(lines[:hdr_idx[0]]).split("# EXTRACTION_SLICE_PREAMBLE_START\n", 1)[1] +
      "".join(blocks) +
      f'echo "  -> Extraction & CLI integration tests PASSED (filtered: {len(blocks)} section(s))."\n', end="")
PY
    ) || exit $?
    exec bash -c "$sliced_script" tests/extraction.sh
  else
    echo "usage: bash tests/extraction.sh [--list | --filter <section-substring>]" >&2
    exit 2
  fi
fi

# EXTRACTION_SLICE_PREAMBLE_START
toolchain=$(lean --print-prefix)
scratch=$(mktemp -d)
# Stop any agent daemon this script started before removing its socket directory, so a failing
# step cannot leave a daemon running until its idle timeout (2026-11-26 review).
cleanup() {
  for sock in "$scratch/test-feijoa-lsp.sock" "$scratch/test-feijoa-ws.sock"; do
    if [[ -S "$sock" ]]; then
      python3 tools/feijoa-lsp-ctl.py --socket "$sock" stop > /dev/null 2>&1 || true
    fi
  done
  rm -rf -- "$scratch"
}
trap cleanup EXIT

feijoa_bin="${FEIJOA_BIN_OVERRIDE:-$PWD/.lake/build/bin/feijoa}"
if [[ "${FEIJOA_SKIP_BUILD:-0}" == "1" ]]; then
  if [[ ! -x "$feijoa_bin" ]]; then
    echo "ERROR: FEIJOA_SKIP_BUILD=1 but $feijoa_bin is not executable" >&2
    exit 2
  fi
else
  lake build feijoa:exe Feijoa.Extract
fi
lean_path=$(lake env sh -c 'printf "%s" "$LEAN_PATH"')
jobs=$(nproc 2>/dev/null || echo 4)

run_lean() {
  LEAN_PATH="$lean_path" "$toolchain/bin/lean" "$@"
}

# Verify independent `--verify` Lean certificates in parallel; exit 255 stops xargs immediately
# on the first failure and names the exact failing file (Issue #56).
verify_lean_parallel() {
  printf '%s\0' "$@" | xargs -0 -P "$jobs" -n 1 sh -c '
    LEAN_PATH="$1" "$2" "$3" || { echo "ERROR: Lean certificate check failed: $3" >&2; exit 255; }
  ' _ "$lean_path" "$toolchain/bin/lean"
}

# Compile independent zero-import extracted Lean files to native binaries in parallel (`out:src.lean`
# pairs inside `dir`), stopping on the first error and naming the failing target (Issue #56).
compile_native_parallel() {
  local dir="$1"
  shift
  printf '%s\0' "$@" | xargs -0 -P "$jobs" -n 1 sh -c '
    dir="$1"; tc="$2"; spec="$3"
    out="${spec%%:*}"; src="${spec#*:}"
    unset LEAN_PATH LEAN_SRC_PATH
    cd "$dir"
    "$tc/bin/lean" -c "${out}.c" "$src" && "$tc/bin/leanc" -o "$out" "${out}.c" || {
      echo "ERROR: native C compile failed: $out ($src)" >&2
      exit 255
    }
  ' _ "$dir" "$toolchain"
}

# Run independent shell commands in parallel, stopping on the first error and naming it.
run_cmds_parallel() {
  printf '%s\0' "$@" | xargs -0 -P "$jobs" -n 1 bash -euo pipefail -c '
    eval "$1" || { echo "ERROR: parallel step failed: $1" >&2; exit 255; }
  ' _
}
# EXTRACTION_SLICE_PREAMBLE_END

echo "  -> Checking all checked V1 example modules via feijoa check"
"$feijoa_bin" check examples/NatAdd.fj
"$feijoa_bin" check --json examples/NatAdd.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.NatAdd"], d
assert len(d["declarations"]) == 3, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check examples/Funext.fj
"$feijoa_bin" check examples/NatClient.fj
"$feijoa_bin" check examples/Path.fj
"$feijoa_bin" check examples/NatPaths.fj
"$feijoa_bin" check --json examples/NatPaths.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert "Examples.Path" in d["modules"] and "Examples.NatPaths" in d["modules"], d
assert len(d["declarations"]) == 19, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check examples/Univalence.fj
"$feijoa_bin" check --json examples/Univalence.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.Univalence"], d
assert len(d["declarations"]) == 19, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check examples/BinNat.fj
"$feijoa_bin" check --json examples/BinNat.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.NatBase", "Examples.Univalence", "Examples.BinNat"], d
assert len(d["declarations"]) == 45, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check examples/List.fj
"$feijoa_bin" check --json examples/List.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.NatBase", "Examples.ListOps"], d
assert len(d["declarations"]) == 19, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check examples/Circle.fj
"$feijoa_bin" check --json examples/Circle.fj | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.Univalence", "Examples.NatBase", "Examples.BinNat", "Examples.Circle"], d
assert len(d["declarations"]) == 78, d
assert any(decl["name"] == "Examples.Circle.loop_ne_refl" and decl["kind"] == "theorem" for decl in d["declarations"]), d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'

echo "  -> Verifying F2 negative CLI diagnostics (BAD_OVERLAP, BAD_CAP, COVER_NOT_ENTAILED)"
cat > "$scratch/BadCover.fj" <<'FJ'
module Examples.BadCover
def bad : PathP (_. Nat) zero zero :=
  <i> split [i = 0 -> zero | i = 1 -> zero]
FJ
cat > "$scratch/BadOverlap.fj" <<'FJ'
module Examples.BadOverlap
def bad : PathP (_. PathP (_. Nat) zero zero) (<i> zero) (<i> zero) :=
  <i> <j> hcom Nat 0 1 [i = 0 \/ j = 0 -> _. split [i = 0 -> zero | j = 0 -> succ zero]] zero
FJ
cat > "$scratch/BadCap.fj" <<'FJ'
module Examples.BadCap
def bad : PathP (_. Nat) zero zero :=
  <i> hcom Nat 0 1 [i = 0 -> _. zero] (succ zero)
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadCover.fj" 2> "$scratch/bad_cover.json" > /dev/null
rc_cov=$?
"$feijoa_bin" check --json "$scratch/BadOverlap.fj" 2> "$scratch/bad_overlap.json" > /dev/null
rc_ov=$?
"$feijoa_bin" check --json "$scratch/BadCap.fj" 2> "$scratch/bad_cap.json" > /dev/null
rc_cap=$?
set -e
if [[ "$rc_cov" -ne 1 || "$rc_ov" -ne 1 || "$rc_cap" -ne 1 ]]; then
  echo "ERROR: expected exit code 1 for F2 negative files, got $rc_cov / $rc_ov / $rc_cap" >&2
  exit 1
fi
python3 - "$scratch/bad_cover.json" "$scratch/bad_overlap.json" "$scratch/bad_cap.json" <<'PY'
import json, sys
expected = [
    (sys.argv[1], "COVER_NOT_ENTAILED", "Examples.BadCover.bad", 2, 1),
    (sys.argv[2], "BAD_OVERLAP", "Examples.BadOverlap.bad", 2, 1),
    (sys.argv[3], "BAD_CAP", "Examples.BadCap.bad", 2, 1),
]
for path, code, decl, line, col in expected:
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error", d
    assert d["stage"] == "kernel", d
    assert d["code"] == code, d
    assert d["declaration"] == decl, d
    assert d["span"]["line"] == line and d["span"]["col"] == col, d
PY

echo "  -> Verifying F3 V1 front-end syntax, positive check, and negative CLI diagnostics"
cat > "$scratch/F3Smoke.fj" <<'FJ'
module Examples.F3Smoke
def ty0 : U 0 := cPi (x : cBool 0) -> cNat 0
def ty1 : U 1 := lift (cBool 0)
def idTy : Pi (A : U 0) -> Pi (x : El A) -> El A :=
  fun (A : U 0) => fun (x : El A) => x
def idBool : Pi (b : Bool) -> Bool := idTy (cBool 0)
def glueZero : Glue [0 = 1 -> (Bool, abort)] Nat :=
  glue [0 = 1 -> (Bool, abort, abort)] Nat zero
def unglueZero : Nat :=
  unglue [0 = 1 -> abort] Nat glueZero
FJ
"$feijoa_bin" check --json "$scratch/F3Smoke.fj" | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert len(d["declarations"]) == 6, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'

cat > "$scratch/BadU0.fj" <<'FJ'
module Examples.BadU0
def bad : U 0 := cU 0 0
FJ
cat > "$scratch/BadGlueEq.fj" <<'FJ'
module Examples.BadGlueEq
def bad : Glue [0 = 0 -> (Bool, true)] Bool := true
FJ
cat > "$scratch/BadGlueBdry.fj" <<'FJ'
module Examples.BadGlueBdry
def idBoolEq :
  Sigma (f : Pi (x : Bool) -> Bool) *
    Pi (y : Bool) ->
      Sigma (c : Sigma (x : Bool) * PathP (_. Bool) (f x) y) *
        Pi (w : Sigma (x : Bool) * PathP (_. Bool) (f x) y) ->
          PathP (_. Sigma (x : Bool) * PathP (_. Bool) (f x) y) c w :=
  (fun (x : Bool) => x,
   fun (y : Bool) =>
     ((y, <i> y),
      fun (w : Sigma (x : Bool) * PathP (_. Bool) x y) =>
        <i> (hcom Bool 1 0 [i = 0 \/ i = 1 -> j. split [i = 0 -> y | i = 1 -> (snd w) @ j]] y,
             <k> hcom Bool 1 k [i = 0 \/ i = 1 -> j. split [i = 0 -> y | i = 1 -> (snd w) @ j]] y)))
def bad : Glue [0 = 0 -> (Bool, idBoolEq)] Bool :=
  glue [0 = 0 -> (Bool, idBoolEq, true)] Bool false
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadU0.fj" 2> "$scratch/bad_u0.json" > /dev/null
rc_u0=$?
"$feijoa_bin" check --json "$scratch/BadGlueEq.fj" 2> "$scratch/bad_glue_eq.json" > /dev/null
rc_geq=$?
"$feijoa_bin" check --json "$scratch/BadGlueBdry.fj" 2> "$scratch/bad_glue_bdry.json" > /dev/null
rc_gbd=$?
set -e
if [[ "$rc_u0" -ne 1 || "$rc_geq" -ne 1 || "$rc_gbd" -ne 1 ]]; then
  echo "ERROR: expected exit code 1 for F3 negative files, got $rc_u0 / $rc_geq / $rc_gbd" >&2
  exit 1
fi
python3 - "$scratch/bad_u0.json" "$scratch/bad_glue_eq.json" "$scratch/bad_glue_bdry.json" <<'PY'
import json, sys
expected = [
    (sys.argv[1], "INVALID_UNIVERSE_LEVEL", "Examples.BadU0.bad", 2, 1),
    (sys.argv[2], "TYPE_MISMATCH", "Examples.BadGlueEq.bad", 2, 1),
    (sys.argv[3], "BAD_GLUE_BOUNDARY", "Examples.BadGlueBdry.bad", 14, 1),
]
for path, code, decl, line, col in expected:
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error", d
    assert d["stage"] == "kernel", d
    assert d["code"] == code, d
    assert d["declaration"] == decl, d
    assert d["span"]["line"] == line and d["span"]["col"] == col, d
PY

echo "  -> Verifying F4 S1 V1 negative CLI diagnostic (PATH_BOUNDARY_MISMATCH)"
cat > "$scratch/BadS1Bdry.fj" <<'FJ'
module Examples.BadS1Bdry
def bad : Nat := s1Rec (_. Nat) zero (_. succ zero) base
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadS1Bdry.fj" 2> "$scratch/bad_s1_bdry.json" > /dev/null
rc_s1_bdry=$?
set -e
if [[ "$rc_s1_bdry" -ne 1 ]]; then
  echo "ERROR: expected exit code 1 for BadS1Bdry, got $rc_s1_bdry" >&2
  exit 1
fi
python3 - "$scratch/bad_s1_bdry.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "kernel", d
assert d["code"] == "PATH_BOUNDARY_MISMATCH", d
assert d["declaration"] == "Examples.BadS1Bdry.bad", d
assert d["span"]["line"] == 2 and d["span"]["col"] == 1, d
PY

echo "  -> Verifying negative CLI exit codes (1=error, 2=usage/IO, 3=out-of-fuel)"
cat > "$scratch/BadLast.fj" <<'FJ'
module Examples.BadLast
def ok : Nat := zero
def bad : Nat := true
FJ
set +e
"$feijoa_bin" check "$scratch/BadLast.fj" > /dev/null 2>&1
rc_bad=$?
"$feijoa_bin" check --json "$scratch/BadLast.fj" 2> "$scratch/bad.json" > /dev/null
rc_bad_json=$?
"$feijoa_bin" check --fuel 1 examples/NatAdd.fj > /dev/null 2>&1
rc_fuel=$?
"$feijoa_bin" check "$scratch/DoesNotExist.fj" > /dev/null 2>&1
rc_io=$?
set -e
if [[ "$rc_bad" -ne 1 || "$rc_bad_json" -ne 1 ]]; then
  echo "ERROR: expected exit code 1 for ill-typed file, got $rc_bad / $rc_bad_json" >&2
  exit 1
fi
# Issue #204: output that cannot be delivered is a host I/O error (exit 2), with or without
# --timeout-ms, and never an uncaught exception's status 1.
if [[ -w /dev/full ]]; then
  set +e
  "$feijoa_bin" check examples/NatAdd.fj > /dev/full 2> /dev/null
  rc_full_out=$?
  "$feijoa_bin" check --timeout-ms 60000 examples/NatAdd.fj > /dev/full 2> /dev/null
  rc_full_timed=$?
  "$feijoa_bin" check "$scratch/DoesNotExist.fj" > /dev/null 2> /dev/full
  rc_full_err=$?
  set -e
  if [[ "$rc_full_out" -ne 2 || "$rc_full_timed" -ne 2 || "$rc_full_err" -ne 2 ]]; then
    echo "ERROR: expected exit 2 when output cannot be written, got $rc_full_out / $rc_full_timed / $rc_full_err" >&2
    exit 1
  fi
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
run_cmds_parallel \
  "'$feijoa_bin' extract --verify examples/NatAdd.fj --entry Examples.NatAdd.add --output '$scratch/VerifyAdd.lean'" \
  "'$feijoa_bin' extract --verify examples/NatAdd.fj --entry Examples.NatAdd.certAdd --output '$scratch/VerifyCertAdd.lean'" \
  "'$feijoa_bin' extract --verify examples/Path.fj --entry Examples.Path.coeNat --output '$scratch/VerifyCoeNat.lean'" \
  "'$feijoa_bin' extract --verify examples/Path.fj --entry Examples.Path.transportCert --output '$scratch/VerifyTransportCert.lean'" \
  "'$feijoa_bin' extract --verify examples/NatPaths.fj --entry Examples.NatPaths.certAddComm --output '$scratch/VerifyCertAddComm.lean'" \
  "'$feijoa_bin' extract --verify examples/Univalence.fj --entry Examples.Univalence.negByUA --output '$scratch/VerifyNegByUA.lean'" \
  "'$feijoa_bin' extract --verify examples/Univalence.fj --entry Examples.Univalence.negByUARev --output '$scratch/VerifyNegByUARev.lean'" \
  "'$feijoa_bin' extract --verify examples/BinNat.fj --entry Examples.BinNat.natAddViaParity --output '$scratch/VerifyNatAddViaParity.lean'" \
  "'$feijoa_bin' extract --verify --lift-bool --json examples/Univalence.fj --entry Examples.Univalence.dynUA --output '$scratch/VerifyDynUA.lean' > '$scratch/dyn_ua_meta.json'" \
  "'$feijoa_bin' extract --verify examples/List.fj --entry Examples.ListOps.certAppend --output '$scratch/VerifyCertAppend.lean'" \
  "'$feijoa_bin' extract --verify examples/List.fj --entry Examples.ListOps.reverseNat --output '$scratch/VerifyReverseNat.lean'" \
  "'$feijoa_bin' extract --verify examples/List.fj --entry Examples.ListOps.mapSucc --output '$scratch/VerifyMapSucc.lean'" \
  "'$feijoa_bin' extract --verify examples/List.fj --entry Examples.ListOps.flattenNat --output '$scratch/VerifyFlattenNat.lean'" \
  "'$feijoa_bin' extract --verify examples/Circle.fj --entry Examples.Circle.windRefl --output '$scratch/VerifyWindRefl.lean'" \
  "'$feijoa_bin' extract --verify examples/Circle.fj --entry Examples.Circle.windLoop --output '$scratch/VerifyWindLoop.lean'" \
  "'$feijoa_bin' extract --verify examples/Circle.fj --entry Examples.Circle.windInvLoop --output '$scratch/VerifyWindInvLoop.lean'" \
  "'$feijoa_bin' extract --verify examples/Circle.fj --entry Examples.Circle.windLoop2 --output '$scratch/VerifyWindLoop2.lean'" \
  "'$feijoa_bin' extract --verify examples/Circle.fj --entry Examples.Circle.windLoopCancel --output '$scratch/VerifyWindLoopCancel.lean'" \
  "'$feijoa_bin' extract --verify examples/Circle.fj --entry Examples.Circle.windChoice --output '$scratch/VerifyWindChoice.lean'"

python3 - "$scratch/dyn_ua_meta.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "ok" and d["verify"] is True and d["liftBool"] is True and d["assumptions"] == [], d
PY

verify_lean_parallel \
  "$scratch/VerifyAdd.lean" \
  "$scratch/VerifyCertAdd.lean" \
  "$scratch/VerifyCoeNat.lean" \
  "$scratch/VerifyTransportCert.lean" \
  "$scratch/VerifyCertAddComm.lean" \
  "$scratch/VerifyNegByUA.lean" \
  "$scratch/VerifyNegByUARev.lean" \
  "$scratch/VerifyNatAddViaParity.lean" \
  "$scratch/VerifyDynUA.lean" \
  "$scratch/VerifyCertAppend.lean" \
  "$scratch/VerifyReverseNat.lean" \
  "$scratch/VerifyMapSucc.lean" \
  "$scratch/VerifyFlattenNat.lean" \
  "$scratch/VerifyWindRefl.lean" \
  "$scratch/VerifyWindLoop.lean" \
  "$scratch/VerifyWindInvLoop.lean" \
  "$scratch/VerifyWindLoop2.lean" \
  "$scratch/VerifyWindLoopCancel.lean" \
  "$scratch/VerifyWindChoice.lean"

echo "  -> Standalone zero-import native C compilation & unbounded Nat/List execution"
run_cmds_parallel \
  "'$feijoa_bin' extract examples/NatAdd.fj --entry Examples.NatAdd.add --output '$scratch/ExtractedAdd.lean'" \
  "'$feijoa_bin' extract examples/NatAdd.fj --entry Examples.NatAdd.certAdd --output '$scratch/ExtractedCertAdd.lean'" \
  "'$feijoa_bin' extract examples/NatClient.fj --entry Examples.NatClient.sumDemo --output '$scratch/ExtractedSumDemo.lean'" \
  "'$feijoa_bin' extract examples/Path.fj --entry Examples.Path.coeNat --output '$scratch/ExtractedCoeNat.lean'" \
  "'$feijoa_bin' extract examples/Path.fj --entry Examples.Path.transportCert --output '$scratch/ExtractedTransportCert.lean'" \
  "'$feijoa_bin' extract examples/NatPaths.fj --entry Examples.NatPaths.certAddComm --output '$scratch/ExtractedCertAddComm.lean'" \
  "'$feijoa_bin' extract examples/Univalence.fj --entry Examples.Univalence.negByUA --output '$scratch/ExtractedNegByUA.lean'" \
  "'$feijoa_bin' extract examples/Univalence.fj --entry Examples.Univalence.negByUARev --output '$scratch/ExtractedNegByUARev.lean'" \
  "'$feijoa_bin' extract examples/BinNat.fj --entry Examples.BinNat.natAddViaParity --output '$scratch/ExtractedNatAddViaParity.lean'" \
  "'$feijoa_bin' extract --lift-bool examples/Univalence.fj --entry Examples.Univalence.dynUA --output '$scratch/ExtractedDynUA.lean'" \
  "'$feijoa_bin' extract examples/List.fj --entry Examples.ListOps.certAppend --output '$scratch/ExtractedCertAppend.lean'" \
  "'$feijoa_bin' extract examples/List.fj --entry Examples.ListOps.reverseNat --output '$scratch/ExtractedReverseNat.lean'" \
  "'$feijoa_bin' extract examples/List.fj --entry Examples.ListOps.mapSucc --output '$scratch/ExtractedMapSucc.lean'" \
  "'$feijoa_bin' extract examples/List.fj --entry Examples.ListOps.flattenNat --output '$scratch/ExtractedFlattenNat.lean'" \
  "'$feijoa_bin' extract examples/Circle.fj --entry Examples.Circle.windRefl --output '$scratch/ExtractedWindRefl.lean'" \
  "'$feijoa_bin' extract examples/Circle.fj --entry Examples.Circle.windLoop --output '$scratch/ExtractedWindLoop.lean'" \
  "'$feijoa_bin' extract examples/Circle.fj --entry Examples.Circle.windInvLoop --output '$scratch/ExtractedWindInvLoop.lean'" \
  "'$feijoa_bin' extract examples/Circle.fj --entry Examples.Circle.windLoop2 --output '$scratch/ExtractedWindLoop2.lean'" \
  "'$feijoa_bin' extract examples/Circle.fj --entry Examples.Circle.windLoopCancel --output '$scratch/ExtractedWindLoopCancel.lean'" \
  "'$feijoa_bin' extract examples/Circle.fj --entry Examples.Circle.windChoice --output '$scratch/ExtractedWindChoice.lean'"

compile_native_parallel "$scratch" \
  extracted_add:ExtractedAdd.lean \
  extracted_cert_add:ExtractedCertAdd.lean \
  extracted_sum_demo:ExtractedSumDemo.lean \
  extracted_coe_nat:ExtractedCoeNat.lean \
  extracted_transport_cert:ExtractedTransportCert.lean \
  extracted_cert_add_comm:ExtractedCertAddComm.lean \
  extracted_neg_by_ua:ExtractedNegByUA.lean \
  extracted_neg_by_ua_rev:ExtractedNegByUARev.lean \
  extracted_nat_add_via_parity:ExtractedNatAddViaParity.lean \
  extracted_dyn_ua:ExtractedDynUA.lean \
  extracted_cert_append:ExtractedCertAppend.lean \
  extracted_reverse_nat:ExtractedReverseNat.lean \
  extracted_map_succ:ExtractedMapSucc.lean \
  extracted_flatten_nat:ExtractedFlattenNat.lean \
  extracted_wind_refl:ExtractedWindRefl.lean \
  extracted_wind_loop:ExtractedWindLoop.lean \
  extracted_wind_inv_loop:ExtractedWindInvLoop.lean \
  extracted_wind_loop2:ExtractedWindLoop2.lean \
  extracted_wind_loop_cancel:ExtractedWindLoopCancel.lean \
  extracted_wind_choice:ExtractedWindChoice.lean

(
  cd "$scratch"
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

  out_cert=$(./extracted_cert_add '[500000, 1]')
  if [[ "$out_cert" != "500001" ]]; then
    echo "ERROR: expected 500001 from proof-erased certAdd, got '$out_cert'" >&2
    exit 1
  fi

  out_sum_l=$(./extracted_sum_demo '[{"inl": 99}]')
  out_sum_r=$(./extracted_sum_demo '[{"inr": true}]')
  if [[ "$out_sum_l" != "99" || "$out_sum_r" != "1" ]]; then
    echo "ERROR: unexpected sumDemo outputs: '$out_sum_l' / '$out_sum_r'" >&2
    exit 1
  fi

  out_coe=$(./extracted_coe_nat '[500000]')
  if [[ "$out_coe" != "500000" ]]; then
    echo "ERROR: expected 500000 from coeNat, got '$out_coe'" >&2
    exit 1
  fi

  # Verify emitted metadata explicitly warns callers of erased input preconditions
  grep -F 'erased-input-preconditions: yes' ExtractedTransportCert.lean > /dev/null
  # In-domain call (x = y = n = 10; reflexivity supplies both erased source proofs)
  out_tc_in=$(./extracted_transport_cert '[10, 10, 10]')
  # Erasure-only call (out-of-domain for source proofs; tests erased runtime projection)
  out_tc_erased=$(./extracted_transport_cert '[10, 20, 500000]')
  if [[ "$out_tc_in" != "10" || "$out_tc_erased" != "500000" ]]; then
    echo "ERROR: unexpected transportCert outputs: '$out_tc_in' / '$out_tc_erased'" >&2
    exit 1
  fi

  grep -F 'erased-input-preconditions: none' ExtractedCertAddComm.lean > /dev/null
  grep -F 'assumptions: `[]`' ExtractedCertAddComm.lean > /dev/null
  out_comm=$(./extracted_cert_add_comm '[500000, 1]')
  if [[ "$out_comm" != "500001" ]]; then
    echo "ERROR: expected 500001 from dependent-coe certAddComm, got '$out_comm'" >&2
    exit 1
  fi

  if [[ "$(./extracted_neg_by_ua '[true]')" != "false" || "$(./extracted_neg_by_ua '[false]')" != "true" ]]; then
    echo "ERROR: unexpected negByUA outputs" >&2
    exit 1
  fi

  if [[ "$(./extracted_neg_by_ua_rev '[true]')" != "false" || "$(./extracted_neg_by_ua_rev '[false]')" != "true" ]]; then
    echo "ERROR: unexpected negByUARev outputs" >&2
    exit 1
  fi

  grep -F 'assumptions: `[]`' ExtractedNatAddViaParity.lean > /dev/null
  out_parity_small=$(./extracted_nat_add_via_parity '[2, 1]')
  out_parity_big=$(./extracted_nat_add_via_parity '[500000, 1]')
  if [[ "$out_parity_small" != "3" || "$out_parity_big" != "500001" ]]; then
    echo "ERROR: unexpected natAddViaParity outputs: '$out_parity_small' / '$out_parity_big'" >&2
    exit 1
  fi

  if [[ "$(./extracted_dyn_ua '[true, true]')" != "true" || \
        "$(./extracted_dyn_ua '[true, false]')" != "false" || \
        "$(./extracted_dyn_ua '[false, true]')" != "false" || \
        "$(./extracted_dyn_ua '[false, false]')" != "true" ]]; then
    echo "ERROR: unexpected dynUA (--lift-bool) outputs" >&2
    exit 1
  fi

  grep -F 'assumptions: `[]`' ExtractedCertAppend.lean > /dev/null
  grep -F 'erased-input-preconditions: none' ExtractedCertAppend.lean > /dev/null
  if [[ "$(./extracted_cert_append '[[1, 2], [3, 4, 5]]')" != "[1,2,3,4,5]" || \
        "$(./extracted_cert_append '[[], [7, 8]]')" != "[7,8]" || \
        "$(./extracted_cert_append '[[], []]')" != "[]" ]]; then
    echo "ERROR: unexpected certAppend outputs" >&2
    exit 1
  fi
  set +e
  ./extracted_cert_append '[[1, 2], [3,,4]]' > /dev/null 2>&1
  rc_list_bad=$?
  set -e
  if [[ "$rc_list_bad" -ne 1 ]]; then
    echo "ERROR: expected exit 1 on malformed JSON list input, got $rc_list_bad" >&2
    exit 1
  fi

  if [[ "$(./extracted_reverse_nat '[[10, 20, 30]]')" != "[30,20,10]" || \
        "$(./extracted_reverse_nat '[[]]')" != "[]" ]]; then
    echo "ERROR: unexpected reverseNat outputs" >&2
    exit 1
  fi

  if [[ "$(./extracted_map_succ '[[0, 1, 99]]')" != "[1,2,100]" ]]; then
    echo "ERROR: unexpected mapSucc output" >&2
    exit 1
  fi
  # Deep 20,000-element list verifies tail-recursive `listFoldHost` O(1) stack in C!
  big_list_ok=$(python3 -c 'print("[[" + ",".join(str(i) for i in range(20000)) + "]]")' \
    | ./extracted_map_succ \
    | python3 -c 'import json, sys; xs = json.load(sys.stdin); assert len(xs) == 20000 and xs[0] == 1 and xs[-1] == 20000; print("ok")')
  if [[ "$big_list_ok" != "ok" ]]; then
    echo "ERROR: 20,000-element listFoldHost stress test failed" >&2
    exit 1
  fi

  if [[ "$(./extracted_flatten_nat '[[[1, 2], [], [3, 4, 5]]]')" != "[1,2,3,4,5]" || \
        "$(./extracted_flatten_nat '[[]]')" != "[]" ]]; then
    echo "ERROR: unexpected flattenNat outputs" >&2
    exit 1
  fi

  grep -F 'assumptions: `[]`' ExtractedWindLoop2.lean > /dev/null
  if [[ "$(./extracted_wind_refl '[]')" != '{"inl":0}' || \
        "$(./extracted_wind_loop '[]')" != '{"inl":1}' || \
        "$(./extracted_wind_inv_loop '[]')" != '{"inr":0}' || \
        "$(./extracted_wind_loop2 '[]')" != '{"inl":2}' || \
        "$(./extracted_wind_loop_cancel '[]')" != '{"inl":0}' || \
        "$(./extracted_wind_choice '[true]')" != '{"inl":1}' || \
        "$(./extracted_wind_choice '[false]')" != '{"inr":0}' ]]; then
    echo "ERROR: unexpected Circle winding-number outputs" >&2
    exit 1
  fi
)

# `feijoa extract --run` (issue #216) evaluates the entry in process with `IRExpr.eval`. Its stdout
# and exit code must equal the native binary's, byte for byte, on the same arguments.
run_parity() {
  local bin="$1" flags="$2" file="$3" entry="$4" input="$5"
  local native_out in_out native_rc in_rc
  set +e
  native_out=$(cd "$scratch" && "./$bin" "$input" 2>/dev/null; echo "rc=$?")
  # shellcheck disable=SC2086
  in_out=$("$feijoa_bin" extract $flags "$file" --entry "$entry" --run "$input" 2>/dev/null; echo "rc=$?")
  set -e
  if [[ "$native_out" != "$in_out" ]]; then
    echo "ERROR: extract --run differs from native $bin on $input:" >&2
    echo "  native: $native_out" >&2
    echo "  --run:  $in_out" >&2
    exit 1
  fi
}
run_parity extracted_add "" examples/NatAdd.fj Examples.NatAdd.add '[500000, 1]'
run_parity extracted_add "" examples/NatAdd.fj Examples.NatAdd.add '[1, "bad"]'
run_parity extracted_cert_add "" examples/NatAdd.fj Examples.NatAdd.certAdd '[17, 25]'
run_parity extracted_sum_demo "" examples/NatClient.fj Examples.NatClient.sumDemo '[{"inr": true}]'
run_parity extracted_transport_cert "" examples/Path.fj Examples.Path.transportCert '[10, 20, 500000]'
run_parity extracted_neg_by_ua "" examples/Univalence.fj Examples.Univalence.negByUA '[true]'
run_parity extracted_neg_by_ua "" examples/Univalence.fj Examples.Univalence.negByUA '[false]'
run_parity extracted_neg_by_ua_rev "" examples/Univalence.fj Examples.Univalence.negByUARev '[true]'
run_parity extracted_nat_add_via_parity "" examples/BinNat.fj Examples.BinNat.natAddViaParity '[500000, 1]'
run_parity extracted_dyn_ua "--lift-bool" examples/Univalence.fj Examples.Univalence.dynUA '[true, false]'
run_parity extracted_cert_append "" examples/List.fj Examples.ListOps.certAppend '[[1, 2], [3, 4, 5]]'
run_parity extracted_cert_append "" examples/List.fj Examples.ListOps.certAppend '[[1, 2], [3,,4]]'
run_parity extracted_reverse_nat "" examples/List.fj Examples.ListOps.reverseNat '[[10, 20, 30]]'
run_parity extracted_reverse_nat "" examples/List.fj Examples.ListOps.reverseNat '[[]]'
run_parity extracted_flatten_nat "" examples/List.fj Examples.ListOps.flattenNat '[[[1, 2], [], [3, 4, 5]]]'
run_parity extracted_wind_loop2 "" examples/Circle.fj Examples.Circle.windLoop2 '[]'
run_parity extracted_wind_loop2 "--v1-strict" examples/Circle.fj Examples.Circle.windLoop2 '[]'
run_parity extracted_wind_choice "" examples/Circle.fj Examples.Circle.windChoice '[false]'
run_parity extracted_wind_inv_loop "" examples/Circle.fj Examples.Circle.windInvLoop '[]'
# `--run -` reads the arguments from stdin, as the native binary does without an argument; a
# 20,000-element list checks that the in-process folds do not exhaust the stack either.
python3 -c 'print("[[" + ",".join(str(i) for i in range(20000)) + "]]")' > "$scratch/big_list.json"
native_big=$("$scratch/extracted_map_succ" < "$scratch/big_list.json")
run_big=$("$feijoa_bin" extract examples/List.fj --entry Examples.ListOps.mapSucc --run - < "$scratch/big_list.json")
if [[ "$native_big" != "$run_big" || -z "$run_big" ]]; then
  echo "ERROR: extract --run - on a 20,000-element list differs from the native mapSucc" >&2
  exit 1
fi
# A malformed argument is INVALID_RUN_INPUT, exit 1 like the native binary; --run with an option
# that writes or certifies a Lean file is a usage error, exit 2; an extraction error keeps its code.
run_rc() {
  set +e
  "$feijoa_bin" "$@" > "$scratch/run_rc.out" 2> "$scratch/run_rc.err"
  local rc=$?
  set -e
  echo "$rc"
}
[[ "$(run_rc extract --json examples/NatAdd.fj --entry Examples.NatAdd.add --run '[1]')" == 1 ]] \
  && grep -F '"code":"INVALID_RUN_INPUT"' "$scratch/run_rc.err" > /dev/null \
  && [[ ! -s "$scratch/run_rc.out" ]] \
  || { echo "ERROR: --run with too few arguments must report INVALID_RUN_INPUT, exit 1, empty stdout" >&2; exit 1; }
[[ "$(run_rc extract examples/NatAdd.fj --entry Examples.NatAdd.add --run '[1, 2] x')" == 1 ]] \
  && grep -F 'INVALID_RUN_INPUT' "$scratch/run_rc.err" > /dev/null \
  || { echo "ERROR: --run with trailing input must report INVALID_RUN_INPUT, exit 1" >&2; exit 1; }
for conflict in "--output $scratch/RunConflict.lean" "--verify" "--json --stats"; do
  # shellcheck disable=SC2086
  [[ "$(run_rc extract $conflict examples/NatAdd.fj --entry Examples.NatAdd.add --run '[1, 2]')" == 2 ]] \
    && grep -F -- '--run cannot be combined' "$scratch/run_rc.err" > /dev/null \
    || { echo "ERROR: --run with $conflict must be a usage error, exit 2" >&2; exit 1; }
done
[[ ! -e "$scratch/RunConflict.lean" ]] || { echo "ERROR: --run with --output wrote a file" >&2; exit 1; }
[[ "$(run_rc extract examples/NatAdd.fj --entry Examples.NatAdd.add --run)" == 2 ]] \
  || { echo "ERROR: --run without a value must be a usage error, exit 2" >&2; exit 1; }
[[ "$(run_rc extract examples/NatAdd.fj --entry Examples.NatAdd.missing --run '[]')" == 1 ]] \
  && grep -F 'ENTRY_NOT_FOUND' "$scratch/run_rc.err" > /dev/null \
  || { echo "ERROR: --run on a missing entry must report ENTRY_NOT_FOUND, exit 1" >&2; exit 1; }
[[ "$(run_rc extract --fuel 0 examples/NatAdd.fj --entry Examples.NatAdd.add --run '[1, 2]')" == 3 ]] \
  || { echo "ERROR: --run out of fuel must exit 3" >&2; exit 1; }
# Erased input preconditions: the value is printed, and stderr says the result is proved only for
# arguments that satisfy them; the native file records the same fact in its header.
[[ "$(run_rc extract examples/Path.fj --entry Examples.Path.transportCert --run '[10, 20, 500000]')" == 0 ]] \
  && [[ "$(cat "$scratch/run_rc.out")" == 500000 ]] \
  && grep -F 'ERASED_INPUT_PRECONDITIONS' "$scratch/run_rc.err" > /dev/null \
  || { echo "ERROR: --run on transportCert must print 500000 and warn ERASED_INPUT_PRECONDITIONS" >&2; exit 1; }
[[ "$(run_rc extract examples/NatAdd.fj --entry Examples.NatAdd.add --run '[1, 2]')" == 0 && ! -s "$scratch/run_rc.err" ]] \
  || { echo "ERROR: --run on add must print nothing on stderr" >&2; exit 1; }
# Evaluation is not bounded by --fuel; --timeout-ms bounds it (TIMEOUT, exit 3). The budget of 3 s
# outlasts checking and extracting List.fj (well under 0.1 s) and expires during the ~20 s reverse,
# so it bounds the evaluation itself. Stdin that is not UTF-8 is a host read failure here (IO_ERROR,
# exit 2), where the native wrapper exits 1.
[[ "$(run_rc extract --timeout-ms 3000 examples/List.fj --entry Examples.ListOps.reverseNat --run - < "$scratch/big_list.json")" == 3 ]] \
  && grep -F 'TIMEOUT' "$scratch/run_rc.err" > /dev/null && [[ ! -s "$scratch/run_rc.out" ]] \
  || { echo "ERROR: --run under --timeout-ms 3000 on a 20,000-element reverse must exit 3 with TIMEOUT and empty stdout" >&2; exit 1; }
printf '[\xff]' > "$scratch/bad_utf8.json"
[[ "$(run_rc extract examples/NatAdd.fj --entry Examples.NatAdd.add --run - < "$scratch/bad_utf8.json")" == 2 ]] \
  && grep -F 'IO_ERROR' "$scratch/run_rc.err" > /dev/null \
  || { echo "ERROR: --run - on non-UTF-8 stdin must report IO_ERROR, exit 2" >&2; exit 1; }

echo "  -> Testing same-typed entry distinction & M2.6 import-loader budget (D2/D3)"
cat > "$scratch/SameType.fj" <<'FJ'
module Examples.SameType
def fZero : Pi (n : Nat) -> Nat := fun (n : Nat) => zero
def fOne  : Pi (n : Nat) -> Nat := fun (n : Nat) => succ zero
FJ
"$feijoa_bin" extract --verify "$scratch/SameType.fj" --entry Examples.SameType.fZero --output "$scratch/VerifySameZero.lean"
"$feijoa_bin" extract --verify "$scratch/SameType.fj" --entry Examples.SameType.fOne  --output "$scratch/VerifySameOne.lean"
verify_lean_parallel "$scratch/VerifySameZero.lean" "$scratch/VerifySameOne.lean"
"$feijoa_bin" extract "$scratch/SameType.fj" --entry Examples.SameType.fZero --output "$scratch/SameZero.lean"
"$feijoa_bin" extract "$scratch/SameType.fj" --entry Examples.SameType.fOne  --output "$scratch/SameOne.lean"
compile_native_parallel "$scratch" same_zero:SameZero.lean same_one:SameOne.lean
(
  cd "$scratch"
  out_sz=$(./same_zero '[7]')
  out_so=$(./same_one '[7]')
  if [[ "$out_sz" != "0" || "$out_so" != "1" ]]; then
    echo "ERROR: expected 0 / 1 from SameType.fZero / fOne, got '$out_sz' / '$out_so'" >&2
    exit 1
  fi
)

mkdir -p "$scratch/imp"
for i in 1 2 3 4; do
  printf 'module M%d\ndef v%d : Nat := zero\n' "$i" "$i" > "$scratch/imp/M${i}.fj"
done
cat > "$scratch/imp/Root3.fj" <<'FJ'
module Root3
import M1
import M2
import M3
import M1
def ok : Nat := M3.v3
FJ
cat > "$scratch/imp/Root4.fj" <<'FJ'
module Root4
import M1
import M2
import M3
import M4
def ok : Nat := M4.v4
FJ
cat > "$scratch/imp/RootMiss.fj" <<'FJ'
module RootMiss
import DoesNotExist
def ok : Nat := zero
FJ
"$feijoa_bin" check --max-imports 3 "$scratch/imp/Root3.fj" > /dev/null
set +e
"$feijoa_bin" check --json --max-imports 3 "$scratch/imp/Root4.fj" 2> "$scratch/imp_limit.json" > /dev/null
rc_imp_limit=$?
"$feijoa_bin" check --json --max-imports 3 "$scratch/imp/RootMiss.fj" 2> "$scratch/imp_miss.json" > /dev/null
rc_imp_miss=$?
set -e
if [[ "$rc_imp_limit" -ne 3 || "$rc_imp_miss" -ne 1 ]]; then
  echo "ERROR: expected exit 3 (import limit) and 1 (missing module), got $rc_imp_limit / $rc_imp_miss" >&2
  exit 1
fi
python3 - "$scratch/imp_limit.json" "$scratch/imp_miss.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d_lim = json.load(f)
assert d_lim["status"] == "error" and d_lim["code"] == "IMPORT_LIMIT_EXCEEDED", d_lim
with open(sys.argv[2]) as f:
    d_miss = json.load(f)
assert d_miss["status"] == "error" and d_miss["code"] == "MISSING_MODULE", d_miss
PY

echo "  -> Rejecting axiom-dependent (live & erased-field) and live-cubical exports via CLI"
cat > "$scratch/AxExport.fj" <<'FJ'
module Examples.AxExport
axiom secret : Nat
def bad : Nat := succ secret
FJ
cat > "$scratch/Conditional.fj" <<'FJ'
module Conditional
axiom premise : PathP (_. Nat) zero (succ zero)
def witness : Sigma (s : Nat) * PathP (_. Nat) s (succ zero) := (zero, premise)
def clean : Nat := zero
FJ
cat > "$scratch/LiveComExport.fj" <<'FJ'
module Examples.LiveComExport
def bad : Pi (p : PathP (_. U 0) (cNat 0) (cNat 0)) -> Pi (n : Nat) -> Nat :=
  fun (p : PathP (_. U 0) (cNat 0) (cNat 0)) => fun (n : Nat) => coe (i. El (p @ i)) 0 1 n
FJ
set +e
"$feijoa_bin" extract --json "$scratch/AxExport.fj" --entry Examples.AxExport.bad 2> "$scratch/ax_def.json" > /dev/null
rc_ax_def=$?
"$feijoa_bin" extract --json --allow-erased-assumptions "$scratch/AxExport.fj" --entry Examples.AxExport.bad 2> "$scratch/ax_live.json" > /dev/null
rc_ax_live=$?
"$feijoa_bin" extract --json "$scratch/Conditional.fj" --entry Conditional.witness 2> "$scratch/cond_def.json" > /dev/null
rc_cond_def=$?
"$feijoa_bin" extract --json "$scratch/LiveComExport.fj" --entry Examples.LiveComExport.bad 2> "$scratch/live_com.json" > /dev/null
rc_live=$?
"$feijoa_bin" extract --json examples/Univalence.fj --entry Examples.Univalence.dynUA 2> "$scratch/dyn_strict.json" > /dev/null
rc_dyn_strict=$?
"$feijoa_bin" extract --json --lift-bool examples/Univalence.fj --entry Examples.Univalence.dynNatUA 2> "$scratch/dyn_nat_lift.json" > /dev/null
rc_dyn_nat=$?
"$feijoa_bin" extract --json examples/Circle.fj --entry Examples.Circle.winding 2> "$scratch/live_s1.json" > /dev/null
rc_live_s1=$?
set -e
if [[ "$rc_ax_def" -ne 1 || "$rc_ax_live" -ne 1 || "$rc_cond_def" -ne 1 || "$rc_live" -ne 1 || "$rc_dyn_strict" -ne 1 || "$rc_dyn_nat" -ne 1 || "$rc_live_s1" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for axiom/live-cubical exports, got $rc_ax_def / $rc_ax_live / $rc_cond_def / $rc_live / $rc_dyn_strict / $rc_dyn_nat / $rc_live_s1" >&2
  exit 1
fi
"$feijoa_bin" extract --json --allow-erased-assumptions "$scratch/Conditional.fj" --entry Conditional.witness --output "$scratch/CondWitness.lean" > "$scratch/cond_optin.json"
"$feijoa_bin" extract --json "$scratch/Conditional.fj" --entry Conditional.clean --output "$scratch/CondClean.lean" > "$scratch/cond_clean.json"
python3 - "$scratch/ax_def.json" "$scratch/ax_live.json" "$scratch/cond_def.json" "$scratch/live_com.json" "$scratch/dyn_strict.json" "$scratch/dyn_nat_lift.json" "$scratch/live_s1.json" "$scratch/cond_optin.json" "$scratch/cond_clean.json" <<'PY'
import json, sys
for path, code in [
    (sys.argv[1], "ENTRY_HAS_ASSUMPTIONS"),
    (sys.argv[2], "DEPENDS_ON_AXIOM"),
    (sys.argv[3], "ENTRY_HAS_ASSUMPTIONS"),
    (sys.argv[4], "LIVE_CUBICAL_OP"),
    (sys.argv[5], "LIVE_CUBICAL_OP"),
    (sys.argv[6], "LIVE_CUBICAL_OP"),
    (sys.argv[7], "LIVE_CUBICAL_OP"),
]:
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error", d
    assert d["stage"] == "extract", d
    assert d["code"] == code, d
with open(sys.argv[8]) as f:
    d_opt = json.load(f)
assert d_opt["status"] == "ok" and d_opt["assumptions"] == ["Conditional.premise"], d_opt
with open(sys.argv[9]) as f:
    d_cln = json.load(f)
assert d_cln["status"] == "ok" and d_cln["assumptions"] == [], d_cln
PY
# `--run` under --allow-erased-assumptions names the assumptions on stderr, as the Lean header and
# the JSON report above do, and leaves stdout unchanged; an entry without assumptions warns nothing.
for pipeline in "" "--v1-strict"; do
  # shellcheck disable=SC2086
  [[ "$(run_rc extract $pipeline --allow-erased-assumptions "$scratch/Conditional.fj" --entry Conditional.witness --run '[]')" == 0 ]] \
    && [[ "$(cat "$scratch/run_rc.out")" == 0 ]] \
    && grep -F 'ERASED_ASSUMPTIONS' "$scratch/run_rc.err" | grep -F 'Conditional.premise' > /dev/null \
    || { echo "ERROR: --run $pipeline --allow-erased-assumptions on Conditional.witness must print 0 and name Conditional.premise in an ERASED_ASSUMPTIONS warning" >&2; exit 1; }
done
[[ "$(run_rc extract --allow-erased-assumptions "$scratch/Conditional.fj" --entry Conditional.clean --run '[]')" == 0 && ! -s "$scratch/run_rc.err" ]] \
  || { echo "ERROR: --run --allow-erased-assumptions on Conditional.clean must print nothing on stderr" >&2; exit 1; }

echo "  -> Empty erases like PathP (#410): an Empty or refutation entry is ERASED_EXPORT_TYPE, a refutation input is an erased precondition, a live emptyRec is UNSUPPORTED_EMPTY_TYPE"
# Before #410 all four entries failed with UNSUPPORTED_EMPTY_TYPE because their types mention Empty.
cat > "$scratch/EmptyExport.fj" <<'FJ'
module EmptyExport
axiom ax0 : Empty
axiom ax1 : Pi (n : Nat) -> Empty
def noVal : Empty := ax0
def refute : Pi (n : Nat) -> Empty := ax1
def given : Pi (r : Pi (n : Nat) -> Empty) -> Pi (b : Bool) -> Bool :=
  fun (r : Pi (n : Nat) -> Empty) => fun (b : Bool) => b
def exfalso : Pi (e : Empty) -> Nat := fun (e : Empty) => emptyRec (_. Nat) e
FJ
# The axioms make noVal and refute checkable; --allow-erased-assumptions lets the type check run.
for row in noVal:ERASED_EXPORT_TYPE refute:ERASED_EXPORT_TYPE exfalso:UNSUPPORTED_EMPTY_TYPE; do
  entry=${row%%:*}; code=${row#*:}
  [[ "$(run_rc extract --json --allow-erased-assumptions "$scratch/EmptyExport.fj" --entry "EmptyExport.$entry")" == 1 ]] \
    && python3 -c 'import json, sys; d = json.load(open(sys.argv[1])); assert d["stage"] == "extract" and d["code"] == sys.argv[2], d' "$scratch/run_rc.err" "$code" \
    || { echo "ERROR: EmptyExport.$entry must fail with $code:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done
[[ "$(run_rc extract --json "$scratch/EmptyExport.fj" --entry EmptyExport.given --output "$scratch/EmptyGiven.lean")" == 0 ]] \
  && python3 -c 'import json, sys; d = json.load(open(sys.argv[1])); assert d["status"] == "ok" and d["erasedInputPreconditions"] is True, d' "$scratch/run_rc.out" \
  && grep -F 'erased-input-preconditions: yes' "$scratch/EmptyGiven.lean" > /dev/null \
  && [[ "$(run_rc extract "$scratch/EmptyExport.fj" --entry EmptyExport.given --run '[false]')" == 0 && "$(cat "$scratch/run_rc.out")" == false ]] \
  || { echo "ERROR: EmptyExport.given must extract with an erased input precondition and run [false] to false" >&2; exit 1; }

echo "  -> Testing decoded erased-input-preconditions across direct & El/code spellings (M4.7b)"
cat > "$scratch/ReviewPrecond.fj" <<'FJ'
module ReviewPrecond
def direct : Pi (x : Nat) -> Pi (y : Nat) -> Pi (p : PathP (_. Nat) x y) -> Nat :=
  fun (x : Nat) => fun (y : Nat) => fun (p : PathP (_. Nat) x y) => x
def indirect : El (cPi (x : cNat 0) -> cPi (y : cNat 0) -> cPi (p : cPathP (_. cNat 0) x y) -> cNat 0) :=
  fun (x : Nat) => fun (y : Nat) => fun (p : PathP (_. Nat) x y) => x
def sneaky : Pi (x : Nat) -> Sigma (f : Pi (p : PathP (_. Nat) x zero) -> Nat) * PathP (_. Nat) x x :=
  fun (x : Nat) => (fun (p : PathP (_. Nat) x zero) => x, <i> x)
def boolIdDirect : Pi (b : Bool) -> Bool :=
  fun (b : Bool) => b
def boolIdIndirect : Pi (b : El (cBool 0)) -> Bool :=
  fun (b : Bool) => b
def boolIdCode : El (cPi (_ : cBool 0) -> cBool 0) :=
  fun (b : Bool) => b
FJ
for name in direct indirect sneaky boolIdDirect boolIdIndirect boolIdCode; do
  "$feijoa_bin" extract --json "$scratch/ReviewPrecond.fj" --entry "ReviewPrecond.$name" --output "$scratch/RP_${name}.lean" > "$scratch/rp_${name}.json"
  "$feijoa_bin" extract --json --verify "$scratch/ReviewPrecond.fj" --entry "ReviewPrecond.$name" --output "$scratch/RPV_${name}.lean" > "$scratch/rpv_${name}.json"
done
verify_lean_parallel \
  "$scratch/RPV_direct.lean" \
  "$scratch/RPV_indirect.lean" \
  "$scratch/RPV_sneaky.lean" \
  "$scratch/RPV_boolIdDirect.lean" \
  "$scratch/RPV_boolIdIndirect.lean" \
  "$scratch/RPV_boolIdCode.lean"
python3 - "$scratch" <<'PY'
import json, os, sys
s = sys.argv[1]
cases = [
    ("direct", True),
    ("indirect", True),
    ("sneaky", True),
    ("boolIdDirect", False),
    ("boolIdIndirect", False),
    ("boolIdCode", False),
]
for name, expected in cases:
    for prefix, lean_prefix in [("rp", "RP"), ("rpv", "RPV")]:
        with open(os.path.join(s, f"{prefix}_{name}.json")) as f:
            d = json.load(f)
        assert d["status"] == "ok", (name, prefix, d)
        assert d["erasedInputPreconditions"] is expected, (name, prefix, expected, d)
        with open(os.path.join(s, f"{lean_prefix}_{name}.lean")) as f:
            src = f.read()
        expected_hdr = (
            "- erased-input-preconditions: yes (caller must satisfy erased source proof obligations)"
            if expected else
            "- erased-input-preconditions: none"
        )
        assert expected_hdr in src, (name, lean_prefix, expected_hdr)
PY

echo "  -> Testing import directory IO_ERROR, RFC 8259 control-char JSON escaping, and strict JSON numbers (M4.7c)"
mkdir -p "$scratch/io_dir_test/D.fj"
cat > "$scratch/io_dir_test/Root.fj" <<'FJ'
module Root
import D
def x : Nat := zero
FJ
set +e
"$feijoa_bin" check --json "$scratch/io_dir_test/D.fj" 2> "$scratch/io_root_dir.json" > /dev/null
rc_io_root=$?
"$feijoa_bin" check --json "$scratch/io_dir_test/Root.fj" 2> "$scratch/io_imp_dir.json" > /dev/null
rc_io_imp=$?
set -e
if [[ "$rc_io_root" -ne 2 || "$rc_io_imp" -ne 2 ]]; then
  echo "ERROR: expected exit 2 for root/import directory I/O errors, got $rc_io_root / $rc_io_imp" >&2
  exit 1
fi
python3 - "$scratch/io_root_dir.json" "$scratch/io_imp_dir.json" ".lake/build/bin/feijoa" "$scratch" <<'PY'
import json, os, subprocess, sys
for path, needle in [(sys.argv[1], "D.fj"), (sys.argv[2], "D.fj")]:
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error", d
    assert d["stage"] == "cli", d
    assert d["code"] == "IO_ERROR", d
    assert needle in d["message"], d

feijoa_bin = sys.argv[3]
scratch = sys.argv[4]
# Verify every control character permitted in a Linux filename (0x01..0x1f; 0x00 is NUL and invalid in POSIX paths)
for code in range(1, 32):
    bad_path = os.path.join(scratch, f"missing_{code}_{chr(code)}.fj")
    proc = subprocess.run([feijoa_bin, "check", "--json", bad_path], capture_output=True)
    assert proc.returncode == 2, (code, proc.returncode, proc.stderr)
    d = json.loads(proc.stderr.decode("utf-8"))
    assert d["status"] == "error" and d["code"] == "IO_ERROR", (code, d)
    assert chr(code) in d["message"], (code, d)
PY

# Verify standalone zero-import native binary enforces strict RFC 8259 §6 numbers (rejects leading zeros)
(
  cd "$scratch"
  out_z=$(./extracted_add '[0, 0]')
  [[ "$out_z" == "0" ]] || { echo "ERROR: expected 0 for [0, 0], got $out_z" >&2; exit 1; }
  out_z42=$(./extracted_add '[0, 42]')
  [[ "$out_z42" == "42" ]] || { echo "ERROR: expected 42 for [0, 42], got $out_z42" >&2; exit 1; }
  set +e
  ./extracted_add '[03, 09]' >/dev/null 2>&1
  rc_lz1=$?
  ./extracted_add '[00, 1]' >/dev/null 2>&1
  rc_lz2=$?
  set -e
  if [[ "$rc_lz1" -eq 0 || "$rc_lz2" -eq 0 ]]; then
    echo "ERROR: standalone binary must reject leading zeros ([03, 09] / [00, 1]), got rc $rc_lz1 / $rc_lz2" >&2
    exit 1
  fi
)

echo "  -> Testing V2 validated front end, --v1-strict, --emit-v1 round-trip & V2 negatives (M5.1)"
for ex in examples/NatAdd.fj examples/Funext.fj examples/NatClient.fj examples/Path.fj examples/NatPaths.fj examples/Univalence.fj examples/BinNat.fj examples/List.fj examples/Circle.fj; do
  "$feijoa_bin" check --v1-strict "$ex" > /dev/null
done

cat > "$scratch/V2CliSmoke.fj" <<'FJ'
module Examples.V2CliSmoke
def addPair (p : Nat * Nat) : Nat := fst p
def reflNat (n : Nat) : Path Nat n n := <i> n
def polyId : Pi (A : U 0) (x : El A) -> El A := fun (A : U 0) (x : El A) => x
theorem reflThm (n : Nat) : n =[Nat] n := <i> n
FJ
"$feijoa_bin" check --json "$scratch/V2CliSmoke.fj" | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.V2CliSmoke"], d
assert len(d["declarations"]) == 4, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check --emit-v1 "$scratch/V2CliSmoke.fj" > "$scratch/V2CliSmoke_emitted_v1.fj"
"$feijoa_bin" check --v1-strict --json "$scratch/V2CliSmoke_emitted_v1.fj" | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.V2CliSmoke"], d
assert len(d["declarations"]) == 4, d
'

cat > "$scratch/V2BadTacticDef.fj" <<'FJ'
module Examples.V2BadTacticDef
def bad (n : Nat) : Nat := by { exact n }
FJ
cat > "$scratch/V2BadHole.fj" <<'FJ'
module Examples.V2BadHole
def bad (n : Nat) : Nat := ?todo
FJ
set +e
"$feijoa_bin" check --v1-strict --json "$scratch/V2CliSmoke.fj" 2> "$scratch/v1_rejects_v2.json" > /dev/null
rc_v1_rej=$?
"$feijoa_bin" check --json "$scratch/V2BadTacticDef.fj" 2> "$scratch/v2_tac_def.json" > /dev/null
rc_v2_tac=$?
"$feijoa_bin" check --json "$scratch/V2BadHole.fj" 2> "$scratch/v2_hole.json" > /dev/null
rc_v2_hole=$?
set -e
if [[ "$rc_v1_rej" -ne 1 || "$rc_v2_tac" -ne 1 || "$rc_v2_hole" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for V2/V1-strict negative CLI checks, got $rc_v1_rej / $rc_v2_tac / $rc_v2_hole" >&2
  exit 1
fi
python3 - "$scratch/v1_rejects_v2.json" "$scratch/v2_tac_def.json" "$scratch/v2_hole.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d1 = json.load(f)
assert d1["status"] == "error" and d1["stage"] == "parse", d1
with open(sys.argv[2]) as f:
    d2 = json.load(f)
assert d2["status"] == "error" and d2["stage"] == "elab" and d2["code"] == "TACTIC_IN_TRANSPARENT_DEF", d2
with open(sys.argv[3]) as f:
    d3 = json.load(f)
assert d3["status"] == "error" and d3["stage"] == "elab" and d3["code"] == "UNSOLVED_HOLE", d3
PY

echo "  -> Testing the V2 ring tactic (#302, #316): the 33 corpus identities, a generic ring, integer coefficients, let-bound names (#427), and eight refusals for their stated reasons"
mkdir -p "$scratch/ring"
"$feijoa_bin" check --root lib examples/v2/RingCorpus.fj > "$scratch/ring/corpus.out"
ring_ok=$(grep -c '^  theorem V2.RingCorpus\..* (assumptions: \[\])$' "$scratch/ring/corpus.out" || true)
if [[ "$ring_ok" -ne 40 ]]; then
  echo "ERROR: expected 40 theorems of examples/v2/RingCorpus.fj accepted with no assumptions, got $ring_ok" >&2
  cat "$scratch/ring/corpus.out" >&2
  exit 1
fi
# Generated locals are `_r<k>`: a parameter of that name must not be captured, and the false
# twin of a true identity must stay refused (renaming invariance for the new binders).
cat > "$scratch/ring/RingNames.fj" <<'FJ'
module RingNames
import Foundations.Prelude
import Numbers.Rationals
import Numbers.RationalsRing
import Hierarchy.RingTactic
theorem names (_r0 _r1 r : Q) :
    mult_Q (plus_Q _r0 _r1) r = plus_Q (mult_Q r _r1) (mult_Q _r0 r) :=
  by { ring iscommutativering_Q }
theorem keyword_only_as_tactic (ring : Q) : plus_Q ring zero_Q = ring :=
  by { ring iscommutativering_Q }
theorem ring_still_a_name (ring : Q) : ring = ring := by { exact <i> ring }
-- A `let`-bound name is read as its value (#427), also through a chain of names.
theorem let_alias (a0 : Q) : plus_Q a0 zero_Q = a0 :=
  let a := a0 in
  let g : plus_Q a zero_Q = a0 := by { ring iscommutativering_Q } in
  g
theorem let_chain (a0 : Q) :
    mult_Q (plus_Q a0 one_Q) (plus_Q a0 one_Q) = plus_Q (mult_Q a0 a0) (plus_Q (plus_Q a0 a0) one_Q) :=
  let a := plus_Q a0 one_Q in
  let b := mult_Q a a in
  let g : b = plus_Q (mult_Q a0 a0) (plus_Q (plus_Q a0 a0) one_Q) := by { ring iscommutativering_Q } in
  g
FJ
"$feijoa_bin" check --root lib "$scratch/ring/RingNames.fj" > /dev/null
ring_hdr='module RingBad
import Foundations.Prelude
import Numbers.Rationals
import Numbers.RationalsRing'
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (_r0 _r1 r : Q) :\n    mult_Q (plus_Q _r0 _r1) r = plus_Q (mult_Q r _r1) (mult_Q _r1 r) :=\n  by { ring iscommutativering_Q }\n' "$ring_hdr" > "$scratch/ring/NotIdentity.fj"
# Identities false only in a coefficient (#316): `x + x + x = x + x`, and `2 * x = 3 * x` with
# numerals, which the normal form reads as one coefficient.
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (x : Q) : plus_Q (plus_Q x x) x = plus_Q x x :=\n  by { ring iscommutativering_Q }\n' "$ring_hdr" > "$scratch/ring/CoefCopies.fj"
# The false twin of `RingNames.let_alias` (#427): unfolding `a` must not make `a0 + 1 = a0` hold.
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (a0 : Q) : plus_Q a0 one_Q = a0 :=\n  let a := a0 in\n  let g : plus_Q a one_Q = a0 := by { ring iscommutativering_Q } in\n  g\n' "$ring_hdr" > "$scratch/ring/LetFalse.fj"
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (x : Q) : mult_Q (plus_Q one_Q one_Q) x = mult_Q (plus_Q one_Q (plus_Q one_Q one_Q)) x :=\n  by { ring iscommutativering_Q }\n' "$ring_hdr" > "$scratch/ring/CoefNumeral.fj"
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (b : Bool) : b = b :=\n  by { ring iscommutativering_Q }\n' "$ring_hdr" > "$scratch/ring/NotEquation.fj"
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (x : Q) : Pi (y : Q) -> plus_Q x y = plus_Q y x :=\n  by { ring iscommutativering_Q }\n' "$ring_hdr" > "$scratch/ring/NotEquationPi.fj"
printf '%s\nimport Hierarchy.RingTactic\ntheorem bad (x y : Q) : plus_Q x y = plus_Q y x :=\n  by { ring Q_plus_comm }\n' "$ring_hdr" > "$scratch/ring/NotCommRing.fj"
printf '%s\ntheorem bad (x y : Q) : plus_Q x y = plus_Q y x :=\n  by { ring iscommutativering_Q }\n' "$ring_hdr" > "$scratch/ring/NoImport.fj"
for case in NotIdentity:"different normal forms" CoefCopies:"different normal forms" LetFalse:"different normal forms" CoefNumeral:"different normal forms" NotEquation:"not an equation in the carrier" NotEquationPi:"not an equation in the carrier" NotCommRing:"not a structure 'IsCommutativeRing" NoImport:"needs 'import Hierarchy.RingTactic'"; do
  f="${case%%:*}"
  want="${case#*:}"
  set +e
  "$feijoa_bin" check --root lib --json "$scratch/ring/$f.fj" 2> "$scratch/ring/$f.json" > /dev/null
  rc=$?
  set -e
  if [[ "$rc" -ne 1 ]]; then
    echo "ERROR: ring negative control $f: expected exit 1, got $rc" >&2
    exit 1
  fi
  python3 - "$scratch/ring/$f.json" "$want" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "RING_FAILED", d
assert sys.argv[2] in d["message"], (sys.argv[2], d["message"])
PY
done

echo "  -> Testing the V2 ring tactic on fields (#302): 12 corpus identities, seven refusals for their stated reasons, and a named hole in a hypothesis"
mkdir -p "$scratch/ring"
"$feijoa_bin" check --root lib examples/v2/FieldCorpus.fj > "$scratch/ring/field.out"
field_ok=$(grep -c '^  theorem V2.FieldCorpus\..* (assumptions: \[\])$' "$scratch/ring/field.out" || true)
if [[ "$field_ok" -ne 12 ]]; then
  echo "ERROR: expected 12 theorems of examples/v2/FieldCorpus.fj accepted with no assumptions, got $field_ok" >&2
  cat "$scratch/ring/field.out" >&2
  exit 1
fi
field_hdr='module FieldBad
import Foundations.Prelude
import Numbers.Rationals
import Hierarchy.Field
import Numbers.RationalsRing
import Numbers.RationalsField
import Hierarchy.RingTactic'
# Generated locals are `_r<k>` for the structures, atoms and hypotheses alike: parameters of
# those names must not be captured, and an unused hypothesis on another carrier is still refused.
printf '%s\nimport Hierarchy.FieldTactic\ntheorem names (_r0 _r1 _r2 : Q) (_r3 : Path Q _r1 zero_Q -> Empty) :\n    mult_Q (mult_Q _r0 (inv_Q _r1)) (mult_Q _r1 _r2) = mult_Q _r2 _r0 :=\n  by { ring isdecfield_Q, _r3 }\n' "$field_hdr" > "$scratch/ring/FieldNames.fj"
"$feijoa_bin" check --root lib "$scratch/ring/FieldNames.fj" > /dev/null
# A hypothesis on `b0` cancels `inv b` under `let b := b0` (#427).
printf '%s\nimport Hierarchy.FieldTactic\ntheorem let_inv (b0 : Q) (h : Path Q b0 zero_Q -> Empty) : mult_Q (inv_Q b0) b0 = one_Q :=\n  let b := b0 in\n  let g : mult_Q (inv_Q b) b = one_Q := by { ring isdecfield_Q, h } in\n  g\n' "$field_hdr" > "$scratch/ring/FieldLet.fj"
"$feijoa_bin" check --root lib "$scratch/ring/FieldLet.fj" > /dev/null
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (b : Q) : mult_Q (inv_Q b) b = one_Q :=\n  by { ring isdecfield_Q }\n' "$field_hdr" > "$scratch/ring/FieldMissing.fj"
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (d b : Q) (hb : Path Q b zero_Q -> Empty) : mult_Q (mult_Q d (inv_Q d)) b = b :=\n  by { ring isdecfield_Q, hb }\n' "$field_hdr" > "$scratch/ring/FieldWrongAtom.fj"
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (b : Q) (hb : Path Q b one_Q -> Empty) : mult_Q (inv_Q b) b = one_Q :=\n  by { ring isdecfield_Q, hb }\n' "$field_hdr" > "$scratch/ring/FieldWrongZero.fj"
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (c : Bool) (hc : Path Bool c true -> Empty) (b : Q) (hb : Path Q b zero_Q -> Empty) : mult_Q (inv_Q b) b = one_Q :=\n  by { ring isdecfield_Q, hb, hc }\n' "$field_hdr" > "$scratch/ring/FieldWrongCarrier.fj"
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (b : Q) (hb : Path Q b zero_Q -> Empty) : mult_Q (inv_Q b) b = one_Q :=\n  by { ring iscommutativering_Q, hb }\n' "$field_hdr" > "$scratch/ring/FieldOnRing.fj"
printf '%s\ntheorem bad (b : Q) (hb : Path Q b zero_Q -> Empty) : mult_Q (inv_Q b) b = one_Q :=\n  by { ring isdecfield_Q, hb }\n' "$field_hdr" > "$scratch/ring/FieldNoImport.fj"
# A named hole inside a hypothesis must be seen by the validator's named-hole check, which walks
# the hypothesis list of the tactic.
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (b : Q) (hb : Path Q b zero_Q -> Empty) : mult_Q (inv_Q b) b = one_Q :=\n  by { ring isdecfield_Q, (fun (p : Path Q b zero_Q) => hb ?q) }\n' "$field_hdr" > "$scratch/ring/FieldHole.fj"
set +e
"$feijoa_bin" check --root lib --json "$scratch/ring/FieldHole.fj" 2> "$scratch/ring/FieldHole.json" > /dev/null
rc=$?
set -e
if [[ "$rc" -ne 1 ]] || ! grep -q '"code":"UNSOLVED_HOLE".*?q' "$scratch/ring/FieldHole.json"; then
  echo "ERROR: a named hole in a ring hypothesis was not refused as UNSOLVED_HOLE (exit $rc)" >&2
  cat "$scratch/ring/FieldHole.json" >&2
  exit 1
fi
printf '%s\nimport Hierarchy.FieldTactic\ntheorem bad (e : Q) (h : Path Q (plus_Q one_Q one_Q) zero_Q -> Empty) :\n    plus_Q (mult_Q e (inv_Q (plus_Q one_Q one_Q))) (mult_Q e (inv_Q (plus_Q one_Q one_Q))) = e :=\n  by { ring isdecfield_Q, h }\n' "$field_hdr" > "$scratch/ring/FieldSumDenominator.fj"
for case in FieldMissing:"the inverse of 'b' can cancel only under a hypothesis" FieldWrongAtom:"the inverse of 'd' can cancel only under a hypothesis" FieldWrongZero:"hypothesis 1 has type" FieldWrongCarrier:"hypothesis 2 has type" FieldOnRing:"non-zero hypotheses need a structure 'IsDecField" FieldNoImport:"needs 'import Hierarchy.FieldTactic'" FieldSumDenominator:"does not clear denominators"; do
  f="${case%%:*}"
  want="${case#*:}"
  set +e
  "$feijoa_bin" check --root lib --json "$scratch/ring/$f.fj" 2> "$scratch/ring/$f.json" > /dev/null
  rc=$?
  set -e
  if [[ "$rc" -ne 1 ]]; then
    echo "ERROR: field negative control $f: expected exit 1, got $rc" >&2
    exit 1
  fi
  python3 - "$scratch/ring/$f.json" "$want" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "RING_FAILED", d
assert sys.argv[2] in d["message"], (sys.argv[2], d["message"])
PY
done

echo "  -> Testing ADR-19 instance arguments, stages 1 to 3 (#383, #384, #385): examples/v2/InstanceArgs.fj, seven lib/Hierarchy modules ported to instance binders, methods and declared instances with every V1 statement unchanged, and the six #398 Lub method lines"
mkdir -p "$scratch/instargs"
"$feijoa_bin" check --root lib examples/v2/InstanceArgs.fj > "$scratch/instargs/example.out"
inst_ok=$(grep -c '^  \(theorem\|def\) V2.InstanceArgs\..* (assumptions: \[\])$' "$scratch/instargs/example.out" || true)
if [[ "$inst_ok" -ne 13 ]]; then
  echo "ERROR: expected 13 declarations of examples/v2/InstanceArgs.fj accepted with no assumptions, got $inst_ok" >&2
  cat "$scratch/instargs/example.out" >&2
  exit 1
fi
python3 tests/instance-args/check.py "$feijoa_bin"
# #398: a method whose slot unification fixes before the search fills it. The six `Lub` lines of
# the issue, each its own module over lib/OrderTheory/LeastUpperBounds.fj. The issue reports the
# first four as UNSOLVED_META (the fourth as UNSOLVED_LEVEL_META); the last two are its controls.
lub398=(
  'is_least_upperbound.{u, v, w} R D lub_element.{u, v, w} := L.lub_property'
  'is_least_upperbound.{u, v, w} R D lub_element.{u, v, w} := lub_property.{u, v, w} {{L}}'
  'lub_element.{u, v, w} = lub_element.{u, v, w} := refl.{u}'
  'is_least_upperbound.{u, v, w} R D lub_element := lub_property'
  'is_least_upperbound.{u, v, w} R D lub_element.{u, v, w} := lub_property.{u, v, w}'
  'is_least_upperbound.{u, v, w} R D L.lub_element := L.lub_property'
)
for k in "${!lub398[@]}"; do
  printf 'module LubMeth%s\nimport Foundations.Prelude\nimport OrderTheory.LeastUpperBounds\n\nsection S\n  universe u v w\n  variable {X : U u} {R : X -> X -> U v} {I : U w} {D : I -> X} [L : Lub.{u, v, w} R D]\n  include L\n  def b : %s\nend S\n' \
    "$k" "${lub398[$k]}" > "$scratch/instargs/LubMeth$k.fj"
  if ! "$feijoa_bin" check --root lib "$scratch/instargs/LubMeth$k.fj" > "$scratch/instargs/LubMeth$k.out" 2>&1 \
      || ! grep -qx "  def LubMeth$k\.b (assumptions: \[\])" "$scratch/instargs/LubMeth$k.out"; then
    echo "ERROR: #398 Lub method line $k must check with no assumptions: ${lub398[$k]}" >&2
    cat "$scratch/instargs/LubMeth$k.out" >&2
    exit 1
  fi
done

echo "  -> Testing the V2 linarith tactic (#324): the 138 corpus goals, a generic ordered field, generated names, passed terms, goals coded as Empty, let-bound names (#427), and thirteen refusals for their stated reasons"
mkdir -p "$scratch/linarith"
"$feijoa_bin" check --root lib examples/v2/LinarithCorpus.fj > "$scratch/linarith/corpus.out"
lin_ok=$(grep -c '^  theorem V2.LinarithCorpus\..* (assumptions: \[\])$' "$scratch/linarith/corpus.out" || true)
if [[ "$lin_ok" -ne 138 ]]; then
  echo "ERROR: expected 138 theorems of examples/v2/LinarithCorpus.fj accepted with no assumptions, got $lin_ok" >&2
  cat "$scratch/linarith/corpus.out" >&2
  exit 1
fi
cat > "$scratch/linarith/LinGen.fj" <<'FJ'
module LinGen
import Foundations.Prelude
import Hierarchy.Operations
import Hierarchy.Ring
import Hierarchy.Field
import Hierarchy.OrderedRing
import Hierarchy.RingTactic
import Hierarchy.LinarithTactic
import Foundations.Truncation
import Numbers.Rationals
import Numbers.RationalsRing
import Numbers.RationalsField
import Numbers.RationalsOrder
import Numbers.RationalsOrderedField

section Gen
  universe u v w
  variable {A : U u} {plus : Plus.{u} A} {mult : Mult.{u} A} {z : Zero.{u} A} {o : One.{u} A}
    {neg : Neg.{u} A} {inv : Inv.{u} A} {le : Le.{u, v} A} {lt : Lt.{u, w} A}
    (OF : IsOrderedField.{u, v, w} plus mult z o neg inv le lt)
  include OF

  theorem gen1 (x y : A) (h : lt x y) (h2 : le y (plus x x)) :
      lt (plus x y) (plus (plus x x) (plus x x)) :=
    by { linarith OF }
  theorem gen2 (e : A) (h : lt z e) : lt (mult e (inv (plus o o))) e :=
    by { linarith OF }
  theorem gen3 (e : A) : plus (mult e (inv (plus o o))) (mult e (inv (plus o o))) = e :=
    by { linarith OF }
end Gen

-- Generated locals are `_l<k>`: parameters of those names must not be captured.
theorem names (_l0 _l1 _l2 : Q) (_l3 : lt_Q _l0 _l1) (_l4 : le_Q _l1 _l2) : lt_Q _l0 _l2 :=
  by { linarith isorderedfield_Q }
-- A hypothesis passed as a term, and one the tactic must not need from scope.
theorem named (x y : Q) : lt_Q x (plus_Q x one_Q) :=
  by { linarith isorderedfield_Q, (lintac_one_pos isorderedfield_Q) }
-- Hypotheses introduced by an earlier tactic are in scope.
theorem introduced (x y : Q) : lt_Q x y -> lt_Q x (plus_Q y one_Q) :=
  by { intro h; linarith isorderedfield_Q }
-- `linarith` stays an ordinary name outside a tactic block.
theorem linarith (x : Q) : x = x := <i> x
-- A goal that reduces to `Empty` is read as `Empty`: its code, as such and as it arrives under
-- `truncRecProp isPropEmpty` (issue #428).
theorem code (x : Q) (h : lt_Q x x) : El (cEmpty 0) :=
  by { linarith isorderedfield_Q }
theorem codeTrunc (x y : Q) (h : lt_Q x y) (h2 : lt_Q y x) (t : Trunc Unit) : Empty :=
  truncRecProp.{0, 0} isPropEmpty (fun (_ : Unit) => by { linarith isorderedfield_Q }) t
-- A `let`-bound name is read as its value (#427), in the goal and in a hypothesis in scope.
theorem let_alias (a0 : Q) (p : lt_Q zero_Q a0) : lt_Q zero_Q a0 :=
  let a := a0 in
  let g : lt_Q zero_Q a := by { linarith isorderedfield_Q } in
  g
theorem let_chain (a0 : Q) (p : lt_Q zero_Q a0) : lt_Q a0 (plus_Q a0 a0) :=
  let a := a0 in
  let b := plus_Q a a in
  let k : lt_Q zero_Q a := p in
  let g : lt_Q a0 b := by { linarith isorderedfield_Q } in
  g
FJ
"$feijoa_bin" check --root lib "$scratch/linarith/LinGen.fj" > "$scratch/linarith/gen.out"
lin_gen=$(grep -c '^  theorem LinGen\..* (assumptions: \[\])$' "$scratch/linarith/gen.out" || true)
if [[ "$lin_gen" -ne 11 ]]; then
  echo "ERROR: expected 11 theorems of LinGen.fj accepted with no assumptions, got $lin_gen" >&2
  cat "$scratch/linarith/gen.out" >&2
  exit 1
fi
lin_hdr='module LinBad
import Foundations.Prelude
import Numbers.Rationals
import Hierarchy.OrderedRing
import Numbers.RationalsRing
import Numbers.RationalsField
import Numbers.RationalsOrder
import Numbers.RationalsOrderedField
import Hierarchy.RingTactic'
# False goals: one that does not follow, one false only in a coefficient (`e / 3 + e / 3 = e`,
# the false twin of `CutsApprox.v:37`, and `3 x ≤ y` from `2 x ≤ y`), and one false only in
# strictness (`≤` given, `<` asked).
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : lt_Q x y) : lt_Q y x :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/NotFollow.fj"
# The false twin of `LinGen.names`: parameters named like the generated locals must not be
# captured into a proof of the reversed inequality.
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (_l0 _l1 _l2 : Q) (_l3 : lt_Q _l0 _l1) (_l4 : le_Q _l1 _l2) : lt_Q _l2 _l0 :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/NamesFalse.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (e : Q) :\n    plus_Q (mult_Q e (inv_Q (plus_Q one_Q (plus_Q one_Q one_Q)))) (mult_Q e (inv_Q (plus_Q one_Q (plus_Q one_Q one_Q)))) = e :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/CoefDenominator.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : lt_Q zero_Q x) (h2 : le_Q (plus_Q x x) y) : le_Q (plus_Q x (plus_Q x x)) y :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/CoefCopies.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : le_Q x y) : lt_Q x y :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/Strict.fj"
# The false twin of `LinGen.let_alias` (#427): unfolding `a` must not make `1 < a0` follow.
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (a0 : Q) (p : lt_Q zero_Q a0) : lt_Q one_Q a0 :=\n  let a := a0 in\n  let g : lt_Q one_Q a := by { linarith isorderedfield_Q } in\n  g\n' "$lin_hdr" > "$scratch/linarith/LetFalse.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (b : Bool) : b = b :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/NotGoal.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : lt_Q x y) : lt_Q x y :=\n  by { linarith iscommutativering_Q }\n' "$lin_hdr" > "$scratch/linarith/NotField.fj"
printf '%s\ntheorem bad (x y : Q) (h : lt_Q x y) : lt_Q x y :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/NoImport.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) : lt_Q x y :=\n  by { linarith isorderedfield_Q, Q_plus_comm }\n' "$lin_hdr" > "$scratch/linarith/BadTerm.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (c : Bool) (h : Path Bool c true) : lt_Q x (plus_Q x one_Q) :=\n  by { linarith isorderedfield_Q, h }\n' "$lin_hdr" > "$scratch/linarith/WrongCarrier.fj"
# A goal coded as `Empty` is still refused when it does not follow (before #428 it was refused
# as no goal at all), and the code of another type is not read as `Empty`.
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : lt_Q x y) : El (cEmpty 0) :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/CodeFalse.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x : Q) (h : lt_Q x x) : El (cUnit 0) :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/CodeUnit.fj"
for case in NotFollow:"does not follow from the hypotheses by linear arithmetic (goal" NamesFalse:"does not follow from the hypotheses" CoefDenominator:"does not follow from the hypotheses" CoefCopies:"does not follow from the hypotheses" Strict:"only the non-strict 'le t s' does" LetFalse:"does not follow from the hypotheses" NotGoal:"the goal is not 'lt t s'" NotField:"not a structure 'IsOrderedField" NoImport:"needs 'import Hierarchy.LinarithTactic'" BadTerm:"term 1 has type" WrongCarrier:"term 1 has type" CodeFalse:"does not follow from the hypotheses by linear arithmetic (goal: El (cEmpty 0))" CodeUnit:"nor 'Empty' (goal: El (cUnit 0))"; do
  f="${case%%:*}"
  want="${case#*:}"
  set +e
  "$feijoa_bin" check --root lib --json "$scratch/linarith/$f.fj" 2> "$scratch/linarith/$f.json" > /dev/null
  rc=$?
  set -e
  if [[ "$rc" -ne 1 ]]; then
    echo "ERROR: linarith negative control $f: expected exit 1, got $rc" >&2
    exit 1
  fi
  python3 - "$scratch/linarith/$f.json" "$want" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "LINARITH_FAILED", d
assert sys.argv[2] in d["message"], (sys.argv[2], d["message"])
PY
done
# A named hole inside a passed term must be seen by the validator's named-hole check.
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : lt_Q x y) : lt_Q x y :=\n  by { linarith isorderedfield_Q, ?q }\n' "$lin_hdr" > "$scratch/linarith/Hole.fj"
set +e
"$feijoa_bin" check --root lib --json "$scratch/linarith/Hole.fj" 2> "$scratch/linarith/Hole.json" > /dev/null
rc=$?
set -e
if [[ "$rc" -ne 1 ]] || ! grep -q '"code":"UNSOLVED_HOLE".*?q' "$scratch/linarith/Hole.json"; then
  echo "ERROR: a named hole in a linarith term was not refused as UNSOLVED_HOLE (exit $rc)" >&2
  cat "$scratch/linarith/Hole.json" >&2
  exit 1
fi

echo "  -> Testing M5.2 V2 implicits, @f, El/code/lift, dual let & scope/face/meta CLI diagnostics"
mkdir -p "$scratch/v2m52"
cat > "$scratch/v2m52/Lib.fj" <<'FJ'
module Lib
def polyId {A : U 0} (x : A) : A := x
def refl {A : U 0} {x : A} : x = x := <i> x
def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y := <i> f (p @ i)
FJ
cat > "$scratch/v2m52/Client.fj" <<'FJ'
module Client
import Lib
def usePoly : List Nat := polyId (cons zero nil)
def useAt : Nat := @polyId Nat zero
def lift2 : U 2 := cNat 0
def addM (m n : Nat) : Nat := natRec _ n (k r. succ r) m
def addZeroR (n : Nat) : addM n zero = n := natRec _ refl (k r. ap (fun x => succ x) r) n
def letBoth (n : Nat) : Nat * Nat := let y := succ n in (y, y)
FJ
"$feijoa_bin" check --root "$scratch/v2m52" --json "$scratch/v2m52/Client.fj" | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Lib", "Client"], d
assert len(d["declarations"]) == 9, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
mkdir -p "$scratch/v2m52_v1"
"$feijoa_bin" check --root "$scratch/v2m52" --emit-v1 "$scratch/v2m52/Lib.fj" > "$scratch/v2m52_v1/Lib.fj"
"$feijoa_bin" check --root "$scratch/v2m52" --emit-v1 "$scratch/v2m52/Client.fj" > "$scratch/v2m52_v1/Client.fj"
"$feijoa_bin" check --v1-strict --root "$scratch/v2m52_v1" "$scratch/v2m52_v1/Client.fj" > /dev/null

cat > "$scratch/V2BadScope.fj" <<'FJ'
module V2BadScope
def reflN {x : Nat} : Path Nat x x := <i> x
def bad : Pi (x : Nat) -> Path Nat x x :=
  let m : Nat := _ in fun (x : Nat) => (reflN : Path Nat m x)
FJ
cat > "$scratch/V2BadFace.fj" <<'FJ'
module V2BadFace
def reflN {x : Nat} : Path Nat x x := <i> x
def bad : Path Nat zero zero :=
  let m : Nat := _ in
  <i> hcom Nat 0 1 [i = 0 -> _. (reflN : Path Nat m zero) @ i] zero
FJ
cat > "$scratch/V2BadUnsolved.fj" <<'FJ'
module V2BadUnsolved
def ignore {A : U 0} (n : Nat) : Nat := n
def bad : Nat := ignore zero
FJ
set +e
"$feijoa_bin" check --json "$scratch/V2BadScope.fj" 2> "$scratch/v2_scope.json" > /dev/null
rc_scope=$?
"$feijoa_bin" check --json "$scratch/V2BadFace.fj" 2> "$scratch/v2_face.json" > /dev/null
rc_face=$?
"$feijoa_bin" check --json "$scratch/V2BadUnsolved.fj" 2> "$scratch/v2_unsolved.json" > /dev/null
rc_unsolved=$?
set -e
if [[ "$rc_scope" -ne 1 || "$rc_face" -ne 1 || "$rc_unsolved" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for M5.2 scope/face/unsolved CLI negatives, got $rc_scope / $rc_face / $rc_unsolved" >&2
  exit 1
fi
python3 - "$scratch/v2_scope.json" "$scratch/v2_face.json" "$scratch/v2_unsolved.json" <<'PY'
import json, sys
for path, code in [
    (sys.argv[1], "META_SCOPE_ESCAPE"),
    (sys.argv[2], "META_FACE_ESCAPE"),
    (sys.argv[3], "UNSOLVED_META"),
]:
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == code, (code, d)
PY

echo "  -> Testing M5.3 V2 match, structural recursion, V2 native C extraction & NON_STRUCTURAL_RECURSION"
cat > "$scratch/V2MatchExtract.fj" <<'FJ'
module V2MatchExtract
def refl {A : U 0} {x : A} : x = x := <i> x
def sym {A : U 0} {x y : A} (p : x = y) : y = x :=
  <i> hcom A 0 1 [i = 0 \/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x
def trans {A : U 0} {x y z : A} (p : x = y) (q : y = z) : x = z :=
  <i> hcom A 0 1 [i = 0 \/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)
def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=
  <i> f (p @ i)
def add (m n : Nat) : Nat :=
  match m with | zero => n | succ k => succ (add k n) end
def append {A : U 0} (xs ys : List A) : List A :=
  match xs with | nil => ys | cons h t => cons h (append t ys) end
def appendNat (xs ys : List Nat) : List Nat := append xs ys
theorem add_zero_right (n : Nat) : add n zero = n :=
  match n with | zero => refl | succ k => ap (fun x => succ x) (add_zero_right k) end
theorem add_succ_right (m n : Nat) : add m (succ n) = succ (add m n) :=
  match m with | zero => refl | succ k => ap (fun x => succ x) (add_succ_right k n) end
theorem add_comm (m n : Nat) : add m n = add n m :=
  match m with
  | zero => sym (add_zero_right n)
  | succ k => trans (ap (fun x => succ x) (add_comm k n)) (sym (add_succ_right n k))
  end
def certAdd (m n : Nat) : Sigma (s : Nat) * (s = add n m) := (add m n, add_comm m n)
FJ
"$feijoa_bin" extract --verify "$scratch/V2MatchExtract.fj" \
  --entry V2MatchExtract.certAdd --output "$scratch/VerifyV2CertAdd.lean"
run_lean "$scratch/VerifyV2CertAdd.lean"
"$feijoa_bin" extract "$scratch/V2MatchExtract.fj" \
  --entry V2MatchExtract.certAdd --output "$scratch/ExtractedV2CertAdd.lean"
"$feijoa_bin" extract "$scratch/V2MatchExtract.fj" \
  --entry V2MatchExtract.appendNat --output "$scratch/ExtractedV2AppendNat.lean"
"$feijoa_bin" extract --v1-strict examples/NatAdd.fj \
  --entry Examples.NatAdd.add --output "$scratch/ExtractedV1StrictAdd.lean"
(
  cd "$scratch"
  unset LEAN_PATH LEAN_SRC_PATH
  "$toolchain/bin/lean" -c ExtractedV2CertAdd.c ExtractedV2CertAdd.lean
  "$toolchain/bin/leanc" -o extracted_v2_cert_add ExtractedV2CertAdd.c
  "$toolchain/bin/lean" -c ExtractedV2AppendNat.c ExtractedV2AppendNat.lean
  "$toolchain/bin/leanc" -o extracted_v2_append_nat ExtractedV2AppendNat.c
  if [[ "$(./extracted_v2_cert_add '[500000, 1]')" != "500001" || \
        "$(./extracted_v2_append_nat '[[1, 2], [3, 4, 5]]')" != "[1,2,3,4,5]" ]]; then
    echo "ERROR: unexpected M5.3 V2 native extracted outputs" >&2
    exit 1
  fi
)

cat > "$scratch/V2BadRec.fj" <<'FJ'
module V2BadRec
def bad (n : Nat) : Nat := match n with | zero => zero | succ k => bad (succ k) end
FJ
set +e
"$feijoa_bin" check --json "$scratch/V2BadRec.fj" 2> "$scratch/v2_bad_rec.json" > /dev/null
rc_rec=$?
set -e
if [[ "$rc_rec" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for V2BadRec, got $rc_rec" >&2
  exit 1
fi
python3 - "$scratch/v2_bad_rec.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "NON_STRUCTURAL_RECURSION", d
PY

echo "  -> Testing M5.4 V2 batch cubical tactics, HoTT rewrite, --goals human/JSON & UIP rejection"
cat > "$scratch/V2Tactics.fj" <<'FJ'
module V2Tactics
def add (m n : Nat) : Nat :=
  match m with | zero => n | succ k => succ (add k n) end
theorem add_zero_right (n : Nat) : add n zero = n := by {
  induction n; rfl; ap (fun (k : Nat) => succ k); exact ih
}
theorem add_succ_right (m n : Nat) : add m (succ n) = succ (add m n) := by {
  induction m; rfl; cong (fun (k : Nat) => succ k); exact ih
}
theorem add_comm (m n : Nat) : add m n = add n m := by {
  induction m; sym; exact add_zero_right n;
  rewrite (add_succ_right n m); ap (fun (k : Nat) => succ k); exact ih
}
FJ
"$feijoa_bin" check --goals "$scratch/V2Tactics.fj" > /dev/null
"$feijoa_bin" check --emit-v1 "$scratch/V2Tactics.fj" > "$scratch/V2Tactics_v1.fj"
"$feijoa_bin" check --v1-strict "$scratch/V2Tactics_v1.fj" > /dev/null

cat > "$scratch/V2GoalsWip.fj" <<'FJ'
module V2GoalsWip
theorem wip1 (n : Nat) : n = n := ?needRefl
theorem wip2 (n : Nat) : n = n := by { induction n; rfl }
FJ
cat > "$scratch/V2BadUip.fj" <<'FJ'
module V2BadUip
theorem uip_bad (p : Path S1 base base) : p = (<i> base) := by { rewrite p; rfl }
FJ
set +e
"$feijoa_bin" check --goals --json "$scratch/V2GoalsWip.fj" > "$scratch/v2_goals.json" 2> /dev/null
rc_goals=$?
"$feijoa_bin" check --json "$scratch/V2GoalsWip.fj" 2> "$scratch/v2_batch_hole.json" > /dev/null
rc_bhole=$?
"$feijoa_bin" check --json "$scratch/V2BadUip.fj" 2> "$scratch/v2_bad_uip.json" > /dev/null
rc_uip=$?
set -e
if [[ "$rc_goals" -ne 1 || "$rc_bhole" -ne 1 || "$rc_uip" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for --goals/batch-hole/UIP-rewrite, got $rc_goals / $rc_bhole / $rc_uip" >&2
  exit 1
fi
python3 - "$scratch/v2_goals.json" "$scratch/v2_batch_hole.json" "$scratch/v2_bad_uip.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    dg = json.load(f)
assert dg["status"] == "goals" and dg["code"] == "UNSOLVED_HOLE" and len(dg["goals"]) == 2, dg
assert dg["goals"][0]["hole"] == "needRefl" and dg["goals"][0]["declaration"] == "V2GoalsWip.wip1", dg
assert dg["goals"][1]["hole"] is None and dg["goals"][1]["declaration"] == "V2GoalsWip.wip2", dg
with open(sys.argv[2]) as f:
    db = json.load(f)
assert db["status"] == "error" and db["stage"] == "elab" and db["code"] == "UNSOLVED_HOLE", db
with open(sys.argv[3]) as f:
    du = json.load(f)
assert du["status"] == "error" and du["stage"] == "elab" and du["code"] == "REWRITE_MOTIVE_ILL_TYPED", du
PY
# Issue #12 (PR #277 review): after `apply foo`, `--goals` reports the goal the next tactic meets.
# `foo (n : Nat) (h : P n)` against `P zero` leaves `n` to a deferred first-order approximation; the goal
# reported is `h : P zero`, and `exact h` closes it (FeijoaTests/V2/Hygiene.lean §47n, ShN7).
cat > "$scratch/V2GoalOrder.fj" <<'FJ'
module V2GoalOrder
def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end
def P (n : Nat) : U 0 := Path Nat (pred n) zero
def foo (n : Nat) (h : P n) : P n := h
theorem t (h : P zero) : P zero := by { apply foo }
FJ
set +e
"$feijoa_bin" check --goals --json "$scratch/V2GoalOrder.fj" > "$scratch/v2_goal_order.json" 2> /dev/null
rc_order=$?
set -e
if [[ "$rc_order" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for --goals after 'apply foo', got $rc_order" >&2
  exit 1
fi
python3 - "$scratch/v2_goal_order.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    goals = json.load(f)["goals"]
targets = [g["target"] for g in goals]
if targets != ["El (V2GoalOrder.P zero)"]:
    sys.exit(f"ERROR: --goals after 'apply foo' should report one goal 'El (V2GoalOrder.P zero)', got {targets}")
PY

echo "  -> Testing flagship examples/v2/ + lib/Foundations library (12 unified modules incl. Equiv, Hedberg, Hopf, Ω¹(S¹) ≃ ℤ, Susp, Trunc, UniversePoly, Swan's Id, Set Quotients & Homotopy Pushouts), --v1-strict isolation, --emit-v1 round-trip & native C extraction"
for v2ex in lib/Foundations/Prelude.fj examples/v2/NatList.fj examples/v2/LoopSpace.fj examples/v2/Suspension.fj examples/v2/Truncation.fj examples/v2/UniversePoly.fj examples/v2/Identity.fj lib/Foundations/Equiv.fj examples/v2/Hedberg.fj examples/v2/Hopf.fj examples/v2/Quotient.fj examples/v2/Pushout.fj; do
  "$feijoa_bin" check --root lib --json "$v2ex" > "$scratch/v2_ex.json"
  python3 - "$scratch/v2_ex.json" "$v2ex" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "ok", (sys.argv[2], d)
assert all(decl["assumptions"] == [] for decl in d["declarations"]), (sys.argv[2], d)
if sys.argv[2].endswith("lib/Foundations/Prelude.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude"], d["modules"]
    assert len(d["declarations"]) >= 61, len(d["declarations"])
    assert "Foundations.Prelude.ua" in names and "Foundations.Prelude.uaBeta" in names, names
    assert "Foundations.Prelude.Lift" in names and "Foundations.Prelude.liftEquiv" in names, names
    assert "Foundations.Prelude.isPropPi" in names and "Foundations.Prelude.isPropSigma" in names, names
    assert "Foundations.Prelude.sigmaPath" in names and "Foundations.Prelude.isSetOfIsProp" in names, names
    assert "Foundations.Prelude.propEquiv" in names and "Foundations.Prelude.uaNeg" in names, names
    assert "Foundations.Prelude.true_ne_false" in names and "Foundations.Prelude.isSetBool" in names, names
    assert "Foundations.Prelude.isSetNat" in names, names
if sys.argv[2].endswith("LoopSpace.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.LoopSpace"], d["modules"]
    assert "V2.LoopSpace.loopSpaceEquiv" in names, names
    assert "V2.LoopSpace.decodeEncode" in names and "V2.LoopSpace.encodeDecode" in names, names
    assert "V2.LoopSpace.isSetInt" in names and "V2.LoopSpace.loop_ne_refl" in names, names
if sys.argv[2].endswith("Suspension.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.Suspension"], d["modules"]
    assert "V2.Suspension.suspEmptyEquiv" in names and "V2.Suspension.suspBoolEquiv" in names, names
    assert "V2.Suspension.surf" in names and "V2.Suspension.coeSuspNegMerid" in names, names
    assert "V2.Suspension.suspRefl" in names, names
if sys.argv[2].endswith("Truncation.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.Truncation"], d["modules"]
    assert "V2.Truncation.isPropTrunc" in names and "V2.Truncation.truncInd" in names, names
    assert "V2.Truncation.truncIdemEquiv" in names and "V2.Truncation.truncEmptyEquiv" in names, names
    assert "V2.Truncation.surjComp" in names and "V2.Truncation.coeTruncNegIn" in names, names
    assert "V2.Truncation.truncReflTac" in names and "V2.Truncation.certTruncTwo" in names, names
if sys.argv[2].endswith("UniversePoly.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.UniversePoly"], d["modules"]
    assert sum(1 for n in names if n.startswith("V2.UniversePoly.")) == 18, len(names)
    assert "Foundations.Prelude.ua" in names and "Foundations.Prelude.Lift" in names, names
    assert "V2.UniversePoly.uaLiftU0" in names and "V2.UniversePoly.uaSwapU0" in names, names
    assert "V2.UniversePoly.uaSwapU0Beta" in names and "V2.UniversePoly.isPropLiftUnitSigma" in names, names
    assert "V2.UniversePoly.liftUnitEquivUnit" in names, names
    assert "V2.UniversePoly.certPolyUA" in names and "V2.UniversePoly.certPolyLiftNat" in names, names
if sys.argv[2].endswith("Identity.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.Identity"], d["modules"]
    assert sum(1 for n in names if n.startswith("V2.Identity.")) == 54, len(names)
    assert "V2.Identity.J" in names and "V2.Identity.J_beta" in names, names
    assert "V2.Identity.J_beta_S1" in names and "V2.Identity.J_beta_Susp" in names, names
    assert "V2.Identity.J_beta_Trunc" in names and "V2.Identity.J_beta_U" in names, names
    assert "V2.Identity.idEquivPath" in names and "V2.Identity.funextId" in names, names
    assert "V2.Identity.uaId" in names and "V2.Identity.uaId_beta" in names, names
    assert "V2.Identity.loop_ne_refl_id" in names, names
    assert "V2.Identity.certIdAdd" in names and "V2.Identity.certIdNotByUA" in names, names
if sys.argv[2].endswith("Equiv.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Foundations.Equiv"], d["modules"]
    assert "Foundations.Equiv.Retract" in names and "Foundations.Equiv.retractIsSet" in names, names
    assert "Foundations.Equiv.isPropIsContr" in names and "Foundations.Equiv.isPropIsProp" in names, names
    assert "Foundations.Equiv.isPropIsSet" in names and "Foundations.Equiv.isPropIsEquiv" in names, names
    assert "Foundations.Equiv.compEquiv" in names and "Foundations.Equiv.invEquiv" in names, names
    assert "Foundations.Equiv.uaIdEquiv" in names and "Foundations.Equiv.propUnivalence" in names, names
    assert "Foundations.Equiv.hpropPath" in names and "Foundations.Equiv.hsetPath" in names, names
    assert "Foundations.Equiv.certCompNeg" in names, names
if sys.argv[2].endswith("Hedberg.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.Hedberg"], d["modules"]
    assert "V2.Hedberg.isSetOfConstEndo" in names and "V2.Hedberg.hedberg" in names, names
    assert "V2.Hedberg.decBool" in names and "V2.Hedberg.decNat" in names, names
    assert "V2.Hedberg.decSum" in names and "V2.Hedberg.decProd" in names, names
    assert "V2.Hedberg.decList" in names and "V2.Hedberg.isSetList" in names, names
    assert "V2.Hedberg.isSetListNat" in names and "V2.Hedberg.certDecEqNat" in names, names
    assert "V2.Hedberg.certDecEqListNat" in names, names
if sys.argv[2].endswith("Hopf.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Foundations.Equiv", "V2.LoopSpace", "V2.Hopf"], d["modules"]
    assert "V2.Hopf.mulS1" in names and "V2.Hopf.rotEquiv" in names, names
    assert "V2.Hopf.Hopf" in names and "V2.Hopf.TotalHopf" in names, names
    assert "V2.Hopf.hopfTransportMerid" in names and "V2.Hopf.hopfMonodromy_surfMerid" in names, names
    assert "V2.Hopf.surfMerid_ne_refl" in names and "V2.Hopf.hopf_not_const" in names, names
    assert "V2.Hopf.hopfWinding_eq_pos1" in names and "V2.Hopf.certHopfWinding" in names, names
if sys.argv[2].endswith("Quotient.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.Quotient"], d["modules"]
    assert "V2.Quotient.isSetQuot" in names and "V2.Quotient.quotRecSet" in names, names
    assert "V2.Quotient.quotIndProp" in names and "V2.Quotient.quotMap" in names, names
    assert "V2.Quotient.parityQuotEquivBool" in names and "V2.Quotient.parityQuot_zero_ne_one" in names, names
    assert "V2.Quotient.ZQuot" in names and "V2.Quotient.zAdd_comm" in names, names
    assert "V2.Quotient.zAdd_assoc" in names and "V2.Quotient.zAdd_neg_r" in names, names
    assert "V2.Quotient.zQuotEquivInt" in names and "V2.Quotient.zQuot_effective" in names, names
    assert "V2.Quotient.zQuot_zero_ne_one" in names, names
    assert "V2.Quotient.certQuotParity" in names and "V2.Quotient.certZQuotDiff" in names, names
if sys.argv[2].endswith("Pushout.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "V2.Pushouts"], d["modules"]
    assert "V2.Pushouts.PushoutTy" in names and "V2.Pushouts.pushoutRecNondep" in names, names
    assert "V2.Pushouts.gluePath_forms_eq" in names and "V2.Pushouts.pushoutSwap" in names, names
    assert "V2.Pushouts.pushoutToUnit_tac" in names and "V2.Pushouts.coePushoutDisj_inl_true" in names, names
    assert "V2.Pushouts.Join" in names and "V2.Pushouts.Wedge" in names and "V2.Pushouts.Cofib" in names, names
    assert "V2.Pushouts.S3" in names and "V2.Pushouts.s3Glue" in names, names
    assert "V2.Pushouts.pushoutEmptyEquivSum" in names and "V2.Pushouts.suspEquivPushout" in names, names
    assert "V2.Pushouts.uaSuspPushout" in names and "V2.Pushouts.s1PushoutEquiv" in names, names
    assert "V2.Pushouts.uaS1Pushout" in names and "V2.Pushouts.certPushoutBit" in names, names
    assert "V2.Pushouts.certPushoutBit_spec" in names and "V2.Pushouts.openPushoutBit" in names, names
PY
  # Category 8: `--v1-strict` must reject V2-only source cleanly (exit 1)
  set +e
  "$feijoa_bin" check --root lib --v1-strict "$v2ex" > /dev/null 2>&1
  rc_strict=$?
  set -e
  if [[ "$rc_strict" -ne 1 ]]; then
    echo "ERROR: expected --v1-strict to reject $v2ex with exit 1, got $rc_strict" >&2
    exit 1
  fi
done

# Zero-trust multi-module `--emit-v1` -> `--v1-strict` round-trip for all 12 `examples/v2/` modules
mkdir -p "$scratch/v2_emitted"
run_cmds_parallel \
  "'$feijoa_bin' check --root lib --emit-v1 lib/Foundations/Prelude.fj > '$scratch/v2_emitted/Prelude.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/NatList.fj > '$scratch/v2_emitted/NatList.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/LoopSpace.fj > '$scratch/v2_emitted/LoopSpace.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Suspension.fj > '$scratch/v2_emitted/Suspension.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Truncation.fj > '$scratch/v2_emitted/Truncation.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/UniversePoly.fj > '$scratch/v2_emitted/UniversePoly.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Identity.fj > '$scratch/v2_emitted/Identity.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 lib/Foundations/Equiv.fj > '$scratch/v2_emitted/Equiv.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Hedberg.fj > '$scratch/v2_emitted/Hedberg.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Hopf.fj > '$scratch/v2_emitted/Hopf.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Quotient.fj > '$scratch/v2_emitted/Quotient.fj'" \
  "'$feijoa_bin' check --root lib --emit-v1 examples/v2/Pushout.fj > '$scratch/v2_emitted/Pushout.fj'"
run_cmds_parallel \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/NatList.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/LoopSpace.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Suspension.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Truncation.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/UniversePoly.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Identity.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Equiv.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Hedberg.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Hopf.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Quotient.fj' > /dev/null" \
  "'$feijoa_bin' check --v1-strict --root '$scratch/v2_emitted' '$scratch/v2_emitted/Pushout.fj' > /dev/null"

# Certified `V2` extraction (`--verify` kernel rfl + standalone native C execution)
run_cmds_parallel \
  "'$feijoa_bin' extract --root lib --verify examples/v2/NatList.fj --entry V2.NatList.certAddComm --output '$scratch/VerifyV2CertAddComm.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/NatList.fj --entry V2.NatList.certAppend --output '$scratch/VerifyV2CertAppend.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodePos3 --output '$scratch/VerifyV2Pos3.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodeNeg2 --output '$scratch/VerifyV2Neg2.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Suspension.fj --entry V2.Suspension.certSuspEmptyBit --output '$scratch/VerifyV2SuspBit.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Suspension.fj --entry V2.Suspension.coeSuspEmptyNorth --output '$scratch/VerifyV2SuspNorth.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Truncation.fj --entry V2.Truncation.certTruncBit --output '$scratch/VerifyV2TruncBit.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Truncation.fj --entry V2.Truncation.certTruncTwo --output '$scratch/VerifyV2TruncTwo.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/UniversePoly.fj --entry V2.UniversePoly.certPolyUA --output '$scratch/VerifyV2PolyUA.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/UniversePoly.fj --entry V2.UniversePoly.certPolyLiftNat --output '$scratch/VerifyV2PolyLiftNat.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Identity.fj --entry V2.Identity.certIdAdd --output '$scratch/VerifyV2IdAdd.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Identity.fj --entry V2.Identity.certIdNotByUA --output '$scratch/VerifyV2IdNotByUA.lean'" \
  "'$feijoa_bin' extract --root lib --verify lib/Foundations/Equiv.fj --entry Foundations.Equiv.certCompNeg --output '$scratch/VerifyV2CompNeg.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Hedberg.fj --entry V2.Hedberg.certDecEqNat --output '$scratch/VerifyV2DecEqNat.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Hedberg.fj --entry V2.Hedberg.certDecEqListNat --output '$scratch/VerifyV2DecEqListNat.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Hopf.fj --entry V2.Hopf.certHopfWinding --output '$scratch/VerifyV2HopfWind.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Quotient.fj --entry V2.Quotient.certQuotParity --output '$scratch/VerifyV2QuotParity.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Quotient.fj --entry V2.Quotient.certZQuotDiff --output '$scratch/VerifyV2ZQuotDiff.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/v2/Pushout.fj --entry V2.Pushouts.certPushoutBit --output '$scratch/VerifyV2PushoutBit.lean'"

verify_lean_parallel \
  "$scratch/VerifyV2CertAddComm.lean" \
  "$scratch/VerifyV2CertAppend.lean" \
  "$scratch/VerifyV2Pos3.lean" \
  "$scratch/VerifyV2Neg2.lean" \
  "$scratch/VerifyV2SuspBit.lean" \
  "$scratch/VerifyV2SuspNorth.lean" \
  "$scratch/VerifyV2TruncBit.lean" \
  "$scratch/VerifyV2TruncTwo.lean" \
  "$scratch/VerifyV2PolyUA.lean" \
  "$scratch/VerifyV2PolyLiftNat.lean" \
  "$scratch/VerifyV2IdAdd.lean" \
  "$scratch/VerifyV2IdNotByUA.lean" \
  "$scratch/VerifyV2CompNeg.lean" \
  "$scratch/VerifyV2DecEqNat.lean" \
  "$scratch/VerifyV2DecEqListNat.lean" \
  "$scratch/VerifyV2HopfWind.lean" \
  "$scratch/VerifyV2QuotParity.lean" \
  "$scratch/VerifyV2ZQuotDiff.lean" \
  "$scratch/VerifyV2PushoutBit.lean"

run_cmds_parallel \
  "'$feijoa_bin' extract --root lib examples/v2/NatList.fj --entry V2.NatList.certAddComm --output '$scratch/V2CertAddComm.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/NatList.fj --entry V2.NatList.certAppend --output '$scratch/V2CertAppend.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/LoopSpace.fj --entry V2.LoopSpace.windLoop2 --output '$scratch/V2WindLoop2.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodePos3 --output '$scratch/V2WindPos3.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodeNeg2 --output '$scratch/V2WindNeg2.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Suspension.fj --entry V2.Suspension.certSuspEmptyBit --output '$scratch/V2SuspBit.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Suspension.fj --entry V2.Suspension.coeSuspEmptyNorth --output '$scratch/V2SuspNorth.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Suspension.fj --entry V2.Suspension.coeSuspEmptySouth --output '$scratch/V2SuspSouth.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Truncation.fj --entry V2.Truncation.certTruncBit --output '$scratch/V2TruncBit.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Truncation.fj --entry V2.Truncation.certTruncTwo --output '$scratch/V2TruncTwo.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/UniversePoly.fj --entry V2.UniversePoly.certPolyUA --output '$scratch/V2PolyUA.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/UniversePoly.fj --entry V2.UniversePoly.certPolyLiftNat --output '$scratch/V2PolyLiftNat.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Identity.fj --entry V2.Identity.certIdAdd --output '$scratch/V2IdAdd.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Identity.fj --entry V2.Identity.certIdNotByUA --output '$scratch/V2IdNotByUA.lean'" \
  "'$feijoa_bin' extract --root lib lib/Foundations/Equiv.fj --entry Foundations.Equiv.certCompNeg --output '$scratch/V2CompNeg.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Hedberg.fj --entry V2.Hedberg.certDecEqNat --output '$scratch/V2DecEqNat.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Hedberg.fj --entry V2.Hedberg.certDecEqListNat --output '$scratch/V2DecEqListNat.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Hopf.fj --entry V2.Hopf.certHopfWinding --output '$scratch/V2HopfWind.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Quotient.fj --entry V2.Quotient.certQuotParity --output '$scratch/V2QuotParity.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Quotient.fj --entry V2.Quotient.certZQuotDiff --output '$scratch/V2ZQuotDiff.lean'" \
  "'$feijoa_bin' extract --root lib examples/v2/Pushout.fj --entry V2.Pushouts.certPushoutBit --output '$scratch/V2PushoutBit.lean'"

compile_native_parallel "$scratch" \
  V2CertAddComm:V2CertAddComm.lean \
  V2CertAppend:V2CertAppend.lean \
  V2WindLoop2:V2WindLoop2.lean \
  V2WindPos3:V2WindPos3.lean \
  V2WindNeg2:V2WindNeg2.lean \
  V2SuspBit:V2SuspBit.lean \
  V2SuspNorth:V2SuspNorth.lean \
  V2SuspSouth:V2SuspSouth.lean \
  V2TruncBit:V2TruncBit.lean \
  V2TruncTwo:V2TruncTwo.lean \
  V2PolyUA:V2PolyUA.lean \
  V2PolyLiftNat:V2PolyLiftNat.lean \
  V2IdAdd:V2IdAdd.lean \
  V2IdNotByUA:V2IdNotByUA.lean \
  V2CompNeg:V2CompNeg.lean \
  V2DecEqNat:V2DecEqNat.lean \
  V2DecEqListNat:V2DecEqListNat.lean \
  V2HopfWind:V2HopfWind.lean \
  V2QuotParity:V2QuotParity.lean \
  V2ZQuotDiff:V2ZQuotDiff.lean \
  V2PushoutBit:V2PushoutBit.lean
(
  cd "$scratch"
  out_add="$(./V2CertAddComm '[500000, 1]')"
  out_app="$(./V2CertAppend '[[1, 2, 3], [4, 5]]')"
  out_l2="$(./V2WindLoop2 '[]')"
  out_p3="$(./V2WindPos3 '[]')"
  out_n2="$(./V2WindNeg2 '[]')"
  out_sb_t="$(./V2SuspBit '[true]')"
  out_sb_f="$(./V2SuspBit '[false]')"
  out_sn="$(./V2SuspNorth '[]')"
  out_ss="$(./V2SuspSouth '[]')"
  out_tb_t="$(./V2TruncBit '[true]')"
  out_tb_f="$(./V2TruncBit '[false]')"
  out_t2="$(./V2TruncTwo '[]')"
  out_pua_t="$(./V2PolyUA '[true]')"
  out_pua_f="$(./V2PolyUA '[false]')"
  out_plift="$(./V2PolyLiftNat '[500000]')"
  out_id_add="$(./V2IdAdd '[500000, 1]')"
  out_id_not_t="$(./V2IdNotByUA '[true]')"
  out_id_not_f="$(./V2IdNotByUA '[false]')"
  out_cn_t="$(./V2CompNeg '[true]')"
  out_cn_f="$(./V2CompNeg '[false]')"
  out_dn_t="$(./V2DecEqNat '[42, 42]')"
  out_dn_f="$(./V2DecEqNat '[42, 43]')"
  out_dl_t="$(./V2DecEqListNat '[[1, 2, 3], [1, 2, 3]]')"
  out_dl_f="$(./V2DecEqListNat '[[1, 2, 3], [1, 2, 4]]')"
  out_hw="$(./V2HopfWind '[]')"
  out_qp_0="$(./V2QuotParity '[0]')"
  out_qp_1="$(./V2QuotParity '[1]')"
  out_qp_42="$(./V2QuotParity '[42]')"
  out_zd_0="$(./V2ZQuotDiff '[0, 0]')"
  out_zd_pos="$(./V2ZQuotDiff '[5, 2]')"
  out_zd_neg="$(./V2ZQuotDiff '[2, 7]')"
  out_pb_t="$(./V2PushoutBit '[true]')"
  out_pb_f="$(./V2PushoutBit '[false]')"
  if [[ "$out_add" != "500001" || "$out_app" != "[1,2,3,4,5]" || "$out_l2" != '{"inl":2}' || "$out_p3" != '{"inl":3}' || "$out_n2" != '{"inr":1}' || "$out_sb_t" != "true" || "$out_sb_f" != "false" || "$out_sn" != "true" || "$out_ss" != "false" || "$out_tb_t" != "true" || "$out_tb_f" != "false" || "$out_t2" != "2" || "$out_pua_t" != "false" || "$out_pua_f" != "true" || "$out_plift" != "500000" || "$out_id_add" != "500001" || "$out_id_not_t" != "false" || "$out_id_not_f" != "true" || "$out_cn_t" != "true" || "$out_cn_f" != "false" || "$out_dn_t" != "true" || "$out_dn_f" != "false" || "$out_dl_t" != "true" || "$out_dl_f" != "false" || "$out_hw" != '{"inl":1}' || "$out_qp_0" != "true" || "$out_qp_1" != "false" || "$out_qp_42" != "true" || "$out_zd_0" != "0" || "$out_zd_pos" != "3" || "$out_zd_neg" != "5" || "$out_pb_t" != "false" || "$out_pb_f" != "true" ]]; then
    echo "ERROR: V2 native outputs mismatch: add=$out_add app=$out_app l2=$out_l2 p3=$out_p3 n2=$out_n2 sb=$out_sb_t/$out_sb_f sn=$out_sn ss=$out_ss tb=$out_tb_t/$out_tb_f t2=$out_t2 pua=$out_pua_t/$out_pua_f plift=$out_plift id_add=$out_id_add id_not=$out_id_not_t/$out_id_not_f cn=$out_cn_t/$out_cn_f dn=$out_dn_t/$out_dn_f dl=$out_dl_t/$out_dl_f hw=$out_hw qp=$out_qp_0/$out_qp_1/$out_qp_42 zd=$out_zd_0/$out_zd_pos/$out_zd_neg pb=$out_pb_t/$out_pb_f" >&2
    exit 1
  fi
)

# Negative extraction check: open `S1`, `Susp`, `Trunc`, `Id`, `Quot` & `Pushout` rejected with LIVE_CUBICAL_OP
set +e
"$feijoa_bin" extract --root lib --json examples/v2/LoopSpace.fj --entry V2.LoopSpace.windRoundTrip --output "$scratch/unused.lean" 2> "$scratch/v2_live_s1.json" > /dev/null
rc_live=$?
"$feijoa_bin" extract --root lib --json examples/v2/Suspension.fj --entry V2.Suspension.openSuspBit --output "$scratch/unused2.lean" 2> "$scratch/v2_live_susp.json" > /dev/null
rc_live_susp=$?
"$feijoa_bin" extract --root lib --json examples/v2/Truncation.fj --entry V2.Truncation.openTruncUnit --output "$scratch/unused3.lean" 2> "$scratch/v2_live_trunc.json" > /dev/null
rc_live_trunc=$?
"$feijoa_bin" extract --root lib --json examples/v2/Identity.fj --entry V2.Identity.openIdUse --output "$scratch/unused4.lean" 2> "$scratch/v2_live_id.json" > /dev/null
rc_live_id=$?
"$feijoa_bin" extract --root lib --json examples/v2/Quotient.fj --entry V2.Quotient.openQuotParity --output "$scratch/unused5.lean" 2> "$scratch/v2_live_quot.json" > /dev/null
rc_live_quot=$?
"$feijoa_bin" extract --root lib --json examples/v2/Pushout.fj --entry V2.Pushouts.openPushoutBit --output "$scratch/unused6.lean" 2> "$scratch/v2_live_pushout.json" > /dev/null
rc_live_pushout=$?
set -e
if [[ "$rc_live" -ne 1 || "$rc_live_susp" -ne 1 || "$rc_live_trunc" -ne 1 || "$rc_live_id" -ne 1 || "$rc_live_quot" -ne 1 || "$rc_live_pushout" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for LIVE_CUBICAL_OP checks, got $rc_live / $rc_live_susp / $rc_live_trunc / $rc_live_id / $rc_live_quot / $rc_live_pushout" >&2
  exit 1
fi
python3 - "$scratch/v2_live_s1.json" "$scratch/v2_live_susp.json" "$scratch/v2_live_trunc.json" "$scratch/v2_live_id.json" "$scratch/v2_live_quot.json" "$scratch/v2_live_pushout.json" <<'PY'
import json, sys
for p in sys.argv[1:]:
    with open(p) as f:
        d = json.load(f)
    assert d["status"] == "error" and d["stage"] == "extract" and d["code"] == "LIVE_CUBICAL_OP", (p, d)
PY

# #290: a type-level LIVE_CUBICAL_OP (empty chain) says the type is not F2, not an empty "via "; a term-level one keeps its chain
set +e
"$feijoa_bin" extract --root lib --json examples/v2/Quotient.fj --entry V2.Quotient.boolToParityQuot --output "$scratch/unused7.lean" 2> "$scratch/v2_live_quot_ty.json" > /dev/null
rc_live_quot_ty=$?
set -e
if [[ "$rc_live_quot_ty" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for type-level LIVE_CUBICAL_OP, got $rc_live_quot_ty" >&2
  exit 1
fi
python3 - "$scratch/v2_live_quot_ty.json" "$scratch/v2_live_quot.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["code"] == "LIVE_CUBICAL_OP", d
assert d["message"] == "cannot extract 'V2.Quotient.boolToParityQuot': live unreduced cubical type: a type it must erase is not an F2 type", d
with open(sys.argv[2]) as f:
    d = json.load(f)
assert d["message"] == "cannot extract 'V2.Quotient.openQuotParity': live unreduced cubical operation via V2.Quotient.openQuotParity", d
PY

# Negative `M6.2` `Susp`, `M6.4` `Trunc`, `M10.2` `Quot` & `M10.4b` `Pushout` CLI diagnostics (`NOT_SUSP`, `NOT_TRUNC`, `NOT_QUOT`, `NOT_PUSHOUT` & `PATH_BOUNDARY_MISMATCH`)
cat > "$scratch/BadNotPushout.fj" <<'FJ'
module BadNotPushout
def bad : Nat := inlP zero
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadNotPushout.fj" 2> "$scratch/bad_not_pushout.json" > /dev/null
rc_not_pushout=$?
set -e
if [[ "$rc_not_pushout" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for BadNotPushout, got $rc_not_pushout" >&2
  exit 1
fi
python3 - "$scratch/bad_not_pushout.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "NOT_PUSHOUT", d
PY
cat > "$scratch/BadNotQuot.fj" <<'FJ'
module BadNotQuot
def bad : Nat := quotIn zero
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadNotQuot.fj" 2> "$scratch/bad_not_quot.json" > /dev/null
rc_not_quot=$?
set -e
if [[ "$rc_not_quot" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for BadNotQuot, got $rc_not_quot" >&2
  exit 1
fi
python3 - "$scratch/bad_not_quot.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "NOT_QUOT", d
PY
cat > "$scratch/BadNotSusp.fj" <<'FJ'
module BadNotSusp
def bad : Nat := north
FJ
cat > "$scratch/BadSuspBdry.fj" <<'FJ'
module BadSuspBdry
def bad (x : Susp Bool) : Bool :=
  match x with | north => true | south => false | merid a i => true end
FJ
cat > "$scratch/BadNotTrunc.fj" <<'FJ'
module BadNotTrunc
def bad : Nat := inTrunc true
FJ
cat > "$scratch/BadTruncBdry.fj" <<'FJ'
module BadTruncBdry
def bad (x : Trunc Bool) : Bool :=
  match x with | inTrunc b => b | squash => fun _ _ _ _ => <i> true end
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadNotSusp.fj" 2> "$scratch/bad_not_susp.json" > /dev/null
rc_ns=$?
"$feijoa_bin" check --json "$scratch/BadSuspBdry.fj" 2> "$scratch/bad_susp_bdry.json" > /dev/null
rc_sb=$?
"$feijoa_bin" check --json "$scratch/BadNotTrunc.fj" 2> "$scratch/bad_not_trunc.json" > /dev/null
rc_nt=$?
"$feijoa_bin" check --json "$scratch/BadTruncBdry.fj" 2> "$scratch/bad_trunc_bdry.json" > /dev/null
rc_tb=$?
set -e
if [[ "$rc_ns" -ne 1 || "$rc_sb" -ne 1 || "$rc_nt" -ne 1 || "$rc_tb" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for Susp/Trunc negative CLI diagnostics, got $rc_ns / $rc_sb / $rc_nt / $rc_tb" >&2
  exit 1
fi
python3 - "$scratch/bad_not_susp.json" "$scratch/bad_susp_bdry.json" "$scratch/bad_not_trunc.json" "$scratch/bad_trunc_bdry.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d1 = json.load(f)
assert d1["status"] == "error" and d1["stage"] == "elab" and d1["code"] == "NOT_SUSP", d1
with open(sys.argv[2]) as f:
    d2 = json.load(f)
assert d2["status"] == "error" and d2["stage"] == "kernel" and d2["code"] == "PATH_BOUNDARY_MISMATCH", d2
with open(sys.argv[3]) as f:
    d3 = json.load(f)
assert d3["status"] == "error" and d3["stage"] == "elab" and d3["code"] == "NOT_TRUNC", d3
with open(sys.argv[4]) as f:
    d4 = json.load(f)
assert d4["status"] == "error" and d4["stage"] == "kernel" and d4["code"] == "PATH_BOUNDARY_MISMATCH", d4
PY

# Negative `M6.9` `F5b` universe-polymorphism CLI diagnostics (V2 + V1-strict + polymorphic extraction rejection)
cat > "$scratch/BadUnsolvedLvl.fj" <<'FJ'
module BadUnsolvedLvl
def phantom.{u} : Bool := true
def bad : Bool := phantom
FJ
cat > "$scratch/BadDupLvl.fj" <<'FJ'
module BadDupLvl
def dup.{u, u} : Pi (A : U u) -> Pi (_ : El A) -> El A := fun (A : U u) => fun (x : El A) => x
FJ
cat > "$scratch/BadUnknownLvl.fj" <<'FJ'
module BadUnknownLvl
def bad.{u} : U v := cNat 0
FJ
cat > "$scratch/BadArityLvl.fj" <<'FJ'
module BadArityLvl
def idp.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x
def bad : Bool := idp.{0, 1} (cBool 0) true
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadUnsolvedLvl.fj" 2> "$scratch/bad_unsolved_lvl.json" > /dev/null
rc_ul=$?
"$feijoa_bin" check --json "$scratch/BadDupLvl.fj" 2> "$scratch/bad_dup_lvl_v2.json" > /dev/null
rc_dl2=$?
"$feijoa_bin" check --v1-strict --json "$scratch/BadDupLvl.fj" 2> "$scratch/bad_dup_lvl_v1.json" > /dev/null
rc_dl1=$?
"$feijoa_bin" check --json "$scratch/BadUnknownLvl.fj" 2> "$scratch/bad_unk_lvl_v2.json" > /dev/null
rc_uk2=$?
"$feijoa_bin" check --v1-strict --json "$scratch/BadUnknownLvl.fj" 2> "$scratch/bad_unk_lvl_v1.json" > /dev/null
rc_uk1=$?
"$feijoa_bin" check --json "$scratch/BadArityLvl.fj" 2> "$scratch/bad_ar_lvl_v2.json" > /dev/null
rc_ar2=$?
"$feijoa_bin" check --v1-strict --json "$scratch/BadArityLvl.fj" 2> "$scratch/bad_ar_lvl_v1.json" > /dev/null
rc_ar1=$?
"$feijoa_bin" extract --root lib --json lib/Foundations/Prelude.fj --entry Foundations.Prelude.liftOut --output "$scratch/unused_poly.lean" 2> "$scratch/bad_poly_ext.json" > /dev/null
rc_pe=$?
set -e
if [[ "$rc_ul" -ne 1 || "$rc_dl2" -ne 1 || "$rc_dl1" -ne 1 || "$rc_uk2" -ne 1 || "$rc_uk1" -ne 1 || "$rc_ar2" -ne 1 || "$rc_ar1" -ne 1 || "$rc_pe" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for F5b negative CLI diagnostics, got $rc_ul / $rc_dl2 / $rc_dl1 / $rc_uk2 / $rc_uk1 / $rc_ar2 / $rc_ar1 / $rc_pe" >&2
  exit 1
fi
python3 - \
  "$scratch/bad_unsolved_lvl.json" \
  "$scratch/bad_dup_lvl_v2.json" "$scratch/bad_dup_lvl_v1.json" \
  "$scratch/bad_unk_lvl_v2.json" "$scratch/bad_unk_lvl_v1.json" \
  "$scratch/bad_ar_lvl_v2.json" "$scratch/bad_ar_lvl_v1.json" \
  "$scratch/bad_poly_ext.json" <<'PY'
import json, sys
expected = [
    ("elab", "UNSOLVED_LEVEL_META"),
    ("elab", "DUPLICATE_LEVEL_PARAM"),
    ("resolve", "DUPLICATE_LEVEL_PARAM"),
    ("elab", "UNKNOWN_LEVEL_VAR"),
    ("resolve", "UNKNOWN_LEVEL_VAR"),
    ("elab", "LEVEL_ARITY_MISMATCH"),
    ("kernel", "LEVEL_ARITY_MISMATCH"),
    ("extract", "NON_DATA_EXPORT_TYPE"),
]
for path, (stage, code) in zip(sys.argv[1:], expected):
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error" and d["stage"] == stage and d["code"] == code, (path, stage, code, d)
PY

# Negative `M6.14` `F5c` Swan's `Id` CLI diagnostics (`NOT_ID` & `BAD_ID_CONSTANT`, V2 + V1-strict)
cat > "$scratch/BadNotId.fj" <<'FJ'
module BadNotId
def bad : Nat := idIn [0 = 0] (<i> zero)
FJ
cat > "$scratch/BadIdConst.fj" <<'FJ'
module BadIdConst
def bad : Id S1 base base := idIn [0 = 0] (<i> loop i)
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadNotId.fj" 2> "$scratch/bad_not_id_v2.json" > /dev/null
rc_ni2=$?
"$feijoa_bin" check --v1-strict --json "$scratch/BadNotId.fj" 2> "$scratch/bad_not_id_v1.json" > /dev/null
rc_ni1=$?
"$feijoa_bin" check --json "$scratch/BadIdConst.fj" 2> "$scratch/bad_id_const_v2.json" > /dev/null
rc_ic2=$?
"$feijoa_bin" check --v1-strict --json "$scratch/BadIdConst.fj" 2> "$scratch/bad_id_const_v1.json" > /dev/null
rc_ic1=$?
set -e
if [[ "$rc_ni2" -ne 1 || "$rc_ni1" -ne 1 || "$rc_ic2" -ne 1 || "$rc_ic1" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for F5c negative CLI diagnostics, got $rc_ni2 / $rc_ni1 / $rc_ic2 / $rc_ic1" >&2
  exit 1
fi
python3 - \
  "$scratch/bad_not_id_v2.json" "$scratch/bad_not_id_v1.json" \
  "$scratch/bad_id_const_v2.json" "$scratch/bad_id_const_v1.json" <<'PY'
import json, sys
expected = [
    ("elab", "NOT_ID"),
    ("kernel", "NOT_ID"),
    ("kernel", "BAD_ID_CONSTANT"),
    ("kernel", "BAD_ID_CONSTANT"),
]
for path, (stage, code) in zip(sys.argv[1:], expected):
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error" and d["stage"] == stage and d["code"] == code, (path, stage, code, d)
PY

echo "  -> Testing F-4 standalone Runtime.lean zero-import build, verbatim embedding, prelude parity & invalid UTF-8 stdin"
# 1. Verify Feijoa/Extract/Runtime.lean stays strictly zero-import (compiles with LEAN_PATH unset).
(unset LEAN_PATH LEAN_SRC_PATH && lean Feijoa/Extract/Runtime.lean)
# 2. Verify EmitLean.standaloneRuntimePrelude embeds Feijoa/Extract/Runtime.lean byte-for-byte.
run_lean --stdin <<'LEAN'
import Feijoa.Extract.EmitLean
#eval do
  let disk ← IO.FS.readFile "Feijoa/Extract/Runtime.lean"
  if Feijoa.Extract.standaloneRuntimePrelude != disk ++ "\n" then
    throw (IO.userError "standaloneRuntimePrelude drifted from Feijoa/Extract/Runtime.lean")
LEAN
# 3. Mechanical parity test: instantiate live `Feijoa.Extract.standaloneRuntimePrelude` in a sibling
# namespace and check equality against verified `Feijoa.Extract.{CoreIR, Codec}` across all 6 DataTys.
run_lean --stdin > "$scratch/PreludeParity.lean" <<'LEAN'
import Feijoa.Extract.EmitLean
#eval IO.println (
  "import Feijoa.Extract.CoreIR\n" ++
  "import Feijoa.Extract.Codec\n\n" ++
  (Feijoa.Extract.standaloneRuntimePrelude.replace "Feijoa.Extract" "Feijoa.ExtractStandalone") ++
  "namespace ParityCheck\n" ++
  "open Feijoa.Extract\n" ++
  "private abbrev sUnit := Feijoa.ExtractStandalone.DataTy.unit\n" ++
  "private abbrev sBool := Feijoa.ExtractStandalone.DataTy.bool\n" ++
  "private abbrev sNat := Feijoa.ExtractStandalone.DataTy.nat\n" ++
  "private abbrev sPair := Feijoa.ExtractStandalone.DataTy.pair\n" ++
  "private abbrev sSum := Feijoa.ExtractStandalone.DataTy.sum\n" ++
  "private abbrev sList := Feijoa.ExtractStandalone.DataTy.list\n" ++
  "#guard Feijoa.ExtractStandalone.natFoldHost 10 (fun k a => a + k) 5 == natFoldHost 10 (fun k a => a + k) 5\n" ++
  "#guard Feijoa.ExtractStandalone.listFoldHost ([] : List Nat) (fun h t acc => (h + t.length) :: acc) [1, 2, 3] == listFoldHost ([] : List Nat) (fun h t acc => (h + t.length) :: acc) [1, 2, 3]\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars sUnit () == encodeJsonChars .unit ()\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars sBool true == encodeJsonChars .bool true\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars sBool false == encodeJsonChars .bool false\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars sNat 0 == encodeJsonChars .nat 0\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars sNat 12345 == encodeJsonChars .nat 12345\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars (sPair sNat sBool) (7, false) == encodeJsonChars (.pair .nat .bool) (7, false)\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars (sSum sNat sBool) (.inl 42) == encodeJsonChars (.sum .nat .bool) (.inl 42)\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars (sSum sNat sBool) (.inr true) == encodeJsonChars (.sum .nat .bool) (.inr true)\n" ++
  "#guard Feijoa.ExtractStandalone.encodeJsonChars (sList (sPair sNat sBool)) [(0, true), (9, false)] == encodeJsonChars (.list (.pair .nat .bool)) [(0, true), (9, false)]\n" ++
  "#guard (match Feijoa.ExtractStandalone.decodeArgsChars [sUnit, sBool, sNat, sPair sNat sBool, sSum sNat sBool, sList sNat] \"[ null , true , 42 , [7,false] , {\\\"inr\\\":true} , [0,1,2] ]\".toList, decodeArgsChars [.unit, .bool, .nat, .pair .nat .bool, .sum .nat .bool, .list .nat] \"[ null , true , 42 , [7,false] , {\\\"inr\\\":true} , [0,1,2] ]\".toList with | .ok a, .ok b => a == b | _, _ => false)\n" ++
  "#guard (match Feijoa.ExtractStandalone.decodeArgsChars [sNat] \"[00]\".toList, decodeArgsChars [.nat] \"[00]\".toList with | .error e1, .error e2 => e1.render == e2.render | _, _ => false)\n" ++
  "#guard (match Feijoa.ExtractStandalone.decodeArgsChars [sList sNat] \"[[03]]\".toList, decodeArgsChars [.list .nat] \"[[03]]\".toList with | .error e1, .error e2 => e1.render == e2.render | _, _ => false)\n" ++
  "#guard (match Feijoa.ExtractStandalone.decodeArgsChars [sSum sNat sBool] \"[{\\\"bad\\\":1}]\".toList, decodeArgsChars [.sum .nat .bool] \"[{\\\"bad\\\":1}]\".toList with | .error e1, .error e2 => e1.render == e2.render | _, _ => false)\n" ++
  "#guard (match Feijoa.ExtractStandalone.decodeArgsChars [sNat] \"[1] trailing\".toList, decodeArgsChars [.nat] \"[1] trailing\".toList with | .error e1, .error e2 => e1.render == e2.render | _, _ => false)\n" ++
  "end ParityCheck\n"
)
LEAN
run_lean "$scratch/PreludeParity.lean"

# Invalid UTF-8 stdin must return exit 1 with a clean `feijoa-extracted:` stderr message (no uncaught exception)
if [[ ! -x "$scratch/extracted_add" ]]; then
  "$feijoa_bin" extract examples/NatAdd.fj --entry Examples.NatAdd.add --output "$scratch/ExtractedAdd.lean" > /dev/null
  compile_native_parallel "$scratch" "extracted_add:ExtractedAdd.lean"
fi
set +e
printf '\xff\xfe' | "$scratch/extracted_add" > /dev/null 2> "$scratch/bad_utf8.err"
rc_utf8=$?
set -e
if [[ "$rc_utf8" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for invalid UTF-8 stdin on standalone binary, got $rc_utf8" >&2
  exit 1
fi
if ! grep -q '^feijoa-extracted: input error:' "$scratch/bad_utf8.err"; then
  echo "ERROR: expected clean 'feijoa-extracted: input error:' stderr, got:" >&2
  cat "$scratch/bad_utf8.err" >&2
  exit 1
fi
if grep -qi 'uncaught exception' "$scratch/bad_utf8.err"; then
  echo "ERROR: invalid UTF-8 stdin leaked an uncaught exception:" >&2
  cat "$scratch/bad_utf8.err" >&2
  exit 1
fi

echo "  -> Testing that every emitted main is one call to the shared exportedMain (issue #411)"
# The pure step of a native program's `main` is `runExportedChars` in Runtime.lean, the function
# `feijoa extract --run` calls (`CLI.evalExtracted`, pinned by `runExportedChars_ok`). Outside the
# embedded runtime, an emitted file may name none of the three steps, and its `main` must be the
# one-line call. Two negative controls (an inlined `main`, a stray decode) must fail for their reason.
"$feijoa_bin" extract examples/NatAdd.fj --entry Examples.NatAdd.add --output "$scratch/MainCallStandalone.lean" > /dev/null
"$feijoa_bin" extract --verify examples/NatAdd.fj --entry Examples.NatAdd.add --output "$scratch/MainCallVerify.lean" > /dev/null
python3 - "$scratch/MainCallStandalone.lean" "$scratch/MainCallVerify.lean" <<'PY'
import pathlib, re, sys

runtime = pathlib.Path("Feijoa/Extract/Runtime.lean").read_text()
MAIN = "def main (args : List String) : IO UInt32 :=\n  Feijoa.Extract.exportedMain exportSig exported args\n"
PURE = re.compile(r"\b(decodeArgsChars|evalArgs|encodeJsonChars|runExportedChars)\b")

def problem(text, standalone):
    body = text
    if standalone:
        if not text.startswith(runtime):
            return "does not start with Runtime.lean"
        body = text[len(runtime):]
    if not body.endswith(MAIN):
        return "main is not the one-line call to exportedMain"
    m = PURE.search(body)
    if m:
        return f"names {m.group(1)} outside the embedded runtime"
    return None

standalone = pathlib.Path(sys.argv[1]).read_text()
verify = pathlib.Path(sys.argv[2]).read_text()
for name, text, sa in [("standalone", standalone, True), ("--verify", verify, False)]:
    p = problem(text, sa)
    if p is not None:
        sys.exit(f"ERROR: emitted {name} file: {p}")

# Negative control 1: the `main` emitted before issue #411, with the three steps inlined.
inlined = (
    "def main (args : List String) : IO UInt32 := do\n"
    "  let inputStr ← match args with\n"
    "    | [s] => pure s\n"
    "    | _ => return 2\n"
    "  match Feijoa.Extract.decodeArgsChars exportSig.inputs inputStr.toList with\n"
    "  | .error err => return 1\n"
    "  | .ok vals =>\n"
    "      let res := Feijoa.Extract.evalArgs exportSig.inputs exportSig.output exported vals\n"
    "      IO.println (String.ofList (Feijoa.Extract.encodeJsonChars exportSig.output res))\n"
    "      return 0\n"
)
got = problem(standalone.replace(MAIN, inlined), True)
if got != "main is not the one-line call to exportedMain":
    sys.exit(f"ERROR: negative control (inlined main) was not rejected for its reason: {got!r}")
# Negative control 2: the one-line `main` kept, with a decode step printed beside it.
stray = standalone.replace(MAIN, "def helper := @Feijoa.Extract.decodeArgsChars\n\n" + MAIN)
got = problem(stray, True)
if got != "names decodeArgsChars outside the embedded runtime":
    sys.exit(f"ERROR: negative control (stray decode) was not rejected for its reason: {got!r}")
PY

echo "  -> Testing F-5 CLI --json usage errors & conflicting flag rejections"
for tc in \
  "check_bad_flag|check --json --bogus-flag" \
  "extract_bad_flag|extract --json --bogus-flag" \
  "bad_cmd|bogus-subcmd --json" \
  "emit_v1_json|check --emit-v1 --json examples/NatAdd.fj" \
  "emit_v1_goals|check --emit-v1 --goals --json examples/NatAdd.fj" \
  "v1_strict_goals|check --v1-strict --goals --json examples/NatAdd.fj" \
  "strict_cache_no_dir|check --strict-cache --json examples/NatAdd.fj" \
  "cache_v1_strict|check --cache-dir /tmp --v1-strict --json examples/NatAdd.fj" \
  "cache_goals|check --cache-dir /tmp --goals --json examples/NatAdd.fj" \
  "cache_no_sub|cache --json" \
  "cache_gc_no_dir|cache gc --json" \
  "cache_gc_bad_age|cache gc --cache-dir /tmp --max-age-days soon --json" \
  "cache_gc_bad_flag|cache gc --cache-dir /tmp --bogus --json" \
  "trust_cache_no_dir|check --trust-cache --json examples/NatAdd.fj" \
  "extract_trust_cache|extract --cache-dir /tmp --trust-cache --json examples/NatAdd.fj --entry NatAdd.add"
do
  label="${tc%%|*}"
  cmd_args="${tc#*|}"
  set +e
  # shellcheck disable=SC2086
  "$feijoa_bin" $cmd_args > /dev/null 2> "$scratch/cli_${label}.json"
  rc_cli=$?
  set -e
  if [[ "$rc_cli" -ne 2 ]]; then
    echo "ERROR: expected exit 2 for CLI case '$label' ($cmd_args), got $rc_cli" >&2
    exit 1
  fi
  python3 - "$scratch/cli_${label}.json" "$label" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "cli" and d["code"] == "USAGE_ERROR", (sys.argv[2], d)
PY
done

echo "  -> Testing issue #97: nested let elaboration stays fast (depth 14, checked and inferred let chains, under --timeout-ms)"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, os, subprocess, sys
feijoa, scratch = sys.argv[1], sys.argv[2]
ws = os.path.join(scratch, "let_depth_ws")
os.makedirs(ws, exist_ok=True)
def succs(k, v): return "succ (" * k + v + ")" * k
n = 14
forms = {
    # each let used once by the next (zeta), values with implicit arguments
    "LetOnce": "".join(f"  let a{i} := ap.{{0, 0}} (fun (w : Nat) => succ w) {'p' if i == 1 else f'a{i-1}'} in\n" for i in range(1, n + 1)),
    # annotated lets, each used once
    "LetAnn": "".join(f"  let a{i} : {succs(i, 'x')} = {succs(i, 'y')} := ap.{{0, 0}} (fun (w : Nat) => succ w) {'p' if i == 1 else f'a{i-1}'} in\n"
                      for i in range(1, n + 1)),
}
for name, lets in forms.items():
    src = (f"module {name}\nimport Foundations.Prelude\n"
           f"theorem t (x y : Nat) (p : x = y) : {succs(n, 'x')} = {succs(n, 'y')} :=\n{lets}  a{n}\n")
    open(os.path.join(ws, name + ".fj"), "w").write(src)
# each let used twice by the next
src = ("module LetTwice\nimport Foundations.Prelude\ntheorem t (x : Nat) (p : x = x) : x = x :=\n"
       "  let a1 := trans.{0} p p in\n" + "".join(f"  let a{i} := trans.{{0}} a{i-1} a{i-1} in\n" for i in range(2, n + 1)) + f"  a{n}\n")
open(os.path.join(ws, "LetTwice.fj"), "w").write(src)
# the chain as the value of an unannotated let, so it is elaborated with no expected type and the
# growth would come through the type the let returns
chain = "".join(f"let a{i} := ap.{{0, 0}} (fun (w : Nat) => succ w) {'p' if i == 1 else f'a{i-1}'} in " for i in range(1, n + 1)) + f"a{n}"
src = (f"module LetSynth\nimport Foundations.Prelude\n"
       f"theorem t (x y : Nat) (p : x = y) : {succs(n, 'x')} = {succs(n, 'y')} :=\n  let r := ({chain}) in r\n")
open(os.path.join(ws, "LetSynth.fj"), "w").write(src)
# the chain inferred inside a pair (PR #99 review)
src = (f"module LetPair\nimport Foundations.Prelude\n"
       f"theorem t (x y : Nat) (p : x = y) : {succs(n, 'x')} = {succs(n, 'y')} :=\n  fst (({chain}), zero)\n")
open(os.path.join(ws, "LetPair.fj"), "w").write(src)
# Before the fix these took hours (about 6x per level, 35 s at depth 10); now milliseconds. A
# TIMEOUT (exit 3) means elaboration is exponential in the nesting depth again.
for name in ["LetOnce", "LetAnn", "LetTwice", "LetSynth", "LetPair"]:
    r = subprocess.run([feijoa, "check", "--json", "--timeout-ms", "20000", "--root", "lib", "--root", ws,
                        os.path.join(ws, name + ".fj")], capture_output=True, text=True)
    if r.returncode == 3:
        code = json.loads(r.stderr.strip().splitlines()[-1]).get("code")
        assert code != "TIMEOUT", f"{name}: depth-{n} let chain hit the time budget (exponential let elaboration?)"
    assert r.returncode == 0, (name, r.returncode, r.stderr)
    assert json.loads(r.stdout)["modules"] == ["Foundations.Prelude", name], r.stdout
PY

echo "  -> Testing M7.3/#57 content-addressed .fjc disk cache (SHA-256 keys, --strict-cache, tampering, invalidation, coexisting versions, cache gc)"
python3 - "$feijoa_bin" "$scratch" <<'PY'
import glob, hashlib, json, os, subprocess, sys, time

feijoa, scratch = sys.argv[1], sys.argv[2]
ws = os.path.join(scratch, "cache_ws")
cdir = os.path.join(scratch, "cache_dir")
os.makedirs(ws, exist_ok=True)
LIB = "module CacheLib\ndef inc (n : Nat) : Nat := succ n\ntheorem inc_zero : inc zero = succ zero := <i> succ zero\n"
CLI = ("module CacheCli\nimport CacheLib\ndef inc2 (n : Nat) : Nat := inc (inc n)\n"
       "theorem inc2_zero : inc2 zero = succ (succ zero) := <i> succ (succ zero)\n")
lib_f, cli_f = os.path.join(ws, "CacheLib.fj"), os.path.join(ws, "CacheCli.fj")
def write(p, s): open(p, "w").write(s)
write(lib_f, LIB); write(cli_f, CLI)

def check(*extra, strict=False):
    cmd = [feijoa, "check", "--json", "--cache-dir", cdir, "--root", ws] + (["--strict-cache"] if strict else []) + list(extra) + [cli_f]
    return subprocess.run(cmd, capture_output=True, text=True)

def objects():
    out = {}
    for p in glob.glob(os.path.join(cdir, "objects", "*", "*.fjc")):
        out.setdefault(json.load(open(p))["moduleName"], []).append(p)
    return out

def sha(b): return hashlib.sha256(b).hexdigest()

def payload_hash(a):
    fields = {k: a[k] for k in ["schemaVersion", "mode", "moduleName", "fuel", "checkerId", "sourceHash",
                                "imports", "key", "v1Source", "declarations"]}
    return sha(json.dumps(fields, separators=(",", ":"), ensure_ascii=False).encode())

def module_key(a):
    lines = [f"schema={a['schemaVersion']}", f"mode={a['mode']}", f"fuel={a['fuel']}", f"checker={a['checkerId']}",
             f"module={a['moduleName']}", f"source={a['sourceHash']}"] + [f"import={i['module']}:{i['key']}" for i in a["imports"]]
    return sha("".join(l + "\n" for l in lines).encode())

# 1. A cold check stores one object per module under its key, and an independent recomputation
#    (hashlib) agrees with every recorded digest: source bytes, binary, key and payload.
r = check(); assert r.returncode == 0, r.stderr
cold = r.stdout
objs = objects()
assert sorted(objs) == ["CacheCli", "CacheLib"] and all(len(v) == 1 for v in objs.values()), objs
binary_id = sha(open(feijoa, "rb").read())
for mod, (p,) in objs.items():
    a = json.load(open(p))
    assert a["schemaVersion"] == "feijoa-cache-v2", a["schemaVersion"]
    assert os.path.basename(p) == a["key"] + ".fjc" and os.path.basename(os.path.dirname(p)) == a["key"][:2], p
    assert a["sourceHash"] == sha(open(os.path.join(ws, mod + ".fj"), "rb").read()), mod
    assert a["checkerId"] == binary_id, (a["checkerId"], binary_id)
    assert a["key"] == module_key(a), mod
    assert a["payloadHash"] == payload_hash(a), mod
assert json.load(open(objs["CacheCli"][0]))["imports"][0]["key"] == json.load(open(objs["CacheLib"][0]))["key"]
memos = glob.glob(os.path.join(cdir, "checkers", "*.id"))
assert len(memos) == 1 and open(memos[0]).read().strip() == binary_id, memos

# 2. A warm --strict-cache check hits and reports exactly what the cold check did.
r = check(strict=True); assert r.returncode == 0 and r.stdout == cold, (r.returncode, r.stderr)

lib_obj = objects()["CacheLib"][0]
pristine = open(lib_obj).read()
FAKE = ("module CacheLib\n"
        "def inc : Pi (n : Nat) -> Nat := fun (n : Nat) => zero\n"
        "theorem inc_zero : PathP (_. Nat) (inc zero) zero := <i> zero\n")

def tamper(recompute_payload):
    a = json.loads(pristine)
    a["v1Source"] = FAKE
    if recompute_payload:
        a["payloadHash"] = payload_hash(a)
    json.dump(a, open(lib_obj, "w"), separators=(",", ":"), ensure_ascii=False)

def expect_tampered(why):
    r = check(strict=True)
    assert r.returncode == 1, (why, r.returncode, r.stdout, r.stderr)
    d = json.loads(r.stderr)
    assert d["stage"] == "cache" and d["code"] == "CACHE_TAMPERED", (why, d)
    return d

# 3. A changed payload whose payload hash was not updated is caught by the integrity check...
tamper(recompute_payload=False)
d = expect_tampered("payload hash")
assert "payload hash" in d["message"], d
# ... and without --strict-cache the check heals: same report, object rewritten.
r = check(); assert r.returncode == 0 and r.stdout == cold, r.stderr
r = check(strict=True); assert r.returncode == 0, r.stderr

# 4. A kernel-valid forgery with a recomputed payload hash passes the integrity check. The verified
#    check reads no hints, so it checks the sources, and the object differs from what it verified
#    (issues #154, #225).
tamper(recompute_payload=True)
d = expect_tampered("forged payload")
assert "differs from the one this check verified" in d["message"], d
r = check(); assert r.returncode == 0 and r.stdout == cold, r.stderr

# 5. A malformed object is reported as CACHE_TAMPERED under --strict-cache, and heals cleanly
#    under default --cache-dir.
open(lib_obj, "w").write('{ "schemaVersion": "feijoa-cache-v2", broken')
d = expect_tampered("malformed json")
assert "JSON parse" in d["message"], d
r = check(); assert r.returncode == 0 and r.stdout == cold, r.stderr
r = check(strict=True); assert r.returncode == 0, r.stderr

# 6. Editing CacheLib changes its key and, through the import key, CacheCli's. The new versions are
#    stored next to the old ones, and going back to the old sources hits the old objects.
old_keys = {m: json.load(open(p[0]))["key"] for m, p in objects().items()}
write(lib_f, LIB.replace("succ n", "succ (succ n)").replace("inc zero = succ zero := <i> succ zero",
      "inc zero = succ (succ zero) := <i> succ (succ zero)"))
r = check(); assert r.returncode == 1, r  # CacheCli's theorem is now false
write(cli_f, CLI.replace("succ (succ zero) := <i> succ (succ zero)",
      "succ (succ (succ (succ zero))) := <i> succ (succ (succ (succ zero)))"))
r = check(); assert r.returncode == 0, r.stderr
objs = objects()
assert all(len(objs[m]) == 2 for m in ("CacheLib", "CacheCli")), objs
new_keys = {m: json.load(open(p))["key"] for m, ps in objs.items() for p in ps if json.load(open(p))["key"] != old_keys[m]}
assert set(new_keys) == {"CacheLib", "CacheCli"}, new_keys
write(lib_f, LIB); write(cli_f, CLI)
r = check(strict=True); assert r.returncode == 0 and r.stdout == cold, r.stderr
assert all(len(objects()[m]) == 2 for m in ("CacheLib", "CacheCli"))

# 7. feijoa cache gc: objects, memos and temporaries (including stray .clock-* and .id.tmp-*)
#    older than the limit go, recent ones stay, and version-1 files are removed. A hit rewrites an
#    object more than a day old, so the age gc sees is the time since last use: of four objects
#    all made 40 days old, the two the next check uses are kept. A check afterwards still succeeds.
old = time.time() - 40 * 86400
for ps in objects().values():
    for p in ps:
        os.utime(p, (old, old))
before = {p: open(p).read() for ps in objects().values() for p in ps}
r = check(strict=True); assert r.returncode == 0 and r.stdout == cold, r.stderr
for ps in objects().values():
    for p in ps:
        used = json.load(open(p))["key"] in old_keys.values()
        assert (os.path.getmtime(p) > old + 86400) == used, (p, used)
        assert json.loads(open(p).read()) == json.loads(before[p]), p
tmp = objs["CacheLib"][0] + ".tmp-999"
clock_root = os.path.join(cdir, ".clock-999")
clock_objs = os.path.join(cdir, "objects", ".clock-999")
memo_tmp = os.path.join(cdir, "checkers", "deadbeef.id.tmp-999")
for stale_tmp in (tmp, clock_root, clock_objs, memo_tmp):
    open(stale_tmp, "w").write("partial")
    os.utime(stale_tmp, (old, old))
open(os.path.join(cdir, "CacheLib.fjc"), "w").write("{}")
r = subprocess.run([feijoa, "cache", "gc", "--cache-dir", cdir, "--max-age-days", "30", "--json"], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
g = json.loads(r.stdout)
assert (g["status"], g["removedObjects"], g["keptObjects"], g["removedTemporary"], g["removedLegacy"]) == ("ok", 2, 2, 4, 1), g
assert sorted(json.load(open(p))["key"] for ps in objects().values() for p in ps) == sorted(old_keys.values())
for stale_tmp in (tmp, clock_root, clock_objs, memo_tmp):
    assert not os.path.exists(stale_tmp), stale_tmp
assert not os.path.exists(os.path.join(cdir, "CacheLib.fjc"))
assert all(os.listdir(d) for d in glob.glob(os.path.join(cdir, "objects", "*"))), "empty shard directory left behind"
r = check(strict=True); assert r.returncode == 0 and r.stdout == cold, r.stderr
r = subprocess.run([feijoa, "cache", "gc", "--cache-dir", os.path.join(scratch, "no_such_cache")], capture_output=True, text=True)
assert r.returncode == 0 and "removed 0 object(s), kept 0" in r.stdout, (r.stdout, r.stderr)
# A regular file passed as --cache-dir fails with exit 2 (IO_ERROR), not silent ok.
reg_file = os.path.join(scratch, "not_a_cache_dir")
open(reg_file, "w").write("not a dir")
r = subprocess.run([feijoa, "cache", "gc", "--cache-dir", reg_file, "--json"], capture_output=True, text=True)
assert r.returncode == 2, (r.returncode, r.stdout, r.stderr)
d = json.loads(r.stderr)
assert d["stage"] == "cli" and d["code"] == "IO_ERROR", d
# --max-age-days 0 empties the store; the next check rebuilds it.
r = subprocess.run([feijoa, "cache", "gc", "--cache-dir", cdir, "--max-age-days", "0", "--json"], capture_output=True, text=True)
g = json.loads(r.stdout)
assert r.returncode == 0 and (g["removedObjects"], g["keptObjects"], g["removedCheckerMemos"]) == (2, 0, 1), g
r = check(); assert r.returncode == 0 and r.stdout == cold and sorted(objects()) == ["CacheCli", "CacheLib"], r.stderr
PY

echo "  -> Testing #57 step 2 --trust-cache (trusted hits, labels, partial trust, error fallback, skipped checks, other binaries)"
python3 - "$(pwd)/.lake/build/bin/feijoa" "$scratch" <<'PY'
import glob, hashlib, json, os, shutil, subprocess, sys

feijoa, scratch = sys.argv[1], sys.argv[2]
ws = os.path.join(scratch, "trust_ws")
cdir = os.path.join(scratch, "trust_cache")
os.makedirs(ws, exist_ok=True)
SRC = {
    "TrustLib": "module TrustLib\ndef inc (n : Nat) : Nat := succ n\ntheorem inc_zero : inc zero = succ zero := <i> succ zero\n",
    "TrustMid": "module TrustMid\nimport TrustLib\ndef inc2 (n : Nat) : Nat := inc (inc n)\n"
                "theorem inc2_zero : inc2 zero = succ (succ zero) := <i> succ (succ zero)\n",
    "TrustCli": "module TrustCli\nimport TrustMid\ndef inc4 (n : Nat) : Nat := inc2 (inc2 n)\n"
                "theorem inc4_zero : inc4 zero = succ (succ (succ (succ zero))) := <i> succ (succ (succ (succ zero)))\n",
}
path = {m: os.path.join(ws, m + ".fj") for m in SRC}
def write_all(extra=None):
    for m, s in SRC.items():
        open(path[m], "w").write(s + ((extra or {}).get(m, "")))
write_all()

def run(*extra, binary=feijoa, cache=True):
    cmd = [binary, "check", "--json", "--root", ws] + (["--cache-dir", cdir] if cache else []) + list(extra) + [path["TrustCli"]]
    return subprocess.run(cmd, capture_output=True, text=True)

def verdict(r):
    """The report without the trust label, for comparison with a verified run."""
    d = json.loads(r.stdout)
    d.pop("trustedModules", None)
    return d

def objects():
    out = {}
    for p in glob.glob(os.path.join(cdir, "objects", "*", "*.fjc")):
        out.setdefault(json.load(open(p))["moduleName"], []).append(p)
    return out

def sha(b): return hashlib.sha256(b).hexdigest()

def payload_hash(a):
    fields = {k: a[k] for k in ["schemaVersion", "mode", "moduleName", "fuel", "checkerId", "sourceHash",
                                "imports", "key", "v1Source", "declarations"]}
    return sha(json.dumps(fields, separators=(",", ":"), ensure_ascii=False).encode())

# 1. Populate the cache with a verified run; without --trust-cache the report has no trust field.
r = run(); assert r.returncode == 0, r.stderr
cold = r.stdout
assert "trustedModules" not in json.loads(cold)
uncached = run(cache=False); assert uncached.returncode == 0 and uncached.stdout == cold, uncached.stderr

# 2. Everything hits: all three modules are trusted, and the report is the verified one plus the label.
r = run("--trust-cache"); assert r.returncode == 0, r.stderr
d = json.loads(r.stdout)
assert d["trustedModules"] == ["TrustLib", "TrustMid", "TrustCli"], d["trustedModules"]
assert verdict(r) == json.loads(cold)
# Human output says how many modules were checked and marks every trusted declaration.
h = subprocess.run([feijoa, "check", "--root", ws, "--cache-dir", cdir, "--trust-cache", path["TrustCli"]],
                   capture_output=True, text=True)
lines = h.stdout.splitlines()
assert h.returncode == 0 and lines[0].startswith("ok: checked 0 of 3 module(s), 6 declaration(s); trusted from the cache"), lines[0]
assert "(--trust-cache): TrustLib, TrustMid, TrustCli" in lines[0], lines[0]
assert all(l.endswith("[trusted]") for l in lines[1:]) and len(lines) == 7, lines

# 3. An edited root is checked against the trusted imports; the result equals a verified run.
#    (Each such run stores the root's new object, so every edit below is a fresh one.)
write_all({"TrustCli": "def trustExtra : Nat := zero\n"})
r = run("--trust-cache"); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == ["TrustLib", "TrustMid"], r.stdout
v = run(cache=False); assert v.returncode == 0 and verdict(r) == json.loads(v.stdout)
write_all({"TrustCli": "def trustExtra2 : Nat := zero\n"})
h = subprocess.run([feijoa, "check", "--root", ws, "--cache-dir", cdir, "--trust-cache", path["TrustCli"]],
                   capture_output=True, text=True)
assert h.returncode == 0 and h.stdout.startswith("ok: checked 1 of 3 module(s)"), h.stdout.splitlines()[0]
assert sum(l.endswith("[trusted]") for l in h.stdout.splitlines()) == 4, h.stdout

# 4. An edited import changes every key above it: nothing it reaches is trusted, the edited files
#    are checked, and the next run trusts the objects that run wrote.
write_all({"TrustLib": "def libExtra : Nat := zero\n"})
r = run("--trust-cache"); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == [], r.stdout
r = run("--trust-cache"); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == ["TrustLib", "TrustMid", "TrustCli"], r.stdout

# 5. A rejection never rests on the cache: when the trusted run fails, the verified check decides,
#    and its diagnostic is exactly the one a run without any cache gives.
write_all({"TrustCli": "def trustBad : Nat := Nat\n"})
r = run("--trust-cache")
v = run(cache=False)
assert r.returncode == 1 and v.returncode == 1 and r.stderr == v.stderr and r.stdout == "", (r.returncode, r.stderr, v.stderr)

# 6. A different --fuel is a different key: nothing is trusted on the first run.
write_all()
r = run("--trust-cache", "--fuel", "2048"); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == [], r.stdout

# 7. A different checker binary is a different key. A byte appended to a copy of the binary gives
#    it another SHA-256; it trusts nothing at first, then only the objects it wrote itself.
other = os.path.join(scratch, "feijoa-other")
shutil.copyfile(feijoa, other)
with open(other, "ab") as f:
    f.write(b"\0")
os.chmod(other, 0o755)
r = run("--trust-cache", binary=other); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == [], r.stdout
r = run("--trust-cache", binary=other); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == ["TrustLib", "TrustMid", "TrustCli"], r.stdout
ids = {json.load(open(p))["checkerId"] for ps in objects().values() for p in ps}
assert sha(open(other, "rb").read()) in ids and sha(open(feijoa, "rb").read()) in ids, ids
r = run("--trust-cache"); assert r.returncode == 0 and len(json.loads(r.stdout)["trustedModules"]) == 3, r.stdout

# 8. Trusted modules really are not re-checked. A TrustLib object edited (payload hash recomputed)
#    to hold an ill-typed proof of `inc_zero` (`<i> zero` is not a path from `inc zero` to
#    `succ zero`):
#    - --trust-cache accepts it, so the `[trusted]` label is truthful;
#    - the verified cached check still re-checks: it rejects the object under --strict-cache and
#      heals it otherwise.
#    (An edited object with a different number of declarations from the source fails the trusted
#    run, and the verified check decides, as in step 9.)
FAKE = ("module TrustLib\n"
        "def inc : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"
        "theorem inc_zero : PathP (_. Nat) (inc zero) (succ zero) := <i> zero\n")
binary_id = sha(open(feijoa, "rb").read())
# The object for TrustLib's current source, this binary and the default fuel. Step 4 left an older
# version and step 6 a --fuel 2048 one, and which a glob lists first depends on the key hashes.
lib_src_hash = sha(open(path["TrustLib"], "rb").read())
def is_current_lib(p):
    a = json.load(open(p))
    return a["checkerId"] == binary_id and a["sourceHash"] == lib_src_hash and a["fuel"] == 1024
lib_obj = next(p for p in objects()["TrustLib"] if is_current_lib(p))
pristine = open(lib_obj).read()
a = json.loads(pristine)
a["v1Source"] = FAKE
a["payloadHash"] = payload_hash(a)
json.dump(a, open(lib_obj, "w"), separators=(",", ":"), ensure_ascii=False)
r = run("--trust-cache"); assert r.returncode == 0, r.stderr
d = json.loads(r.stdout)
assert d["trustedModules"] == ["TrustLib", "TrustMid", "TrustCli"] and verdict(r) == json.loads(cold), d
r = run("--strict-cache")
d = json.loads(r.stderr)
assert r.returncode == 1 and d["code"] == "CACHE_TAMPERED" and d["module"] == "TrustLib", (r.returncode, d)
r = run(); assert r.returncode == 0 and r.stdout == cold, r.stderr
assert json.loads(open(lib_obj).read())["v1Source"] != FAKE

# 9. An edited import object that breaks the checked root: the trusted run fails, so the verified
#    check decides; it checks the sources and heals the object.
a = json.loads(open(lib_obj).read())
a["v1Source"] = ("module TrustLib\n"
                 "def inc : Pi (n : Nat) -> Nat := fun (n : Nat) => zero\n"
                 "theorem inc_zero : PathP (_. Nat) (inc zero) zero := <i> zero\n")
a["payloadHash"] = payload_hash(a)
json.dump(a, open(lib_obj, "w"), separators=(",", ":"), ensure_ascii=False)
write_all({"TrustCli": "def trustExtra9 : Nat := zero\n"})
r = run("--trust-cache"); assert r.returncode == 0, r.stderr
assert json.loads(r.stdout)["trustedModules"] == [], r.stdout
assert "zero\ntheorem" not in json.loads(open(lib_obj).read())["v1Source"]
write_all()

# 10. --strict-cache still refuses a malformed object before anything is trusted.
open(lib_obj, "w").write('{ "schemaVersion": "feijoa-cache-v2", broken')
r = run("--trust-cache", "--strict-cache")
assert r.returncode == 1 and json.loads(r.stderr)["code"] == "CACHE_TAMPERED", (r.returncode, r.stderr)

# 11. Emitted V1 is evidence to re-check, so --trust-cache refuses to produce it.
r = run("--trust-cache", "--emit-v1-dir", os.path.join(scratch, "trust_emit"))
d = json.loads(r.stderr)
assert r.returncode == 2 and d["code"] == "USAGE_ERROR" and "--trust-cache cannot be combined" in d["message"], (r.returncode, d)
PY

echo "  -> Testing M7.5 end-to-end stdio JSON-RPC 'feijoa lsp' server & negative protocol controls"
set +e
"$feijoa_bin" lsp --unknown-flag > /dev/null 2>&1
rc_lsp_bad=$?
set -e
if [[ "$rc_lsp_bad" -ne 2 ]]; then
  echo "ERROR: expected exit 2 for 'feijoa lsp --unknown-flag', got $rc_lsp_bad" >&2
  exit 1
fi

python3 - "$(pwd)/.lake/build/bin/feijoa" "$(pwd)/examples/v2" "$scratch" <<'PY'
import json
import os
import subprocess
import sys

feijoa_bin, v2_root, scratch = sys.argv[1], sys.argv[2], sys.argv[3]

def send_raw(proc, body_bytes):
    hdr = f"Content-Length: {len(body_bytes)}\r\n\r\n".encode("ascii")
    proc.stdin.write(hdr + body_bytes)
    proc.stdin.flush()

def send_msg(proc, obj):
    send_raw(proc, json.dumps(obj).encode("utf-8"))

def recv_msg(proc):
    headers = {}
    while True:
        line = proc.stdout.readline()
        assert line, "unexpected EOF reading LSP headers"
        s = line.decode("utf-8").strip()
        if s == "":
            break
        if ":" in s:
            k, v = s.split(":", 1)
            headers[k.strip().lower()] = v.strip()
    length = int(headers["content-length"])
    body = proc.stdout.read(length)
    assert len(body) == length, (len(body), length)
    return json.loads(body.decode("utf-8"))

proc = subprocess.Popen(
    [feijoa_bin, "lsp", "--root", v2_root, "--root", os.path.join(v2_root, "..", "..", "lib")],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
)

# 1. Malformed JSON body -> -32700 Parse Error
send_raw(proc, b"{not valid json")
r_parse = recv_msg(proc)
assert r_parse["error"]["code"] == -32700, r_parse

# 2. Request before initialize -> -32002 ServerNotInitialized
send_msg(proc, {"jsonrpc": "2.0", "id": 1, "method": "feijoa/stats", "params": {}})
r_uninit = recv_msg(proc)
assert r_uninit["error"]["code"] == -32002, r_uninit

# 3. initialize + initialized
send_msg(proc, {
    "jsonrpc": "2.0", "id": 2, "method": "initialize",
    "params": {"rootUri": "file://" + os.path.abspath(v2_root)}
})
r_init = recv_msg(proc)
caps = r_init["result"]["capabilities"]
assert caps["textDocumentSync"] == 1 and caps["feijoaGoalsProvider"] is True, r_init
# ADR-26: no text-editor capability is advertised.
for cap in ("hoverProvider", "definitionProvider", "completionProvider", "documentSymbolProvider"):
    assert cap not in caps, (cap, r_init)
assert r_init["result"]["serverInfo"]["name"] == "feijoa", r_init
send_msg(proc, {"jsonrpc": "2.0", "method": "initialized", "params": {}})

# 4. didOpen real examples/v2/LoopSpace.fj -> 0 diagnostics
loop_path = os.path.abspath(os.path.join(v2_root, "LoopSpace.fj"))
loop_uri = "file://" + loop_path
loop_src = open(loop_path, "r", encoding="utf-8").read()
send_msg(proc, {
    "jsonrpc": "2.0", "method": "textDocument/didOpen",
    "params": {"textDocument": {"uri": loop_uri, "version": 1, "text": loop_src}}
})
n_open = recv_msg(proc)
assert n_open["method"] == "textDocument/publishDiagnostics", n_open
assert n_open["params"]["uri"] == loop_uri and n_open["params"]["diagnostics"] == [], n_open

# 5. ADR-26: the four text-editor requests answer method-not-found (-32601) on an open document.
lines = loop_src.splitlines()
eq_line = next(i for i, ln in enumerate(lines) if ln.startswith("def loopSpaceEquiv"))
pos = {"line": eq_line, "character": lines[eq_line].index("loopSpaceEquiv") + 2}
for k, m in enumerate(["textDocument/hover", "textDocument/definition", "textDocument/completion",
                       "textDocument/documentSymbol"]):
    send_msg(proc, {"jsonrpc": "2.0", "id": 30 + k, "method": m,
                    "params": {"textDocument": {"uri": loop_uri}, "position": pos}})
    r_ed = recv_msg(proc)
    assert r_ed["id"] == 30 + k and "result" not in r_ed and r_ed["error"]["code"] == -32601, (m, r_ed)

# 8. Incremental tail didChange on LoopSpace.fj reuses Prelude + all leading declarations!
loop_src_tail = loop_src + "\ntheorem lspTailCheck : windLoop2 = int2 := <i> int2\n"
send_msg(proc, {
    "jsonrpc": "2.0", "method": "textDocument/didChange",
    "params": {
        "textDocument": {"uri": loop_uri, "version": 2},
        "contentChanges": [{"text": loop_src_tail}]
    }
})
n_tail = recv_msg(proc)
assert n_tail["params"]["diagnostics"] == [], n_tail
send_msg(proc, {"jsonrpc": "2.0", "id": 6, "method": "feijoa/stats", "params": {}})
r_stats = recv_msg(proc)
st = r_stats["result"]
assert st["reusedDepMods"] == 1 and st["reusedDecls"] >= 50 and st["checkedDecls"] == 1, st

# 9. Open cubical hole `?goal1` + `feijoa/goals`, then an unfinished `by { ... }` block
hole_uri = "file://" + os.path.abspath(os.path.join(scratch, "LspHole.fj"))
hole_src = (
    "module LspHole\n"
    "import Foundations.Prelude\n\n"
    "theorem liveGoal (n : Nat) : Path Nat n n := <i> ?goal1\n"
)
send_msg(proc, {
    "jsonrpc": "2.0", "method": "textDocument/didOpen",
    "params": {"textDocument": {"uri": hole_uri, "version": 1, "text": hole_src}}
})
n_hole = recv_msg(proc)
assert len(n_hole["params"]["diagnostics"]) == 1, n_hole
assert n_hole["params"]["diagnostics"][0]["severity"] == 3, n_hole
assert n_hole["params"]["diagnostics"][0]["code"] == "UNSOLVED_HOLE", n_hole

send_msg(proc, {
    "jsonrpc": "2.0", "id": 7, "method": "feijoa/goals",
    "params": {"textDocument": {"uri": hole_uri}}
})
r_goals = recv_msg(proc)
assert r_goals["result"]["status"] == "goals", r_goals
g0 = r_goals["result"]["goals"][0]
assert g0["hole"] == "goal1" and g0["dims"] == ["i"], g0

by_src = "module LspHole\nimport Foundations.Prelude\n\ntheorem tacComp : Pi (n : Nat) -> Path Nat n n := by { intro n }\n"
send_msg(proc, {
    "jsonrpc": "2.0", "method": "textDocument/didChange",
    "params": {"textDocument": {"uri": hole_uri, "version": 2}, "contentChanges": [{"text": by_src}]}
})
n_by = recv_msg(proc)
assert len(n_by["params"]["diagnostics"]) == 1, n_by

# 10. Unknown method -> -32601, shutdown -> null, post-shutdown -> -32600, exit -> code 0
send_msg(proc, {"jsonrpc": "2.0", "id": 10, "method": "workspace/unknown", "params": {}})
r_unk = recv_msg(proc)
assert r_unk["error"]["code"] == -32601, r_unk

send_msg(proc, {"jsonrpc": "2.0", "id": 11, "method": "shutdown", "params": None})
r_shut = recv_msg(proc)
assert r_shut["result"] is None, r_shut

send_msg(proc, {"jsonrpc": "2.0", "id": 12, "method": "feijoa/stats", "params": {}})
r_post = recv_msg(proc)
assert r_post["error"]["code"] == -32600, r_post

send_msg(proc, {"jsonrpc": "2.0", "method": "exit", "params": None})
rc = proc.wait(timeout=10)
assert rc == 0, f"expected clean exit 0 after shutdown+exit, got {rc}"

# 11. Ungraceful exit before shutdown -> exit code 1 (LSP 3.17 Base Protocol / exit notification)
proc2 = subprocess.Popen(
    [feijoa_bin, "lsp"],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
)
send_msg(proc2, {"jsonrpc": "2.0", "method": "exit", "params": None})
rc2 = proc2.wait(timeout=10)
assert rc2 == 1, f"expected exit 1 on exit-without-shutdown, got {rc2}"
PY

echo "  -> Testing M7.6 agent-usable LSP bridges (tools/feijoa-lsp-ctl.py persistent daemon & tools/feijoa-mcp.py MCP server)"
ctl_sock="$scratch/test-feijoa-lsp.sock"
# 1. Persistent warm CLI daemon over isolated scratch socket: cold check -> warm speculative try -> goals -> stop
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json check examples/v2/LoopSpace.fj > "$scratch/ctl_check1.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json try examples/v2/LoopSpace.fj \
  --append 'theorem ctlDraft (n : Nat) : Path Nat n n := <i> ?hCtl' > "$scratch/ctl_try_hole.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json try examples/v2/LoopSpace.fj \
  --append 'theorem ctlDraft : windLoop2 = int2 := <i> int2' > "$scratch/ctl_try_ok.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json goals examples/v2/LoopSpace.fj > "$scratch/ctl_goals.json"
# ADR-26: the editor subcommands are gone (argparse exits 2 on an unknown subcommand).
for gone in hover def symbols complete; do
  set +e
  python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib "$gone" examples/v2/LoopSpace.fj 1 1 > /dev/null 2>&1
  rc_gone=$?
  set -e
  if [[ "$rc_gone" -ne 2 ]]; then
    echo "ERROR: feijoa-lsp-ctl.py still accepts the editor subcommand '$gone' (exit $rc_gone)" >&2
    exit 1
  fi
done
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json status > "$scratch/ctl_status.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json stop > "$scratch/ctl_stop.json"

# Negative control: missing file exits non-zero cleanly (exit 2)
set +e
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json check "$scratch/no_such_file.fj" > /dev/null 2>&1
rc_ctl_missing=$?
set -e
if [[ "$rc_ctl_missing" -ne 2 ]]; then
  echo "ERROR: expected exit 2 for missing file in feijoa-lsp-ctl.py, got $rc_ctl_missing" >&2
  exit 1
fi
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/v2 --root lib --json stop > /dev/null

# Live cross-file disk edit propagation test on a scratch workspace
mkdir -p "$scratch/ctl_ws"
ctl_ws_sock="$scratch/test-feijoa-ws.sock"
cat > "$scratch/ctl_ws/DepLib.fj" <<'FJ'
module DepLib
def baseVal : Nat := succ zero
FJ
cat > "$scratch/ctl_ws/DepCli.fj" <<'FJ'
module DepCli
import DepLib
theorem checkBase : baseVal = succ zero := <i> succ zero
FJ
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_ws_sock" --root "$scratch/ctl_ws" --json check "$scratch/ctl_ws/DepCli.fj" > "$scratch/ctl_dep_ok.json"
# Modify imported DepLib.fj on disk so DepCli.fj now fails -> warm daemon must detect mtime change and report error (exit 1)
sleep 0.05
cat > "$scratch/ctl_ws/DepLib.fj" <<'FJ'
module DepLib
def baseVal : Nat := zero
FJ
set +e
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_ws_sock" --root "$scratch/ctl_ws" --json check "$scratch/ctl_ws/DepCli.fj" > "$scratch/ctl_dep_err.json"
rc_dep_err=$?
set -e
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_ws_sock" --root "$scratch/ctl_ws" --json stop > /dev/null
if [[ "$rc_dep_err" -ne 1 ]]; then
  echo "ERROR: expected exit 1 after editing imported DepLib.fj on disk, got $rc_dep_err" >&2
  exit 1
fi

python3 - "$scratch" "$ctl_sock" "$ctl_ws_sock" <<'PY'
import json, os, sys
scratch, sock1, sock2 = sys.argv[1], sys.argv[2], sys.argv[3]

c1 = json.load(open(os.path.join(scratch, "ctl_check1.json")))
assert c1["ok"] is True and c1["diagnostics"] == [], c1

th = json.load(open(os.path.join(scratch, "ctl_try_hole.json")))
assert th["ok"] is False and th["goalStatus"] == "goals", th
assert th["goals"][0]["hole"] == "hCtl" and th["goals"][0]["dims"] == ["i"], th
assert th["stats"]["reusedDepMods"] == 1 and th["stats"]["reusedDecls"] >= 50 and th["stats"]["checkedDecls"] == 1, th

tok = json.load(open(os.path.join(scratch, "ctl_try_ok.json")))
assert tok["ok"] is True and tok["diagnostics"] == [], tok
assert tok["stats"]["reusedDepMods"] == 1 and tok["stats"]["reusedDecls"] >= 50 and tok["stats"]["checkedDecls"] == 1, tok

g = json.load(open(os.path.join(scratch, "ctl_goals.json")))
assert g["status"] == "ok" and g["goals"] == [], g

st = json.load(open(os.path.join(scratch, "ctl_status.json")))
assert st["running"] is True, st

sp = json.load(open(os.path.join(scratch, "ctl_stop.json")))
assert sp["stopped"] is True, sp

dep_ok = json.load(open(os.path.join(scratch, "ctl_dep_ok.json")))
dep_err = json.load(open(os.path.join(scratch, "ctl_dep_err.json")))
assert dep_ok["ok"] is True and dep_err["ok"] is False and len(dep_err["diagnostics"]) == 1, (dep_ok, dep_err)

assert not os.path.exists(sock1) and not os.path.exists(sock2), (sock1, sock2)
PY

# 2. Zero-dependency MCP stdio server (`tools/feijoa-mcp.py`) end-to-end JSON-RPC session
python3 - "$(pwd)/tools/feijoa-mcp.py" "$(pwd)/examples/v2" <<'PY'
import json, os, subprocess, sys

mcp_script, v2_root = sys.argv[1], sys.argv[2]
proc = subprocess.Popen(
    [sys.executable, mcp_script, "--root", v2_root, "--root", os.path.join(v2_root, "..", "..", "lib")],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
)

def rpc(obj):
    proc.stdin.write((json.dumps(obj) + "\n").encode("utf-8"))
    proc.stdin.flush()
    if "id" not in obj:
        return None
    line = proc.stdout.readline()
    assert line, "unexpected EOF from feijoa-mcp.py"
    return json.loads(line.decode("utf-8"))

r_init = rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}})
assert r_init["result"]["serverInfo"]["name"] == "feijoa-mcp", r_init
assert r_init["result"]["protocolVersion"] == "2025-06-18", r_init
rpc({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}})

r_ping = rpc({"jsonrpc": "2.0", "id": 2, "method": "ping"})
assert r_ping["result"] == {}, r_ping

r_list = rpc({"jsonrpc": "2.0", "id": 3, "method": "tools/list"})
tool_names = {t["name"] for t in r_list["result"]["tools"]}
assert tool_names == {"feijoa_check", "feijoa_goals", "feijoa_try_edit"}, tool_names

# Check LoopSpace.fj via relative path
r_chk = rpc({"jsonrpc": "2.0", "id": 4, "method": "tools/call",
             "params": {"name": "feijoa_check", "arguments": {"file": "LoopSpace.fj"}}})
assert r_chk["result"]["isError"] is False, r_chk
d_chk = r_chk["result"]["structuredContent"]
assert d_chk["ok"] is True and d_chk["diagnostics"] == [], d_chk

# ADR-26: a removed editor tool is an unknown tool
r_hov = rpc({"jsonrpc": "2.0", "id": 5, "method": "tools/call",
             "params": {"name": "feijoa_hover", "arguments": {"file": "LoopSpace.fj", "line": 311, "column": 7}}})
assert r_hov["result"]["isError"] is True, r_hov

# Speculative try_edit with open tactic goal -> returns live goals and reuses 55/56 decls!
r_try1 = rpc({"jsonrpc": "2.0", "id": 7, "method": "tools/call",
              "params": {"name": "feijoa_try_edit",
                         "arguments": {"file": "LoopSpace.fj",
                                       "append": "theorem mcpDemo : Pi (n : Nat) -> Path Nat n n := by { intro n }"}}})
d_try1 = r_try1["result"]["structuredContent"]
assert d_try1["ok"] is False and d_try1["goalStatus"] == "goals" and len(d_try1["goals"]) == 1, d_try1
assert d_try1["stats"]["reusedDepMods"] == 1 and d_try1["stats"]["reusedDecls"] >= 50, d_try1

# Close proof via try_edit -> ok: True in ~8 ms
r_try2 = rpc({"jsonrpc": "2.0", "id": 8, "method": "tools/call",
              "params": {"name": "feijoa_try_edit",
                         "arguments": {"file": "LoopSpace.fj",
                                       "append": "theorem mcpDemo : Pi (n : Nat) -> Path Nat n n := by { intro n; rfl }"}}})
d_try2 = r_try2["result"]["structuredContent"]
assert d_try2["ok"] is True and d_try2["diagnostics"] == [] and d_try2["stats"]["reusedDecls"] >= 50, d_try2

# Negative controls: unknown tool -> isError: True; unknown method -> -32601
r_bad_tool = rpc({"jsonrpc": "2.0", "id": 9, "method": "tools/call",
                  "params": {"name": "feijoa_nope", "arguments": {}}})
assert r_bad_tool["result"]["isError"] is True, r_bad_tool

r_bad_meth = rpc({"jsonrpc": "2.0", "id": 10, "method": "resources/nope"})
assert r_bad_meth["error"]["code"] == -32601, r_bad_meth

# Clean EOF shutdown terminates MCP server & child feijoa lsp with exit 0
proc.stdin.close()
rc = proc.wait(timeout=10)
assert rc == 0, f"expected clean exit 0 on MCP EOF, got {rc}"

# 2b. Verify MCP 2024-11-05 omits `structuredContent` while returning full JSON in `content[0].text`
proc_old = subprocess.Popen(
    [sys.executable, mcp_script, "--root", v2_root, "--root", os.path.join(v2_root, "..", "..", "lib")],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
)
def rpc_old(obj):
    proc_old.stdin.write((json.dumps(obj) + "\n").encode("utf-8"))
    proc_old.stdin.flush()
    if "id" not in obj:
        return None
    line = proc_old.stdout.readline()
    assert line, "unexpected EOF from feijoa-mcp.py (2024-11-05)"
    return json.loads(line.decode("utf-8"))
r_i24 = rpc_old({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}})
assert r_i24["result"]["protocolVersion"] == "2024-11-05", r_i24
r_c24 = rpc_old({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                 "params": {"name": "feijoa_check", "arguments": {"file": "NatList.fj"}}})
assert "structuredContent" not in r_c24["result"], r_c24
parsed_c24 = json.loads(r_c24["result"]["content"][0]["text"])
assert parsed_c24["file"].endswith("NatList.fj") and "diagnostics" in parsed_c24, parsed_c24
proc_old.stdin.close()
assert proc_old.wait(timeout=10) == 0
PY

echo "  -> Testing self-review cache hardening (--strict-cache error attribution & ?h-in-theorem hint rejection)"
python3 - "$(pwd)/.lake/build/bin/feijoa" "$scratch" <<'PY'
import json, os, subprocess, sys

feijoa_bin, scratch = sys.argv[1], sys.argv[2]
ws = os.path.join(scratch, "strict_cache_ws")
cdir = os.path.join(scratch, "strict_cache_dir")
os.makedirs(ws, exist_ok=True)
lib = os.path.join(ws, "ScLib.fj")
cli = os.path.join(ws, "ScCli.fj")
open(lib, "w").write("module ScLib\ndef x : Nat := zero\n")
open(cli, "w").write("module ScCli\nimport ScLib\ndef y : Nat := x\n")

# 1. Warm cache
r1 = subprocess.run([feijoa_bin, "check", "--root", ws, "--cache-dir", cdir, "--json", cli], capture_output=True, text=True)
assert r1.returncode == 0, (r1.returncode, r1.stdout, r1.stderr)

# 2. Introduce a normal user typo in uncached ScCli.fj (ScLib.fjc stays a valid hit):
#    --strict-cache MUST report the real UNKNOWN_NAME error with span, NOT CACHE_TAMPERED!
open(cli, "w").write("module ScCli\nimport ScLib\ndef y : Nat := doesNotExist\n")
r2 = subprocess.run([feijoa_bin, "check", "--root", ws, "--cache-dir", cdir, "--strict-cache", "--json", cli], capture_output=True, text=True)
assert r2.returncode == 1, r2
d2 = json.loads(r2.stderr)
assert d2["stage"] == "elab" and d2["code"] == "UNKNOWN_NAME" and d2["span"] is not None, d2

# 3. Forged .fjc artifact with matching sourceHash/artifactHash for `theorem bad : Nat := ?h`
#    MUST be rejected under BOTH --strict-cache and default --cache-dir. Both report exactly what the
#    uncached check reports, the source's own named hole (UNSOLVED_HOLE, issue #155): the verified
#    cached check reads no object (issues #154, #225).
hole_file = os.path.join(ws, "ScHole.fj")
hole_src = "module ScHole\ntheorem bad : Nat := ?h\n"
open(hole_file, "w").write("module ScHole\ntheorem bad : Nat := zero\n")
cdir2 = os.path.join(scratch, "strict_cache_hole")
r3 = subprocess.run([feijoa_bin, "check", "--root", ws, "--cache-dir", cdir2, "--json", hole_file], capture_output=True, text=True)
assert r3.returncode == 0, (r3.returncode, r3.stderr)
# Forge a content-addressed artifact for the new source the way an attacker who knows the format
# would: recompute the SHA-256 source hash, the key and the payload hash (Feijoa/CLI/Cache.lean),
# and store the old, hole-free V1 under the new key.
import glob, hashlib
def sha(b): return hashlib.sha256(b).hexdigest()
(old_path,) = glob.glob(os.path.join(cdir2, "objects", "*", "*.fjc"))
art = json.load(open(old_path))
open(hole_file, "w").write(hole_src)
art["sourceHash"] = sha(hole_src.encode())
key_lines = [f"schema={art['schemaVersion']}", f"mode={art['mode']}", f"fuel={art['fuel']}",
             f"checker={art['checkerId']}", f"module={art['moduleName']}", f"source={art['sourceHash']}"]
art["key"] = sha("".join(l + "\n" for l in key_lines).encode())
fields = {k: art[k] for k in ["schemaVersion", "mode", "moduleName", "fuel", "checkerId", "sourceHash",
                              "imports", "key", "v1Source", "declarations"]}
art["payloadHash"] = sha(json.dumps(fields, separators=(",", ":"), ensure_ascii=False).encode())
fjc_path = os.path.join(cdir2, "objects", art["key"][:2], art["key"] + ".fjc")
os.makedirs(os.path.dirname(fjc_path), exist_ok=True)
json.dump(art, open(fjc_path, "w"), separators=(",", ":"), ensure_ascii=False)

r_plain = subprocess.run([feijoa_bin, "check", "--root", ws, "--json", hole_file], capture_output=True, text=True)
assert r_plain.returncode == 1, (r_plain.returncode, r_plain.stdout, r_plain.stderr)
d_plain = json.loads(r_plain.stderr)
assert d_plain["code"] == "UNSOLVED_HOLE", d_plain

r4 = subprocess.run([feijoa_bin, "check", "--root", ws, "--cache-dir", cdir2, "--strict-cache", "--json", hole_file], capture_output=True, text=True)
assert r4.returncode == 1, (r4.returncode, r4.stdout, r4.stderr)
assert json.loads(r4.stderr) == d_plain, (r4.stderr, d_plain)

r5 = subprocess.run([feijoa_bin, "check", "--root", ws, "--cache-dir", cdir2, "--json", hole_file], capture_output=True, text=True)
assert r5.returncode == 1, (r5.returncode, r5.stdout, r5.stderr)
assert json.loads(r5.stderr) == d_plain, (r5.stderr, d_plain)
PY

echo "  -> Testing M10.0n numeric literals: a literal extracts to IRExpr.nLit and runs natively with host Nat"
cat > "$scratch/Lits.fj" <<'FJ'
module Lits

import Foundations.Naturals

-- `nat_pow` over the literal 2, and a literal above 2^64 (host `Nat` has no fixed width).
def certPow (n : Nat) : Nat := nat_pow 2 n
def certBig (n : Nat) : Nat := add n 18446744073709551616
-- A type family over a literal: extraction reduces `Tup 2` to `Nat * (Nat * Unit)`, as it does
-- `Tup (succ (succ zero))`.
def Tup (n : Nat) : U 0 :=
  match n with
  | zero => cUnit 0
  | succ k => cSigma (_ : cNat 0) * Tup k
  end
def certTup (n : Nat) : Tup 2 := (n, (2, tt))
FJ
for e in certPow certBig certTup; do
  "$feijoa_bin" extract --root lib --verify "$scratch/Lits.fj" --entry "Lits.$e" --output "$scratch/VerifyLits_$e.lean"
  "$feijoa_bin" extract --root lib "$scratch/Lits.fj" --entry "Lits.$e" --output "$scratch/Lits_$e.lean"
done
verify_lean_parallel \
  "$scratch/VerifyLits_certPow.lean" \
  "$scratch/VerifyLits_certBig.lean" \
  "$scratch/VerifyLits_certTup.lean"
compile_native_parallel "$scratch" \
  Lits_certPow:Lits_certPow.lean \
  Lits_certBig:Lits_certBig.lean \
  Lits_certTup:Lits_certTup.lean
(
  cd "$scratch"
  out_pow10="$(./Lits_certPow '[10]')"
  out_pow0="$(./Lits_certPow '[0]')"
  out_big="$(./Lits_certBig '[1]')"
  out_tup="$(./Lits_certTup '[7]')"
  if [[ "$out_pow10" != "1024" || "$out_pow0" != "1" || "$out_big" != "18446744073709551617" \
        || "$out_tup" != "[7,[2,null]]" ]]; then
    echo "ERROR: literal extraction outputs mismatch: pow10=$out_pow10 pow0=$out_pow0 big=$out_big tup=$out_tup" >&2
    exit 1
  fi
)

echo "  -> Testing Issue #18 FastSubst extraction scaling (24-arg type family & 24-arg erased polymorphism)"
python3 - "$scratch" ".lake/build/bin/feijoa" <<'PY'
import json, pathlib, subprocess, sys, time

scratch = pathlib.Path(sys.argv[1])
feijoa = sys.argv[2]

N = 24
params = " ".join(f"(a{i} : U 0)" for i in range(1, N + 1))
args = " ".join("(cNat 0)" for _ in range(1, N + 1))

t24 = scratch / "T24.fj"
t24.write_text(f"module T24\n\ndef T {params} : U 0 := a1\ndef e (n : T {args}) : T {args} := n\n")
t24_out = scratch / "VerifyT24.lean"

e24 = scratch / "E24.fj"
e24.write_text(
    f"module E24\n\n"
    f"def idPoly {params} (x : a1) : a1 := x\n"
    f"def g (n : Nat) : Nat := idPoly {args} n\n"
)
e24_out = scratch / "VerifyE24.lean"

for label, fj, entry, out in [
    ("T24 (extWhnfTm)", t24, "T24.e", t24_out),
    ("E24 (Residualize/Lower)", e24, "E24.g", e24_out),
]:
    t0 = time.perf_counter()
    r = subprocess.run(
        [feijoa, "extract", "--verify", "--entry", entry, str(fj), "--output", str(out)],
        capture_output=True, text=True,
    )
    dt = time.perf_counter() - t0
    assert r.returncode == 0, f"{label} extract failed: {r.stderr}"
    assert dt < 1.0, f"{label} extract regressed past 1.0 s budget: {dt:.3f} s"

# Negative control: mismatched return type on the 24-arg family is rejected with TYPE_MISMATCH.
t24_bad = scratch / "T24Bad.fj"
t24_bad.write_text(f"module T24Bad\n\ndef T {params} : U 0 := a1\ndef e (n : T {args}) : Bool := n\n")
rb = subprocess.run(
    [feijoa, "extract", "--json", "--entry", "T24Bad.e", str(t24_bad)],
    capture_output=True, text=True,
)
assert rb.returncode == 1, (rb.returncode, rb.stdout, rb.stderr)
db = json.loads(rb.stderr)
assert db["code"] == "TYPE_MISMATCH", db
PY
verify_lean_parallel "$scratch/VerifyT24.lean" "$scratch/VerifyE24.lean"

echo "  -> Testing Issue #15 eliminator simulation regressions (natRec, boolRec, sumRec, listRec, Tup 2)"
cat > "$scratch/SimElims.fj" <<'FJ'
module SimElims

-- 1. natRec type family over a decimal literal (exact PR #13 case: `def p : Tup 2 := (1, (2, tt))`)
def Tup (n : Nat) : U 0 :=
  match n with
  | zero => cUnit 0
  | succ k => cSigma (_ : cNat 0) * Tup k
  end
def p : Tup 2 := (1, (2, tt))
def simNatRec (u : Unit) : Tup 2 := p

-- 2. boolRec in a computed type family and term
def BoolTy (b : Bool) : U 0 :=
  match b with
  | true => cNat 0
  | false => cBool 0
  end
def simBoolTrue (n : BoolTy true) : BoolTy true := succ n
def simBoolFalse (b : BoolTy false) : BoolTy false :=
  match b with
  | true => false
  | false => true
  end

-- 3. sumRec in a computed type family and term
def SumTy (s : Sum Nat Bool) : U 0 :=
  match s with
  | inl n => Tup n
  | inr b => BoolTy b
  end
def simSumLeft (u : Unit) : SumTy (inl 2) := (3, (4, tt))
def simSumRight (b : SumTy (inr false)) : Bool := b

-- 4. listRec in a computed type family and term
def ListProd (xs : List Nat) : U 0 :=
  match xs with
  | nil => cUnit 0
  | cons _ tl => cSigma (_ : cNat 0) * ListProd tl
  end
def simListRec (x : Nat) : ListProd (cons 10 (cons 20 nil)) := (x, (20, tt))
FJ
"$feijoa_bin" check "$scratch/SimElims.fj"
for e in simNatRec simBoolTrue simBoolFalse simSumLeft simSumRight simListRec; do
  "$feijoa_bin" extract --verify "$scratch/SimElims.fj" --entry "SimElims.$e" --output "$scratch/VerifySim_$e.lean"
  "$feijoa_bin" extract "$scratch/SimElims.fj" --entry "SimElims.$e" --output "$scratch/Sim_$e.lean"
done
verify_lean_parallel \
  "$scratch/VerifySim_simNatRec.lean" \
  "$scratch/VerifySim_simBoolTrue.lean" \
  "$scratch/VerifySim_simBoolFalse.lean" \
  "$scratch/VerifySim_simSumLeft.lean" \
  "$scratch/VerifySim_simSumRight.lean" \
  "$scratch/VerifySim_simListRec.lean"
compile_native_parallel "$scratch" \
  Sim_simNatRec:Sim_simNatRec.lean \
  Sim_simBoolTrue:Sim_simBoolTrue.lean \
  Sim_simBoolFalse:Sim_simBoolFalse.lean \
  Sim_simSumLeft:Sim_simSumLeft.lean \
  Sim_simSumRight:Sim_simSumRight.lean \
  Sim_simListRec:Sim_simListRec.lean
(
  cd "$scratch"
  out_nat="$(./Sim_simNatRec '[null]')"
  out_bt="$(./Sim_simBoolTrue '[41]')"
  out_bf="$(./Sim_simBoolFalse '[true]')"
  out_sl="$(./Sim_simSumLeft '[null]')"
  out_sr="$(./Sim_simSumRight '[true]')"
  out_lr="$(./Sim_simListRec '[9]')"
  if [[ "$out_nat" != "[1,[2,null]]" || "$out_bt" != "42" || "$out_bf" != "false" \
        || "$out_sl" != "[3,[4,null]]" || "$out_sr" != "true" || "$out_lr" != "[9,[20,null]]" ]]; then
    echo "ERROR: Issue #15 simulation regression outputs mismatch: nat=$out_nat bt=$out_bt bf=$out_bf sl=$out_sl sr=$out_sr lr=$out_lr" >&2
    exit 1
  fi
)

echo "  -> Testing M10.3 named structures (examples/v2/Algebra.fj: V2 check, --v1-strict isolation, --emit-v1-dir, --verify rfl, native C)"
"$feijoa_bin" check --root lib examples/v2/Algebra.fj > /dev/null
set +e
"$feijoa_bin" check --v1-strict --root lib examples/v2/Algebra.fj > /dev/null 2>&1
rc_alg_v1strict=$?
set -e
if [[ "$rc_alg_v1strict" -eq 0 ]]; then
  echo "ERROR: --v1-strict must reject V2 structure syntax in examples/v2/Algebra.fj" >&2
  exit 1
fi
mkdir -p "$scratch/alg_v1"
"$feijoa_bin" check --emit-v1-dir "$scratch/alg_v1" --root lib examples/v2/Algebra.fj > /dev/null
"$feijoa_bin" check --v1-strict --root "$scratch/alg_v1" "$scratch/alg_v1/V2/Algebra.fj" > /dev/null
"$feijoa_bin" extract --root lib --verify examples/v2/Algebra.fj --entry V2.Algebra.certMonoidPow --output "$scratch/VerifyAlgPow.lean"
"$feijoa_bin" extract --root lib --verify examples/v2/Algebra.fj --entry V2.Algebra.certMonoidMul --output "$scratch/VerifyAlgMul.lean"
verify_lean_parallel "$scratch/VerifyAlgPow.lean" "$scratch/VerifyAlgMul.lean"
"$feijoa_bin" extract --root lib examples/v2/Algebra.fj --entry V2.Algebra.certMonoidPow --output "$scratch/AlgPow.lean"
"$feijoa_bin" extract --root lib examples/v2/Algebra.fj --entry V2.Algebra.certMonoidMul --output "$scratch/AlgMul.lean"
compile_native_parallel "$scratch" AlgPow:AlgPow.lean AlgMul:AlgMul.lean
(
  cd "$scratch"
  if [[ "$(./AlgPow '[3, 4]')" != "81" || \
        "$(./AlgPow '[2, 10]')" != "1024" || \
        "$(./AlgPow '[0, 0]')" != "1" || \
        "$(./AlgMul '[7, 6]')" != "42" || \
        "$(./AlgMul '[0, 99]')" != "0" ]]; then
    echo "ERROR: unexpected M10.3 Algebra.fj native C extraction outputs" >&2
    exit 1
  fi
)

echo "  -> Native extraction of lib/ integer and rational arithmetic agrees with the checker (examples/v2/ExtractNumbers.fj)"
# The samples are the source's `<stem>_sample[_<suffix>]` theorems, `Path T (<stem>_e args) value`,
# which the checker accepts only if it evaluates `<stem>_e args` to `value`; each must check with no
# assumptions, and each `_e` entry needs at least one. They are read as rows
# `entry|JSON input|JSON output` for the extracted programs.
num_fj=examples/v2/ExtractNumbers.fj
"$feijoa_bin" check --root lib "$num_fj" > "$scratch/num_check.txt"
num_rows_txt=$(python3 - "$num_fj" "$scratch/num_check.txt" <<'PY'
import json, re, sys
src = open(sys.argv[1]).read()
checked = open(sys.argv[2]).read()
module = re.search(r"^module (\S+)", src, re.M).group(1)
def atom(ts, i):
    if ts[i] != "(":
        return ts[i], i + 1
    items, i = [], i + 1
    while ts[i] != ")":
        t, i = atom(ts, i)
        items.append(t)
    return items, i + 1
def data(t):
    if isinstance(t, list):
        if "," in t:
            k = t.index(",")
            return [data(t[:k]), data(t[k + 1:])]
        if len(t) == 1:
            return data(t[0])
        if len(t) == 2 and t[0] in ("posS", "negS"):
            n = data(t[1])
            return {"inr": {"inr": n}} if t[0] == "posS" else {"inl": n}
        raise SystemExit(f"unsupported sample term {t}")
    if t.isdigit():
        return int(t)
    if t in ("true", "false"):
        return t == "true"
    if t == "int_zero":
        return {"inr": {"inl": None}}
    raise SystemExit(f"unsupported sample term {t}")
enc = lambda v: json.dumps(v, separators=(",", ":"))
entries = set(re.findall(r"^\s*def (\w+_e)\b", src, re.M))
seen = set()
for name, stem, rest in re.findall(r"^theorem ((\w+?)_sample\w*) : Path (.*?) :=", src, re.M):
    if f"theorem {module}.{name} (assumptions: [])" not in checked:
        raise SystemExit(f"{name} did not check without assumptions")
    ts = re.findall(r"[(),]|[^\s(),]+", rest)
    _, i = atom(ts, 0)
    call, i = atom(ts, i)
    value, i = atom(ts, i)
    if i != len(ts) or not isinstance(call, list) or call[0] != stem + "_e":
        raise SystemExit(f"{name} is not `Path T ({stem}_e args) value`")
    seen.add(call[0])
    print(f"{call[0]}|{enc([data(a) for a in call[1:]])}|{enc(data(value))}")
if not entries or seen != entries:
    raise SystemExit(f"entries {sorted(entries)} and sampled entries {sorted(seen)} differ")
PY
)
num_rows=()
while IFS= read -r row; do num_rows+=("$row"); done <<< "$num_rows_txt"
num_cmds=()
num_bins=()
num_certs=()
for entry in $(printf '%s\n' "${num_rows[@]}" | cut -d'|' -f1 | sort -u); do
  num_cmds+=("'$feijoa_bin' extract --root lib '$num_fj' --entry V2.ExtractNumbers.$entry --output '$scratch/Num_$entry.lean'")
  num_bins+=("num_$entry:Num_$entry.lean")
  num_cmds+=("'$feijoa_bin' extract --root lib --verify '$num_fj' --entry V2.ExtractNumbers.$entry --output '$scratch/VerifyNum_$entry.lean'")
  num_certs+=("$scratch/VerifyNum_$entry.lean")
done
run_cmds_parallel "${num_cmds[@]}"
# Every certificate checks under Lean's default heartbeats, including `q_plus_cmp_e` and
# `q_mult_cmp_e`, whose term-mode `rfl` timed out in the elaborator before `kernel_rfl` (#261).
verify_lean_parallel "${num_certs[@]}"
# Negative control for `kernel_rfl`: flipping one boolean literal in the printed `exported` of a
# `Q` certificate must fail in the kernel at `exported_matches_ir`, not pass and not time out.
python3 - "$scratch/VerifyNum_q_mult_cmp_e.lean" "$scratch/VerifyNumMutated.lean" <<'PY'
import sys
src = open(sys.argv[1]).read()
i, j = src.index("def exported :"), src.index("def exportedIR")
k = src.rindex("true", i, j)
open(sys.argv[2], "w").write(src[:k] + "false" + src[k + 4:])
PY
if LEAN_PATH="$lean_path" "$toolchain/bin/lean" "$scratch/VerifyNumMutated.lean" > "$scratch/VerifyNumMutated.out" 2>&1; then
  echo "ERROR: a certificate whose exported differs from its IR passed the Lean check" >&2
  exit 1
fi
if ! grep -q "(kernel) declaration type mismatch, 'exported_matches_ir" "$scratch/VerifyNumMutated.out"; then
  echo "ERROR: the mutated certificate did not fail in the kernel at exported_matches_ir:" >&2
  cat "$scratch/VerifyNumMutated.out" >&2
  exit 1
fi
compile_native_parallel "$scratch" "${num_bins[@]}"
(
  cd "$scratch"
  for row in "${num_rows[@]}"; do
    entry=${row%%|*}; rest=${row#*|}; input=${rest%%|*}; expected=${rest#*|}
    got=$(./"num_$entry" "$input")
    if [[ "$got" != "$expected" ]]; then
      echo "ERROR: native $entry on $input gave $got; the checker evaluates $expected" >&2
      exit 1
    fi
  done
)

echo "  -> extract --stats --json (#365): the report or diagnostic without --stats plus a deterministic stats field, in V2 and --v1-strict; usage errors without --json or --output"
python3 - "$feijoa_bin" "$scratch/xstats" <<'PY'
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
scratch.mkdir(parents=True, exist_ok=True)
src = pathlib.Path("examples/NatAdd.fj")

def extract(entry, *args):
    return subprocess.run([feijoa, "extract", *args, str(src), "--entry", entry],
                          capture_output=True, text=True, timeout=60)

# Usage: without --json there is no report, and without --output stdout carries the Lean source.
for extra in ([], ["--json"], ["--output", str(scratch / "u.lean")]):
    r = extract("Examples.NatAdd.add", "--stats", *extra)
    assert r.returncode == 2 and "USAGE_ERROR" in r.stderr and "--stats requires --json and --output" in r.stderr, \
        (extra, r.returncode, r.stderr)
assert not (scratch / "u.lean").exists()

# The output with --stats is the output without it plus "stats", on success (with and without
# --verify, in both pipelines) and on an extraction error; the counts repeat exactly, also under
# --timeout-ms, and the extracted Lean source is the same file.
cases = [("Examples.NatAdd.add", [], 0), ("Examples.NatAdd.add", ["--v1-strict"], 0),
         ("Examples.NatAdd.add", ["--verify"], 0), ("Examples.NatAdd.nope", [], 1)]
for entry, mode, expect in cases:
    plain_out, stats_out = scratch / "plain.lean", scratch / "stats.lean"
    plain = extract(entry, "--json", *mode, "--output", str(plain_out))
    assert plain.returncode == expect, (entry, mode, plain.returncode, plain.stderr)
    counts = []
    for extra in ([], [], ["--timeout-ms", "20000"]):
        r = extract(entry, "--json", "--stats", *mode, *extra, "--output", str(stats_out))
        assert r.returncode == expect, (entry, mode, r.returncode, r.stderr)
        out = json.loads(r.stdout if expect == 0 else r.stderr)
        st = out.pop("stats")
        assert set(st) == {"allocations", "loadedModules", "sourceBytes"}, st
        assert all(isinstance(v, int) for v in st.values()) and st["allocations"] > 0, st
        assert st["loadedModules"] == 1 and st["sourceBytes"] == len(src.read_bytes()), st
        if expect == 0:
            assert out == json.loads(plain.stdout.replace(str(plain_out), str(stats_out))), (out, plain.stdout)
            assert stats_out.read_bytes() == plain_out.read_bytes(), (entry, mode)
        else:
            assert out == json.loads(plain.stderr) and out["code"] == "ENTRY_NOT_FOUND", (out, plain.stderr)
        counts.append(st)
    assert counts[0] == counts[1] == counts[2], (entry, mode, counts)
PY

echo "  -> Extraction & CLI integration tests PASSED."
