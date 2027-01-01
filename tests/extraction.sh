#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

# Two Bazel tests run this script (BUILD.bazel), so that a change to lib/ runs only a part again:
# `--part library` is the sections whose first line is `# Reads lib/.`, and `--part rest`, where there
# is no lib/, is all others. A `--filter` after it chooses among all sections instead.
part=
if [[ "${1:-}" == "--part" && ("${2:-}" == "library" || "${2:-}" == "rest") ]]; then
  part=$2
  shift 2
fi

# Bazel builds what this needs and runs this script again on it (bazel/gate_test.sh). It sets
# TEST_SRCDIR for every test.
if [[ "${1:-}" != "--list" && -z "${TEST_SRCDIR:-}" ]]; then
  if [[ -n "${FEIJOA_BIN_OVERRIDE:-}" ]]; then
    echo "ERROR: this tests the program that Bazel builds, not FEIJOA_BIN_OVERRIDE" >&2
    exit 2
  fi
  if [[ $# -eq 0 ]]; then
    exec bash scripts/bazel.sh test --test_output=streamed //:extraction_test //:extraction_library_test
  fi
  exec bash scripts/bazel.sh test --test_output=streamed "${@/#/--test_arg=}" //:extraction_library_test
fi

if [[ $# -gt 0 || -n "$part" ]]; then
  if [[ $# -eq 1 && "$1" == "--list" ]]; then
    python3 - <<'PY'
import pathlib
lines = pathlib.Path("tests/extraction.sh").read_text(encoding="utf-8").splitlines()
for ln in lines[:-1]:
    if ln.startswith('echo "  -> '):
        print(ln[len('echo "  -> '):-1])
PY
    exit 0
  elif [[ $# -eq 0 || ($# -eq 2 && "$1" == "--filter" && -n "$2") ]]; then
    sliced_script=$(python3 - "$part" "${2:-}" <<'PY'
import pathlib, sys
part, pat = sys.argv[1:]
lines = pathlib.Path("tests/extraction.sh").read_text(encoding="utf-8").splitlines(keepends=True)
hdr_idx = [i for i, ln in enumerate(lines) if ln.startswith('echo "  -> ')]
blocks = []
for k, start in enumerate(hdr_idx[:-1]):
    end = hdr_idx[k + 1]
    library = lines[start + 1] == "# Reads lib/.\n"
    if pat in lines[start] if pat else library == (part == "library"):
        blocks.append("".join(lines[start:end]))
if not blocks:
    print(f"ERROR: --filter {pat!r} matched 0 extraction sections. Available sections:", file=sys.stderr)
    for start in hdr_idx[:-1]:
        print("  - " + lines[start].strip()[len('echo "  -> '):-1], file=sys.stderr)
    sys.exit(2)
which = "filtered" if pat else part
print("set -euo pipefail\n" +
      "".join(lines[:hdr_idx[0]]).split("# EXTRACTION_SLICE_PREAMBLE_START\n", 1)[1] +
      "".join(blocks) +
      f'echo "  -> Extraction & CLI integration tests PASSED ({which}: {len(blocks)} section(s))."\n', end="")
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

feijoa_bin="$PWD/.bazel/bin/bin/feijoa"
lean_path=${FEIJOA_BUILD:?set by bazel/gate_test.sh}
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

echo "  -> Checking the explicit example modules via feijoa check"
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

echo "  -> Verifying F3 explicit syntax, positive check, and negative CLI diagnostics"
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
    (sys.argv[2], "TYPE_MISMATCH", "Examples.BadGlueEq.bad", 2, 33),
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

echo "  -> Verifying F4 S1 negative CLI diagnostic (PATH_BOUNDARY_MISMATCH)"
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
# The place is the branch for `loop`, and not the declaration (#646).
assert d["span"]["line"] == 2 and d["span"]["col"] == 42, d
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
# #503: the tube of this composition has the only `i` in the Bool that chooses the path, and its face
# `0 = 1` cannot hold. The evaluator computes the composition from its base, so the Bool is `not flag`
# and does not depend on `i`. `--lift-bool` then splits on `flag`, and the program is `xor`.
cp examples/Univalence.fj "$scratch/DeadScr.fj"
cat >> "$scratch/DeadScr.fj" <<'FJ'

def deadScr : Pi (flag : Bool) -> Pi (b : Bool) -> Bool :=
  fun (flag : Bool) =>
  fun (b : Bool) =>
    coe (i. El ((boolRec (_. PathP (_. U 0) (cBool 0) (cBool 0))
      (com (k. El (uaNeg @ k)) 0 1 [0 = 1 -> k. (<_> true) @ i] flag)
      (ua (cBool 0) (cBool 0) (idEquiv (cBool 0))) uaNeg) @ i)) 0 1 b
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
for row in "[true,true] false" "[true,false] true" "[false,true] true" "[false,false] false"; do
  [[ "$(run_rc extract --lift-bool "$scratch/DeadScr.fj" --entry Examples.Univalence.deadScr --run "${row% *}")" == 0 && "$(cat "$scratch/run_rc.out")" == "${row#* }" ]] \
    || { echo "ERROR: deadScr on ${row% *} must run to ${row#* }:" >&2; cat "$scratch/run_rc.out" "$scratch/run_rc.err" >&2; exit 1; }
done
# The kernel's evaluator also computes a composition at a data type, which can stand in a type. The
# extractor had its own evaluator before, which stopped there, so it refused this entry.
cat > "$scratch/DataCom.fj" <<'FJ'
module DataCom
def fam (b : Bool) : U 0 := boolRec (_. U 0) b (cNat 0) (cBool 0)
def comFam : fam (coe (_. Bool) 0 1 true) := 3
FJ
[[ "$(run_rc extract "$scratch/DataCom.fj" --entry DataCom.comFam --run '[]')" == 0 && "$(cat "$scratch/run_rc.out")" == 3 ]] \
  || { echo "ERROR: DataCom.comFam must extract and run to 3:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
# `--run` under --allow-erased-assumptions names the assumptions on stderr, as the Lean header and
# the JSON report above do, and leaves stdout unchanged; an entry without assumptions warns nothing.
[[ "$(run_rc extract --allow-erased-assumptions "$scratch/Conditional.fj" --entry Conditional.witness --run '[]')" == 0 ]] \
  && [[ "$(cat "$scratch/run_rc.out")" == 0 ]] \
  && grep -F 'ERASED_ASSUMPTIONS' "$scratch/run_rc.err" | grep -F 'Conditional.premise' > /dev/null \
  || { echo "ERROR: --run --allow-erased-assumptions on Conditional.witness must print 0 and name Conditional.premise in an ERASED_ASSUMPTIONS warning" >&2; exit 1; }
[[ "$(run_rc extract --allow-erased-assumptions "$scratch/Conditional.fj" --entry Conditional.clean --run '[]')" == 0 && ! -s "$scratch/run_rc.err" ]] \
  || { echo "ERROR: --run --allow-erased-assumptions on Conditional.clean must print nothing on stderr" >&2; exit 1; }

echo "  -> Empty erases like PathP (#410): an Empty or refutation entry is ERASED_EXPORT_TYPE, a refutation input is an erased precondition, a live emptyRec is UNSUPPORTED_EMPTY_TYPE"
# Before #410 all four entries failed with UNSUPPORTED_EMPTY_TYPE because their types mention Empty. exfalso still does, because
# of the axioms.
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

echo "  -> Types, elements of Empty and proofs by recursion are left out of a program (ADR-35). An element of Empty is refused if the file has an axiom"
cat > "$scratch/LeftOut.fj" <<'FJ'
module LeftOut
def left (x : Sum Nat Empty) : Nat := match x with | inl n => n | inr e => emptyRec _ e end
def same (e : Empty) (b : Bool) : Bool := b
def exfalso (e : Empty) : Nat := emptyRec _ e
def leq (n m : Nat) : U 0 :=
  match n with | zero => Unit | succ k => match m with | zero => Empty | succ j => leq k j end end
def leq_refl (n : Nat) : leq n n := match n with | zero => tt | succ k => leq_refl k end
def pred_leq (n m : Nat) : leq m n -> Nat :=
  match m return (k. leq k n -> Nat) with
  | zero => fun p => n
  | succ k => match n return (j. leq (succ k) j -> Nat) with | zero => fun q => emptyRec _ q | succ j => fun q => j end
  end
def pred_self (n : Nat) : Nat := pred_leq n n (leq_refl n)
def Below (n : Nat) : U 0 := Sigma (m : Nat) * leq m n
def walk (k n : Nat) : Below n -> Nat :=
  match k with | zero => fun x => fst x | succ j => fun x => succ (walk j n x) end
def walk_top (k n : Nat) : Nat := walk k n (n, leq_refl n)
def twice (A : U 0) (k : Nat) : A -> A * A := match k with | zero => fun x => (x, x) | succ j => fun x => (fst (twice A j x), x) end
def twice_top (k n : Nat) : Nat := fst (snd (twice (Below n) k (n, leq_refl n)))
FJ
for row in 'left|[{"inl":4}]|4' 'same|[true]|true' 'pred_self|[3]|2' 'walk_top|[2,7]|9' 'twice_top|[2,7]|7'; do
  IFS='|' read -r entry input want <<< "$row"
  [[ "$(run_rc extract "$scratch/LeftOut.fj" --entry "LeftOut.$entry" --run "$input")" == 0 && "$(cat "$scratch/run_rc.out")" == "$want" ]] \
    || { echo "ERROR: LeftOut.$entry on $input must be $want:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done
# Nobody has an element of Empty, so an input of type Empty is a precondition like any other proof.
for entry in same exfalso; do
  [[ "$(run_rc extract "$scratch/LeftOut.fj" --entry "LeftOut.$entry")" == 0 ]] \
    && grep -F "erased-input-preconditions: yes" "$scratch/run_rc.out" > /dev/null \
    || { echo "ERROR: LeftOut.$entry must extract with an erased input precondition:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done
sed 's/^module LeftOut$/module LeftOutAx\naxiom ax : Empty/' "$scratch/LeftOut.fj" > "$scratch/LeftOutAx.fj"
for entry in left exfalso; do
  [[ "$(run_rc extract --json "$scratch/LeftOutAx.fj" --entry "LeftOutAx.$entry")" == 1 ]] \
    && grep -F UNSUPPORTED_EMPTY_TYPE "$scratch/run_rc.err" > /dev/null \
    || { echo "ERROR: with an axiom in the file, LeftOutAx.$entry must fail with UNSUPPORTED_EMPTY_TYPE:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done
[[ "$(run_rc extract "$scratch/LeftOutAx.fj" --entry LeftOutAx.same --run '[true]')" == 0 && "$(cat "$scratch/run_rc.out")" == true ]] \
  || { echo "ERROR: with an axiom in the file, LeftOutAx.same must still run:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
# A number with a proof about it. The proof's type is a case split on an unknown n in one place, and Unit in another. A
# program holds the unit value for it in both. Two earlier versions refused some of these programs.
cat > "$scratch/TwoForms.fj" <<'FJ'
module TwoForms
def Holds (n : Nat) : U 0 := match n with | zero => Empty | succ k => Unit end
def Tagged (n : Nat) : U 0 := Nat * (match n return (k. U 0) with | zero => Empty | succ k => Unit end)
def Opt (n : Nat) : U 0 := Sum (Tagged n) (match n return (k. U 0) with | zero => Empty | succ k => Unit end)
def pair : Tagged 2 := (3, tt)
def next (x : List (Tagged 1)) : List (Tagged 2) := match x with | nil => nil | cons y ys => cons (succ (fst y), tt) (next ys) end
def ident (n : Nat) (x : Tagged (succ n)) : Tagged (succ n) := x
def own (x : Tagged 2) : Tagged 2 := ident 1 x
def inside (k : Nat) : Nat := fst (ident 1 (match k with | zero => (4, tt) | succ j => (j, tt) end : Nat * Unit))
def idents (n : Nat) (x : List (List (Tagged (succ n)))) : List (List (Tagged (succ n))) := x
def lists (x : List (List (Nat * Unit))) : List (List (Nat * Unit)) := idents 1 x
def ident_opt (n : Nat) (x : Opt (succ n)) : Opt (succ n) := x
def sums (x : Sum (Nat * Unit) Unit) : Sum (Nat * Unit) Unit := ident_opt 1 x
def twice (n : Nat) (f : Tagged (succ n) -> Tagged (succ n)) (x : Tagged (succ n)) : Tagged (succ n) := f (f x)
def functions (k : Nat) : Nat * Unit := twice 1 ((fun x => (succ (fst x), tt)) : Nat * Unit -> Nat * Unit) (k, tt)
def through (n : Nat) (f : Holds (succ n) -> Nat) (g : Nat -> Holds (succ n)) : Nat := f (g 0)
def proofs (k : Nat) : Nat := through 1 ((fun u => succ k) : Unit -> Nat) ((fun n => tt) : Nat -> Unit)
def coe_sum (k : Nat) : Nat := match coe (i. Opt 2) 0 1 (inl (k, tt)) with | inl y => fst y | inr _ => 0 end
def coe_list (k : Nat) : Nat := match coe (i. List (match 2 return (j. U 0) with | zero => Empty | succ j => Unit end)) 0 1 (cons tt nil) with | nil => 0 | cons y ys => k end
def coe_open (n : Nat) (x : Opt (succ n)) : Opt (succ n) := coe (i. Opt (succ n)) 0 1 x
def coe_known (k : Nat) : Nat := match coe_open 1 (inl (k, tt)) with | inl y => fst y | inr _ => 0 end
FJ
for row in 'pair|[]|[3,null]' 'next|[[[1,null],[2,null]]]|[[2,null],[3,null]]' 'own|[[4,null]]|[4,null]' 'inside|[6]|5' \
    'lists|[[[[1,null]],[]]]|[[[1,null]],[]]' 'sums|[{"inl":[5,null]}]|{"inl":[5,null]}' 'sums|[{"inr":null}]|{"inr":null}' \
    'functions|[5]|[7,null]' 'proofs|[5]|6' 'coe_sum|[5]|5' 'coe_list|[5]|5' 'coe_known|[5]|5'; do
  IFS='|' read -r entry input want <<< "$row"
  [[ "$(run_rc extract "$scratch/TwoForms.fj" --entry "TwoForms.$entry" --run "$input")" == 0 && "$(cat "$scratch/run_rc.out")" == "$want" ]] \
    || { echo "ERROR: TwoForms.$entry on $input must be $want:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done
# The same inside loops. An earlier version held no value for a proof with an unknown n, and converted a list or a
# function each time that it met the other form. These took 24 to 52 s then, and take under 0.1 s.
cat > "$scratch/FormsInLoops.fj" <<'FJ'
module FormsInLoops
def leq (n m : Nat) : U 0 :=
  match n with | zero => Unit | succ k => match m with | zero => Empty | succ j => leq k j end end
def AtLeast (a : Nat) : U 0 := Sigma (x : Nat) * leq a x
def first (a : Nat) (l : List (AtLeast a)) : Nat := match l with | nil => 0 | cons y ys => fst y end
def fill (k : Nat) (acc : List (AtLeast 0)) : List (AtLeast 0) := match k with | zero => acc | succ j => fill j (cons (j, tt) acc) end
def spin (k : Nat) (l : List (AtLeast 0)) (r : Nat) : Nat := match k with | zero => r | succ j => spin j l (first 0 l) end
def read (size k : Nat) : Nat := spin k (fill size nil) 1
def same (a : Nat) (l : List (AtLeast a)) : List (AtLeast a) := l
def pass (k : Nat) (l : List (AtLeast 0)) : List (AtLeast 0) := match k with | zero => l | succ j => pass j (same 0 l) end
def pass_list (size k : Nat) : Nat := succ (first 0 (pass k (fill size nil)))
def same_fun (a : Nat) (f : AtLeast a -> Nat) : AtLeast a -> Nat := f
def pass_f (k : Nat) (f : AtLeast 0 -> Nat) : AtLeast 0 -> Nat := match k with | zero => f | succ j => pass_f j (same_fun 0 f) end
def call (n : Nat) (f : AtLeast 0 -> Nat) (r : Nat) : Nat := match n with | zero => r | succ j => call j f (f (j, tt)) end
def pass_fun (n k : Nat) : Nat := call n (pass_f k (fun x => succ (fst x))) 0
FJ
for row in 'read|0' 'pass_list|1' 'pass_fun|1'; do
  IFS='|' read -r entry want <<< "$row"
  got=$(timeout 8 "$feijoa_bin" extract "$scratch/FormsInLoops.fj" --entry "FormsInLoops.$entry" --run '[100000,1000]' 2>&1) || true
  [[ "$got" == "$want" ]] || { echo "ERROR: FormsInLoops.$entry must give $want within 8 s, got: $got" >&2; exit 1; }
done
# A function that takes a structure with a type in it has to be unfolded. An earlier version translated it for
# an unknown type, and then refused the structure that it is used with.
cat > "$scratch/Structures.fj" <<'FJ'
module Structures
def FMap : U 1 := Sigma (M : U 0 -> U 0) * (Pi (A : U 0) -> M A) * (Pi (A : U 0) -> Nat -> M A -> Sum A Unit) * (Pi (A : U 0) -> Nat -> A -> M A -> M A)
def eqn (n : Nat) : Nat -> Bool :=
  match n with
  | zero => fun m => match m with | zero => true | succ k => false end
  | succ k => fun m => match m with | zero => false | succ j => eqn k j end
  end
def empty (A : U 0) : List (Nat * A) := nil
def find (A : U 0) (k : Nat) (l : List (Nat * A)) : Sum A Unit :=
  match l with | nil => inr tt | cons x t => match eqn (fst x) k with | true => inl (snd x) | false => find A k t end end
def put (A : U 0) (k : Nat) (a : A) (l : List (Nat * A)) : List (Nat * A) := cons (k, a) l
def mk : FMap := (fun A => List (Nat * A), (empty, (find, put)))
def distinct_from (D : FMap) (xs : List Nat) : (fst D) Unit -> List Nat :=
  match xs with
  | nil => fun s => nil
  | cons x t => fun s =>
      match (fst (snd (snd D))) Unit x s with
      | inl u => distinct_from D t s
      | inr u => cons x (distinct_from D t ((snd (snd (snd D))) Unit x tt s))
      end
  end
def distinct (D : FMap) (xs : List Nat) : List Nat := distinct_from D xs ((fst (snd D)) Unit)
-- A map in which each place holds a map of the kind T.
def wrap (T : FMap) : FMap :=
  (fun A => List ((fst T) A), (fun A => nil,
    (fun A k m => match m with | nil => inr tt | cons c t => (fst (snd (snd T))) A k c end,
     fun A k a m => match m with | nil => cons ((snd (snd (snd T))) A k a ((fst (snd T)) A)) nil | cons c t => cons ((snd (snd (snd T))) A k a c) t end)))
def nested (d : Nat) : FMap := match d with | zero => mk | succ e => wrap (nested e) end
def words : List Nat -> List Nat := distinct (nested 4)
FJ
[[ "$(run_rc extract "$scratch/Structures.fj" --entry Structures.words --run '[[3,1,3]]')" == 0 && "$(cat "$scratch/run_rc.out")" == "[3,1]" ]] \
  || { echo "ERROR: Structures.words on [3,1,3] must be [3,1]:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
# A recursion that calls itself with another family of types cannot be unfolded while its number or list is unknown.
cat > "$scratch/ChangingFamily.fj" <<'FJ'
module ChangingFamily
def leq (n m : Nat) : U 0 :=
  match n with | zero => Unit | succ k => match m with | zero => Empty | succ j => leq k j end end
def Dec (A : U 0) : U 0 := Sum A (A -> Empty)
def dec_leq (n m : Nat) : Dec (leq n m) :=
  match n return (x. Dec (leq x m)) with
  | zero => inl tt
  | succ k => match m return (y. Dec (leq (succ k) y)) with | zero => inr (fun e => e) | succ j => dec_leq k j end
  end
def search (k : Nat) : Pi (P : Nat -> U 0) -> (Pi (x : Nat) -> Dec (P x)) -> Sum (Sigma (x : Nat) * P x) Unit :=
  match k with
  | zero => fun P d => inr tt
  | succ j => fun P d => match d 0 with
      | inl p => inl (0, p)
      | inr np => match search j (fun x => P (succ x)) (fun x => d (succ x)) with | inl w => inl (succ (fst w), snd w) | inr u => inr u end
      end
  end
-- One more than the first number below k that is at least m, or 0.
def first_from (k m : Nat) : Nat := match search k (leq m) (dec_leq m) with | inl w => succ (fst w) | inr u => 0 end
def any_from (l : List Nat) : Pi (P : Nat -> U 0) -> (Pi (x : Nat) -> Dec (P x)) -> Bool :=
  match l with
  | nil => fun P d => false
  | cons x t => fun P d => match d x with | inl p => true | inr np => any_from t (fun y => P (succ y)) (fun y => d (succ y)) end
  end
-- Whether the item at some place i is at least m - i.
def any_large (l : List Nat) (m : Nat) : Bool := any_from l (leq m) (dec_leq m)
def dec_nat (x : Nat) : Dec Nat := inl (succ x)
-- Refused: the proofs in the list are left out for an unknown P, and each item would have to be converted.
def collect (k : Nat) : Pi (P : Nat -> U 0) -> (Pi (x : Nat) -> Dec (P x)) -> List (Sigma (x : Nat) * P 0) :=
  match k with
  | zero => fun P d => nil
  | succ j => fun P d => match d 0 with | inl p => cons (j, p) (collect j (fun x => P x) d) | inr np => nil end
  end
def list_of (k m : Nat) : Nat := match collect k (leq m) (dec_leq m) with | nil => 0 | cons w _ => succ (fst w) end
-- Refused: a program would have to hold elements of the unknown types.
def data (k : Nat) : Nat := match search k (fun x => Nat) dec_nat with | inl w => snd w | inr u => 0 end
FJ
for row in 'first_from|[1000,900]|901' 'any_large|[[1,2,3],5]|true' 'any_large|[[1,2,3],6]|false'; do
  IFS='|' read -r entry input want <<< "$row"
  [[ "$(run_rc extract "$scratch/ChangingFamily.fj" --entry "ChangingFamily.$entry" --run "$input")" == 0 && "$(cat "$scratch/run_rc.out")" == "$want" ]] \
    || { echo "ERROR: ChangingFamily.$entry on $input must be $want:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done
for entry in list_of data; do
  [[ "$(run_rc extract --json "$scratch/ChangingFamily.fj" --entry "ChangingFamily.$entry")" == 1 ]] \
    && grep -F LIVE_CUBICAL_OP "$scratch/run_rc.err" > /dev/null \
    || { echo "ERROR: ChangingFamily.$entry must fail with LIVE_CUBICAL_OP:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }
done

echo "  -> An element of Fin n runs as its number (ADR-35; #589, #615)"
cat > "$scratch/FinNumbers.fj" <<'FJ'
module FinNumbers

def Fin (n : Nat) : U 0 :=
  match n with
  | zero => Empty
  | succ k => Sum (Fin k) Unit
  end

def add (n m : Nat) : Nat := match n with | zero => m | succ k => succ (add k m) end
def mul (n m : Nat) : Nat := match n with | zero => zero | succ k => add m (mul k m) end

-- The sum of c over Fin n.
def total (n : Nat) : (Fin n -> Nat) -> Nat :=
  match n return (k. (Fin k -> Nat) -> Nat) with
  | zero => fun c => 0
  | succ k => fun c => add (total k (fun x => c (inl x))) (c (inr tt))
  end

-- The number of an element, counted from 0.
def toNat (n : Nat) : Fin n -> Nat :=
  match n return (k. Fin k -> Nat) with
  | zero => fun e => emptyRec _ e
  | succ m => fun x => match x with | inl y => toNat m y | inr u => m end
  end

def eqn (n : Nat) : Nat -> Bool :=
  match n with
  | zero => fun m => match m with | zero => true | succ k => false end
  | succ k => fun m => match m with | zero => false | succ j => eqn k j end
  end

-- Whether p holds somewhere on Fin n.
def find (n : Nat) : (Fin n -> Bool) -> Bool :=
  match n return (k. (Fin k -> Bool) -> Bool) with
  | zero => fun p => false
  | succ m => fun p => match p (inr tt) with | true => true | false => find m (fun x => p (inl x)) end
  end

-- Whether a sequence has a repeated value: each item is compared with those before it.
def repeats (n : Nat) : (Fin n -> Nat) -> Bool :=
  match n return (k. (Fin k -> Nat) -> Bool) with
  | zero => fun f => false
  | succ m => fun f => match find m (fun x => eqn (f (inl x)) (f (inr tt))) with
     | true => true
     | false => repeats m (fun x => f (inl x)) end
  end

def square (n : Nat) (x : Fin n) : Nat := mul (toNat n x) (toNat n x)

-- A sum and a search with n as an input. No value repeats, so the search never stops early.
def sum_squares (n : Nat) : Nat := total n (square n)
def repeat_squares (n : Nat) : Bool := repeats n (square n)

-- The same search with values in Fin (succ n).
def ofNat (n k : Nat) : Fin (succ n) :=
  match n return (m. Fin (succ m)) with
  | zero => inr tt
  | succ m => match eqn k (succ m) with | true => inr tt | false => inl (ofNat m k) end
  end
def eqFin (n : Nat) : Fin n -> Fin n -> Bool :=
  match n return (k. Fin k -> Fin k -> Bool) with
  | zero => fun x y => emptyRec _ x
  | succ m => fun x y => match x with
     | inl a => match y with | inl b => eqFin m a b | inr u => false end
     | inr u => match y with | inl b => false | inr v => true end end
  end
def repeatsFin (n m : Nat) : (Fin n -> Fin m) -> Bool :=
  match n return (k. (Fin k -> Fin m) -> Bool) with
  | zero => fun f => false
  | succ k => fun f => match find k (fun x => eqFin m (f (inl x)) (f (inr tt))) with
     | true => true
     | false => repeatsFin k m (fun x => f (inl x)) end
  end
def repeat_fin (n : Nat) : Bool := repeatsFin n (succ n) (fun x => ofNat n (toNat n x))

-- #615: a number in the source.
def ones (n : Nat) : Nat := total n (fun x => 1)
def ones10 : Nat := total 10 (fun x => 1)
def ones1000 : Nat := total 1000 (fun x => 1)

-- The caller of this one reads and writes a sum.
def swap (x : Sum (Sum Empty Unit) Unit) : Sum (Sum Empty Unit) Unit := match x with | inl y => inr tt | inr u => inl (inr tt) end
def number (x : Fin 2) : Nat := toNat 2 x
def middle : Fin 3 := inl (inr tt)
-- An element of Fin n in a pair, in a list and in a sum.
def mid (n : Nat) : Fin (succ n) * Nat := (ofNat n 2, toNat (succ n) (ofNat n 2))
def held (n : Nat) : Nat := toNat (succ n) (fst (mid n))
def sumList (n : Nat) (l : List (Fin n)) : Nat := match l with | nil => 0 | cons x t => add (toNat n x) (sumList n t) end
def inList (n : Nat) : Nat := sumList (succ n) (cons (ofNat n 1) (cons (ofNat n 2) nil))
def orElse (n : Nat) (s : Sum (Fin n) Nat) : Nat := match s with | inl x => toNat n x | inr m => m end
def inSum (n : Nat) : Nat := add (orElse (succ n) (inl (ofNat n 2))) (orElse (succ n) (inr 7))
-- A transport along a type that has Fin i in it, with the same i everywhere.
def coe_fin (n : Nat) : Nat := toNat (succ n) (coe (i. Fin (succ n)) 0 1 (ofNat n 2))
def coe_sum (n : Nat) : Nat := match coe (i. Sum Nat (Fin 1)) 0 1 (inl n) with | inl k => k | inr y => toNat 1 y end
def coe_list (n : Nat) : Nat := sumList 3 (coe (i. List (Fin 3)) 0 1 (cons (ofNat 2 n) (cons (ofNat 2 1) nil)))
-- The same along a path between two known numbers. The number is written with the place on the line in it.
def three : Path Nat 3 3 := <i> 3
def add_zero (n : Nat) : Path Nat (add n 0) n := match n with | zero => <i> zero | succ k => <i> succ (add_zero k @ i) end
def coe_path (n : Nat) : Nat := toNat 3 (coe (i. Fin (three @ i)) 0 1 (ofNat 2 n))
def coe_rec (n : Nat) : Nat := toNat 3 (coe (i. Fin (add_zero 3 @ i)) 0 1 (ofNat 2 n))
def coe_pair (n : Nat) : Nat := toNat 3 (snd (coe (i. Nat * Fin (succ (add_zero 2 @ i))) 0 1 (n, ofNat 2 n)))
def coe_fun (n : Nat) : Nat := toNat 3 ((coe (i. Fin (add_zero 3 @ i) -> Fin (three @ i)) 0 1 (fun (x : Fin 3) => x)) (ofNat 2 n))
def coe_back (n : Nat) : Nat := match coe (i. List (Fin (three @ i))) 1 0 (cons (ofNat 2 n) nil) with | nil => 9 | cons x t => toNat 3 x end
FJ
for row in 'sum_squares|[10]|285' 'repeat_squares|[10]|false' 'repeat_fin|[10]|false' 'ones|[1000]|1000' 'ones1000|[]|1000' \
    'held|[5]|2' 'held|[1]|0' 'inList|[5]|3' 'inSum|[5]|9' \
    'coe_fin|[5]|2' 'coe_fin|[1]|0' 'coe_sum|[5]|5' 'coe_list|[2]|3' \
    'coe_path|[2]|2' 'coe_path|[1]|1' 'coe_rec|[2]|2' 'coe_rec|[0]|0' 'coe_pair|[1]|1' 'coe_fun|[2]|2' 'coe_back|[1]|1' \
    'number|[{"inr":null}]|1' 'middle|[]|{"inl":{"inr":null}}' 'swap|[{"inr":null}]|{"inl":{"inr":null}}' 'swap|[{"inl":{"inr":null}}]|{"inr":null}'; do
  IFS='|' read -r entry input want <<< "$row"
  [[ "$(run_rc extract "$scratch/FinNumbers.fj" --entry "FinNumbers.$entry" --run "$input")" == 0 && "$(cat "$scratch/run_rc.out")" == "$want" ]] \
    || { echo "ERROR: FinNumbers.$entry on $input must be $want:" >&2; cat "$scratch/run_rc.out" "$scratch/run_rc.err" >&2; exit 1; }
done
# The program for 1,000 is as long as the one for 10, up to the digits.
for n in 10 1000; do "$feijoa_bin" extract "$scratch/FinNumbers.fj" --entry "FinNumbers.ones$n" --output "$scratch/ones$n.lean" > /dev/null; done
(( $(wc -c < "$scratch/ones1000.lean") < $(wc -c < "$scratch/ones10.lean") + 50 )) \
  || { echo "ERROR: the program FinNumbers.ones1000 must not be longer than FinNumbers.ones10" >&2; exit 1; }
# An axiom could give Fin 0 an element, so the numbers are off in a file with one, and programs run as before.
sed 's/^module FinNumbers$/module FinNumbersAx\naxiom ax : Empty/' "$scratch/FinNumbers.fj" > "$scratch/FinNumbersAx.fj"
[[ "$(run_rc extract --json "$scratch/FinNumbersAx.fj" --entry FinNumbersAx.ones)" == 1 ]] \
  && grep -F LIVE_CUBICAL_OP "$scratch/run_rc.err" > /dev/null \
  && [[ "$(run_rc extract "$scratch/FinNumbersAx.fj" --entry FinNumbersAx.ones10 --run '[]')" == 0 && "$(cat "$scratch/run_rc.out")" == 10 ]] \
  || { echo "ERROR: with an axiom in the file, ones must fail with LIVE_CUBICAL_OP and ones10 must give 10:" >&2; cat "$scratch/run_rc.err" >&2; exit 1; }

echo "  -> Recursions over the numbers below n run as loops (ADR-35, #615)"
# The programs of FinNumbers.fj, next to the same programs over Nat. Without the passes of CoreIR/Loops.lean the sum
# over 10,000 elements ran for over 10 s, and so did both searches at 1,000.
{ sed 's/^module FinNumbers$/module FinLoops/' "$scratch/FinNumbers.fj"; cat <<'FJ'
-- The same searches as ordinary programs over Nat.
def anyBelow (n : Nat) (p : Nat -> Bool) : Bool := match n with | zero => false | succ k => match p k with | true => true | false => anyBelow k p end end
def repeatsBelow (n : Nat) (f : Nat -> Nat) : Bool :=
  match n with | zero => false | succ k => match anyBelow k (fun x => eqn (f x) (f k)) with | true => true | false => repeatsBelow k f end end
def repeat_nat (n : Nat) : Bool := repeatsBelow n (fun x => mul x x)
def sumBelow (n : Nat) (c : Nat -> Nat) : Nat := match n with | zero => 0 | succ k => add (sumBelow k c) (c k) end
def sum_nat (n : Nat) : Nat := sumBelow n (fun x => mul x x)
FJ
} > "$scratch/FinLoops.fj"
python3 - "$feijoa_bin" "$scratch/FinLoops.fj" <<'PY'
import os, subprocess, sys

feijoa, src = sys.argv[1:]
def run(entry, n, expected):
    before = os.times()
    r = subprocess.run([feijoa, "extract", src, "--entry", f"FinLoops.{entry}", "--run", f"[{n}]"], capture_output=True, text=True, timeout=60)
    after = os.times()
    if r.returncode != 0 or r.stdout.strip() != expected:
        sys.exit(f"ERROR: {entry} at {n} gave exit {r.returncode}, {r.stdout[:80]} {r.stderr[:300]}")
    return after.children_user - before.children_user
for n in (1000, 10000, 100000):
    took = run("sum_squares", n, str((n - 1) * n * (2 * n - 1) // 6))
    if took > 1: sys.exit(f"ERROR: the sum over {n} elements took {took:.2f} s")
# The searches make n * n / 2 comparisons. They take 4 to 5 times as long as over Nat.
for n in (1000, 2000):
    ordinary = run("repeat_nat", n, "false")
    for entry in ("repeat_squares", "repeat_fin"):
        took = run(entry, n, "false")
        if took > 12 * ordinary + 0.5: sys.exit(f"ERROR: {entry} at {n} took {took:.2f} s, and the same search over Nat {ordinary:.2f} s")
PY
# A chain of functions that each call the one before twice. Its program grew by a factor of two with each function, to
# 11 MB for 18 of them, when the passes copied short functions.
{ printf 'module Chain\ndef go (g : Nat -> Nat) (a : Nat) : Nat :=\n  let f0 : Nat -> Nat := fun x => succ (g x) in\n'
  for i in $(seq 18); do echo "  let f$i : Nat -> Nat := fun x => f$((i - 1)) (f$((i - 1)) x) in"; done
  printf '  f18 a\ndef pick (b : Bool) (a : Nat) : Nat := go (match b with | true => fun x => x | false => fun x => succ x end) a\n'
} > "$scratch/Chain.fj"
"$feijoa_bin" extract "$scratch/Chain.fj" --entry Chain.pick --output "$scratch/chain.lean" > /dev/null
(( $(wc -c < "$scratch/chain.lean") < 100000 )) \
  || { echo "ERROR: the program Chain.pick has $(wc -c < "$scratch/chain.lean") characters, and may have 100,000" >&2; exit 1; }
# A chain of 800 `let`s, all of which stay. Extraction took 93 s while each `let` counted the uses of its variable by itself,
# and takes 3 s since one walk counts them all. Before there were passes for loops it took 1.7 s.
python3 - "$feijoa_bin" "$scratch/Lets.fj" <<'PY'
import os, subprocess, sys

feijoa, src = sys.argv[1:]
n = 800
lets = "".join(f"  let x{i} : Nat := g x{i - 1} a in\n" for i in range(1, n + 1))
def sum_of(lo, hi): return f"(g x{lo} x{lo})" if hi - lo == 1 else f"(g {sum_of(lo, (lo + hi) // 2)} {sum_of((lo + hi) // 2, hi)})"
with open(src, "w") as f:
    f.write(f"module Lets\ndef go (a : Nat) (g : Nat -> Nat -> Nat) : Nat :=\n  let x0 : Nat := g a a in\n{lets}  {sum_of(0, n + 1)}\n"
            "def add (x y : Nat) : Nat := match x with | zero => y | succ k => succ (add k y) end\ndef pick (a : Nat) : Nat := go a add\n")
subprocess.run([feijoa, "extract", src, "--fuel", "100000000", "--entry", "Lets.pick", "--output", src + ".lean"], check=True, stdout=subprocess.DEVNULL)
took = os.times().children_user
if took > 25: sys.exit(f"ERROR: extraction of {n} lets took {took:.0f} s")
PY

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
python3 - "$scratch/io_root_dir.json" "$scratch/io_imp_dir.json" ".bazel/bin/bin/feijoa" "$scratch" <<'PY'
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

echo "  -> Testing the validated front end, --emit-core & its negatives (M5.1)"
cat > "$scratch/SurfaceCliSmoke.fj" <<'FJ'
module Examples.SurfaceCliSmoke
def addPair (p : Nat * Nat) : Nat := fst p
def reflNat (n : Nat) : Path Nat n n := <i> n
def polyId : Pi (A : U 0) (x : El A) -> El A := fun (A : U 0) (x : El A) => x
theorem reflThm (n : Nat) : n =[Nat] n := <i> n
FJ
"$feijoa_bin" check --json "$scratch/SurfaceCliSmoke.fj" | python3 -c '
import json, sys
d = json.load(sys.stdin)
assert d["status"] == "ok", d
assert d["modules"] == ["Examples.SurfaceCliSmoke"], d
assert len(d["declarations"]) == 4, d
for decl in d["declarations"]:
    assert decl["assumptions"] == [], decl
'
"$feijoa_bin" check --emit-core "$scratch/SurfaceCliSmoke.fj" > "$scratch/SurfaceCliSmoke_core.txt"
grep -qx 'module Examples.SurfaceCliSmoke' "$scratch/SurfaceCliSmoke_core.txt"
[[ "$(grep -cE '^(def|theorem) ' "$scratch/SurfaceCliSmoke_core.txt")" == 4 ]] \
  || { echo "ERROR: --emit-core must print the four declarations of SurfaceCliSmoke" >&2; exit 1; }

cat > "$scratch/SurfaceBadTacticDef.fj" <<'FJ'
module Examples.SurfaceBadTacticDef
def bad (n : Nat) : Nat := by { exact n }
FJ
cat > "$scratch/SurfaceBadHole.fj" <<'FJ'
module Examples.SurfaceBadHole
def bad (n : Nat) : Nat := ?todo
FJ
set +e
"$feijoa_bin" check --json "$scratch/SurfaceBadTacticDef.fj" 2> "$scratch/surface_tac_def.json" > /dev/null
rc_surface_tac=$?
"$feijoa_bin" check --json "$scratch/SurfaceBadHole.fj" 2> "$scratch/surface_hole.json" > /dev/null
rc_surface_hole=$?
set -e
if [[ "$rc_surface_tac" -ne 1 || "$rc_surface_hole" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for negative CLI checks, got $rc_surface_tac / $rc_surface_hole" >&2
  exit 1
fi
python3 - "$scratch/surface_tac_def.json" "$scratch/surface_hole.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d2 = json.load(f)
assert d2["status"] == "error" and d2["stage"] == "elab" and d2["code"] == "TACTIC_IN_TRANSPARENT_DEF", d2
with open(sys.argv[2]) as f:
    d3 = json.load(f)
assert d3["status"] == "error" and d3["stage"] == "elab" and d3["code"] == "UNSOLVED_HOLE", d3
PY

echo "  -> Testing the ring tactic (#302, #316): the 33 corpus identities, a generic ring, integer coefficients, let-bound names (#427), and eight refusals for their stated reasons"
# Reads lib/.
mkdir -p "$scratch/ring"
"$feijoa_bin" check --root lib examples/surface/RingCorpus.fj > "$scratch/ring/corpus.out"
ring_ok=$(grep -c '^  theorem Surface.RingCorpus\..* (assumptions: \[\])$' "$scratch/ring/corpus.out" || true)
if [[ "$ring_ok" -ne 40 ]]; then
  echo "ERROR: expected 40 theorems of examples/surface/RingCorpus.fj accepted with no assumptions, got $ring_ok" >&2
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
for case in NotIdentity:"different normal forms" CoefCopies:"different normal forms" LetFalse:"different normal forms" CoefNumeral:"different normal forms" NotEquation:"not an equation in the carrier of the given ring (goal: b =[Bool] b)" NotEquationPi:"not an equation in the carrier" NotCommRing:"not a structure 'IsCommutativeRing" NoImport:"needs 'import Hierarchy.RingTactic'"; do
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

echo "  -> Testing the ring tactic on fields (#302): 12 corpus identities, seven refusals for their stated reasons, and a named hole in a hypothesis"
# Reads lib/.
mkdir -p "$scratch/ring"
"$feijoa_bin" check --root lib examples/surface/FieldCorpus.fj > "$scratch/ring/field.out"
field_ok=$(grep -c '^  theorem Surface.FieldCorpus\..* (assumptions: \[\])$' "$scratch/ring/field.out" || true)
if [[ "$field_ok" -ne 12 ]]; then
  echo "ERROR: expected 12 theorems of examples/surface/FieldCorpus.fj accepted with no assumptions, got $field_ok" >&2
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
# An operation may be a name applied to others, as `inv p` is (#658).
printf '%s\nimport Hierarchy.FieldTactic\ntheorem applied (A P : U 0) (plus : P -> A -> A -> A) (mult : A -> A -> A) (z o : A) (neg : A -> A)\n    (inv : P -> A -> A) (F : Pi (p : P) -> @IsDecField.{0} A (plus p) mult z o neg (inv p)) (p : P)\n    (x y : A) (h : y = z -> Empty) : plus p x z = mult (mult x y) (inv p y) :=\n  by { ring (F p), h }\n' "$field_hdr" > "$scratch/ring/FieldApplied.fj"
"$feijoa_bin" check --root lib "$scratch/ring/FieldApplied.fj" > /dev/null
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
for case in FieldMissing:"the inverse of 'b' can cancel only under a hypothesis" FieldWrongAtom:"the inverse of 'd' can cancel only under a hypothesis" FieldWrongZero:"hypothesis 1 has type" FieldWrongCarrier:"hypothesis 2 has type '(c =[Bool] true) -> Empty'" FieldOnRing:"non-zero hypotheses need a structure 'IsDecField" FieldNoImport:"needs 'import Hierarchy.FieldTactic'" FieldSumDenominator:"does not clear denominators"; do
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

echo "  -> Testing ADR-19 instance arguments, stages 1 to 3 (#383, #384, #385): examples/surface/InstanceArgs.fj, seven lib/Hierarchy modules ported to instance binders, methods and declared instances with every core statement unchanged, and the six #398 Lub method lines"
# Reads lib/.
mkdir -p "$scratch/instargs"
"$feijoa_bin" check --root lib examples/surface/InstanceArgs.fj > "$scratch/instargs/example.out"
inst_ok=$(grep -c '^  \(theorem\|def\) Surface.InstanceArgs\..* (assumptions: \[\])$' "$scratch/instargs/example.out" || true)
if [[ "$inst_ok" -ne 13 ]]; then
  echo "ERROR: expected 13 declarations of examples/surface/InstanceArgs.fj accepted with no assumptions, got $inst_ok" >&2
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

echo "  -> Testing the linarith tactic (#324): the 138 corpus goals, a generic ordered field, generated names, passed terms, goals coded as Empty, let-bound names (#427), and thirteen refusals for their stated reasons"
# Reads lib/.
mkdir -p "$scratch/linarith"
"$feijoa_bin" check --root lib examples/surface/LinarithCorpus.fj > "$scratch/linarith/corpus.out"
lin_ok=$(grep -c '^  theorem Surface.LinarithCorpus\..* (assumptions: \[\])$' "$scratch/linarith/corpus.out" || true)
if [[ "$lin_ok" -ne 138 ]]; then
  echo "ERROR: expected 138 theorems of examples/surface/LinarithCorpus.fj accepted with no assumptions, got $lin_ok" >&2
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
# Neither end of this path shows its type, which is what is wrong, so the message gives it.
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (m n : Nat) (h : Path Nat n m) : lt_Q x (plus_Q x one_Q) :=\n  by { linarith isorderedfield_Q, h }\n' "$lin_hdr" > "$scratch/linarith/WrongCarrierVars.fj"
# A goal coded as `Empty` is still refused when it does not follow (before #428 it was refused
# as no goal at all), and the code of another type is not read as `Empty`.
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x y : Q) (h : lt_Q x y) : El (cEmpty 0) :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/CodeFalse.fj"
printf '%s\nimport Hierarchy.LinarithTactic\ntheorem bad (x : Q) (h : lt_Q x x) : El (cUnit 0) :=\n  by { linarith isorderedfield_Q }\n' "$lin_hdr" > "$scratch/linarith/CodeUnit.fj"
for case in NotFollow:"does not follow from the hypotheses by linear arithmetic (goal" NamesFalse:"does not follow from the hypotheses" CoefDenominator:"does not follow from the hypotheses" CoefCopies:"does not follow from the hypotheses" Strict:"only the non-strict 'le t s' does" LetFalse:"does not follow from the hypotheses" NotGoal:"nor 'Empty' (goal: b =[Bool] b)" NotField:"not a structure 'IsOrderedField" NoImport:"needs 'import Hierarchy.LinarithTactic'" BadTerm:"term 1 has type" WrongCarrier:"term 1 has type 'c =[Bool] true'" WrongCarrierVars:"term 1 has type 'n =[Nat] m'" CodeFalse:"does not follow from the hypotheses by linear arithmetic (goal: Empty)" CodeUnit:"nor 'Empty' (goal: Unit)"; do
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

echo "  -> Testing M5.2 implicits, @f, El/code/lift, dual let & scope/face/meta CLI diagnostics"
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

cat > "$scratch/SurfaceBadScope.fj" <<'FJ'
module SurfaceBadScope
def reflN {x : Nat} : Path Nat x x := <i> x
def bad : Pi (x : Nat) -> Path Nat x x :=
  let m : Nat := _ in fun (x : Nat) => (reflN : Path Nat m x)
FJ
cat > "$scratch/SurfaceBadFace.fj" <<'FJ'
module SurfaceBadFace
def reflN {x : Nat} : Path Nat x x := <i> x
def bad : Path Nat zero zero :=
  let m : Nat := _ in
  <i> hcom Nat 0 1 [i = 0 -> _. (reflN : Path Nat m zero) @ i] zero
FJ
cat > "$scratch/SurfaceBadUnsolved.fj" <<'FJ'
module SurfaceBadUnsolved
def ignore {A : U 0} (n : Nat) : Nat := n
def bad : Nat := ignore zero
FJ
set +e
"$feijoa_bin" check --json "$scratch/SurfaceBadScope.fj" 2> "$scratch/surface_scope.json" > /dev/null
rc_scope=$?
"$feijoa_bin" check --json "$scratch/SurfaceBadFace.fj" 2> "$scratch/surface_face.json" > /dev/null
rc_face=$?
"$feijoa_bin" check --json "$scratch/SurfaceBadUnsolved.fj" 2> "$scratch/surface_unsolved.json" > /dev/null
rc_unsolved=$?
set -e
if [[ "$rc_scope" -ne 1 || "$rc_face" -ne 1 || "$rc_unsolved" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for M5.2 scope/face/unsolved CLI negatives, got $rc_scope / $rc_face / $rc_unsolved" >&2
  exit 1
fi
python3 - "$scratch/surface_scope.json" "$scratch/surface_face.json" "$scratch/surface_unsolved.json" <<'PY'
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

echo "  -> Testing M5.3 match, structural recursion, native C extraction & NON_STRUCTURAL_RECURSION"
cat > "$scratch/SurfaceMatchExtract.fj" <<'FJ'
module SurfaceMatchExtract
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
"$feijoa_bin" extract --verify "$scratch/SurfaceMatchExtract.fj" \
  --entry SurfaceMatchExtract.certAdd --output "$scratch/VerifySurfaceCertAdd.lean"
run_lean "$scratch/VerifySurfaceCertAdd.lean"
"$feijoa_bin" extract "$scratch/SurfaceMatchExtract.fj" \
  --entry SurfaceMatchExtract.certAdd --output "$scratch/ExtractedSurfaceCertAdd.lean"
"$feijoa_bin" extract "$scratch/SurfaceMatchExtract.fj" \
  --entry SurfaceMatchExtract.appendNat --output "$scratch/ExtractedSurfaceAppendNat.lean"
"$feijoa_bin" extract examples/NatAdd.fj \
  --entry Examples.NatAdd.add --output "$scratch/ExtractedNatAdd.lean"
(
  cd "$scratch"
  unset LEAN_PATH LEAN_SRC_PATH
  "$toolchain/bin/lean" -c ExtractedSurfaceCertAdd.c ExtractedSurfaceCertAdd.lean
  "$toolchain/bin/leanc" -o extracted_surface_cert_add ExtractedSurfaceCertAdd.c
  "$toolchain/bin/lean" -c ExtractedSurfaceAppendNat.c ExtractedSurfaceAppendNat.lean
  "$toolchain/bin/leanc" -o extracted_surface_append_nat ExtractedSurfaceAppendNat.c
  if [[ "$(./extracted_surface_cert_add '[500000, 1]')" != "500001" || \
        "$(./extracted_surface_append_nat '[[1, 2], [3, 4, 5]]')" != "[1,2,3,4,5]" ]]; then
    echo "ERROR: unexpected M5.3 native extracted outputs" >&2
    exit 1
  fi
)

cat > "$scratch/SurfaceBadRec.fj" <<'FJ'
module SurfaceBadRec
def bad (n : Nat) : Nat := match n with | zero => zero | succ k => bad (succ k) end
FJ
set +e
"$feijoa_bin" check --json "$scratch/SurfaceBadRec.fj" 2> "$scratch/surface_bad_rec.json" > /dev/null
rc_rec=$?
set -e
if [[ "$rc_rec" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for SurfaceBadRec, got $rc_rec" >&2
  exit 1
fi
python3 - "$scratch/surface_bad_rec.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["status"] == "error" and d["stage"] == "elab" and d["code"] == "NON_STRUCTURAL_RECURSION", d
PY

echo "  -> Testing M5.4 batch cubical tactics, HoTT rewrite, --goals human/JSON & UIP rejection"
cat > "$scratch/SurfaceTactics.fj" <<'FJ'
module SurfaceTactics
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
"$feijoa_bin" check --goals "$scratch/SurfaceTactics.fj" > /dev/null

cat > "$scratch/SurfaceGoalsWip.fj" <<'FJ'
module SurfaceGoalsWip
theorem wip1 (n : Nat) : n = n := ?needRefl
theorem wip2 (n : Nat) : n = n := by { induction n; rfl }
FJ
cat > "$scratch/SurfaceBadUip.fj" <<'FJ'
module SurfaceBadUip
theorem uip_bad (p : Path S1 base base) : p = (<i> base) := by { rewrite p; rfl }
FJ
set +e
"$feijoa_bin" check --goals --json "$scratch/SurfaceGoalsWip.fj" > "$scratch/surface_goals.json" 2> /dev/null
rc_goals=$?
"$feijoa_bin" check --json "$scratch/SurfaceGoalsWip.fj" 2> "$scratch/surface_batch_hole.json" > /dev/null
rc_bhole=$?
"$feijoa_bin" check --json "$scratch/SurfaceBadUip.fj" 2> "$scratch/surface_bad_uip.json" > /dev/null
rc_uip=$?
set -e
if [[ "$rc_goals" -ne 1 || "$rc_bhole" -ne 1 || "$rc_uip" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for --goals/batch-hole/UIP-rewrite, got $rc_goals / $rc_bhole / $rc_uip" >&2
  exit 1
fi
python3 - "$scratch/surface_goals.json" "$scratch/surface_batch_hole.json" "$scratch/surface_bad_uip.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    dg = json.load(f)
assert dg["status"] == "goals" and dg["code"] == "UNSOLVED_HOLE" and len(dg["goals"]) == 2, dg
assert dg["goals"][0]["hole"] == "needRefl" and dg["goals"][0]["declaration"] == "SurfaceGoalsWip.wip1", dg
assert dg["goals"][1]["hole"] is None and dg["goals"][1]["declaration"] == "SurfaceGoalsWip.wip2", dg
with open(sys.argv[2]) as f:
    db = json.load(f)
assert db["status"] == "error" and db["stage"] == "elab" and db["code"] == "UNSOLVED_HOLE", db
with open(sys.argv[3]) as f:
    du = json.load(f)
assert du["status"] == "error" and du["stage"] == "elab" and du["code"] == "REWRITE_MOTIVE_ILL_TYPED", du
PY
# Issue #12 (PR #277 review): after `apply foo`, `--goals` reports the goal the next tactic meets.
# `foo (n : Nat) (h : P n)` against `P zero` leaves `n` to a deferred first-order approximation; the goal
# reported is `h : P zero`, and `exact h` closes it (FeijoaTests/Surface/Hygiene.lean §47n, ShN7).
cat > "$scratch/SurfaceGoalOrder.fj" <<'FJ'
module SurfaceGoalOrder
def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end
def P (n : Nat) : U 0 := Path Nat (pred n) zero
def foo (n : Nat) (h : P n) : P n := h
theorem t (h : P zero) : P zero := by { apply foo }
FJ
set +e
"$feijoa_bin" check --goals --json "$scratch/SurfaceGoalOrder.fj" > "$scratch/surface_goal_order.json" 2> /dev/null
rc_order=$?
set -e
if [[ "$rc_order" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for --goals after 'apply foo', got $rc_order" >&2
  exit 1
fi
python3 - "$scratch/surface_goal_order.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    goals = json.load(f)["goals"]
targets = [g["target"] for g in goals]
if targets != ["SurfaceGoalOrder.P zero"]:
    sys.exit(f"ERROR: --goals after 'apply foo' should report one goal 'SurfaceGoalOrder.P zero', got {targets}")
PY

echo "  -> Testing flagship examples/surface/ + lib/Foundations library (12 unified modules incl. Equiv, Hedberg, Hopf, Ω¹(S¹) ≃ ℤ, suspensions, Trunc, UniversePoly, Swan's Id, Set Quotients & Homotopy Pushouts) & native C extraction"
# Reads lib/.
for example in lib/Foundations/Prelude.fj examples/surface/NatList.fj examples/surface/LoopSpace.fj examples/surface/Suspension.fj examples/surface/Truncation.fj examples/surface/UniversePoly.fj examples/surface/Identity.fj lib/Foundations/Equiv.fj examples/surface/Hedberg.fj examples/surface/Hopf.fj examples/surface/Quotient.fj examples/surface/Pushout.fj; do
  "$feijoa_bin" check --root lib --json "$example" > "$scratch/surface_ex.json"
  python3 - "$scratch/surface_ex.json" "$example" <<'PY'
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
    assert d["modules"] == ["Foundations.Prelude", "Surface.LoopSpace"], d["modules"]
    assert "Surface.LoopSpace.loopSpaceEquiv" in names, names
    assert "Surface.LoopSpace.decodeEncode" in names and "Surface.LoopSpace.encodeDecode" in names, names
    assert "Surface.LoopSpace.isSetInt" in names and "Surface.LoopSpace.loop_ne_refl" in names, names
if sys.argv[2].endswith("Suspension.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Surface.Suspension"], d["modules"]
    assert "Surface.Suspension.suspEmptyEquiv" in names and "Surface.Suspension.suspBoolEquiv" in names, names
    assert "Surface.Suspension.surf" in names and "Surface.Suspension.coeSuspNegMerid" in names, names
    assert "Surface.Suspension.suspRefl" in names, names
if sys.argv[2].endswith("Truncation.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Surface.Truncation"], d["modules"]
    assert "Surface.Truncation.isPropTrunc" in names and "Surface.Truncation.truncInd" in names, names
    assert "Surface.Truncation.truncIdemEquiv" in names and "Surface.Truncation.truncEmptyEquiv" in names, names
    assert "Surface.Truncation.surjComp" in names and "Surface.Truncation.coeTruncNegIn" in names, names
    assert "Surface.Truncation.truncReflTac" in names and "Surface.Truncation.certTruncTwo" in names, names
if sys.argv[2].endswith("UniversePoly.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Surface.UniversePoly"], d["modules"]
    assert sum(1 for n in names if n.startswith("Surface.UniversePoly.")) == 18, len(names)
    assert "Foundations.Prelude.ua" in names and "Foundations.Prelude.Lift" in names, names
    assert "Surface.UniversePoly.uaLiftU0" in names and "Surface.UniversePoly.uaSwapU0" in names, names
    assert "Surface.UniversePoly.uaSwapU0Beta" in names and "Surface.UniversePoly.isPropLiftUnitSigma" in names, names
    assert "Surface.UniversePoly.liftUnitEquivUnit" in names, names
    assert "Surface.UniversePoly.certPolyUA" in names and "Surface.UniversePoly.certPolyLiftNat" in names, names
if sys.argv[2].endswith("Identity.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Surface.Identity"], d["modules"]
    assert sum(1 for n in names if n.startswith("Surface.Identity.")) == 55, len(names)
    assert "Surface.Identity.J" in names and "Surface.Identity.J_beta" in names, names
    assert "Surface.Identity.J_beta_S1" in names and "Surface.Identity.J_beta_Susp" in names, names
    assert "Surface.Identity.J_beta_Trunc" in names and "Surface.Identity.J_beta_U" in names, names
    assert "Surface.Identity.idEquivPath" in names and "Surface.Identity.funextId" in names, names
    assert "Surface.Identity.uaId" in names and "Surface.Identity.uaId_beta" in names, names
    assert "Surface.Identity.loop_ne_refl_id" in names, names
    assert "Surface.Identity.certIdAdd" in names and "Surface.Identity.certIdNotByUA" in names, names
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
    assert d["modules"] == ["Foundations.Prelude", "Surface.Hedberg"], d["modules"]
    assert "Surface.Hedberg.isSetOfConstEndo" in names and "Surface.Hedberg.hedberg" in names, names
    assert "Surface.Hedberg.decBool" in names and "Surface.Hedberg.decNat" in names, names
    assert "Surface.Hedberg.decSum" in names and "Surface.Hedberg.decProd" in names, names
    assert "Surface.Hedberg.decList" in names and "Surface.Hedberg.isSetList" in names, names
    assert "Surface.Hedberg.isSetListNat" in names and "Surface.Hedberg.certDecEqNat" in names, names
    assert "Surface.Hedberg.certDecEqListNat" in names, names
if sys.argv[2].endswith("Hopf.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Foundations.Equiv", "Surface.LoopSpace", "Surface.Suspension", "Surface.Hopf"], d["modules"]
    assert "Surface.Hopf.mulS1" in names and "Surface.Hopf.rotEquiv" in names, names
    assert "Surface.Hopf.Hopf" in names and "Surface.Hopf.TotalHopf" in names, names
    assert "Surface.Hopf.hopfTransportMerid" in names and "Surface.Hopf.hopfMonodromy_surfMerid" in names, names
    assert "Surface.Hopf.surfMerid_ne_refl" in names and "Surface.Hopf.hopf_not_const" in names, names
    assert "Surface.Hopf.hopfWinding_eq_pos1" in names and "Surface.Hopf.certHopfWinding" in names, names
if sys.argv[2].endswith("Quotient.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Surface.Quotient"], d["modules"]
    assert "Surface.Quotient.isSetQuot" in names and "Surface.Quotient.quotRecSet" in names, names
    assert "Surface.Quotient.quotIndProp" in names and "Surface.Quotient.quotMap" in names, names
    assert "Surface.Quotient.parityQuotEquivBool" in names and "Surface.Quotient.parityQuot_zero_ne_one" in names, names
    assert "Surface.Quotient.ZQuot" in names and "Surface.Quotient.zAdd_comm" in names, names
    assert "Surface.Quotient.zAdd_assoc" in names and "Surface.Quotient.zAdd_neg_r" in names, names
    assert "Surface.Quotient.zQuotEquivInt" in names and "Surface.Quotient.zQuot_effective" in names, names
    assert "Surface.Quotient.zQuot_zero_ne_one" in names, names
    assert "Surface.Quotient.certQuotParity" in names and "Surface.Quotient.certZQuotDiff" in names, names
if sys.argv[2].endswith("Pushout.fj"):
    names = {decl["name"] for decl in d["declarations"]}
    assert d["modules"] == ["Foundations.Prelude", "Surface.Pushouts"], d["modules"]
    assert "Surface.Pushouts.PushoutTy" in names and "Surface.Pushouts.pushoutRecNondep" in names, names
    assert "Surface.Pushouts.gluePath_forms_eq" in names and "Surface.Pushouts.pushoutSwap" in names, names
    assert "Surface.Pushouts.pushoutToUnit_tac" in names and "Surface.Pushouts.coePushoutDisj_inl_true" in names, names
    assert "Surface.Pushouts.Join" in names and "Surface.Pushouts.Wedge" in names and "Surface.Pushouts.Cofib" in names, names
    assert "Surface.Pushouts.S3" in names and "Surface.Pushouts.s3Glue" in names, names
    assert "Surface.Pushouts.pushoutEmptyEquivSum" in names and "Surface.Pushouts.certPushoutBit" in names, names
    assert "Surface.Pushouts.certPushoutBit_spec" in names and "Surface.Pushouts.openPushoutBit" in names, names
PY
done

# Certified extraction (`--verify` kernel rfl + standalone native C execution)
run_cmds_parallel \
  "'$feijoa_bin' extract --root lib --verify examples/surface/NatList.fj --entry Surface.NatList.certAddComm --output '$scratch/VerifySurfaceCertAddComm.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/NatList.fj --entry Surface.NatList.certAppend --output '$scratch/VerifySurfaceCertAppend.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windDecodePos3 --output '$scratch/VerifySurfacePos3.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windDecodeNeg2 --output '$scratch/VerifySurfaceNeg2.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Suspension.fj --entry Surface.Suspension.certSuspEmptyBit --output '$scratch/VerifySurfaceSuspBit.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Suspension.fj --entry Surface.Suspension.coeSuspEmptyNorth --output '$scratch/VerifySurfaceSuspNorth.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Truncation.fj --entry Surface.Truncation.certTruncBit --output '$scratch/VerifySurfaceTruncBit.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Truncation.fj --entry Surface.Truncation.certTruncTwo --output '$scratch/VerifySurfaceTruncTwo.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/UniversePoly.fj --entry Surface.UniversePoly.certPolyUA --output '$scratch/VerifySurfacePolyUA.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/UniversePoly.fj --entry Surface.UniversePoly.certPolyLiftNat --output '$scratch/VerifySurfacePolyLiftNat.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Identity.fj --entry Surface.Identity.certIdAdd --output '$scratch/VerifySurfaceIdAdd.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Identity.fj --entry Surface.Identity.certIdNotByUA --output '$scratch/VerifySurfaceIdNotByUA.lean'" \
  "'$feijoa_bin' extract --root lib --verify lib/Foundations/Equiv.fj --entry Foundations.Equiv.certCompNeg --output '$scratch/VerifySurfaceCompNeg.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Hedberg.fj --entry Surface.Hedberg.certDecEqNat --output '$scratch/VerifySurfaceDecEqNat.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Hedberg.fj --entry Surface.Hedberg.certDecEqListNat --output '$scratch/VerifySurfaceDecEqListNat.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Hopf.fj --entry Surface.Hopf.certHopfWinding --output '$scratch/VerifySurfaceHopfWind.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Quotient.fj --entry Surface.Quotient.certQuotParity --output '$scratch/VerifySurfaceQuotParity.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Quotient.fj --entry Surface.Quotient.certZQuotDiff --output '$scratch/VerifySurfaceZQuotDiff.lean'" \
  "'$feijoa_bin' extract --root lib --verify examples/surface/Pushout.fj --entry Surface.Pushouts.certPushoutBit --output '$scratch/VerifySurfacePushoutBit.lean'"

verify_lean_parallel \
  "$scratch/VerifySurfaceCertAddComm.lean" \
  "$scratch/VerifySurfaceCertAppend.lean" \
  "$scratch/VerifySurfacePos3.lean" \
  "$scratch/VerifySurfaceNeg2.lean" \
  "$scratch/VerifySurfaceSuspBit.lean" \
  "$scratch/VerifySurfaceSuspNorth.lean" \
  "$scratch/VerifySurfaceTruncBit.lean" \
  "$scratch/VerifySurfaceTruncTwo.lean" \
  "$scratch/VerifySurfacePolyUA.lean" \
  "$scratch/VerifySurfacePolyLiftNat.lean" \
  "$scratch/VerifySurfaceIdAdd.lean" \
  "$scratch/VerifySurfaceIdNotByUA.lean" \
  "$scratch/VerifySurfaceCompNeg.lean" \
  "$scratch/VerifySurfaceDecEqNat.lean" \
  "$scratch/VerifySurfaceDecEqListNat.lean" \
  "$scratch/VerifySurfaceHopfWind.lean" \
  "$scratch/VerifySurfaceQuotParity.lean" \
  "$scratch/VerifySurfaceZQuotDiff.lean" \
  "$scratch/VerifySurfacePushoutBit.lean"

run_cmds_parallel \
  "'$feijoa_bin' extract --root lib examples/surface/NatList.fj --entry Surface.NatList.certAddComm --output '$scratch/SurfaceCertAddComm.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/NatList.fj --entry Surface.NatList.certAppend --output '$scratch/SurfaceCertAppend.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windLoop2 --output '$scratch/SurfaceWindLoop2.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windDecodePos3 --output '$scratch/SurfaceWindPos3.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windDecodeNeg2 --output '$scratch/SurfaceWindNeg2.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Suspension.fj --entry Surface.Suspension.certSuspEmptyBit --output '$scratch/SurfaceSuspBit.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Suspension.fj --entry Surface.Suspension.coeSuspEmptyNorth --output '$scratch/SurfaceSuspNorth.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Suspension.fj --entry Surface.Suspension.coeSuspEmptySouth --output '$scratch/SurfaceSuspSouth.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Truncation.fj --entry Surface.Truncation.certTruncBit --output '$scratch/SurfaceTruncBit.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Truncation.fj --entry Surface.Truncation.certTruncTwo --output '$scratch/SurfaceTruncTwo.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/UniversePoly.fj --entry Surface.UniversePoly.certPolyUA --output '$scratch/SurfacePolyUA.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/UniversePoly.fj --entry Surface.UniversePoly.certPolyLiftNat --output '$scratch/SurfacePolyLiftNat.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Identity.fj --entry Surface.Identity.certIdAdd --output '$scratch/SurfaceIdAdd.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Identity.fj --entry Surface.Identity.certIdNotByUA --output '$scratch/SurfaceIdNotByUA.lean'" \
  "'$feijoa_bin' extract --root lib lib/Foundations/Equiv.fj --entry Foundations.Equiv.certCompNeg --output '$scratch/SurfaceCompNeg.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Hedberg.fj --entry Surface.Hedberg.certDecEqNat --output '$scratch/SurfaceDecEqNat.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Hedberg.fj --entry Surface.Hedberg.certDecEqListNat --output '$scratch/SurfaceDecEqListNat.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Hopf.fj --entry Surface.Hopf.certHopfWinding --output '$scratch/SurfaceHopfWind.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Quotient.fj --entry Surface.Quotient.certQuotParity --output '$scratch/SurfaceQuotParity.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Quotient.fj --entry Surface.Quotient.certZQuotDiff --output '$scratch/SurfaceZQuotDiff.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Pushout.fj --entry Surface.Pushouts.certPushoutBit --output '$scratch/SurfacePushoutBit.lean'"

compile_native_parallel "$scratch" \
  SurfaceCertAddComm:SurfaceCertAddComm.lean \
  SurfaceCertAppend:SurfaceCertAppend.lean \
  SurfaceWindLoop2:SurfaceWindLoop2.lean \
  SurfaceWindPos3:SurfaceWindPos3.lean \
  SurfaceWindNeg2:SurfaceWindNeg2.lean \
  SurfaceSuspBit:SurfaceSuspBit.lean \
  SurfaceSuspNorth:SurfaceSuspNorth.lean \
  SurfaceSuspSouth:SurfaceSuspSouth.lean \
  SurfaceTruncBit:SurfaceTruncBit.lean \
  SurfaceTruncTwo:SurfaceTruncTwo.lean \
  SurfacePolyUA:SurfacePolyUA.lean \
  SurfacePolyLiftNat:SurfacePolyLiftNat.lean \
  SurfaceIdAdd:SurfaceIdAdd.lean \
  SurfaceIdNotByUA:SurfaceIdNotByUA.lean \
  SurfaceCompNeg:SurfaceCompNeg.lean \
  SurfaceDecEqNat:SurfaceDecEqNat.lean \
  SurfaceDecEqListNat:SurfaceDecEqListNat.lean \
  SurfaceHopfWind:SurfaceHopfWind.lean \
  SurfaceQuotParity:SurfaceQuotParity.lean \
  SurfaceZQuotDiff:SurfaceZQuotDiff.lean \
  SurfacePushoutBit:SurfacePushoutBit.lean
(
  cd "$scratch"
  out_add="$(./SurfaceCertAddComm '[500000, 1]')"
  out_app="$(./SurfaceCertAppend '[[1, 2, 3], [4, 5]]')"
  out_l2="$(./SurfaceWindLoop2 '[]')"
  out_p3="$(./SurfaceWindPos3 '[]')"
  out_n2="$(./SurfaceWindNeg2 '[]')"
  out_sb_t="$(./SurfaceSuspBit '[true]')"
  out_sb_f="$(./SurfaceSuspBit '[false]')"
  out_sn="$(./SurfaceSuspNorth '[]')"
  out_ss="$(./SurfaceSuspSouth '[]')"
  out_tb_t="$(./SurfaceTruncBit '[true]')"
  out_tb_f="$(./SurfaceTruncBit '[false]')"
  out_t2="$(./SurfaceTruncTwo '[]')"
  out_pua_t="$(./SurfacePolyUA '[true]')"
  out_pua_f="$(./SurfacePolyUA '[false]')"
  out_plift="$(./SurfacePolyLiftNat '[500000]')"
  out_id_add="$(./SurfaceIdAdd '[500000, 1]')"
  out_id_not_t="$(./SurfaceIdNotByUA '[true]')"
  out_id_not_f="$(./SurfaceIdNotByUA '[false]')"
  out_cn_t="$(./SurfaceCompNeg '[true]')"
  out_cn_f="$(./SurfaceCompNeg '[false]')"
  out_dn_t="$(./SurfaceDecEqNat '[42, 42]')"
  out_dn_f="$(./SurfaceDecEqNat '[42, 43]')"
  out_dl_t="$(./SurfaceDecEqListNat '[[1, 2, 3], [1, 2, 3]]')"
  out_dl_f="$(./SurfaceDecEqListNat '[[1, 2, 3], [1, 2, 4]]')"
  out_hw="$(./SurfaceHopfWind '[]')"
  out_qp_0="$(./SurfaceQuotParity '[0]')"
  out_qp_1="$(./SurfaceQuotParity '[1]')"
  out_qp_42="$(./SurfaceQuotParity '[42]')"
  out_zd_0="$(./SurfaceZQuotDiff '[0, 0]')"
  out_zd_pos="$(./SurfaceZQuotDiff '[5, 2]')"
  out_zd_neg="$(./SurfaceZQuotDiff '[2, 7]')"
  out_pb_t="$(./SurfacePushoutBit '[true]')"
  out_pb_f="$(./SurfacePushoutBit '[false]')"
  if [[ "$out_add" != "500001" || "$out_app" != "[1,2,3,4,5]" || "$out_l2" != '{"inl":2}' || "$out_p3" != '{"inl":3}' || "$out_n2" != '{"inr":1}' || "$out_sb_t" != "true" || "$out_sb_f" != "false" || "$out_sn" != "true" || "$out_ss" != "false" || "$out_tb_t" != "true" || "$out_tb_f" != "false" || "$out_t2" != "2" || "$out_pua_t" != "false" || "$out_pua_f" != "true" || "$out_plift" != "500000" || "$out_id_add" != "500001" || "$out_id_not_t" != "false" || "$out_id_not_f" != "true" || "$out_cn_t" != "true" || "$out_cn_f" != "false" || "$out_dn_t" != "true" || "$out_dn_f" != "false" || "$out_dl_t" != "true" || "$out_dl_f" != "false" || "$out_hw" != '{"inl":1}' || "$out_qp_0" != "true" || "$out_qp_1" != "false" || "$out_qp_42" != "true" || "$out_zd_0" != "0" || "$out_zd_pos" != "3" || "$out_zd_neg" != "5" || "$out_pb_t" != "false" || "$out_pb_f" != "true" ]]; then
    echo "ERROR: native outputs mismatch: add=$out_add app=$out_app l2=$out_l2 p3=$out_p3 n2=$out_n2 sb=$out_sb_t/$out_sb_f sn=$out_sn ss=$out_ss tb=$out_tb_t/$out_tb_f t2=$out_t2 pua=$out_pua_t/$out_pua_f plift=$out_plift id_add=$out_id_add id_not=$out_id_not_t/$out_id_not_f cn=$out_cn_t/$out_cn_f dn=$out_dn_t/$out_dn_f dl=$out_dl_t/$out_dl_f hw=$out_hw qp=$out_qp_0/$out_qp_1/$out_qp_42 zd=$out_zd_0/$out_zd_pos/$out_zd_neg pb=$out_pb_t/$out_pb_f" >&2
    exit 1
  fi
)

# A value of type `Unit` is not computed, so a program may take it from an open `Trunc`.
got_unit=$("$feijoa_bin" extract --root lib examples/surface/Truncation.fj --entry Surface.Truncation.openTruncUnit --run '[3]' 2>&1) || true
[[ "$got_unit" == null ]] || { echo "ERROR: Surface.Truncation.openTruncUnit on 3 must be null, got: $got_unit" >&2; exit 1; }

# Negative extraction check: open `S1`, suspension, `Trunc`, `Id`, `Quot` & `Pushout` rejected with LIVE_CUBICAL_OP
set +e
"$feijoa_bin" extract --root lib --json examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windRoundTrip --output "$scratch/unused.lean" 2> "$scratch/surface_live_s1.json" > /dev/null
rc_live=$?
"$feijoa_bin" extract --root lib --json examples/surface/Suspension.fj --entry Surface.Suspension.openSuspBit --output "$scratch/unused2.lean" 2> "$scratch/surface_live_susp.json" > /dev/null
rc_live_susp=$?
"$feijoa_bin" extract --root lib --json examples/surface/Truncation.fj --entry Surface.Truncation.openTruncBit --output "$scratch/unused3.lean" 2> "$scratch/surface_live_trunc.json" > /dev/null
rc_live_trunc=$?
"$feijoa_bin" extract --root lib --json examples/surface/Identity.fj --entry Surface.Identity.openIdUse --output "$scratch/unused4.lean" 2> "$scratch/surface_live_id.json" > /dev/null
rc_live_id=$?
"$feijoa_bin" extract --root lib --json examples/surface/Quotient.fj --entry Surface.Quotient.openQuotParity --output "$scratch/unused5.lean" 2> "$scratch/surface_live_quot.json" > /dev/null
rc_live_quot=$?
"$feijoa_bin" extract --root lib --json examples/surface/Pushout.fj --entry Surface.Pushouts.openPushoutBit --output "$scratch/unused6.lean" 2> "$scratch/surface_live_pushout.json" > /dev/null
rc_live_pushout=$?
set -e
if [[ "$rc_live" -ne 1 || "$rc_live_susp" -ne 1 || "$rc_live_trunc" -ne 1 || "$rc_live_id" -ne 1 || "$rc_live_quot" -ne 1 || "$rc_live_pushout" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for LIVE_CUBICAL_OP checks, got $rc_live / $rc_live_susp / $rc_live_trunc / $rc_live_id / $rc_live_quot / $rc_live_pushout" >&2
  exit 1
fi
python3 - "$scratch/surface_live_s1.json" "$scratch/surface_live_susp.json" "$scratch/surface_live_trunc.json" "$scratch/surface_live_id.json" "$scratch/surface_live_quot.json" "$scratch/surface_live_pushout.json" <<'PY'
import json, sys
for p in sys.argv[1:]:
    with open(p) as f:
        d = json.load(f)
    assert d["status"] == "error" and d["stage"] == "extract" and d["code"] == "LIVE_CUBICAL_OP", (p, d)
PY

# #290: a type-level LIVE_CUBICAL_OP (empty chain) says the type is not F2, not an empty "via "; a term-level one keeps its chain
set +e
"$feijoa_bin" extract --root lib --json examples/surface/Quotient.fj --entry Surface.Quotient.boolToParityQuot --output "$scratch/unused7.lean" 2> "$scratch/surface_live_quot_ty.json" > /dev/null
rc_live_quot_ty=$?
set -e
if [[ "$rc_live_quot_ty" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for type-level LIVE_CUBICAL_OP, got $rc_live_quot_ty" >&2
  exit 1
fi
python3 - "$scratch/surface_live_quot_ty.json" "$scratch/surface_live_quot.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["code"] == "LIVE_CUBICAL_OP", d
assert d["message"] == "cannot extract 'Surface.Quotient.boolToParityQuot': live unreduced cubical type: a type it must erase is not an F2 type", d
with open(sys.argv[2]) as f:
    d = json.load(f)
assert d["message"] == "cannot extract 'Surface.Quotient.openQuotParity': live unreduced cubical operation via Surface.Quotient.openQuotParity", d
PY

# Negative `M6.4` `Trunc`, `M10.2` `Quot` & `M10.4b` `Pushout` CLI diagnostics (`NOT_TRUNC`, `NOT_QUOT`, `NOT_PUSHOUT` & `PATH_BOUNDARY_MISMATCH`)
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
"$feijoa_bin" check --json "$scratch/BadNotTrunc.fj" 2> "$scratch/bad_not_trunc.json" > /dev/null
rc_nt=$?
"$feijoa_bin" check --json "$scratch/BadTruncBdry.fj" 2> "$scratch/bad_trunc_bdry.json" > /dev/null
rc_tb=$?
set -e
if [[ "$rc_nt" -ne 1 || "$rc_tb" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for Trunc negative CLI diagnostics, got $rc_nt / $rc_tb" >&2
  exit 1
fi
python3 - "$scratch/bad_not_trunc.json" "$scratch/bad_trunc_bdry.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d1 = json.load(f)
assert d1["status"] == "error" and d1["stage"] == "elab" and d1["code"] == "NOT_TRUNC", d1
with open(sys.argv[2]) as f:
    d2 = json.load(f)
assert d2["status"] == "error" and d2["stage"] == "kernel" and d2["code"] == "PATH_BOUNDARY_MISMATCH", d2
PY

# Negative `M6.9` `F5b` universe-polymorphism CLI diagnostics (and polymorphic extraction rejection)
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
"$feijoa_bin" check --json "$scratch/BadDupLvl.fj" 2> "$scratch/bad_dup_lvl_surface.json" > /dev/null
rc_dl2=$?
"$feijoa_bin" check --json "$scratch/BadUnknownLvl.fj" 2> "$scratch/bad_unk_lvl_surface.json" > /dev/null
rc_uk2=$?
"$feijoa_bin" check --json "$scratch/BadArityLvl.fj" 2> "$scratch/bad_ar_lvl_surface.json" > /dev/null
rc_ar2=$?
"$feijoa_bin" extract --root lib --json lib/Foundations/Prelude.fj --entry Foundations.Prelude.liftOut --output "$scratch/unused_poly.lean" 2> "$scratch/bad_poly_ext.json" > /dev/null
rc_pe=$?
set -e
if [[ "$rc_ul" -ne 1 || "$rc_dl2" -ne 1 || "$rc_uk2" -ne 1 || "$rc_ar2" -ne 1 || "$rc_pe" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for F5b negative CLI diagnostics, got $rc_ul / $rc_dl2 / $rc_uk2 / $rc_ar2 / $rc_pe" >&2
  exit 1
fi
python3 - \
  "$scratch/bad_unsolved_lvl.json" \
  "$scratch/bad_dup_lvl_surface.json" \
  "$scratch/bad_unk_lvl_surface.json" \
  "$scratch/bad_ar_lvl_surface.json" \
  "$scratch/bad_poly_ext.json" <<'PY'
import json, sys
expected = [
    ("elab", "UNSOLVED_LEVEL_META"),
    ("elab", "DUPLICATE_LEVEL_PARAM"),
    ("elab", "UNKNOWN_LEVEL_VAR"),
    ("elab", "LEVEL_ARITY_MISMATCH"),
    ("extract", "NON_DATA_EXPORT_TYPE"),
]
for path, (stage, code) in zip(sys.argv[1:], expected):
    with open(path) as f:
        d = json.load(f)
    assert d["status"] == "error" and d["stage"] == stage and d["code"] == code, (path, stage, code, d)
PY

# Negative `M6.14` `F5c` Swan's `Id` CLI diagnostics (`NOT_ID` & `BAD_ID_CONSTANT`)
cat > "$scratch/BadNotId.fj" <<'FJ'
module BadNotId
def bad : Nat := idIn [0 = 0] (<i> zero)
FJ
cat > "$scratch/BadIdConst.fj" <<'FJ'
module BadIdConst
def bad : Id S1 base base := idIn [0 = 0] (<i> loop i)
FJ
set +e
"$feijoa_bin" check --json "$scratch/BadNotId.fj" 2> "$scratch/bad_not_id_surface.json" > /dev/null
rc_ni2=$?
"$feijoa_bin" check --json "$scratch/BadIdConst.fj" 2> "$scratch/bad_id_const_surface.json" > /dev/null
rc_ic2=$?
set -e
if [[ "$rc_ni2" -ne 1 || "$rc_ic2" -ne 1 ]]; then
  echo "ERROR: expected exit 1 for F5c negative CLI diagnostics, got $rc_ni2 / $rc_ic2" >&2
  exit 1
fi
python3 - \
  "$scratch/bad_not_id_surface.json" \
  "$scratch/bad_id_const_surface.json" <<'PY'
import json, sys
expected = [
    ("elab", "NOT_ID"),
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
  "emit_core_json|check --emit-core --json examples/NatAdd.fj" \
  "emit_core_goals|check --emit-core --goals --json examples/NatAdd.fj" \
  "removed_v1_strict|check --v1-strict --json examples/NatAdd.fj" \
  "removed_emit_v1|check --emit-v1 examples/NatAdd.fj --json" \
  "removed_emit_v1_dir|check --emit-v1-dir /tmp examples/NatAdd.fj --json" \
  "removed_cache_dir|check --cache-dir /tmp --json examples/NatAdd.fj" \
  "removed_cache_gc|cache gc --json"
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
# Reads lib/.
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

echo "  -> Testing M7.5 end-to-end stdio JSON-RPC 'feijoa lsp' server & negative protocol controls"
# Reads lib/.
set +e
"$feijoa_bin" lsp --unknown-flag > /dev/null 2>&1
rc_lsp_bad=$?
set -e
if [[ "$rc_lsp_bad" -ne 2 ]]; then
  echo "ERROR: expected exit 2 for 'feijoa lsp --unknown-flag', got $rc_lsp_bad" >&2
  exit 1
fi

python3 - "$(pwd)/.bazel/bin/bin/feijoa" "$(pwd)/examples/surface" "$scratch" <<'PY'
import json
import os
import subprocess
import sys

feijoa_bin, surface_root, scratch = sys.argv[1], sys.argv[2], sys.argv[3]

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
    [feijoa_bin, "lsp", "--root", surface_root, "--root", os.path.join(surface_root, "..", "..", "lib")],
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
    "params": {"rootUri": "file://" + os.path.abspath(surface_root)}
})
r_init = recv_msg(proc)
caps = r_init["result"]["capabilities"]
assert caps["textDocumentSync"] == 1 and caps["feijoaGoalsProvider"] is True, r_init
# ADR-26: no text-editor capability is advertised.
for cap in ("hoverProvider", "definitionProvider", "completionProvider", "documentSymbolProvider"):
    assert cap not in caps, (cap, r_init)
assert r_init["result"]["serverInfo"]["name"] == "feijoa", r_init
send_msg(proc, {"jsonrpc": "2.0", "method": "initialized", "params": {}})

# 4. didOpen real examples/surface/LoopSpace.fj -> 0 diagnostics
loop_path = os.path.abspath(os.path.join(surface_root, "LoopSpace.fj"))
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
# Reads lib/.
ctl_sock="$scratch/test-feijoa-lsp.sock"
# 1. Persistent warm CLI daemon over isolated scratch socket: cold check -> warm speculative try -> goals -> stop
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json check examples/surface/LoopSpace.fj > "$scratch/ctl_check1.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json try examples/surface/LoopSpace.fj \
  --append 'theorem ctlDraft (n : Nat) : Path Nat n n := <i> ?hCtl' > "$scratch/ctl_try_hole.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json try examples/surface/LoopSpace.fj \
  --append 'theorem ctlDraft : windLoop2 = int2 := <i> int2' > "$scratch/ctl_try_ok.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json goals examples/surface/LoopSpace.fj > "$scratch/ctl_goals.json"
# ADR-26: the editor subcommands are gone (argparse exits 2 on an unknown subcommand).
for gone in hover def symbols complete; do
  set +e
  python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib "$gone" examples/surface/LoopSpace.fj 1 1 > /dev/null 2>&1
  rc_gone=$?
  set -e
  if [[ "$rc_gone" -ne 2 ]]; then
    echo "ERROR: feijoa-lsp-ctl.py still accepts the editor subcommand '$gone' (exit $rc_gone)" >&2
    exit 1
  fi
done
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json status > "$scratch/ctl_status.json"
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json stop > "$scratch/ctl_stop.json"

# Negative control: missing file exits non-zero cleanly (exit 2)
set +e
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json check "$scratch/no_such_file.fj" > /dev/null 2>&1
rc_ctl_missing=$?
set -e
if [[ "$rc_ctl_missing" -ne 2 ]]; then
  echo "ERROR: expected exit 2 for missing file in feijoa-lsp-ctl.py, got $rc_ctl_missing" >&2
  exit 1
fi
python3 tools/feijoa-lsp-ctl.py --socket "$ctl_sock" --root examples/surface --root lib --json stop > /dev/null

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
python3 - "$(pwd)/tools/feijoa-mcp.py" "$(pwd)/examples/surface" <<'PY'
import json, os, subprocess, sys

mcp_script, surface_root = sys.argv[1], sys.argv[2]
proc = subprocess.Popen(
    [sys.executable, mcp_script, "--root", surface_root, "--root", os.path.join(surface_root, "..", "..", "lib")],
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
    [sys.executable, mcp_script, "--root", surface_root, "--root", os.path.join(surface_root, "..", "..", "lib")],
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

echo "  -> Testing M10.0n numeric literals: a literal extracts to IRExpr.nLit and runs natively with host Nat"
# Reads lib/.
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
python3 - "$scratch" ".bazel/bin/bin/feijoa" <<'PY'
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

echo "  -> Testing M10.3 named structures (examples/surface/Algebra.fj: check, --emit-core-dir, --verify rfl, native C)"
# Reads lib/.
"$feijoa_bin" check --root lib examples/surface/Algebra.fj > /dev/null
mkdir -p "$scratch/alg_core"
"$feijoa_bin" check --emit-core-dir "$scratch/alg_core" --root lib examples/surface/Algebra.fj > /dev/null
[[ -s "$scratch/alg_core/Surface/Algebra.fj" ]] || { echo "ERROR: --emit-core-dir wrote no Surface/Algebra.fj" >&2; exit 1; }
"$feijoa_bin" extract --root lib --verify examples/surface/Algebra.fj --entry Surface.Algebra.certMonoidPow --output "$scratch/VerifyAlgPow.lean"
"$feijoa_bin" extract --root lib --verify examples/surface/Algebra.fj --entry Surface.Algebra.certMonoidMul --output "$scratch/VerifyAlgMul.lean"
verify_lean_parallel "$scratch/VerifyAlgPow.lean" "$scratch/VerifyAlgMul.lean"
"$feijoa_bin" extract --root lib examples/surface/Algebra.fj --entry Surface.Algebra.certMonoidPow --output "$scratch/AlgPow.lean"
"$feijoa_bin" extract --root lib examples/surface/Algebra.fj --entry Surface.Algebra.certMonoidMul --output "$scratch/AlgMul.lean"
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

echo "  -> Native extraction of lib/ integer and rational arithmetic agrees with the checker (examples/surface/ExtractNumbers.fj)"
# Reads lib/.
# The samples are the source's `<stem>_sample[_<suffix>]` theorems, `Path T (<stem>_e args) value`,
# which the checker accepts only if it evaluates `<stem>_e args` to `value`; each must check with no
# assumptions, and each `_e` entry needs at least one. They are read as rows
# `entry|JSON input|JSON output` for the extracted programs.
num_fj=examples/surface/ExtractNumbers.fj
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
  num_cmds+=("'$feijoa_bin' extract --root lib '$num_fj' --entry Surface.ExtractNumbers.$entry --output '$scratch/Num_$entry.lean'")
  num_bins+=("num_$entry:Num_$entry.lean")
  num_cmds+=("'$feijoa_bin' extract --root lib --verify '$num_fj' --entry Surface.ExtractNumbers.$entry --output '$scratch/VerifyNum_$entry.lean'")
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

echo "  -> A program can branch on the library's decision of leq (ADR-35, #648)"
# Reads lib/.
cat > "$scratch/LeqDec.fj" <<'FJ'
module LeqDec
import Foundations.Prelude
import Foundations.Naturals
def small (a b : Nat) : Bool := match nat_leq_dec a b with | inl _ => true | inr _ => false end
def sub_leq (m n : Nat) : leq m n -> Nat :=
  match m return (k. leq k n -> Nat) with
  | zero => fun _ => n
  | succ k => match n return (j. leq (succ k) j -> Nat) with | zero => fun q => emptyRec _ q | succ j => fun q => sub_leq k j q end
  end
def diff (a b : Nat) : Sum Nat Unit := match nat_leq_dec a b with | inl p => inl (sub_leq a b p) | inr _ => inr tt end
def order (a b : Nat) : Nat * Nat := match leq_dichotomy a b with | inl _ => (a, b) | inr _ => (b, a) end
FJ
for row in 'small|[3,5]|true' 'small|[5,3]|false' 'diff|[3,5]|{"inl":2}' 'diff|[5,3]|{"inr":null}' 'order|[7,2]|[2,7]'; do
  IFS='|' read -r entry input want <<< "$row"
  got=$("$feijoa_bin" extract --root lib "$scratch/LeqDec.fj" --entry "LeqDec.$entry" --run "$input" 2>&1) || true
  [[ "$got" == "$want" ]] || { echo "ERROR: LeqDec.$entry on $input must be $want, got $got" >&2; exit 1; }
done

echo "  -> The gcd and prime_above of examples/surface/Primes.fj, whose specifications are proved over lib/, run natively and under --run"
# Reads lib/.
run_cmds_parallel \
  "'$feijoa_bin' extract --root lib examples/surface/Primes.fj --entry Surface.Primes.gcd --output '$scratch/primes_gcd.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/Primes.fj --entry Surface.Primes.prime_above --output '$scratch/primes_prime_above.lean'"
compile_native_parallel "$scratch" primes_gcd:primes_gcd.lean primes_prime_above:primes_prime_above.lean
# 8! + 1 = 40321 = 61 * 661 and 5! + 1 = 121 = 11 * 11, so the results are not the next primes, 11 and 7.
for row in 'gcd|[1071,462]|21' 'gcd|[0,7]|7' 'prime_above|[0]|2' 'prime_above|[5]|11' 'prime_above|[8]|61'; do
  entry=${row%%|*}; rest=${row#*|}; input=${rest%%|*}; expected=${rest#*|}
  got="$("$scratch/primes_$entry" "$input") $("$feijoa_bin" extract --root lib examples/surface/Primes.fj --entry "Surface.Primes.$entry" --run "$input")"
  if [[ "$got" != "$expected $expected" ]]; then
    echo "ERROR: $entry on $input gave '$got' (native, --run); expected $expected" >&2
    exit 1
  fi
done
# The library's own prime_gt is refused, which is why the example has a program of its own.
if got="$("$feijoa_bin" extract --root lib lib/Combinatorics/InfinitePrimes.fj --entry Combinatorics.InfinitePrimes.prime_gt --output "$scratch/primes_prime_gt.lean" 2>&1)" ||
  [[ "$got" != *"error[extract/LIVE_CUBICAL_OP] [Combinatorics.InfinitePrimes.prime_gt]"* ]]; then
  echo "ERROR: expected extraction of prime_gt to fail with LIVE_CUBICAL_OP, got: $got" >&2
  exit 1
fi

echo "  -> The digits of the root of 2 and of rationals from cuts of lib/ (#543)"
# Reads lib/.
"$feijoa_bin" extract --root lib examples/surface/SqrtTwo.fj --entry Surface.SqrtTwo.sqrt2_digits --output "$scratch/digits_sqrt2.lean" > /dev/null
"$feijoa_bin" extract --root lib examples/surface/Digits.fj --entry Surface.Digits.ratio_digits --output "$scratch/digits_ratio.lean" > /dev/null
compile_native_parallel "$scratch" digits_sqrt2:digits_sqrt2.lean digits_ratio:digits_ratio.lean
# The last two would need memory for 2 * 10^8 and for 2 * 10^200 functions without the specialization of
# #568. The hundred decimals are those of the integer square root of 2 * 10^200.
digits100=$(python3 -c 'from math import isqrt; print(isqrt(2 * 10**200))')
for row in '[0]|1' '[1]|14' '[2]|141' '[3]|1414' '[4]|14142' "[100]|$digits100"; do
  got="$("$scratch/digits_sqrt2" "${row%%|*}")"
  if [[ "$got" != "${row#*|}" ]]; then
    echo "ERROR: native sqrt2_digits on ${row%%|*} gave '$got'; expected ${row#*|}" >&2
    exit 1
  fi
done
# Its program has an `if` on a boolean computed by cases on a `Sum`, which Lean once refused (#562).
# 7/4 gives 174: the digits are right to within 2 units in the last place, and 1.74 < 7/4 < 1.76.
for row in '[22,6,3,2]|314' '[7,3,1,2]|174'; do
  got="$("$scratch/digits_ratio" "${row%%|*}") $("$feijoa_bin" extract --root lib examples/surface/Digits.fj --entry Surface.Digits.ratio_digits --run "${row%%|*}")"
  if [[ "$got" != "${row#*|} ${row#*|}" ]]; then
    echo "ERROR: ratio_digits on ${row%%|*} gave '$got' (native, --run); expected ${row#*|}" >&2
    exit 1
  fi
done

echo "  -> The arithmetic of lib/ runs on large numbers (#568, #586)"
# Reads lib/.
run_cmds_parallel \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.mul_sub --output '$scratch/big_mul_sub.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.same --output '$scratch/big_same.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.least --output '$scratch/big_least.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.quotient --output '$scratch/big_quotient.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.remainder --output '$scratch/big_remainder.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.common_divisor --output '$scratch/big_common_divisor.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.power --output '$scratch/big_power.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.scaled_power --output '$scratch/big_scaled_power.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/BigNumbers.fj --entry Surface.BigNumbers.power_of_power --output '$scratch/big_power_of_power.lean'"
compile_native_parallel "$scratch" big_mul_sub:big_mul_sub.lean big_same:big_same.lean big_least:big_least.lean big_quotient:big_quotient.lean \
  big_remainder:big_remainder.lean big_common_divisor:big_common_divisor.lean big_power:big_power.lean \
  big_scaled_power:big_scaled_power.lean big_power_of_power:big_power_of_power.lean
# Each runs in 4 GB of address space, most of which a native program reserves when it starts, and within 60 s.
# By counting, each row with a number near 10^20 would take at least 10^19 steps, and `least` on 10^8 and 3
# would build 10^8 functions if it ran from the bottom up.
for row in 'mul_sub|[100000000000000000000,100000000000000000000,1]|9999999999999999999999999999999999999999' \
  'mul_sub|[2,3,10]|0' 'same|[100000000000000000000,100000000000000000000]|true' 'same|[100000000000000000000,3]|false' \
  'least|[100000000000000000000,100000000000000000001]|100000000000000000000' 'least|[100000000,3]|3' 'least|[3,100000000]|3' 'quotient|[100000000000000000000,7]|14285714285714285714' \
  'quotient|[7,0]|0' 'quotient|[20,7]|2' 'quotient|[21,7]|3' 'quotient|[6,7]|0' 'quotient|[7,1]|7' \
  'remainder|[100000000000000000000,7]|2' 'remainder|[7,0]|7' 'remainder|[20,7]|6' 'remainder|[21,7]|0' 'remainder|[6,7]|6' 'remainder|[7,1]|0' \
  'common_divisor|[123456789012345678901234567890,98765432109876543210]|90' 'common_divisor|[0,5]|5' 'common_divisor|[5,0]|5' \
  'power|[1,100000000000000000000]|1' 'power|[0,0]|1' 'power|[0,100000000000000000000]|0' 'power|[7,3]|343' \
  'scaled_power|[2,100000000000000000000,0]|0' 'scaled_power|[1,4294967296,5]|5' 'scaled_power|[2,3,5]|40' \
  'power_of_power|[100000000000000000000,0]|1' 'power_of_power|[3,2]|64'; do
  entry=${row%%|*}; rest=${row#*|}; input=${rest%%|*}; expected=${rest#*|}
  got="$(ulimit -v 4000000; timeout 60 "$scratch/big_$entry" "$input")" || got="exit $?"
  if [[ "$got" != "$expected" ]]; then
    echo "ERROR: native $entry on $input gave '$got'; expected $expected" >&2
    exit 1
  fi
done
# Powers, and reading and printing a number of 477,122 digits, take well under a second in all. Printing it one
# digit at a time takes over a minute, and so does reading it, which the second program does.
python3 - "$scratch" <<'PY'
import subprocess, sys

scratch = sys.argv[1]
sys.set_int_max_str_digits(0)
big = str(3 ** 1000000)
for entry, args, expected in (
    ("power", "[3,1000000]", big),
    ("mul_sub", f"[{big},1,1]", big[:-1] + str(int(big[-1]) - 1)),
):
    r = subprocess.run([f"{scratch}/big_{entry}"], input=args, capture_output=True, text=True, timeout=20)
    if r.stdout.strip() != expected:
        sys.exit(f"ERROR: native {entry} on a number of {len(big)} digits gave exit {r.returncode}, "
                 f"{len(r.stdout)} characters: {r.stderr[:200]}")
PY

echo "  -> A slow value is computed once where its use can run many times (#593)"
# Reads lib/.
mkdir -p "$scratch/let_once"
cat > "$scratch/let_once/LetOnce.fj" <<'FJ'
module LetOnce
import Foundations.Prelude
import Foundations.Naturals

-- n steps of work that the extractor has no shortcut for
def burn (n : Nat) : Nat :=
  match n with | zero => 1 | succ k => nat_mod (add (mul 3 (burn k)) k) 1000003 end
def apply_all (f : Nat -> Nat) (m : Nat) : Nat :=
  match m with | zero => 0 | succ k => nat_mod (add (f k) (apply_all f k)) 1000003 end

def in_function (b m : Nat) : Nat := let y := burn b in apply_all (fun (a : Nat) => add a y) m
-- the function hides a name of the value
def hidden (a m : Nat) : Nat := let y := burn a in apply_all (fun (a : Nat) => add a y) m
def returned (b : Nat) : Nat -> Nat := let y := burn b in fun (a : Nat) => add a y
def returned_used (b m : Nat) : Nat := let f := returned b in apply_all f m
def in_step (b m : Nat) : Nat :=
  let y := burn b in
  match m with | zero => 0 | succ k => nat_mod (add (add k y) (in_step b k)) 1000003 end
-- One part of a returned pair: the value is bound by a `let`, or is an argument of the call.
def pair_second (b m : Nat) : Nat * Nat := let y := burn b in (m, apply_all (fun (a : Nat) => add a y) m)
def let_part (b m : Nat) : Nat := snd (pair_second b m)
def pair_of (y m : Nat) : Nat * Nat := (m, apply_all (fun (a : Nat) => add a y) m)
def call_part (b m : Nat) : Nat := snd (pair_of (burn b) m)
-- The first part of a pair uses the value too.
def pair_first (b m : Nat) : Nat * Nat := let y := burn b in (apply_all (fun (a : Nat) => add a y) m, y)
def first_part (b m : Nat) : Nat := fst (pair_first b m)
FJ
# Each takes well under a second, and about a minute if the value is computed again at each of the 400 uses.
python3 - "$feijoa_bin" "$scratch/let_once/LetOnce.fj" <<'PY'
import subprocess, sys

b, m, p, y, total = 200000, 400, 1000003, 1, 0
for k in range(b):
    y = (3 * y + k) % p
for k in range(m):
    total = (k + y + total) % p
for entry in ("in_function", "hidden", "returned_used", "in_step", "let_part", "call_part", "first_part"):
    r = subprocess.run([sys.argv[1], "extract", "--root", "lib", "--timeout-ms", "15000", sys.argv[2],
                        "--entry", f"LetOnce.{entry}", "--run", f"[{b},{m}]"], capture_output=True, text=True)
    if r.stdout.strip() != str(total):
        sys.exit(f"ERROR: {entry} gave exit {r.returncode}, '{r.stdout[:80]}' {r.stderr[:200]}; expected {total}")
PY

echo "  -> Recursions over lists stop where the step needs no more, and a part of a returned pair compiles (#591, #592, #599)"
# Reads lib/.
run_cmds_parallel \
  "'$feijoa_bin' extract --root lib examples/surface/ListRecursion.fj --entry Surface.ListRecursion.merged --output '$scratch/rec_merged.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/ListRecursion.fj --entry Surface.ListRecursion.merged_picked --output '$scratch/rec_merged_picked.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/ListRecursion.fj --entry Surface.ListRecursion.union --output '$scratch/rec_union.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/ListRecursion.fj --entry Surface.ListRecursion.first --output '$scratch/rec_first.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/ListRecursion.fj --entry Surface.ListRecursion.last_multiple --output '$scratch/rec_last_multiple.lean'" \
  "'$feijoa_bin' extract --root lib examples/surface/ListRecursion.fj --entry Surface.ListRecursion.passed_multiple --output '$scratch/rec_passed_multiple.lean'"
compile_native_parallel "$scratch" rec_merged:rec_merged.lean \
  rec_merged_picked:rec_merged_picked.lean rec_union:rec_union.lean \
  rec_first:rec_first.lean rec_last_multiple:rec_last_multiple.lean \
  rec_passed_multiple:rec_passed_multiple.lean
# A merge that computes a result which its branch does not use takes exponential time, and one that visits the
# whole list at each call takes quadratic time: about a minute for these lists, which take well under a second.
# The search stops after three steps, where going up from 0 would take 10^20.
python3 - "$scratch" <<'PY'
import json, resource, subprocess, sys

scratch, n = sys.argv[1], 100000
evens, odds = list(range(0, 2 * n, 2)), list(range(1, 2 * n, 2))

def run(entry, args, expected):
    r = subprocess.run([f"{scratch}/rec_{entry}"], input=json.dumps(args), capture_output=True, text=True, timeout=20)
    if r.returncode != 0 or json.loads(r.stdout) != expected:
        sys.exit(f"ERROR: native {entry} gave exit {r.returncode}, {r.stdout[:80]} {r.stderr[:200]}")

# 20 million steps down to 0, which take 9 MB and 32 MB. A function kept for each step would take 470 MB.
# These run first, because the peak is over all programs that have run.
for entry, expected in (("last_multiple", 0), ("passed_multiple", 2 * 10 ** 7 - 1)):
    run(entry, [10 ** 9 + 7, 2 * 10 ** 7], expected)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    if peak > 150:
        sys.exit(f"ERROR: native {entry} took {peak} MB for 20 million steps")

for entry, args, expected in (
    ("merged", [evens, odds], list(range(2 * n))),
    ("merged", [odds, []], odds),
    ("merged", [[1, 1, 4], [0, 1, 9]], [0, 1, 1, 1, 4, 9]),
    ("merged_picked", [evens, odds], list(range(2 * n))),
    ("merged_picked", [[1, 1, 4], [0, 1, 9]], [0, 1, 1, 1, 4, 9]),
    ("union", [evens, odds], list(range(2 * n))),
    ("union", [evens, evens], evens),
    ("union", [[1, 4], [0, 1, 9]], [0, 1, 4, 9]),
    ("first", [[7, 8]], 7),
    ("first", [[]], 0),
    ("last_multiple", [7, 10 ** 20], 10 ** 20 - 2),
    ("last_multiple", [7, 0], 0),
    ("passed_multiple", [2, 1], 0),
):
    run(entry, args, expected)
PY

echo "  -> A match on a part of a returned pair that is a bare inl, inr or nil (#508)"
# Reads lib/.
cat > "$scratch/Part.fj" <<'FJ'
module Part
import Foundations.Prelude
def sum1 (n : Nat) : (Sum Unit Nat) * Nat := (inr n, n)
def sum2 (n : Nat) : Nat * (Sum Unit Nat) := (n, inr n)
def list1 (n : Nat) : (List Nat) * Nat := (nil, n)
def part1 (n : Nat) : Nat := match fst (sum1 n) with | inl _ => 0 | inr k => succ k end
def part2 (n : Nat) : Nat := match snd (sum2 n) with | inl _ => 0 | inr k => succ k end
def part3 (n : Nat) : Nat := match fst (list1 n) with | nil => succ n | cons k _ => k end
FJ
for entry in part1 part2 part3; do
  got=$("$feijoa_bin" extract --root lib --root "$scratch" "$scratch/Part.fj" --entry "Part.$entry" --run '[3]')
  [ "$got" = 4 ] || { echo "ERROR: Part.$entry gave '$got', not 4"; exit 1; }
done

echo "  -> A value bound by let is computed once for all its uses (#593)"
# Reads lib/.
"$feijoa_bin" extract --root lib examples/surface/LetSharing.fj --entry Surface.LetSharing.add_half --output "$scratch/let_add_half.lean" >/dev/null
"$feijoa_bin" extract --root lib examples/surface/LetSharing.fj --entry Surface.LetSharing.count_halves --output "$scratch/let_count_halves.lean" >/dev/null
"$feijoa_bin" extract --root lib examples/surface/LetSharing.fj --entry Surface.LetSharing.unused_part --output "$scratch/let_unused_part.lean" >/dev/null
compile_native_parallel "$scratch" let_add_half:let_add_half.lean
# `--run`, because Lean's compiler merges equal calls and so hides copies. With a copy for each use, `halve_often`
# takes about two minutes here, and `add_half`, whose function would compute the half again for each of its items,
# also about two. Each takes well under a second. `count_from_zero` made 2^n calls of its recursion. `count_halves`
# computes `halves` in one place, and `unused_part` in none.
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, subprocess, sys

feijoa, scratch = sys.argv[1:]
n, items = 200001, list(range(100000))
half = (n + 1) // 2
def run(entry):
    return [feijoa, "extract", "--root", "lib", "examples/surface/LetSharing.fj", "--entry", f"Surface.LetSharing.{entry}", "--run"]
for entry, folds in (("count_halves", 1), ("unused_part", 0)):
    program = open(f"{scratch}/let_{entry}.lean").read().split("def exported :")[1]
    if program.count("natFoldHost") != folds:
        sys.exit(f"ERROR: {entry} computes its pair in {program.count('natFoldHost')} places and not in {folds}:\n{program[:900]}")
for cmd, stdin, expected in (
    (run("halve_often") + [f"[{n}]"], "", n),
    (run("count_from_zero") + ["[2000]"], "", [2000, 2000]),
    (run("count_halves") + ["[7]"], "", 7),
    ([f"{scratch}/let_add_half"], json.dumps([n, items]), [half + i for i in items]),
    ([f"{scratch}/let_add_half"], json.dumps([n, []]), []),
):
    r = subprocess.run(cmd, input=stdin, capture_output=True, text=True, timeout=20)
    if r.returncode != 0 or json.loads(r.stdout) != expected:
        sys.exit(f"ERROR: {cmd[0]} gave exit {r.returncode}, {r.stdout[:80]} {r.stderr[:200]}")
PY

echo "  -> A part of a call in a chain of functions that return pairs is extracted in linear time (#593)"
# Reads lib/.
# Each function uses both parts of the one before. Lowering a whole call for each part doubles the work with each
# level, and so does copying `mul n n`, or lowering an argument that the part does not use: at 40 levels none of
# these ends. The text may grow by the same amount for each level.
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
LEVELS = 40
def extract(step, levels, *more):
    lines = ["module Chain", "import Foundations.Naturals", "def mk (a b : Nat) : Nat * Nat := (a, b)",
             "def twice (a : Nat) : Nat * Nat := (add a a, succ a)", "def p0 (n : Nat) : Nat * Nat := (succ n, n)"]
    lines += [f"def p{i + 1} (n : Nat) : Nat * Nat := {step.replace('P', f'p{i}')}" for i in range(levels)]
    lines += [f"def part (n : Nat) : Nat := fst (p{levels} n)", f"def whole (n : Nat) : Nat * Nat := p{levels} n"]
    (scratch / "Chain.fj").write_text("\n".join(lines) + "\n")
    return subprocess.run([feijoa, "extract", "--root", "lib", str(scratch / "Chain.fj"), *more],
                          capture_output=True, text=True, timeout=20)
def swap(p):
    return [p[1], p[0]]
def fail(*what):
    sys.exit("ERROR: " + " ".join(map(str, what)))
# Each step in Feijoa, and in Python with `p` for the function before
for step, model in (
    ("(snd (P n), fst (P n))", lambda p, n: swap(p(n))),
    ("(snd (P (succ n)), fst (P (succ n)))", lambda p, n: swap(p(n + 1))),
    ("(snd (P (mul n n)), fst (P (mul n n)))", lambda p, n: swap(p(n * n))),
    ("let a : Nat := mul n n in (add a (snd (P a)), fst (P a))",
     lambda p, n: [n * n + p(n * n)[1], p(n * n)[0]]),
    ("match true with | true => (snd (P n), fst (P n)) | false => (n, n) end", lambda p, n: swap(p(n))),
    ("mk (snd (P n)) (fst (P n))", lambda p, n: swap(p(n))),
    ("twice (fst (P n))", lambda p, n: [2 * p(n)[0], p(n)[0] + 1]),
):
    def value(level, n, seen={}):
        key = (step, level, n)
        if key not in seen:
            seen[key] = [n + 1, n] if level == 0 else model(lambda m: value(level - 1, m), n)
        return seen[key]
    expected = value(LEVELS, 1 if "mul" not in step else 0)
    for entry, result in (("part", expected[0]), ("whole", expected)):
        sizes = []
        for levels in (LEVELS // 4, LEVELS // 2, LEVELS):
            out = scratch / "chain.lean"
            r = extract(step, levels, "--entry", f"Chain.{entry}", "--output", str(out))
            if r.returncode != 0:
                fail(entry, "of", levels, "levels of", step, r.stdout[:200], r.stderr[:200])
            sizes.append(len(out.read_text()))
        if sizes[2] - sizes[1] > 3 * (sizes[1] - sizes[0]) + 200:
            fail(entry, "of", step, "has text of", sizes, "characters")
        r = extract(step, LEVELS, "--entry", f"Chain.{entry}", "--run", "[0]" if "mul" in step else "[1]")
        if r.returncode != 0 or json.loads(r.stdout) != result:
            fail(entry, "of", step, "gave", r.stdout[:200], r.stderr[:200], "and not", result)
PY

echo "  -> A chain of functions with a part that cannot be lowered takes time at most cubic in its depth (#661)"
# Reads lib/.
# `bad p n` has a run-time form only when the path `p` is known. So the first attempt to lower a function of the chain
# fails, and the extractor goes on with its definition. Trying again at each level doubled the work: 40 levels did not end.
# So the extractor looks up what failed. A slow lookup shows only in a deep chain, so two depths are compared.
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, resource, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
LEVELS = 40
PATH = "PathP (_. U 0) (cNat 0) (cNat 0)"
def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime
def extract(step, levels, *more, base="bad p n"):
    lines = ["module Fallback", "import Foundations.Prelude", "import Foundations.Naturals",
             "def fibstep (q : Nat * Nat) : Nat * Nat := (snd q, add (fst q) (snd q))",
             f"def bad : Pi (p : {PATH}) -> Pi (n : Nat) -> Nat :=",
             f"  fun (p : {PATH}) => fun (n : Nat) => coe (i. El (p @ i)) 0 1 n",
             "axiom none : Nat -> Empty",
             f"def p0 (p : {PATH}) (n : Nat) : Nat * Nat := ({base}, n)"]
    lines += [f"def p{i + 1} (p : {PATH}) (n : Nat) : Nat * Nat := {step.replace('P', f'p{i} p')}" for i in range(levels)]
    lines += [f"def part (n : Nat) : Nat := fst (p{levels} (<_> cNat 0) n)",
              f"def whole (n : Nat) : Nat * Nat := p{levels} (<_> cNat 0) n",
              f"def refused_part (p : {PATH}) (n : Nat) : Nat := fst (p{levels} p n)",
              f"def refused_whole (p : {PATH}) (n : Nat) : Nat * Nat := p{levels} p n"]
    (scratch / "Fallback.fj").write_text("\n".join(lines) + "\n")
    start = cpu()
    r = subprocess.run([feijoa, "extract", "--root", "lib", str(scratch / "Fallback.fj"), *more],
                       capture_output=True, text=True, timeout=30)
    r.seconds = cpu() - start
    if levels <= LEVELS and r.seconds > 5:
        fail(levels, "levels of", step, *more, "took", f"{r.seconds:.2f} s")
    return r
def refuse(code, step, levels, *more, **base):
    r = extract(step, levels, *more, "--output", str(scratch / "fallback.lean"), **base)
    if r.returncode == 0 or code not in r.stdout + r.stderr:
        fail(levels, "levels of", step, *more, "gave exit", r.returncode, r.stdout[:200], r.stderr[:200])
    return r.seconds
def compare(step, entry, deep, short_time, deep_time):
    if deep_time > (deep / LEVELS) ** 3 * max(short_time, 0.1):
        fail(entry, "of", step, "took", f"{short_time:.2f} s at {LEVELS} levels and {deep_time:.2f} s at {deep}")
def fail(*what):
    sys.exit("ERROR: " + " ".join(map(str, what)))
# The last number is a depth that `--fuel` still allows.
for step, model, deep in (
    ("fibstep (P (succ n))", lambda p, n: [p(n + 1)[1], sum(p(n + 1))], 160),
    ("let q : Nat * Nat := P (succ n) in (add (fst q) (snd q), add (snd q) (fst q))", lambda p, n: [sum(p(n + 1))] * 2, 120),
    ("let a : Nat := mul n n in (add a (snd (P a)), fst (P a))", lambda p, n: [n * n + p(n * n)[1], p(n * n)[0]], 160),
):
    def value(level, n, seen={}):
        key = (step, level, n)
        if key not in seen:
            seen[key] = [n, n] if level == 0 else model(lambda m: value(level - 1, m), n)
        return seen[key]
    expected = value(LEVELS, 1)
    for entry, result in (("part", expected[0]), ("whole", expected)):
        sizes, times = [], []
        for levels in (LEVELS // 4, LEVELS // 2, LEVELS, deep):
            out = scratch / "fallback.lean"
            r = extract(step, levels, "--entry", f"Fallback.{entry}", "--output", str(out))
            if r.returncode != 0:
                fail(entry, "of", levels, "levels of", step, r.stdout[:200], r.stderr[:200])
            sizes.append(len(out.read_text()))
            times.append(r.seconds)
        compare(step, entry, deep, *times[2:])
        if sizes[2] - sizes[1] > 3 * (sizes[1] - sizes[0]) + 200:
            fail(entry, "of", step, "has text of", sizes, "characters")
        r = extract(step, LEVELS, "--entry", f"Fallback.{entry}", "--run", "[1]")
        if r.returncode != 0 or json.loads(r.stdout) != result:
            fail(entry, "of", step, "gave", r.stdout[:200], r.stderr[:200], "and not", result)
    for entry in ("refused_part", "refused_whole"):
        compare(step, entry, deep, *(refuse("LIVE_CUBICAL_OP", step, levels, "--entry", f"Fallback.{entry}")
                                     for levels in (LEVELS, deep)))
    # The same with a chain that ends in an error that evaluating cannot repair, and with one that is too deep.
    for entry in ("part", "whole"):
        refuse("UNSUPPORTED_EMPTY_TYPE", step, LEVELS, "--entry", f"Fallback.{entry}", "--allow-erased-assumptions",
               base="emptyRec (_. Nat) (none n)")
        refuse("OUT_OF_FUEL", step, LEVELS, "--entry", f"Fallback.{entry}", "--fuel", "150")
PY

echo "  -> Deeply nested programs are extracted or refused soon (#617, #632)"
# The extractor tries a function for an unknown argument first, then with its argument. Before it looked up what had
# failed, each level of a chain, of nested arguments, of nested lets or of pairs was tried two to four times.
# `slots` has an argument whose type is a recursion that is no `Fin`, so it needs a known number.
python3 - "$feijoa_bin" "$scratch" <<'PY'
import resource, subprocess, sys

feijoa, scratch = sys.argv[1:]
N = 40
def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime
def module(base):
    lines = ["module Nested",
        "def Dec (A : U 0) : U 0 := Sum A (A -> Empty)",
        "def sel (P : U 0) (d : Dec P) (m : Nat) : Nat := match d with | inl p => succ m | inr np => m end",
        "def yes (n : Nat) : Dec (Trunc Nat) := inl (inTrunc n)",
        "def bad (n : Nat) : Nat := sel (Trunc Nat) (yes n) n",
        "def good (n : Nat) : Nat := succ n",
        "def add (n m : Nat) : Nat := match n with | zero => m | succ k => succ (add k m) end",
        "def dbl (n : Nat) : Nat := add n n",
        "def Fin (n : Nat) : U 0 := match n with | zero => Empty | succ k => Sum (Fin k) Unit end",
        "def total (n : Nat) : (Fin n -> Nat) -> Nat := match n return (k. (Fin k -> Nat) -> Nat) with",
        "  | zero => fun c => 0 | succ k => fun c => add (total k (fun x => c (inl x))) (c (inr tt)) end",
        "def fins (n : Nat) : Nat := total n (fun x => 1)",
        "def Slot (n : Nat) : U 0 := match n with | zero => Nat | succ k => Nat end",
        "def count (n : Nat) : (Slot n -> Nat) -> Nat := match n return (k. (Slot k -> Nat) -> Nat) with",
        "  | zero => fun c => 0 | succ k => fun c => add (count k (fun x => 1)) (c 0) end",
        "def slots (n : Nat) : Nat := count n (fun x => 1)",
        f"def same0 (n : Nat) : Nat := {base} n",
        f"def chain0 (n : Nat) : Nat := {base} n",
        f"def both0 (n m : Nat) : Nat := add m ({base} n)",
        f"def pair0 (n : Nat) : Nat * Nat := ({base} n, n)"]
    for i in range(N):
        lines += [f"def same{i + 1} (n : Nat) : Nat := succ (same{i} n)",
                  f"def chain{i + 1} (n : Nat) : Nat := chain{i} (succ n)",
                  f"def both{i + 1} (n m : Nat) : Nat := both{i} (succ n) (succ m)",
                  f"def pair{i + 1} (n : Nat) : Nat * Nat := (snd (pair{i} n), fst (pair{i} n))"]
    lines += [f"def same (n : Nat) : Nat := same{N} n",
              f"def chain (n : Nat) : Nat := chain{N} n",
              f"def both (n : Nat) : Nat := both{N} n n",
              f"def pairs (n : Nat) : Nat := fst (pair{N} n)",
              f"def args (n : Nat) : Nat := {'dbl (' * N}{base} n{')' * N}",
              "def lets (n : Nat) : Nat := " + "".join(f"let x{i} := succ {f'x{i - 1}' if i else 'n'} in " for i in range(N)) + f"{base} x{N - 1}"]
    lines += [f"def {e}At3 : Nat := {e} 3" for e in ("same", "chain", "both", "pairs", "args", "lets")]
    return "\n".join(lines) + "\n"
# What each entry gives at 3, for a base that gives `n + k`.
results = lambda k: {"same": 3 + k + N, "chain": 3 + N + k, "both": 2 * (3 + N) + k, "pairs": 3 + k, "args": (3 + k) * 2 ** N, "lets": 3 + N + k}
src = f"{scratch}/Nested.fj"
for base in ("good", "bad", "fins", "slots"):
    open(src, "w").write(module(base))
    for entry, value in results(1 if base == "good" else 0).items():
        for closed in (False, True):
            start = cpu()
            args = ["--entry", f"Nested.{entry}At3", "--run", "[]"] if closed else ["--entry", f"Nested.{entry}", "--output", f"{scratch}/nested.lean"]
            r = subprocess.run([feijoa, "extract", src, *args], capture_output=True, text=True, timeout=20)
            took, out = cpu() - start, r.stdout + r.stderr
            if base in ("good", "fins") or closed and base != "bad": ok = r.returncode == 0 and (not closed or r.stdout.strip() == str(value))
            else: ok = r.returncode != 0 and ("EXTRACT_CANNOT_INFER" in out or base == "slots" and "LIVE_CUBICAL_OP" in out)
            if not ok: sys.exit(f"ERROR: {entry} on {base} gave exit {r.returncode}: {out[:300]}")
            if took > (8 if entry == "both" else 3): sys.exit(f"ERROR: {entry} on {base} took {took:.2f} s")
PY

echo "  -> The finite maps of lib/Programs agree with Python, and their time grows no faster than it should (#649)"
# Reads lib/.
maps=(Runs.with_hash Runs.left_hash Runs.left_list Ledger.ledger_nat Distinct.distinct_words)
extract_maps=() compile_maps=()
for entry in "${maps[@]}"; do
  extract_maps+=("'$feijoa_bin' extract --root lib --root examples/finite_maps examples/finite_maps/${entry%.*}.fj --entry MapExamples.$entry --output '$scratch/map_${entry#*.}.lean'")
  compile_maps+=("map_${entry#*.}:map_${entry#*.}.lean")
done
run_cmds_parallel "${extract_maps[@]}"
compile_native_parallel "$scratch" "${compile_maps[@]}"
# Each program with 100,000 entries, transfers or words takes well under a second. With a map whose operations
# take time in proportion to the number of entries, 100,000 entries take minutes. The keys that are multiples
# of 256 would share a few places if the place were chosen by the lowest digits of the key itself.
python3 - "$scratch" <<'PY'
import json, random, subprocess, sys

scratch, n, r = sys.argv[1], 100000, random.Random(1)

def run(entry, args, expected, order=lambda answer: answer):
    p = subprocess.run([f"{scratch}/map_{entry}"], input=json.dumps(args), capture_output=True, text=True, timeout=20)
    if p.returncode != 0 or order(json.loads(p.stdout)) != expected:
        sys.exit(f"ERROR: native {entry} on {str(args)[:200]} gave exit {p.returncode}, {p.stdout[:200]} "
                 f"{p.stderr[:200]}; expected {str(expected)[:200]}")

def left(entries, gone):
    held, gone = dict(reversed(entries)), set(gone)  # the first entry of a key counts
    return sorted([k, v] for k, v in held.items() if k not in gone)

def ledger(accounts, moves):
    held = {}
    for k, v in accounts:
        held[k] = held.get(k, 0) + v
    for p, (q, a) in moves:
        if a <= held.get(p, 0):
            held[p] = held.get(p, 0) - a
            held[q] = held.get(q, 0) + a
    return sorted([k, v] for k, v in held.items())

def distinct(words):
    return [list(w) for w in dict.fromkeys(map(tuple, words))]

for _ in range(40):
    # Few keys. 1,048,573 is the modulus of the hash, so its multiples all share a place.
    keys = [k * r.choice([1, 1048573, 2 ** 70]) for k in range(r.randrange(1, 12))]
    entries = [[r.choice(keys), r.randrange(100)] for _ in range(r.randrange(20))]
    gone = [r.choice(keys) for _ in range(r.randrange(6))]
    for entry in ("left_hash", "left_list"):
        run(entry, [entries, gone], left(entries, gone), sorted)
    moves = [[r.choice(keys), [r.choice(keys), r.randrange(80)]] for _ in range(r.randrange(20))]
    run("ledger_nat", [entries, moves], ledger(entries, moves), sorted)
    words = [[r.randrange(3) for _ in range(r.randrange(4))] for _ in range(r.randrange(30))]
    run("distinct_words", [words], distinct(words))

run("with_hash", [n], n * (n - 1) // 2)
entries, gone = [[256 * k, k] for k in range(n)], [512 * k for k in range(n // 2)]
run("left_hash", [entries, gone], left(entries, gone), sorted)
accounts = [[k, 100] for k in range(n)]
moves = [[r.randrange(n), [r.randrange(n), r.randrange(150)]] for _ in range(n)]
run("ledger_nat", [accounts, moves], ledger(accounts, moves), sorted)
words = [[r.randrange(97, 123) for _ in range(4)] for _ in range(n)]
run("distinct_words", [words], distinct(words))
PY

echo "  -> The ordered maps of lib/Programs agree with Python, and their time grows no faster than it should (#678)"
# Reads lib/.
run_cmds_parallel "'$feijoa_bin' extract --root lib --root examples/ordered_maps examples/ordered_maps/Runs.fj --entry OrderedExamples.Runs.run_tree --output '$scratch/run_tree.lean'"
compile_native_parallel "$scratch" run_tree:run_tree.lean
# 100,000 writes and then 100,000 other commands take about a second. An early draft went through the whole map
# to find the last entry up to a key, though all its proofs passed. With it they take more than 20 seconds.
python3 - "$scratch" <<'PY'
import bisect, json, random, subprocess, sys

scratch, r = sys.argv[1], random.Random(1)

def check(writes, n, space, wide):
    held, keys, todo, answers = {}, [], [], []
    for c in range(writes + n):
        kind, a, b = 0 if c < writes else r.choice([0, 0, 0, 1, 1, 2, 3, 4, 5]), r.randrange(space), r.randrange(space)
        if kind == 5:
            b = a + r.randrange(wide)
        todo.append([kind, [a, b]])
        i = bisect.bisect_left(keys, a)
        if kind == 0:
            if a not in held:
                keys.insert(i, a)
            held[a] = b
        elif kind == 1:
            if held.pop(a, None) is not None:
                keys.pop(i)
        else:
            j = bisect.bisect_right(keys, a)
            found = {2: keys[i:j], 3: keys[i:i + 1], 4: keys[max(j - 1, 0):j],
                     5: keys[i:bisect.bisect_left(keys, b)]}[kind]
            answers.append([[k, held[k]] for k in found])
    answers.append([[k, held[k]] for k in keys])
    p = subprocess.run([f"{scratch}/run_tree"], input=json.dumps([todo]), capture_output=True, text=True, timeout=20)
    if p.returncode != 0 or json.loads(p.stdout) != answers[::-1]:
        sys.exit(f"ERROR: native run_tree on {str(todo)[:200]} gave exit {p.returncode}, {p.stdout[:200]} {p.stderr[:200]}")

for _ in range(40):
    check(0, r.randrange(400), r.choice([5, 30, 200]), 20)
check(100000, 100000, 10 ** 9, 10 ** 5)
PY

echo "  -> The services of examples/services agree with Python on bytes, also on bytes that no client sends (#715)"
# Reads lib/.
service_roots="--root lib --root examples/services"
service_cmds=()
for entry in jobs_tree limits_tree; do
  service_cmds+=("'$feijoa_bin' extract $service_roots examples/services/Runs.fj --entry ServiceExamples.Runs.$entry --output '$scratch/$entry.lean'")
done
run_cmds_parallel "${service_cmds[@]}"
compile_native_parallel "$scratch" jobs_tree:jobs_tree.lean limits_tree:limits_tree.lean
python3 tests/services.py "$scratch"

echo "  -> The product of two matrices in lib/Programs agrees with Python, and stays under its time limit (#691)"
# Reads lib/.
run_cmds_parallel "'$feijoa_bin' extract --root lib --root examples/matrices examples/matrices/Product.fj --entry MatrixExamples.Product.product --output '$scratch/product.lean'"
compile_native_parallel "$scratch" product:product.lean
# Two matrices of 200 by 200 take about a second. A program that looks up each entry in the lists of rows takes
# more than 25 seconds.
python3 - "$scratch" <<'PY'
import json, random, subprocess, sys

scratch, r = sys.argv[1], random.Random(1)

def check(m, n, k, big):
    a, b = ([[r.randrange(big) for _ in range(w)] for _ in range(h)] for h, w in ((m, n), (n, k)))
    expected = [[sum(row[l] * b[l][j] for l in range(n)) for j in range(k)] for row in a]
    p = subprocess.run([f"{scratch}/product"], input=json.dumps([k, a, b]), capture_output=True, text=True, timeout=20)
    if p.returncode != 0 or json.loads(p.stdout) != expected:
        sys.exit(f"ERROR: native product of {m} by {n} and {n} by {k} gave exit {p.returncode}, {p.stdout[:200]} {p.stderr[:200]}")

for _ in range(40):
    check(r.randrange(5), r.randrange(5), r.randrange(5), r.choice([3, 100, 2 ** 70]))
check(10, 10, 10, 100)
check(200, 200, 200, 100)
PY

echo "  -> extract --stats --json (#365): the report or diagnostic without --stats plus a deterministic stats field; usage errors without --json or --output"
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
# --verify) and on an extraction error; the counts repeat exactly, also under
# --timeout-ms, and the extracted Lean source is the same file.
cases = [("Examples.NatAdd.add", [], 0), ("Examples.NatAdd.add", ["--verify"], 0), ("Examples.NatAdd.nope", [], 1)]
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
