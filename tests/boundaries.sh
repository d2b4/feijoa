#!/usr/bin/env bash
# Boundary and parity tests added after the 2026-11-26 full-repository review.
#
# Each block names the defect it guards (docs/capability-map.md, section 4) and tests a
# *property* that the earlier example-based tests did not state:
#   D4/D5  renaming a bound variable never changes a verdict
#   D7     every entry point that reports acceptance agrees with batch `feijoa check`
#   D9     the agent daemon refuses a socket directory it does not own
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
parity_sock="$scratch/parity.sock"
ctl_socks+=("$parity_sock")
for f in Good Bad Hole Unfinished; do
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
python3 tools/feijoa-lsp-ctl.py --socket "$parity_sock" stop > /dev/null 2>&1 || true
[[ "$("$feijoa_bin" check "$scratch/parity/Good.fj" > /dev/null 2>&1; echo $?)" -eq 0 ]] || fail "Good.fj must be accepted"
grep -q '^goals' "$scratch/parity/Hole.ctl.txt" || fail "open goal must be tagged 'goals', got: $(head -1 "$scratch/parity/Hole.ctl.txt")"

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

echo "  -> Boundary and parity tests PASSED."
