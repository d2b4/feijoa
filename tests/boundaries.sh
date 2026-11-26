#!/usr/bin/env bash
# Boundary and parity tests added after the 2026-11-26 full-repository review.
#
# Each block names the defect it guards (docs/capability-map.md, section 4) and tests a
# *property* that the earlier example-based tests did not state:
#   D4/D5  renaming a bound variable never changes a verdict
#   D7     every entry point that reports acceptance agrees with batch `feijoa check`
#   D8     results do not depend on the working directory, the cache, or a bad LSP frame
#   D9     the agent daemon refuses a socket directory it does not own
#   D10    a wall-clock budget bounds what `--fuel` (a depth budget) cannot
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
"$feijoa_bin" check --json --cache-dir "$scratch/not-a-dir/sub" "$scratch/parity/Good.fj" > "$scratch/cw.json" 2> "$scratch/cw.err.json"
python3 - "$scratch/cw.json" "$scratch/cw.err.json" <<'PY'
import json, sys
assert json.load(open(sys.argv[1]))["status"] == "ok"
w = json.loads(open(sys.argv[2]).read())
assert w["severity"] == "warning" and w["code"] == "CACHE_WRITE_FAILED", w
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

echo "  -> Boundary and parity tests PASSED."
