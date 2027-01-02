#!/usr/bin/env bash
# Boundary and parity tests added after the 2026-11-26 full-repository review.
#
# Each block names the defect it guards (docs/capability-map.md, section 4) and tests a
# *property* that the earlier example-based tests did not state:
#   D4/D5  renaming a bound variable never changes a verdict
#   D7     every entry point that reports acceptance agrees with batch `feijoa check`
#   #414   `check` and `check --goals` exit alike on the examples
#   D8     results do not depend on the working directory or a bad LSP frame
#   D9     the agent daemon refuses a socket directory it does not own
#   D10    a wall-clock budget bounds what `--fuel` (a depth budget) cannot
#   #594 products, powers, differences and quotients of literals in closed form
#   #635 differences and quotients of numbers that a recursion computes
#   #595 a type is compared as written before it is evaluated, so a large inequality has a short proof
#   M10.0n decimal literals compute at the default fuel, keep dimension and level slots, and stop
#          at the literal budget with OUT_OF_FUEL
#   M12.1  with several --root directories, a module two roots offer is refused, never chosen
#          by flag order, and a same-named file that declares another module is not an offer
#   D17    higher-path substitution checks cleanly within 1 s, does not
#          grow with --fuel (32 vs 8192), and still rejects a corrupted higher-path proof
#   #125   `check --stats --json` allocation counts repeat exactly, leave verdicts unchanged, and grow
#          by bounded, non-rising ratios over N, 2N and 4N on the workloads of #97, #98, #152, #249,
#          #258, #301, #493, #623, #668, #700, D17, D18 and #409's instance slots, whose cost a slot also has a ceiling;
#          `extract --stats` counts do the same for #18's arity, a Q sum and #503
#   #623   the evaluator frees the arguments that it no longer needs: the memory of a loop and of programs
#          that take lists apart has a ceiling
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
    exec bash scripts/bazel.sh test --test_output=streamed //:boundaries_test //:boundaries_library_test
  fi
  exec bash scripts/bazel.sh test --test_output=streamed "${@/#/--test_arg=}" //:boundaries_library_test
fi

if [[ $# -gt 0 || -n "$part" ]]; then
  if [[ $# -eq 1 && "$1" == "--list" ]]; then
    python3 - <<'PY'
import pathlib
lines = pathlib.Path("tests/boundaries.sh").read_text(encoding="utf-8").splitlines()
for ln in lines[:-1]:
    if ln.startswith('echo "  -> '):
        print(ln[len('echo "  -> '):-1])
PY
    exit 0
  elif [[ $# -eq 0 || ($# -eq 2 && "$1" == "--filter" && -n "$2") ]]; then
    sliced_script=$(python3 - "$part" "${2:-}" <<'PY'
import pathlib, sys
part, pat = sys.argv[1:]
lines = pathlib.Path("tests/boundaries.sh").read_text(encoding="utf-8").splitlines(keepends=True)
hdr_idx = [i for i, ln in enumerate(lines) if ln.startswith('echo "  -> ')]
blocks = []
for k, start in enumerate(hdr_idx[:-1]):
    end = hdr_idx[k + 1]
    library = lines[start + 1] == "# Reads lib/.\n"
    if pat in lines[start] if pat else library == (part == "library"):
        blocks.append("".join(lines[start:end]))
if not blocks:
    print(f"ERROR: --filter {pat!r} matched 0 boundary sections. Available sections:", file=sys.stderr)
    for start in hdr_idx[:-1]:
        print("  - " + lines[start].strip()[len('echo "  -> '):-1], file=sys.stderr)
    sys.exit(2)
which = "filtered" if pat else part
print("set -euo pipefail\n" +
      "".join(lines[:hdr_idx[0]]).split("# BOUNDARIES_SLICE_PREAMBLE_START\n", 1)[1] +
      "".join(blocks) +
      f'echo "  -> Boundary and parity tests PASSED ({which}: {len(blocks)} section(s))."\n', end="")
PY
    ) || exit $?
    exec bash -c "$sliced_script" tests/boundaries.sh
  else
    echo "usage: bash tests/boundaries.sh [--list | --filter <section-substring>]" >&2
    exit 2
  fi
fi

# BOUNDARIES_SLICE_PREAMBLE_START
feijoa_bin="$PWD/.bazel/bin/bin/feijoa"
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
override_err=$(env -u TEST_SRCDIR FEIJOA_BIN_OVERRIDE=/bin/true bash tests/extraction.sh --filter "F-5" 2>&1)
override_rc=$?
set -e
[[ "$filter_rc" -eq 2 && "$filter_err" == *"matched 0 templates"* ]] || \
  fail "expected exit 2 ('matched 0 templates') from alpha_invariance.py --filter on unknown label, got rc=$filter_rc: $filter_err"
[[ "$bfilter_rc" -eq 2 && "$bfilter_err" == *"matched 0 boundary sections"* ]] || \
  fail "expected exit 2 ('matched 0 boundary sections') from boundaries.sh --filter on unknown label, got rc=$bfilter_rc: $bfilter_err"
[[ "$efilter_rc" -eq 2 && "$efilter_err" == *"matched 0 extraction sections"* ]] || \
  fail "expected exit 2 ('matched 0 extraction sections') from extraction.sh --filter on unknown label, got rc=$efilter_rc: $efilter_err"
[[ "$override_rc" -eq 2 && "$override_err" == *"not FEIJOA_BIN_OVERRIDE"* ]] || \
  fail "expected exit 2 from extraction.sh with FEIJOA_BIN_OVERRIDE, got rc=$override_rc: $override_err"

echo "  -> [D4] A let value keeps its meaning under a binder that reuses its variable's name"
mkdir -p "$scratch/cap"
cat > "$scratch/cap/Shadow.fj" <<'FJ'
module Shadow

def f (a : Bool) : Bool -> Path Bool a a := let y := a in fun (a : Bool) => <i> y
FJ
cat > "$scratch/cap/Captured.fj" <<'FJ'
module Captured

def f (a : Bool) : Pi (b : Bool) -> Path Bool b b := let y := a in fun (a : Bool) => <i> y
FJ
"$feijoa_bin" check "$scratch/cap/Shadow.fj" > /dev/null || fail "a let value was refused under a binder of the same name"
set +e
"$feijoa_bin" check --json "$scratch/cap/Captured.fj" > "$scratch/cap/out.json" 2> "$scratch/cap/err.json"
rc=$?
set -e
[[ "$rc" -eq 1 ]] || fail "expected exit 1 for the inner variable's type, got $rc"

echo "  -> [Phase 11.2] A let under a binder that hides a name in its value computes the outer value"
mkdir -p "$scratch/p112"
cat > "$scratch/p112/ShadowBeta.fj" <<'FJ'
module ShadowBeta

def g : Nat := 2
def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y
def h : Nat -> Nat := let y := g in fun (g : Nat) => y
theorem ok1 : f true false = true := <i> true
theorem ok2 : h 0 = 2 := <i> 2
FJ
"$feijoa_bin" check --json "$scratch/p112/ShadowBeta.fj" > "$scratch/p112/ok.json"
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
# lib/Foundations/Naturals.fj `sub`). Both now share `elabSurfaceDeclDrained` (Feijoa/Frontend/Surface/Elab.lean).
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

echo "  -> [#414] check and check --goals exit alike on the examples, an accepted file has no goal, and fj-goals finds a difference"
# Reads lib/.
# What this covers, and its negative controls: tests/goal_parity.py.
python3 tests/goal_parity.py "$feijoa_bin" "$FEIJOA_BUILD/bin/fj-goals" "$scratch" || fail "#414: check and check --goals disagree"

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
# Reads lib/.
# Default roots (none given) are the file's directory plus the repository's lib/, the same as batch
# `feijoa check --root lib <file>`; explicit roots are used exactly as given, with no hidden lib/.
roots_sock_default="$scratch/roots-default.sock"; roots_sock_explicit="$scratch/roots-explicit.sock"
ctl_socks+=("$roots_sock_default" "$roots_sock_explicit")
set +e
"$feijoa_bin" check --root lib examples/surface/NatList.fj > /dev/null 2>&1; rc_batch_lib=$?
"$feijoa_bin" check examples/surface/NatList.fj > /dev/null 2>&1; rc_batch_bare=$?
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_default" --json check examples/surface/NatList.fj > /dev/null 2>&1; rc_ctl_default=$?
python3 tools/feijoa-lsp-ctl.py --socket "$roots_sock_explicit" --root examples/surface --json check examples/surface/NatList.fj > /dev/null 2>&1; rc_ctl_explicit=$?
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
ex = pathlib.Path("examples/surface").resolve()
for f in ["lib/Combinatorics/Cantor.fj", "lib/Foundations/Prelude.fj", "lib/Lib.fj"]:
    got = ctl.default_roots_and_fallback(None, f)
    assert got == ([lib], None), (f, got)
# Outside lib/, lib/ is the only root and the file's directory the fallback, as in batch.
got = ctl.default_roots_and_fallback(None, "examples/surface/NatList.fj")
assert got == ([lib], ex), got
got = ctl.default_roots_and_fallback(["lib/Combinatorics"], "lib/Combinatorics/Cantor.fj")
assert got == ([pathlib.Path("lib/Combinatorics").resolve()], None), got
# The default for a file in W (root lib, fallback W) and an explicit `--root lib --root W` are
# different configurations, so they get different daemons (PR #1 re-review).
assert ctl.default_socket_path([lib], ex, 1024, "feijoa") != ctl.default_socket_path([lib, ex], None, 1024, "feijoa")
# The MCP server starts with the same default (PR #1 re-review): lib/ the only root, examples/surface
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
roots = [pathlib.Path("examples/surface").resolve(), pathlib.Path("lib").resolve()]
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
n = 100
num = "succ (" * n + "zero" + ")" * n
open(sys.argv[1], "w").write(f"""module Blow

def andb (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false
  end

def blow (n : Nat) : Bool -> Bool :=
  match n return (k. Bool -> Bool) with
  | zero => fun b => true
  | succ k => fun b => andb (blow k true) (blow k b)
  end

theorem t : blow ({num}) true = true := <i> true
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

echo "  -> [M10.0n] Numeric literals: arithmetic on literals at the default fuel, slots, budget, emit-core"
# Reads lib/.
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
"$feijoa_bin" check --emit-core --root lib "$lit/Lit.fj" > "$lit/emitted.txt" || fail "--emit-core failed on the literal file"
grep -q '(81, 1024)' "$lit/emitted.txt" || fail "--emit-core does not print literals in decimal"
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

echo "  -> [#594] Arithmetic on literals in closed form, at the default fuel"
# Reads lib/.
lit="$scratch/closed-forms"
mkdir -p "$lit"
cat > "$lit/Closed.fj" <<'FJ'
module Closed

import Foundations.Naturals

theorem mulBig : mul 1000000007 998244353 = 998244359987710471 := <i> 998244359987710471
theorem powBig : nat_pow 10000000 2 = 100000000000000 := <i> 100000000000000
theorem subBig : sub 1000000007 998244353 = 1755654 := <i> 1755654
theorem subZero : sub 998244353 1000000007 = 0 := <i> 0
theorem divBig : nat_div 1000000007 9 = 111111111 := <i> 111111111
theorem modBig : nat_mod 1000000007 9 = 8 := <i> 8
theorem divZero : nat_div 1000000007 0 = 0 := <i> 0
theorem modZero : nat_mod 1000000007 0 = 1000000007 := <i> 1000000007
theorem gcdBig : nat_gcd 123456789012345678901234567890 98765432109876543210 = 90 := <i> 90
-- 1009 is prime, so 2 ^ 1008 leaves 1 (Fermat).
theorem fermat : nat_mod (nat_pow 2 1008) 1009 = 1 := <i> 1
FJ
timeout 20 "$feijoa_bin" check --root lib "$lit/Closed.fj" > /dev/null || fail "arithmetic on literals must need no fuel per unit (#594)"
# The closed forms need numbers. The definitions look only at the heads, so these arguments must go on
# being skipped at the default fuel: `lazy 2000000` would run out of fuel, and `big` would take some
# milliseconds each time, which a recursion repeats. In `failing` an argument that is used is not
# arithmetic, so the definition computes the call after `litArith` gives up.
cat > "$lit/Lazy.fj" <<'FJ'
module Lazy

import Foundations.Naturals

def lazy (n : Nat) : Nat :=
  match n with
  | zero => 0
  | succ k => (fun (m : Nat) => zero) (lazy k)
  end
theorem subLazy : sub (lazy 2000000) 3 = 0 := <i> 0
theorem subLazySecond : sub 0 (lazy 2000000) = 0 := <i> 0
theorem divLazy : fst (nat_div_mod 0 (lazy 2000000) 7 0) = 7 := <i> 7
theorem mulLazy : mul 0 (lazy 2000000) = 0 := <i> 0
def big : Nat := nat_pow 3 1000000
def divisor (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 0 big (divisor k) 0) end
def divisorLater (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 3 big (divisorLater k) 5) end
def divisorLast (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 1 big (divisorLast k) 0) end
def divisorCounted (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 2 (add 5 big) (divisorCounted k) 0) end
def rest (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 0 5 (rest k) big) end
def restCounted (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 2 7 (restCounted k) (add 5 big)) end
def quotient (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => snd (nat_div_mod 0 5 big (quotient k)) end
def failing (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => fst (nat_div_mod 0 big (add (lazy 1) (failing k)) 0) end
theorem divisorLoop : divisor 20000 = 0 := <i> 0
theorem divisorLaterLoop : divisorLater 20000 = 0 := <i> 0
theorem divisorLastLoop : divisorLast 10000 = 10000 := <i> 10000
theorem divisorCountedLoop : divisorCounted 10000 = 10000 := <i> 10000
theorem restLoop : rest 20000 = 0 := <i> 0
theorem restCountedLoop : restCounted 10000 = 0 := <i> 0
theorem quotientLoop : quotient 10000 = 0 := <i> 0
theorem failingLoop : failing 10000 = 0 := <i> 0
FJ
timeout 20 "$feijoa_bin" check --root lib "$lit/Lazy.fj" > /dev/null || fail "an argument that a definition skips must not be evaluated (#594)"
# A number of 60 million binary digits is not computed. It would be held once for each level of fuel, when
# the definition counts down from it: that took 6 GB before the checker stopped.
printf 'module Long\n\nimport Foundations.Naturals\n\ntheorem t : nat_mod 5000 (succ (nat_pow 3 60000000)) = 5000 := <i> 5000\n' > "$lit/Long.fj"
set +e
(ulimit -v 4000000; timeout 20 "$feijoa_bin" check --json --root lib "$lit/Long.fj" > /dev/null 2> "$lit/long.err")
rc_long=$?
set -e
[[ "$rc_long" -eq 3 ]] || fail "a number of 60 million digits must stop with exit 3 in little memory, got $rc_long: $(head -c 300 "$lit/long.err")"
# A wrong value is refused, by the code of a false path endpoint.
for eq in 'mul 1000000007 998244353 = 998244359987710472 := <i> 998244359987710472' \
          'nat_div 1000000007 9 = 111111112 := <i> 111111112' \
          'nat_mod 1000000007 9 = 7 := <i> 7' \
          'sub 1000000007 998244353 = 1755655 := <i> 1755655'; do
  printf 'module Wrong\n\nimport Foundations.Naturals\n\ntheorem t : %s\n' "$eq" > "$lit/Wrong.fj"
  set +e
  "$feijoa_bin" check --json --root lib "$lit/Wrong.fj" > /dev/null 2> "$lit/wrong.err"
  rc_wrong=$?
  set -e
  [[ "$rc_wrong" -eq 1 ]] || fail "a false equation must be rejected with exit 1, got $rc_wrong: $eq"
  grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$lit/wrong.err" || fail "unexpected diagnostic for $eq: $(cat "$lit/wrong.err")"
done
# The budget bounds the size of a number, so repeated squaring stops with a verdict.
cat > "$lit/Square.fj" <<'FJ'
module Square

import Foundations.Naturals

def sq (n : Nat) : Nat :=
  match n with
  | zero => 2
  | succ k => nat_pow (sq k) 1000
  end
theorem t : sq 60 = 1 := <i> 1
FJ
set +e
timeout 60 "$feijoa_bin" check --json --root lib "$lit/Square.fj" > /dev/null 2> "$lit/square.err"
rc_square=$?
set -e
[[ "$rc_square" -eq 3 ]] || fail "a number too long for the budget must stop with exit 3, got $rc_square"

echo "  -> [#635] Differences and quotients of numbers that a recursion computes, at the default fuel"
# Reads lib/.
cat > "$lit/Rec.fj" <<'FJ'
module Rec

import Foundations.Naturals

def fact (n : Nat) : Nat := match n with | zero => 1 | succ k => mul (succ k) (fact k) end
theorem wilson : nat_mod (fact 6) 7 = 6 := <i> 6
theorem wilsonLong : nat_mod (fact 1008) 1009 = 1008 := <i> 1008
theorem factDiv : nat_div (fact 10) (fact 8) = 90 := <i> 90
theorem factSub : sub (fact 8) 40000 = 320 := <i> 320
-- A step that uses its result twice, a function of a number, and a case distinction on a computed number.
def twice (n : Nat) : Nat := match n with | zero => 1 | succ k => add (twice k) (succ (twice k)) end
def square (n : Nat) : Nat := mul n n
def pick (n : Nat) : Nat := match n with | zero => 5000 | succ k => mul k 5000 end
theorem twiceMod : nat_mod (twice 40) 1000 = 551 := <i> 551
theorem squareSub : sub (square 1000) 999000 = 1000 := <i> 1000
theorem pickSub : sub (pick (square 3)) 39999 = 1 := <i> 1
-- A recursion inside a step, whose value depends on the index and on the result so far.
def pile (n : Nat) : Nat := match n with | zero => 0 | succ k => add (fact k) (pile k) end
theorem pileMod : nat_mod (pile 9) 1000 = 234 := <i> 234
-- The definition never looks at `x` here, and a loop from 0 would.
def late (x n : Nat) : Nat := match n with
  | zero => x
  | succ k => match k with | zero => 5 | succ j => succ (late x k) end end
theorem lateSub (x : Nat) : sub (late x 3) 3 = 4 := <i> 4
theorem lateOther (x : Nat) : sub 3 (late x 3) = 0 := <i> 0
FJ
timeout 20 "$feijoa_bin" check --root lib "$lit/Rec.fj" > /dev/null || fail "a difference or quotient of a computed number must need no fuel per unit (#635)"
for eq in 'nat_mod (fact 6) 7 = 5 := <i> 5' 'sub (fact 8) 40000 = 321 := <i> 321'; do
  (sed 's/^module Rec$/module RecWrong/' "$lit/Rec.fj"; printf 'theorem wrong : %s\n' "$eq") > "$lit/RecWrong.fj"
  set +e
  "$feijoa_bin" check --json --root lib "$lit/RecWrong.fj" > /dev/null 2> "$lit/wrong.err"
  rc_wrong=$?
  set -e
  [[ "$rc_wrong" -eq 1 ]] || fail "a false equation must be rejected with exit 1, got $rc_wrong: $eq"
  grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$lit/wrong.err" || fail "unexpected diagnostic for $eq: $(cat "$lit/wrong.err")"
done

echo "  -> [#595] Two spellings of one type are compared before either is evaluated"
# Reads lib/.
cat > "$lit/Order.fj" <<'FJ'
module Order

import Foundations.Naturals

theorem same (p : leq 998244353 1000000007) : leq 998244353 1000000007 := p
theorem big : leq 998244353 1000000007 := leq_of_sub_zero 998244353 1000000007 (<i> 0)
theorem strict : lt 998244353 1000000007 := lt_of_sub_zero 998244353 1000000007 (<i> 0)
theorem chain (n : Nat) (p : leq n 998244353) : leq n 1000000007 :=
  leq_trans n 998244353 1000000007 p big
FJ
timeout 20 "$feijoa_bin" check --root lib "$lit/Order.fj" > /dev/null || fail "a large inequality must need no fuel per unit (#595)"
# A comparison that is evaluated takes up to two levels of fuel for each unit, so these numbers need more than the
# default (#595). Then it takes 0.1 s.
cat > "$lit/Compare.fj" <<'FJ'
module Compare

import Foundations.Naturals

theorem below : leq 5000 6000 := tt
theorem least : nat_min 5000 6000 = 5000 := <i> 5000
FJ
timeout 20 "$feijoa_bin" check --fuel 16384 --root lib "$lit/Compare.fj" > /dev/null || fail "--fuel 16384 must allow comparing 5000 with 6000 (#595)"
# The false inequality has no such proof.
printf 'module Wrong\n\nimport Foundations.Naturals\n\ntheorem t : leq 1000000007 998244353 := leq_of_sub_zero 1000000007 998244353 (<i> 0)\n' > "$lit/Wrong.fj"
set +e
"$feijoa_bin" check --json --root lib "$lit/Wrong.fj" > /dev/null 2> "$lit/wrong.err"
rc_wrong=$?
set -e
[[ "$rc_wrong" -eq 1 ]] || fail "a false inequality must be rejected with exit 1, got $rc_wrong"
grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$lit/wrong.err" || fail "unexpected diagnostic for a false inequality: $(cat "$lit/wrong.err")"

echo "  -> [M12.1] Several --root directories: one offer is used, two offers are refused"
# Reads lib/.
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
expect_code 0 "" "modules spread over two roots resolve" -- check --json --root "$mr/a" --root "$mr/c" "$mr/proj/Client.fj"
expect_code 1 MISSING_MODULE "a module no root offers" -- check --json --root "$mr/a" --root "$mr/e" "$mr/proj/Client.fj"
expect_code 1 AMBIGUOUS_MODULE "two roots offering Lib.Base" -- check --json --root "$mr/a" --root "$mr/b" "$mr/proj/Client.fj"
grep -q "$mr/a/Lib/Base.fj" "$mr/last.err" && grep -q "$mr/b/Lib/Base.fj" "$mr/last.err" \
  || fail "AMBIGUOUS_MODULE must name both files: $(cat "$mr/last.err")"
expect_code 1 AMBIGUOUS_MODULE "the refusal does not depend on flag order" -- check --json --root "$mr/b" --root "$mr/a" "$mr/proj/Client.fj"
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
"$feijoa_bin" check --timeout-ms 1000 --json "$scratch/d17/Probe/PP.fj" > "$scratch/d17/pp.json" 2> "$scratch/d17/pp.err" \
  || fail "D17 two-path concat probe failed to check within 1s: $(cat "$scratch/d17/pp.err")"
rc_bad=0
"$feijoa_bin" check --timeout-ms 1000 --json "$scratch/d17/Probe/PPBad.fj" > "$scratch/d17/pp.bad.json" 2> "$scratch/d17/pp.bad.err" || rc_bad=$?
[[ "$rc_bad" -eq 1 ]] && grep -q '"code":"TYPE_MISMATCH"' "$scratch/d17/pp.bad.err" \
  || fail "D17 negative control must be rejected with TYPE_MISMATCH (rc=$rc_bad): $(cat "$scratch/d17/pp.bad.err")"
python3 - "$feijoa_bin" "$scratch/d17/Probe/PP.fj" "$scratch/d17/pp.json" <<'PY' || fail "D17 probe verdict or fuel-independence check failed"
import json, subprocess, sys, time

feijoa, probe, report = sys.argv[1:4]
rep = json.load(open(report))
assert rep["status"] == "ok" and len(rep["declarations"]) == 3, rep
assert all(d["assumptions"] == [] for d in rep["declarations"]), rep

def best_of_3(fuel):
    times = []
    for _ in range(3):
        t0 = time.perf_counter()
        r = subprocess.run([feijoa, "check", "--fuel", str(fuel), probe],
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

echo "  -> [Issue #24] LSP decodes percent-encoded file:// URIs (space, é, %41) and loads the imports beside them"
uri_dir="$scratch/sp ace é/pct%41x"
mkdir -p "$uri_dir/root/Lib" "$uri_dir/proj"
printf 'module Lib.Base\n\ndef v : Nat := zero\n' > "$uri_dir/root/Lib/Base.fj"
cat > "$uri_dir/proj/Client.fj" <<'FJ'
module Client

import Lib.Base

-- note: Lib.Base.v is documented here
def w : Nat := Lib.Base.v
FJ
python3 - "$feijoa_bin" "$uri_dir/root" "$uri_dir/proj/Client.fj" <<'PY' || fail "LSP URI percent-encoding failed"
import pathlib, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession

binary, root_dir, client_file = sys.argv[1:4]
s = FeijoaLspSession(root_dir=root_dir, fallback_dir=str(pathlib.Path(client_file).parent), feijoa_bin=binary)
try:
    # Issue #24: the client's URI decodes to its path, so the server finds `Lib.Base` under the root.
    chk = s.check(client_file)
    assert chk["ok"], chk
finally:
    s.close()
PY

echo "  -> [D16] Kernel normalizes β/projection/δ redexes inside cPi domains & codomains (with a negative control)"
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
"$feijoa_bin" check --json "$d16_dir/Pos.fj" > "$d16_dir/pos.json" 2> "$d16_dir/pos.err" \
  || fail "D16 positive file failed the check: $(cat "$d16_dir/pos.err")"
rc_d16=0
"$feijoa_bin" check --json "$d16_dir/Neg.fj" > /dev/null 2> "$d16_dir/neg.err" || rc_d16=$?
[[ "$rc_d16" -eq 1 ]] && grep -q '"code":"PATH_BOUNDARY_MISMATCH"' "$d16_dir/neg.err" \
  || fail "D16 negative control must fail with PATH_BOUNDARY_MISMATCH (rc=$rc_d16): $(cat "$d16_dir/neg.err")"

echo "  -> [D18] Nested transparent mismatch (wrap^30) rejects well under 1s (no exponential blowup)"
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

t0 = time.perf_counter()
r = subprocess.run(
    [feijoa, "check", "--timeout-ms", "1000", "--json", str(bad_fj)],
    capture_output=True, text=True,
)
dt = time.perf_counter() - t0
assert r.returncode == 1, (r.returncode, r.stderr)
err = json.loads(r.stderr)
assert err.get("code") == "TYPE_MISMATCH", err
assert dt < 1.0, dt

t0 = time.perf_counter()
rg = subprocess.run(
    [feijoa, "check", "--timeout-ms", "1000", "--json", str(good_fj)],
    capture_output=True, text=True,
)
dtg = time.perf_counter() - t0
assert rg.returncode == 0, (rg.returncode, rg.stderr)
assert dtg < 1.0, dtg
PY

echo "  -> [Issue #21] the elaborator respects --fuel, reports OUT_OF_FUEL (exit 3) on exhaustion, and handles >128 colliding globals"
i21_dir="$scratch/issue21"
mkdir -p "$i21_dir"
python3 - "$feijoa_bin" "$i21_dir" <<'PY' || fail "Issue #21 budget scaling regression failed"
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

# 5b. With a raised --fuel a recursion can go deeper than the stack holds. Lean then aborts the process,
# and `feijoa` reports STACK_LIMIT and exits 3 (#640). Below that depth the answer is the checker's.
deep = out_dir / "Deep.fj"
def deep_run(n, fuel):
    deep.write_text("module Deep\n\ndef neg (b : Bool) : Bool :=\n  match b with\n  | true => false\n  | false => true\n  end\n\n"
                    "def f (n : Nat) : Bool :=\n  match n with\n  | zero => true\n  | succ k => neg (f k)\n  end\n\n"
                    f"theorem t : Path Bool (f {n}) true := <i> true\n")
    r = subprocess.run([feijoa, "check", "--fuel", str(fuel), "--json", str(deep)], capture_output=True, text=True, timeout=60)
    return r.returncode, r.stderr and json.loads(r.stderr).get("code")
assert deep_run(3000000, 20000000) == (3, "STACK_LIMIT"), deep_run(3000000, 20000000)
assert deep_run(3000000, 100000) == (3, "OUT_OF_FUEL"), deep_run(3000000, 100000)
assert deep_run(20000, 100000) == (0, ""), deep_run(20000, 100000)
assert deep_run(20001, 100000) == (1, "PATH_BOUNDARY_MISMATCH"), deep_run(20001, 100000)
# Another abort is not reported so. Under a limit on memory the system refuses the second thread, and the check runs
# without it. A limit that leaves no room for `--timeout-ms`, which needs a thread, is reported in the words of the system.
deep.write_text("module Deep\n\ndef x : Nat := zero\n")
def small_run(*options):
    r = subprocess.run(["bash", "-c", 'ulimit -v 4000000; exec "$0" "$@"', feijoa, "check", "--json", *options, str(deep)],
                       capture_output=True, text=True, timeout=60)
    return r.returncode, r.stderr
assert small_run("--fuel", "2000") == (0, ""), small_run("--fuel", "2000")
code, err = small_run("--fuel", "2000", "--timeout-ms", "20000")
assert code == 0 or "STACK_LIMIT" not in err, (code, err)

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
# Reads lib/.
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
    [feijoa, "resolve", "--defaults", "--file", "examples/surface/NatList.fj", "--json"],
    capture_output=True, text=True,
)
assert r_def.returncode == 0, (r_def.returncode, r_def.stdout, r_def.stderr)
d_def = json.loads(r_def.stdout)
assert d_def["roots"] == [str(pathlib.Path("lib").resolve())], d_def
assert d_def["fallbackDir"] == str(pathlib.Path("examples/surface").resolve()), d_def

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
# `resolve` takes any name segment, a reserved word too.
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
# Reads lib/.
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
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Issue #35 CLI diagnostic or root-let check failed"
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
d35 = scratch / "issue35"
d35.mkdir(parents=True, exist_ok=True)

# Positive: zeta-expanded and beta-shared top-level `let` above root recursive `match`.
pos = d35 / "RootLetOk.fj"
pos.write_text(
    "module RootLetOk\n"
    "def add (m n : Nat) : Nat := match n with | zero => m | succ k => succ (add m k) end\n"
    "def q (n : Nat) : Nat := let z := zero in match n with | zero => z | succ k => q k end\n"
    "def q2 (n : Nat) : Nat := let z := 1 in match n with | zero => z | succ k => add z (q2 k) end\n"
    "theorem t1 : q 3 = 0 := <i> 0\n"
    "theorem t2 : q2 2 = 3 := <i> 3\n"
)
r = subprocess.run([feijoa, "check", "--json", str(pos)], capture_output=True, text=True)
assert r.returncode == 0, (r.returncode, r.stderr)
rep = json.loads(r.stdout)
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

echo "  -> [D15] Trailing-parameter structural recursion, evalNatLit preservation, extraction & negative controls"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "D15 CLI check, evalNatLit, extraction, or negative control failed"
import json, pathlib, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
d15 = scratch / "d15"
d15.mkdir(parents=True, exist_ok=True)

# 1. Positive check + agreement with `Pi` workaround +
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
r = subprocess.run([feijoa, "check", "--json", str(pos)], capture_output=True, text=True)
assert r.returncode == 0, (r.returncode, r.stderr)
rep = json.loads(r.stdout)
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

echo "  -> [Issue #50] Indirect-import type-alias unfolding (Pi/Sigma/Path, hprop_not, negative controls)"
# Reads lib/.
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

# 1. The client checks, without axioms, through an alias it does not import directly.
r = subprocess.run([feijoa, "check", "--json", "--root", str(d50), str(client)], capture_output=True, text=True)
assert r.returncode == 0, (r.returncode, r.stderr)
rep = json.loads(r.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# 2. Real lib/ shape: Combinatorics.Cantor.hprop_not without directly importing Foundations.Equiv.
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

# 3. Negative controls: direct visibility still rejects TA.Fn; false witnesses fail for their exact reason.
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
# [Issue #52] --emit-core-dir batch emission, parity with --emit-core & adversarial controls
# ---------------------------------------------------------------------------
echo "  -> [Issue #52] --emit-core-dir hierarchical emission, --json compatibility & CLI error controls"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Issue #52 --emit-core-dir boundary test failed"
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

# 1. Positive: --emit-core-dir + --json emits every module in the graph matching --emit-core byte-for-byte.
out_dir = d52 / "emitted"
r_dir = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(out_dir), "--root", str(d52 / "src"), str(d52 / "src" / "Top.fj")],
    capture_output=True, text=True,
)
assert r_dir.returncode == 0, (r_dir.returncode, r_dir.stdout, r_dir.stderr)
rep = json.loads(r_dir.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

for rel in ("Sub/Base.fj", "Top.fj"):
    emitted_file = out_dir / rel
    assert emitted_file.is_file(), f"missing emitted core file {emitted_file}"
    r_one = subprocess.run(
        [feijoa, "check", "--emit-core", "--root", str(d52 / "src"), str(d52 / "src" / rel)],
        capture_output=True, text=True,
    )
    assert r_one.returncode == 0, (rel, r_one.returncode, r_one.stderr)
    assert emitted_file.read_text(encoding="utf-8") == r_one.stdout, f"mismatch between --emit-core-dir and --emit-core on {rel}"

# 2. Negative controls: conflicting flags, missing dir arg, unwritable target, failing source.
for label, args, exp_rc, exp_code in [
    ("conflict_emit_core", ["check", "--json", "--emit-core", "--emit-core-dir", str(out_dir), str(d52 / "src" / "Top.fj")], 2, "USAGE_ERROR"),
    ("conflict_goals", ["check", "--json", "--goals", "--emit-core-dir", str(out_dir), str(d52 / "src" / "Top.fj")], 2, "USAGE_ERROR"),
    ("missing_dir_arg", ["check", "--json", "--emit-core-dir"], 2, "USAGE_ERROR"),
]:
    rn = subprocess.run([feijoa, *args], capture_output=True, text=True)
    assert rn.returncode == exp_rc, (label, rn.returncode, rn.stdout, rn.stderr)
    diag = json.loads(rn.stderr.strip().splitlines()[-1])
    assert diag["code"] == exp_code, (label, diag)

# Unwritable target: regular file where a directory is expected -> IO_ERROR (exit 2).
blocking_file = d52 / "not_a_dir"
blocking_file.write_text("file", encoding="utf-8")
r_io = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(blocking_file), "--root", str(d52 / "src"), str(d52 / "src" / "Top.fj")],
    capture_output=True, text=True,
)
assert r_io.returncode == 2, (r_io.returncode, r_io.stdout, r_io.stderr)
assert json.loads(r_io.stderr.strip().splitlines()[-1])["code"] == "IO_ERROR", r_io.stderr

# Failing source: must exit 1 and must NOT write any files to --emit-core-dir.
bad_src = d52 / "src" / "Bad.fj"
bad_src.write_text("module Bad\ndef nope : Nat := true\n", encoding="utf-8")
bad_out = d52 / "bad_out"
r_bad = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(bad_out), "--root", str(d52 / "src"), str(bad_src)],
    capture_output=True, text=True,
)
assert r_bad.returncode == 1, (r_bad.returncode, r_bad.stdout, r_bad.stderr)
assert not bad_out.exists(), f"--emit-core-dir should not be created on rejected check: {list(bad_out.rglob('*'))}"
PY

# ---------------------------------------------------------------------------
# [M10.2] F6a Set Quotients (`Quot A R`) printing & negative CLI controls
# ---------------------------------------------------------------------------
echo "  -> [M10.2] F6a Set Quotients (--emit-core-dir & negative diagnostics)"
# Reads lib/.
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.2 Set Quotients boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_q = pathlib.Path(scratch_str) / "m102_quot"
out_core = d_q / "core"
d_q.mkdir(parents=True)

# 1. Check and print every module (--emit-core-dir) for examples/surface/Quotient.fj
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(out_core), "--root", "lib", "examples/surface/Quotient.fj"],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# 2. Negative controls: NOT_QUOT, boundary mismatch, and a `let` whose variable the relation of `coeQuot`
#    binds again (it has the wrong type because nothing captures it)
neg_cases = [
    ("not_quot_in", "NOT_QUOT", "def bad : Nat := quotIn zero\n"),
    ("not_quot_eq", "NOT_QUOT", "def bad : Nat := quotEq zero zero tt 0\n"),
    ("bad_bdry", "PATH_BOUNDARY_MISMATCH",
     "def bad : Path (Quot Bool (x y. Unit)) (quotIn true) (quotIn true) := <i> quotEq true false tt i\n"),
    ("let_cap_coequot", "TYPE_MISMATCH",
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
# [M10.3] Named Structures (`structure` / `extends` / `.field`) printing
#         and negative CLI diagnostics
# ---------------------------------------------------------------------------
echo "  -> [M10.3] Named Structures (--emit-core-dir, negative diagnostics)"
# Reads lib/.
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.3 Named Structures boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_s = pathlib.Path(scratch_str) / "m103_struct"
out_core = d_s / "core"
d_s.mkdir(parents=True)

# 1. Check and print every module (--emit-core-dir) for examples/surface/Algebra.fj
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(out_core), "--root", "lib", "examples/surface/Algebra.fj"],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# 3. Negative controls: NOT_STRUCT, UNKNOWN_FIELD, AMBIGUOUS_FIELD, UNKNOWN_QUAL_NAME, and a
#    `let` whose variable an inner binder reuses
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
    ("let_cap_proj", "PATH_BOUNDARY_MISMATCH",
     "structure P : U 0 where a : Nat end\n"
     "def bad (p : P) : Pi (q : P) -> Path Nat q.a q.a := let v := p in fun (p : P) => <i> v.a\n"),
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
# [M10.3s] Sections (`section` / `universe` / `variable` / `include` / `end`)
#          printing and proof-cannot-change-statement controls
# ---------------------------------------------------------------------------
echo "  -> [M10.3s] Sections (--emit-core-dir, proof-cannot-change-statement controls)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.3s Sections boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_sec = pathlib.Path(scratch_str) / "m103s_sec"
out_core = d_sec / "core"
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

# 1. Check and print (--emit-core-dir)
r_emit = subprocess.run([feijoa, "check", "--json", "--emit-core-dir", str(out_core), str(sec_file)], capture_output=True, text=True)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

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
# [M10.4b] F6b Homotopy Pushouts (`Pushout A B C f g`) printing & negative CLI controls
# ---------------------------------------------------------------------------
echo "  -> [M10.4b] F6b Homotopy Pushouts (--emit-core-dir & negative diagnostics)"
# Reads lib/.
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M10.4b Homotopy Pushouts boundary test failed"
import json, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_p = pathlib.Path(scratch_str) / "m104b_pushout"
out_core = d_p / "core"
d_p.mkdir(parents=True)

# 1. Check and print every module (--emit-core-dir) for examples/surface/Pushout.fj
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(out_core), "--root", "lib", "examples/surface/Pushout.fj"],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
rep = json.loads(r_emit.stdout)
assert rep["status"] == "ok" and all(d["assumptions"] == [] for d in rep["declarations"]), rep

# 3. Negative controls: NOT_PUSHOUT, boundary mismatch, and a `let` whose variable
#    pushoutRec or coePushout binds again
neg_cases = [
    ("not_pushout_inl", "NOT_PUSHOUT", "def bad : Nat := inlP zero\n"),
    ("not_pushout_inr", "NOT_PUSHOUT", "def bad : Nat := inrP zero\n"),
    ("not_pushout_glue", "NOT_PUSHOUT", "def bad : Nat := glueP zero 0\n"),
    ("not_pushout_rec", "NOT_PUSHOUT", "def bad (n : Nat) : Nat := pushoutRec (_. Nat) (a. a) (b. b) (_ _. zero) n\n"),
    ("bad_bdry", "PATH_BOUNDARY_MISMATCH",
     "def bad : Path (Pushout Bool Bool Unit (fun _ => true) (fun _ => false)) (inlP true) (inrP true) := <i> glueP tt i\n"),
    ("let_cap_coepushout", "TYPE_MISMATCH",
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
echo "  -> [Phase 11.4] import controls (--emit-core-dir, LSP parity, negatives)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Phase 11.4 import controls boundary test failed"
import json, os, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_imp = pathlib.Path(scratch_str) / "p114_imports"
out_core = d_imp / "core"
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

# 1. Check and print every module (--emit-core-dir)
r_emit = subprocess.run(
    [feijoa, "check", "--json", "--emit-core-dir", str(out_core), str(client)],
    capture_output=True, text=True,
)
assert r_emit.returncode == 0, (r_emit.returncode, r_emit.stdout, r_emit.stderr)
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

# 4. LSP parity + invalidation on import filter edit
sock = d_imp / "lsp.sock"
ctl = ["python3", "tools/feijoa-lsp-ctl.py", "--bin", feijoa, "--socket", str(sock), "--root", str(d_imp)]
try:
    r_ok = subprocess.run(ctl + ["check", str(client)], capture_output=True, text=True)
    assert r_ok.returncode == 0 and "ok" in r_ok.stdout, (r_ok.returncode, r_ok.stdout, r_ok.stderr)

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
echo "  -> [Phase 11.5] Module provenance (sources) in check --json (symlinks, space/UTF-8)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "Phase 11.5 module provenance test failed"
import json, os, pathlib, subprocess, sys

feijoa, scratch_str = sys.argv[1], sys.argv[2]
d_src = pathlib.Path(scratch_str) / "p115 café dir"
root_dir = d_src / "root dir"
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

# 1. By path, via symlink, and --goals (0 goals)
combos = [
    ("path", ["--root", str(root_dir), str(main_real)]),
    ("symlink", ["--root", str(root_dir), str(main_link)]),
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

    # 4. Line-number shift in Up -> Down still checks, as batch does.
    time.sleep(0.02)
    up.write_text(up_shifted, encoding="utf-8")
    assert check_ctl(down)[0] == 0
    assert check_batch(down) == 0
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
(d / "lib" / "D1.fj").write_text("module D1\n\ndef x : Nat :=\n")                       # the parser runs out of tokens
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
    for flags in ([], ["--goals"]):
        diag = check(rel, *flags)
        assert diag["stage"] == exp_stage and diag["module"] == "Foo.Bar", (rel, flags, diag)
        assert diag["span"]["line"] in (3, 4), (rel, flags, diag)
    r_ext = subprocess.run([feijoa, "extract", "--json", "--entry", "Foo.Bar.a", str(d / rel)],
                           capture_output=True, text=True)
    assert r_ext.returncode == 1 and json.loads(r_ext.stderr)["module"] == "Foo.Bar", r_ext.stderr
human_bar = subprocess.run([feijoa, "check", str(d / "Foo" / "Bar.fj")], capture_output=True, text=True)
assert human_bar.returncode == 1 and human_bar.stderr.startswith("Foo.Bar:4:1: error[parse/"), human_bar.stderr

for rel, exp_stage in (("my-headerless.fj", "parse"), ("my-bad-hdr.fj", "parse"), ("my-lex-hdr.fj", "lex")):
    for flags in ([], ["--goals"]):
        diag = check(rel, *flags)
        assert diag["stage"] == exp_stage and diag["module"] is None, (rel, flags, diag)
        assert diag["span"]["line"] >= 1, (rel, flags, diag)
human_hdr = subprocess.run([feijoa, "check", str(d / "my-headerless.fj")], capture_output=True, text=True)
assert human_hdr.returncode == 1 and human_hdr.stderr.startswith("1:1: error[parse/"), human_hdr.stderr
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
    assert d_c3["line"] == 3 and d_c3["code"] == "TYPE_MISMATCH" and "in module Broken at 2:18:" in d_c3["message"], d_c3

    r_el = s.check(str(w / "CElab.fj"))
    assert not r_el["ok"] and len(r_el["diagnostics"]) == 1, r_el
    d_el = r_el["diagnostics"][0]
    assert d_el["line"] == 3 and d_el["code"] == "UNKNOWN_NAME" and "in module BrokenElab at 2:18:" in d_el["message"], d_el

    r_ind = s.check(str(w / "CIndirect.fj"))
    assert not r_ind["ok"] and len(r_ind["diagnostics"]) == 1, r_ind
    d_ind = r_ind["diagnostics"][0]
    assert d_ind["line"] == 1 and d_ind["code"] == "TYPE_MISMATCH" and "in module Broken at 2:18:" in d_ind["message"], d_ind

    r_miss = s.check(str(w / "CMissing.fj"))
    assert not r_miss["ok"] and len(r_miss["diagnostics"]) == 1, r_miss
    d_miss = r_miss["diagnostics"][0]
    assert d_miss["line"] == 3 and d_miss["code"] == "MISSING_MODULE" and "Missing" in d_miss["message"], d_miss
finally:
    s.close()
PY

echo "  -> [#142/#158] LSP checking obeys import visibility, root isolation, and unqualified ambiguity refusal"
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

# 1. #142: an unimported module that is open (`Secret`) stays invisible to `NoImp`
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
stray_client_fj = w / "proj" / "StrayClient.fj"
stray_client_fj.write_text("module StrayClient\nimport Q.Dep\ndef use : Nat := strayOnly\n")
# 3. #158 Part 2: ambiguous `M1` + `M2` vs repeated `import M1` + `import M1 as A`
(w / "root" / "M1.fj").write_text("module M1\ndef dup : Nat := zero\n")
(w / "root" / "M2.fj").write_text("module M2\ndef dup : Bool := true\n")
amb_fj = w / "proj" / "Amb.fj"
amb_fj.write_text("module Amb\nimport M1\nimport M2\ndef bad : Nat := dup\ndef q1 : Nat := M1.dup\ndef q2 : Bool := M2.dup\n")
dup_imp_fj = w / "proj" / "DupImp.fj"
dup_imp_fj.write_text("module DupImp\nimport M1\nimport M1 as A\ndef ok : Nat := dup\ndef okA : Nat := A.dup\n")
s = FeijoaLspSession(root_dir=str(w / "root"), fallback_dir=str(w / "proj"), feijoa_bin=feijoa)
try:
    s.ensure_started()
    # #142: keep `Secret.fj` open simultaneously; `NoImp.fj` must not see `Secret.secretVal`
    s._send_doc_and_wait_diags(path_to_uri(secret_fj), str(secret_fj.resolve()), secret_fj.read_text(), speculative=False)
    r_noimp = s.check(str(noimp_fj))
    assert not r_noimp["ok"] and any(d.get("code") == "UNKNOWN_QUAL_NAME" for d in r_noimp["diagnostics"]), r_noimp
    # #158 Part 1a: keep `stray/Q/Dep.fj` open simultaneously; `Client.fj` checks against `root/Q/Dep.fj`
    s._send_doc_and_wait_diags(path_to_uri(stray_dep), str(stray_dep.resolve()), stray_dep.read_text(), speculative=False)
    assert s.check(str(client_fj))["ok"]
    assert not s.check(str(stray_client_fj))["ok"]
    # #158 Part 2: ambiguous unqualified `dup` is refused; `import M1` + `import M1 as A` is not ambiguous
    r_amb = s.check(str(amb_fj))
    assert not r_amb["ok"] and any(d.get("code") == "AMBIGUOUS_NAME" for d in r_amb["diagnostics"]), r_amb
    assert s.check(str(dup_imp_fj))["ok"]
finally:
    s.close()
# 4. #158 Part 1b: two directories `wt1` and `wt2` with byte-identical `Q/Dep.fj` (`modPrefixCache` hit)
#    both check.
empty_root = w / "empty_root"
empty_root.mkdir()
for wt in (w / "wt1", w / "wt2"):
    (wt / "Q" / "Dep.fj").write_text("module Q.Dep\ndef val : Nat := zero\n")
    (wt / "Client.fj").write_text("module Client\nimport Q.Dep\ndef use : Nat := val\n")
s_wt = FeijoaLspSession(root_dir=str(empty_root), feijoa_bin=feijoa)
try:
    assert s_wt.check(str(w / "wt1" / "Client.fj"))["ok"]
    assert s_wt.check(str(w / "wt2" / "Client.fj"))["ok"]
finally:
    s_wt.close()
PY

echo "  -> [#185] feijoa check attributes name and level errors to their defining module (both root and imported)"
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
    ("ExpTerm", "def bad : Nat := Nat\n", "NOT_UNIVERSE"),
]

for mod_name, body, want_code in cases:
    dep = w / f"{mod_name}.fj"
    dep.write_text(f"module {mod_name}\n" + body)
    # 1. Direct root check reports module == mod_name
    r_root = subprocess.run([feijoa, "check", "--json", str(dep)], capture_output=True, text=True)
    assert r_root.returncode == 1, (mod_name, r_root.returncode, r_root.stderr)
    d_root = json.loads(r_root.stderr)
    assert d_root.get("stage") == "elab" and d_root.get("code") == want_code and d_root.get("module") == mod_name, (mod_name, d_root)
    # 2. Imported check reports module == mod_name (never null or the importer!)
    client = w / f"Client_{mod_name}.fj"
    client.write_text(f"module Client_{mod_name}\nimport {mod_name}\ndef z : Nat := zero\n")
    r_imp = subprocess.run([feijoa, "check", "--json", str(client)], capture_output=True, text=True)
    assert r_imp.returncode == 1, (mod_name, r_imp.returncode, r_imp.stderr)
    d_imp = json.loads(r_imp.stderr)
    assert d_imp.get("stage") == "elab" and d_imp.get("code") == want_code and d_imp.get("module") == mod_name, (mod_name, d_imp)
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

echo "  -> [test-runner] --list, 0-match section hints, and bench.sh FEIJOA_BIN_OVERRIDE fail-closed controls, and no undeclared file under Bazel"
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

# Bazel sets TEST_SRCDIR for every test. There bazel/gate_test.sh must hide the files that the test
# does not declare: if a script could read one, a change to it would leave a stale pass in the cache.
if "TEST_SRCDIR" in os.environ:
    seen = [p for p in (".git", "BUILD.bazel", "Main.lean", "docs", "scripts/verify.sh") if os.path.lexists(p)]
    assert not seen, f"UNDECLARED_FILES_VISIBLE: this Bazel test sees files it does not declare: {seen}"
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
        r = subprocess.run([feijoa, "check", str(fp)], capture_output=True, text=True, timeout=10)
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
r_bad = subprocess.run([feijoa, "check", "--json", str(bad_fp)], capture_output=True, text=True, timeout=10)
assert r_bad.returncode == 1 and json.loads(r_bad.stderr).get("code") == "TYPE_MISMATCH", (r_bad.returncode, r_bad.stderr)
PY

echo "  -> [#98] Twice-used let chains with implicits emit O(n) shared core (<15 KB at n=36 vs 10.2 MB at n=18 before) and check through LSP"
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

    e18 = subprocess.run([feijoa, "check", "--emit-core", str(f18)], capture_output=True, text=True, timeout=10)
    e36 = subprocess.run([feijoa, "check", "--emit-core", str(f36)], capture_output=True, text=True, timeout=10)
    assert e18.returncode == 0, (tag, e18.returncode, e18.stderr)
    assert e36.returncode == 0, (tag, e36.returncode, e36.stderr)
    sz18, sz36 = len(e18.stdout.encode()), len(e36.stdout.encode())
    assert sz18 < 10_000 and sz36 < 15_000 and sz36 < 2.5 * sz18, (tag, sz18, sz36)
    assert e36.stdout.count("(fun (a") >= 36, (tag, e36.stdout.count("(fun (a"))

    def bench_check(fp: pathlib.Path) -> float:
        samples = []
        for _ in range(3):
            t0 = time.perf_counter()
            r = subprocess.run([feijoa, "check", str(fp)], capture_output=True, text=True, timeout=10)
            dt = time.perf_counter() - t0
            assert r.returncode == 0, (fp, r.returncode, r.stderr)
            samples.append(dt)
        return statistics.median(samples)

    t18, t36 = bench_check(f18), bench_check(f36)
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

echo "  -> [#125] check --stats --json: deterministic allocation counts that leave verdicts unchanged, N/2N/4N ladders for #97, #98, #152, #249, #258, #301, #412, #493, #623, #668, #700, D17, D18, #409 (with a ceiling a slot), extract --stats ladders for arity, Q and #503"
# Reads lib/.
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

def w603(n):  # n unused lets with implicits (#603: each step read every let value's metavariables again, cubic)
    body = "".join(f"  let q{i} : x = x := trans p p in\n" for i in range(n))
    return (f"module R603x{n}\n{TRANS}theorem t (x : Nat) (p : x = x) : x = x :=\n{body}  p\n", [], 0)

def w98(n):   # twice-used let chain (#98: a zeta-expanded let copied per use)
    body = "".join(f"  let a{i} := trans {'p' if i == 1 else f'a{i-1}'} {'p' if i == 1 else f'a{i-1}'} in\n"
                   for i in range(1, n + 1))
    return (f"module R98x{n}\n{TRANS}theorem t (x : Nat) (p : x = x) : x = x :=\n{body}  a{n}\n", [], 0)

def w249(n):  # n nested checked lambdas (#249: kNone evaluated eagerly, 2^n)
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
    return (hdr + go(n - 1, "p") + "\n", [], 0)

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
def blow (n : Nat) : Bool -> Bool :=
  match n return (k. Bool -> Bool) with
  | zero => fun b => true
  | succ k => fun b => andb (blow k true) (blow k b)
  end
theorem t : blow ({num}) true = true := <i> true
"""
# D10's blow n does 2^n work at any fuel. Its two recursive calls have different arguments, so the
# evaluator cannot share them (#623).
def wBlow(n):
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

# Three ways in which the comparison of terms asked the same question twice at each level (#677). 20 links of the
# first took 8.6 s, and 18 levels of the others 4.8 s and 2.4 s. The table keeps answers only after the first 4,096
# steps, so the ladders start at 20.
def w677(n):  # two chains of n definitions that each use the one before twice
    args = "(op : Nat -> Nat -> Nat) (z : Nat)"
    defs = "".join(f"def {c}0 {args} : Nat := z\n" +
                   "".join(f"def {c}{i + 1} {args} : Nat := op ({c}{i} op z) ({c}{i} op z)\n" for i in range(n))
                   for c in "ab")
    return f"module R677{n}\n{defs}theorem t {args} : Path Nat (a{n} op z) (b{n} op z) := <i> a{n} op z\n", [], 0

def w677a(n):  # the first with an argument of 300 leaves, so that each question has 4,000 nodes or more
    # The steps must raise the limit on a question first, which they have done by 40 links. 160 take 3 s.
    args = "(op : Nat -> Nat -> Nat) (z : Nat)"
    def tree(k): return "z" if k == 1 else f"op ({tree(k // 2)}) ({tree(k - k // 2)})"
    src, flags, expect = w677(n)
    return src.split("theorem")[0] + (f"theorem t {args} : Path Nat (a{n} op ({tree(300)})) (b{n} op ({tree(300)})) := "
                                      f"<i> a{n} op ({tree(300)})\n"), flags, expect

AXIOMS677 = "axiom P : Nat -> Nat -> Nat\naxiom Q : Nat -> U 0\n"
def w677i(n):  # an argument that the definition ignores differs, so comparing the arguments fails and is tried again
    chain = "".join(f"def f{i + 1} (x : Nat) : Nat := P (f{i} x) (f{i} x)\n" for i in range(n))
    return (f"module R677i{n}\n{AXIOMS677}def one (x : Nat) : Nat := x\ndef f0 (x : Nat) : Nat := P x x\n{chain}"
            f"def g (x c : Nat) : Nat := f{n} x\ndef t (a b c : Nat) (q : Q (g (one a) b)) : Q (g a c) := q\n", [], 0)

def w677d(n):  # the same with n nested calls
    a, one_a = "d (" * n + "a" + ")" * n, "d (" * n + "one a" + ")" * n
    return (f"module R677d{n}\n{AXIOMS677}def one (x : Nat) : Nat := x\ndef d (x : Nat) : Nat := P x x\n"
            f"def g (x c : Nat) : Nat := x\ndef t (a b c : Nat) (q : Q (g ({one_a}) b)) : Q (g ({a}) c) := q\n", [], 0)

def w720(n):  # two chains of function types: each link asks for the one before twice, once under one more variable
    defs = "".join(f"def {c}0 (X : U 0) : U 0 := X\n" +
                   "".join(f"def {c}{i + 1} (X : U 0) : U 0 := cPi (x : {c}{i} X) -> {c}{i} X\n" for i in range(n))
                   for c in "ab")
    return f"module R720{n}\n{defs}theorem t (X : U 0) : Path (U 0) (a{n} X) (b{n} X) := <i> a{n} X\n", [], 0

# 1. Usage: --stats needs --json and refuses runs that list goals or emit files.
good = write("StatsGood", f"module StatsGood\n{TRANS}theorem t (x : Nat) (p : x = x) : x = x := trans p p\n")
bad = write("StatsBad", "module StatsBad\ntheorem t (x : Nat) (p : x = succ x) : x = x := p\n")
missing = write("StatsImp", "module StatsImp\nimport Nope\ntheorem t (x : Nat) (p : x = x) : x = x := p\n")
for extra in ([], ["--json", "--goals"], ["--json", "--emit-core-dir", str(scratch / "e")], ["--emit-core"]):
    r = check(good, "--stats", *extra)
    assert r.returncode == 2 and "USAGE_ERROR" in r.stderr, (extra, r.returncode, r.stderr)
assert not (scratch / "e").exists()

# 2. Verdicts: the report or diagnostic with --stats is the one without it plus a "stats" field,
# on acceptance and rejection, and on a missing import (MISSING_MODULE comes from
# the check function, so it carries "stats" too); the counts repeat exactly, also under --timeout-ms.
for path, expect in ((good, 0), (bad, 1), (missing, 1)):
    plain = check(path, "--json")
    assert plain.returncode == expect, (path, plain.returncode, plain.stderr)
    with_stats = stats_of(path, expect=expect)
    st = with_stats.pop("stats")
    assert with_stats == json.loads(plain.stdout if expect == 0 else plain.stderr), (path, with_stats)
    assert st["loadedModules"] == 1 and st["sourceBytes"] == len(path.read_bytes()) and st["allocations"] > 0, st
    again = stats_of(path, expect=expect)["stats"]
    timed = stats_of(path, "--timeout-ms", "20000", expect=expect)["stats"]
    assert again == st == timed, (path, st, again, timed)
assert stats_of(bad, expect=1)["code"] == "TYPE_MISMATCH"
assert stats_of(missing, expect=1)["code"] == "MISSING_MODULE"

# 3. Ladders. Each workload runs at N, 2N and 4N (issue #365). It fails if either doubling ratio
# exceeds 1.25 * 2^p, or if the exponent rises: log2 of the second ratio exceeds log2 of the first by
# more than RISE (tests/growth.py). A polynomial's ratio climbs towards 2^degree from below as lower-order
# terms fade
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
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, "tests")
from growth import ladder_failure

def allocations(name, wl, n):
    src, args, expect = wl(n)
    out = stats_of(write(f"{name.strip('#').replace('/#', '_')}_{n}", src), *args, expect=expect)
    if expect == 1:
        assert out["code"] == ("PATH_BOUNDARY_MISMATCH" if name.startswith("#700") else "TYPE_MISMATCH"), out
    return out["stats"]["allocations"]

def ladder(name, wl, n, p):
    return ladder_failure(name, [(n * k, allocations(name, wl, n * k)) for k in (1, 2, 4)], p)

def w721(n, ty, length="len env"):  # n lets that leave out an argument (#721: each open argument copied the lets before it)
    lets = "".join(f"  let k{i}{ty} := both k{i - 1} (pt a) in\n" for i in range(1, n + 1))
    return (f"module R721x{n}\n"
            "def len (l : List Nat) : Nat := match l with | nil => 0 | cons x xs => succ (len xs) end\n"
            "def Pt {env : List Nat} : U 0 := Nat * Path Nat (@) (@)\n".replace("@", length) +
            f"def pt {{env : List Nat}} (n : Nat) : @Pt env := (n, <_> {length})\n"
            "def both {env : List Nat} (p q : @Pt env) : @Pt env := (fst p, snd q)\n"
            f"def t (a : Nat) : Nat :=\n  let env : List Nat := cons a nil in\n  let k0 : @Pt env := pt a in\n{lets}  a\n",
            [], 0)

CASES = [("#97", w97, 16, 2), ("#98", w98, 16, 2), ("#603", w603, 60, 2), ("#249", w249, 10, 1), ("D17", wD17, 4096, 0),
         ("D18", wD18, 15, 2), ("#301h", w301h, 8, 2), ("#301s/#152", w301s, 16, 2),
         ("#258", w258, 10, 1), ("#412t", w412t, 5, 2), ("#412q", w412q, 5, 2),
         ("#677", w677, 20, 1), ("#677a", w677a, 40, 1), ("#677i", w677i, 20, 1),
         ("#720", w720, 20, 1)]
for name, wl, n, p in CASES:
    why = ladder(name, wl, n, p)
    assert why is None, why

# #677: n nested calls ask about n questions of up to 2n nodes, and each look-up reads one. The count for 20 is mostly
# that of the first 4,096 steps, which keep no answer.
base = allocations("#677d", w677d, 20)
why = ladder_failure("#677d", [(n, allocations("#677d", w677d, n) - base) for n in (40, 80, 160)], 3)
assert why is None, why

# #677: comparisons whose questions all differ, with a limit on the time, because what was slow allocates little.
# The first has 2^14 leaves that differ only deep in the type of their variable. While the hash did not read that far,
# each look-up passed all questions before it: 16.7 s, and 657 s for 2^16 leaves. It takes about 1 s. In the second all
# 2^13 leaves are under 1,000 variables and use the first one. Halving a number of 1,000 bits for each variable took
# 12 s. It takes about 1.5 s.
TREE = ("axiom Q : Nat -> U 0\naxiom Pair : U 0 -> U 0 -> U 0\naxiom W : U 0 -> U 0 -> U 0\n"
        "def dbl (k : Nat) : Nat := match k with | zero => zero | succ j => succ (succ (dbl j)) end\n"
        "def p (n : Nat) : U 0 := Q n\ndef q (n : Nat) : U 0 := Q n\n")
def leaves(leaf):
    return TREE + "".join(
        f"def t{c} (n x k : Nat) : U 0 := match n with | zero => {leaf.replace('LEAF', c)} "
        f"| succ m => Pair (t{c} m x (dbl k)) (t{c} m x (succ (dbl k))) end\n" for c in "pq")
def same(name, depth, leaf, variables):
    return write(name, f"module {name}\n{leaves(leaf)}theorem t {variables} : "
                       f"Path (U 0) (tp {depth} x0 0) (tq {depth} x0 0) := <i> tp {depth} x0 0\n")
DEEP = "cSigma (_ : Nat) * " + "W Nat (" * 10 + "cPathP (_. Nat) 0 k" + ")" * 10
for path in (same("R677deep", 14, f"cPi (y : {DEEP}) -> LEAF (fst y)", "(x0 : Nat)"),
             same("R677vars", 13, "Pair (LEAF x) (LEAF k)", " ".join(f"(x{i} : Nat)" for i in range(1000)))):
    r = subprocess.run([feijoa, "check", str(path)], capture_output=True, text=True, timeout=8)
    assert r.returncode == 0, (path.name, r.returncode, r.stderr[:500])

# #721: from 4 to 8 `let`s with a type it was 132,553 -> 4,878,637 allocations, and 118,055 -> 7,578,970 without.
for name, ty in (("#721t", " : @Pt env"), ("#721", "")):
    base = allocations(name, lambda n: w721(n, ty), 0)
    why = ladder_failure(name, [(n, allocations(name, lambda n: w721(n, ty), n) - base) for n in (2, 4, 8)], 2)
    assert why is None, why
# The same chain is refused if the type doesn't depend on the argument, because nothing determines it then. That took
# as long: 8 `let`s cost 25,070,243 allocations before the error, and 105,107 now.
out = stats_of(write("R721u", w721(8, "", "0")[0]), expect=1)
assert out["code"] == "UNSOLVED_META" and out["stats"]["allocations"] < 1_000_000, out

# #660: a `let` reads all that follows it to count the uses of its variable. It computed the type of every
# application there too, and here each type unfolds through 20 names: 15 more `let`s before 200
# applications cost about 428,000 allocations, and 44,000 without the types.
def w660(n):
    ops = "def Op0 : U 0 := Nat -> Nat\n" + "".join(f"def Op{i} : U 0 := Op{i - 1}\n" for i in range(1, 21))
    lets = "".join(f"  let y{i} : Nat := plus y{i - 1} y{i - 1} in\n" for i in range(1, n + 1))
    return (f"module R660x{n}\n{ops}def f : Op20 := fun n => n\n"
            "def plus (n m : Nat) : Nat :=\n  match n with\n  | zero => m\n  | succ k => succ (plus k m)\n  end\n"
            f"def t (x y0 : Nat) : Nat :=\n{lets}  plus y{n} ({'f (' * 200}x{')' * 200})\n", [], 0)
more = allocations("#660", w660, 16) - allocations("#660", w660, 1)
assert more <= 100_000, f"#660: 15 more lets cost {more} allocations"

# #493: the winding number of n loops is a coercion along n nested Glue types. The Glue rule copies
# its tube, so while it kept a tube that no face reaches, each loop doubled the cost: the counts above
# the module's own at 2, 4 and 8 loops were 383,787 -> 2,446,361 -> 46,949,089, and 20 loops ran out of
# memory. They grow about quadratically now. The ladder stops at 8 loops, where the
# defect already took 0.5 GB (1.5 GB for the inverse loops), so that a regression cannot exhaust memory.
LOOPS = pathlib.Path("examples/surface/LoopSpace.fj").read_text()
def w493(decode, side):
    return lambda n: (LOOPS + (f"theorem w493 : winding ({decode} {n}) = {side} {n} := <_> {side} {n}\n" if n else ""),
                      ["--root", "lib"], 0)
for name, wl in (("#493p", w493("decodePos", "inl")), ("#493n", w493("decodeNeg", "inr"))):
    base = allocations(name, wl, 0)
    why = ladder_failure(name, [(n, allocations(name, wl, n) - base) for n in (2, 4, 8)], 2)
    assert why is None, why

# #668: a body that is refused under n nested annotations. The matcher compared the same two terms again for
# each order in which it could skip an annotation of core, so the count doubled with each: 294,305 at n = 8
# and 4,211,489 at n = 16. Now it asks each question once, and there are about n^2 of them.
def refused(n):
    e = "((g : Pi (b : Bool) -> Pi {A : U 0} -> El A -> El A) true b)"  # refused, which is #236
    for _ in range(n):
        e = f"({e} : Bool)"
    out = stats_of(write(f"R668_{n}", f"module R668_{n}\ndef g (b : Bool) {{A : U 0}} (x : El A) : El A := x\n"
                         f"def f (b : Bool) : Bool := {e}\n"), expect=1)
    assert out["code"] == "SURFACE_BODY_MISMATCH", out
    return out["stats"]["allocations"]
base = refused(0)
why = ladder_failure("#668", [(n, refused(n) - base) for n in (32, 64, 128)], 2)
assert why is None, why

# #673: 2 * n `let`s of equal value, half of them kept in core. The matcher tried them all for each kept one:
# 16 took 1.1 s and 18 took 5.1 s. Now core says which one it keeps.
def equal_lets(n):
    body = "zero"
    for i in range(n):
        body = f"(add x{i} (add y{i} (add y{i} {body})))"
    lets = "".join(f"  let x{i} := zero in let y{i} := zero in\n" for i in reversed(range(n)))
    return f"module E{n}\ndef add (a b : Nat) : Nat := succ b\ndef f : Nat :=\n{lets}  {body}\n", [], 0
base = allocations("#673", equal_lets, 0)
why = ladder_failure("#673", [(n, allocations("#673", equal_lets, n) - base) for n in (8, 16, 32)], 2)
assert why is None, why

# #613: a chain of 700 `let`s needs no larger --fuel. The matcher ran out of it, and called that a mismatch.
lets = "".join(f"  let y{i + 1} := b y{i} in\n" for i in range(700))
r = check(write("L613", f"module L613\ndef g (y0 : Nat) (b : Nat -> Nat) : Nat :=\n{lets}  y700\n"))
assert r.returncode == 0, r.stderr[-500:]

# Three inputs that a table of answers can make slow without allocating more. Each has a limit on its time instead.
def in_time(name, src):
    r = check(write(name, f"module {name}\ndef add (a b : Nat) : Nat := a\ndef t : Nat :=\n{src}\n"),
              "--timeout-ms", "15000", "--fuel", "100000")
    assert r.returncode == 0, (name, r.stderr[-500:])
def tree(lo, hi, leaf):
    if hi - lo == 1: return leaf.format(lo)
    return f"(add {tree(lo, (lo + hi) // 2, leaf)} {tree((lo + hi) // 2, hi, leaf)})"
# 16,384 parts of one size, each of which core can say in two ways. Found by their sizes, each answer was compared with
# all others: 60 s. Now 0.5 s.
in_time("Wide", tree(0, 16384, "(let y : Nat := {} in y)"))
# 16,000 annotations inside each other. A key that reads the whole question took 17 s for 8,000. Now 0.2 s.
in_time("Deep", "(" * 16000 + "0" + " : Nat)" * 16000)
# 8,192 questions under 50 `let`s with 200 additions each. A key that reads the scope took 42 s. Now 1 s.
big = lambda k: "(add " * 200 + str(k) + "".join(f" {j})" for j in range(200))
lets, uses = "".join(f"  let y{i} := {big(i)} in\n" for i in range(50)), "0"
for i in range(50):
    uses = f"(add y{i} {uses})"
in_time("Scope", f"{lets}  add {tree(0, 8192, '({} : Nat)')} {uses}")

# #700: a coercion or a composition at a sum or list type that is stuck is evaluated once. While it was
# evaluated again as an fhcom, each level evaluated the one below it twice. Nesting the coercion of an identity
# function took 1.8 million allocations at 6 levels and 28 million at 8. Nesting compositions in each
# other's sides took 26 times as many at 10 levels as at 5, and now 5 times. The type of that program
# repeats the term, so its source grows faster than n and its exponent still rises at these sizes:
# it has a bound on one ratio instead of a ladder. Both programs are refused, since a composition or
# coercion of a variable in a sum type is stuck. The time limit stops a regression.
SUMID = "fun x => match x with | inl y => inl y | inr z => inr z end"
def w700c(n):
    t = SUMID
    for _ in range(n):
        t = f"coe (_. Sum A A -> Sum A A) 0 1 ({t})"
    return (f"module R700c{n}\ntheorem t (A : U 0) : Path (Sum A A -> Sum A A) ({t}) ({SUMID}) := <i> {SUMID}\n",
            ["--timeout-ms", "20000"], 1)
def w700s(n):
    side = "p @ i0"
    for m in range(1, n + 1):
        side = f"com (_. Sum A A) 0 {'1' if m == n else f'i{m}'} [k{m} = 0 -> i{m-1}. {side}] (inl a)"
    binders = ["".join(f"<k{j}> " for j in range(m, n + 1)) for m in range(1, n + 2)]
    ty = f"Path (Sum A A) ({side}) (same A ({side}))"
    for m in range(n, 0, -1):
        ends = [f"({binders[m]}<_> {side.replace(f'k{m} ', f'{e} ')})" for e in (0, 1)]
        ty = f"PathP (k{m}. {ty}) {ends[0]} {ends[1]}"
    return (f"module R700s{n}\ndef same (A : U 0) (x : Sum A A) : Sum A A := match x with"
            " | inl y => inl y | inr z => inr z end\n"
            f"theorem t (A : U 0) (a : A) (x : Sum A A) (p : Path (Sum A A) (inl a) x) : {ty} := {binders[0]}<_> {side}\n",
            ["--timeout-ms", "20000"], 1)
why = ladder("#700 coercions", w700c, 5, 2)
assert why is None, why
s5, s10 = allocations("#700 sides", w700s, 5), allocations("#700 sides", w700s, 10)
assert s10 < 8 * s5, f"#700 sides: {s5} allocations at 5 levels, {s10} at 10"
# Accepted: a composition in the side of another, where the outer face `i = 0` decides the first `split`. A
# stuck composition whose side has been evaluated on `j = 0` alone has lost that `split`, and was refused.
def w700split(ty, value):
    return lambda n: (f"""module R700split{ty}
theorem t : Path (Path (Path {ty} {value} {value}) (<_> {value}) (<_> {value}))
    (<j> <i> hcom {ty} 0 1 [i = 0 \\/ i = 1 -> k. hcom {ty} 0 1 [j = 0 -> l.
        split [i = 0 \\/ j = 0 -> split [i = 0 /\\ j = 0 -> {value} | i = 1 /\\ j = 0 -> {value}]
              | i = 1 -> {value}]] {value}] {value})
    (<j> <i> {value}) := <_> <j> <i> {value}
""", [], 0)
for ty, value in (("Nat", "1"), ("Bool", "true")):
    allocations(f"#700 split {ty}", w700split(ty, value), 1)

# #623: a recursive result, or an argument, that is used twice is computed once. While the evaluator
# computed it again at each use, every program here took 2^n steps and stopped only at the time limit.
XOR = """def nxor (a b : Bool) : Bool :=
  match a with
  | true => (match b with | true => false | false => true end)
  | false => b
  end
"""
def w623(source, claim):
    return lambda n: (f"module R623_{n}\n{XOR}{source}\ntheorem t : Path Bool ({claim.format(n=n)}) := <i> false\n", [], 0)
for name, wl in (
    ("#623 result", w623("def f (n : Nat) : Bool := match n with | zero => true | succ k => nxor (f k) (f k) end",
                         "f {n}) (false")),
    ("#623 argument", w623("def twice (a : Bool) : Bool := nxor a a\n"
                           "def f (n : Nat) : Bool := match n with | zero => true | succ k => twice (f k) end",
                           "f {n}) (false")),
    # Three steps lead from (true, false) back to it, and each n is a multiple of 3.
    ("#623 pair", w623("def f (n : Nat) : Sigma (_ : Bool) * Bool := match n with | zero => (true, false)"
                       " | succ k => (snd (f k), nxor (fst (f k)) (snd (f k))) end", "snd (f {n})) (false")),
    ("#623 accumulator", w623("def f (n : Nat) : Bool -> Bool := match n return (k. Bool -> Bool) with"
                              " | zero => fun a => a | succ k => fun a => f k (nxor a a) end", "f {n} true) (false")),
    # The same for a definition: each one here uses the one before twice (#636).
    ("#636 definitions", lambda n: w623("def b0 : Bool := true\n" + "".join(
        f"def b{i} : Bool := nxor b{i - 1} b{i - 1}\n" for i in range(1, n + 1)), "b{n}) (false")(n)),
):
    why = ladder(name, wl, 48, 1)
    assert why is None, why

# #623's own program: the search for a value that n + 1 points in Fin n take twice. Its cost grew by
# about 1.6 for each point; now it grows like a power of n, from 135,000 allocations above those of the
# imports at n = 8 to 10.6 million at n = 32.
def w623s(n):
    return ("module R623s\nimport Foundations.Naturals\nimport Hierarchy.Fin\nimport Hierarchy.FinSegments\n"
            "import Hierarchy.FinNat\nimport Combinatorics.FiniteType\nimport Combinatorics.FiniteDecidable\n"
            "import Combinatorics.FiniteInjSurj\ndef repeated_in (n : Nat) : Nat :=\n"
            "  fst (@finite_enumeration_repeats.{0} (Fin (succ n)) finite_fin (fun k => @fin_nat n k))\n"
            + (f"theorem t : Path Nat (repeated_in {n - 1}) 0 := <i> 0\n" if n else ""), ["--root", "lib"], 0)
with ThreadPoolExecutor(4) as pool:
    found = list(pool.map(lambda n: allocations("#623 search", w623s, n), (0, 8, 16, 32)))
why = ladder_failure("#623 search", [(n, a - found[0]) for n, a in zip((8, 16, 32), found[1:])], 4)
assert why is None, why

# 4. Negative controls. D10's blow n does 2^n work, and the counter must see it. A planted quadratic,
# declared linear (p = 1), passes the N-vs-2N check this block ran before #365 at N = 16 but fails the
# ladder on its 2N-to-4N ratio. blow declared with a loose bound (p = 6) stays under the ratio bound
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

q = [(n, allocations("Quad", wQuad, n)) for n in (16, 32, 64)]
assert q[1][1] <= 2.5 * q[0][1], f"planted quadratic: the old N-vs-2N check should pass at N = 16: {q}"
why = ladder_failure("Quad", q, 1)
assert why is not None and why.startswith("Quad: ratio ") and "from 2N to 4N exceeds the bound 2.5" in why, (why, q)
why = ladder("Blow", wBlow, 3, 6)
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

# #503: the extractor's own `Glue` rule doubled an unreachable tube at each nested composition, as the
# kernel's did in #493. The entry is the winding number of n loops, counted above n = 0.
def xWinding(decode, n):
    return (LOOPS + f"def w503 : Sum Nat Nat := winding ({decode} {n})\n", "Surface.LoopSpace.w503", ["--root", "lib"])

for tag, decode in (("p", "decodePos"), ("n", "decodeNeg")):
    with ThreadPoolExecutor(4) as pool:
        ws = list(pool.map(lambda n: extract_allocations(f"XW503{tag}{n}", *xWinding(decode, n)), (0, 2, 4, 8)))
    why = ladder_failure(f"extract winding #503{tag}", [(n, a - ws[0]) for n, a in zip((2, 4, 8), ws[1:])], 2)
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

echo "  -> [#697] Looking up failed terms costs little: two searches over finite types, a long chain of successors, and nested functions that each need a second attempt (#703)"
# Reads lib/.
python3 - "$feijoa_bin" "$scratch" <<'PY'
import json, pathlib, resource, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "u697"
scratch.mkdir()

def run(command, name, src, *args):
    """The report of `feijoa`, and its processor time."""
    path = scratch / f"{name}.fj"
    path.write_text(f"module {name}\n{src}")
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    r = subprocess.run([feijoa, command, "--json", "--stats", "--root", "lib", "--fuel", "1000000000", str(path), *args],
                       capture_output=True, text=True, timeout=240)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    assert r.returncode == 0, (command, name, r.returncode, r.stderr[-500:])
    return json.loads(r.stdout), after.ru_utime - before.ru_utime

def extract(name, src):
    return run("extract", name, src, "--entry", f"{name}.e", "--output", str(scratch / f"{name}.lean"))

ANY = """import Foundations.Prelude
import Foundations.Naturals
import Hierarchy.Fin
def anyFin (n : Nat) : (Fin n -> Bool) -> Bool :=
  match n return (k. (Fin k -> Bool) -> Bool) with
  | zero => fun p => false
  | succ m => fun p => match p (inr tt) with | true => true | false => anyFin m (fun x => p (inl x)) end
  end
"""

# Once a term has failed, the extractor looks up every term before it tries it. The lookup read the types of
# all variables that the term needs, so a search over all pairs of `Fin 100` cost 30.4M allocations, and 21.8M
# after the repair. The evaluator that computes each argument once (#623) makes more steps for a search that
# uses nothing twice: 35.9M now, and 44.4M with the lookup that read all the types.
SEARCH = ANY + """def around (n : Nat) : (Fin n -> Fin n -> Bool) -> Nat :=
  match n return (k. (Fin k -> Fin k -> Bool) -> Nat) with
  | zero => fun r => 0
  | succ m => fun r => add (match anyFin m (fun x => r (inl x) (inr tt)) with | true => 0 | false => 1 end)
      (around m (fun x y => r (inl x) (inl y)))
  end
def e : Nat := around 100 (fun x y => true)
"""
report, _ = extract("XSearch", SEARCH)
assert report["stats"]["allocations"] <= 40_000_000, ("search", report["stats"])

# The lookup also visited a part that a term shares once for each way to reach it. That allocates nothing, so
# this compares the processor time with the time to check the file. Here the first 21 values of a sequence in
# `Fin 20` are searched for one that repeats. That took 26 times as long as the check, and takes as long now.
REPEATS = """import Hierarchy.Fin
import Hierarchy.FinSegments
import Combinatorics.FiniteType
import Combinatorics.FiniteInjSurj
def repeated_in (n : Nat) : Nat :=
  fst (@finite_enumeration_repeats.{0} (Fin (succ n)) finite_fin (fun k => @fin_nat n k))
def e : Nat := repeated_in 19
"""
checked, extracted = run("check", "XRepeats", REPEATS)[1], extract("XRepeats", REPEATS)[1]
assert extracted <= 12 * checked, ("repeats", checked, extracted)

# Every part of a term is looked up, so a lookup must not visit the whole term. The first repair did for a
# chain of successors, and then 20,000 of them took 10 to 40 times as long as the check. They take as long as
# the check now. `anyFin` makes a term fail in the second program, and none fails in the first.
N = 20000
chain = "succ (" * N + "x" + ")" * N
for name, src in (("XChain", f"def e (x : Nat) : Nat := {chain}\n"),
                  ("XChainAfter", ANY + "def e (x : Nat) : Nat := add (match anyFin 3 (fun y => true) with "
                                        f"| true => x | false => 0 end) ({chain})\n")):
    checked, extracted = run("check", name, src)[1], extract(name, src)[1]
    assert extracted <= 5 * checked, (name, checked, extracted)

# #703: each function here can be translated, and so can what is in it, except for the call of `S` with an unknown
# number. So the extractor puts the number in and starts again. A failure inside a part that was translated
# in the end was forgotten, so each level doubled the work: 0.6 s at 12 levels and 7.5 s at 16. Now the
# allocations above those for no level grow with the square of the number of levels. The axiom, which no
# function uses, makes the extractor hold an element of `Fin n` as a sum. Without it no call of `S` fails.
def levels(k):
    fs = "".join(f"def c{i + 1} (n z : Nat) : Nat := add (c{i} 2 z) (S n)\n" for i in range(k))
    return ("""import Foundations.Prelude
import Foundations.Naturals
import Hierarchy.Fin
axiom unused : Nat
def total (n : Nat) : (Fin n -> Nat) -> Nat :=
  match n return (k. (Fin k -> Nat) -> Nat) with
  | zero => fun f => 0
  | succ m => fun f => add (f (inr tt)) (total m (fun x => f (inl x)))
  end
def S (n : Nat) : Nat := total n (fun x => n)
def c0 (n z : Nat) : Nat := z
""" + fs + f"def e (z : Nat) : Nat := c{k} 2 z\n")
base, *above = (extract(f"XLevels{k}", levels(k))[0]["stats"]["allocations"] for k in (0, 20, 40, 80))
above = [a - base for a in above]
assert above[1] <= 5 * above[0] and above[2] <= 5 * above[1], ("levels #703", above)
PY

echo "  -> Object files in the agent server: they spare elaboration if this program made them"
lo="$scratch/lsp-objects"
mkdir -p "$lo/src" "$lo/out/bin" "$lo/out/lib"
ln -s "$feijoa_bin" "$lo/out/bin/feijoa"
printf 'module Base\n\ndef twice (n : Nat) : Nat := succ (succ n)\n' > "$lo/src/Base.fj"
printf 'module Middle\n\nimport Base\n\ndef four : Nat := twice (twice zero)\n' > "$lo/src/Middle.fj"
printf 'module Client\n\nimport Middle\n\ntheorem t : Path Nat four 4 := <_> 4\n' > "$lo/src/Client.fj"
refuses_objects() { # code, what, then the flags
  local code=$1 what=$2 rc=0; shift 2
  "$feijoa_bin" lsp --root "$lo/src" "$@" < /dev/null > /dev/null 2> "$lo/err" || rc=$?
  [[ "$rc" -eq 2 ]] && grep -q "$code" "$lo/err" || fail "$what: exit $rc, expected 2 with $code: $(cat "$lo/err")"
}
refuses_objects USAGE_ERROR "lsp --objects without the digest of the program" --objects "$lo/out/lib"
refuses_objects IO_ERROR "a directory of object files that is not there" --objects "$lo/none" --program-digest 00
python3 - "$feijoa_bin" "$lo" <<'PY' || fail "feijoa lsp must use the object files that this program made, and only those"
import hashlib, pathlib, subprocess, sys
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
feijoa, d = sys.argv[1], pathlib.Path(sys.argv[2])
src, out = d / "src", d / "out" / "lib"
digest = hashlib.sha256(pathlib.Path(feijoa).read_bytes()).hexdigest()

def elaborate(program, fuel=1024):
    (d / "digest").write_text(program)
    for m, imports in (("Base", []), ("Middle", ["Base"])):
        subprocess.run([feijoa, "elaborate", "--fuel", str(fuel), "--program-digest-file", d / "digest",
                        *(a for i in imports for a in ("--interface", out / f"{i}.fji")),
                        "--write-interface", out / f"{m}.fji", "--write-core", out / f"{m}.fjo", src / f"{m}.fj"], check=True)

def first_check(ok=True):
    # The client finds the files beside the program, as in Bazel's output folder.
    s = FeijoaLspSession(root_dir=str(src), feijoa_bin=str(d / "out/bin/feijoa"))
    try:
        r = s.check(src / "Client.fj")
        assert r["ok"] == ok, r
        return r["stats"]["reusedDepElabs"]
    finally:
        s.close()

def expect(what, reused, ok=True):
    got = first_check(ok)
    assert got == reused, f"{what}: {got} imports were not elaborated, expected {reused}"

expect("no files", 0)
elaborate(digest)
expect("files of this program", 2)
middle = (out / "Middle.fjo").read_bytes()
(out / "Middle.fjo").write_bytes(middle[:-1] + bytes([middle[-1] ^ 1]))
expect("a damaged file", 1)
(out / "Middle.fjo").write_bytes(middle)
base = (src / "Base.fj").read_text()
(src / "Base.fj").write_text(base.replace("succ (succ n)", "succ n"))
expect("a changed definition, which makes the theorem false", 0, ok=False)
(src / "Base.fj").write_text(base + "-- a comment\n")
expect("a comment, which leaves what the importer sees as it was", 1)
(src / "Base.fj").write_text(base)
elaborate(digest, fuel=2000)
expect("files made with other fuel", 0)
elaborate("0" * 64)
expect("files of another program", 0)
PY

echo "  -> old-types: the kernel tells another way to write a statement from another statement, and nothing goes unnoticed"
ot="$scratch/old-types"
# `M` and `Other` both declare `Two`, so that the name alone does not say which one the old statement means.
old_types_build() { # folder, body of `d`, statement and proof of `t`, further declarations, a module of its own
  local b="$ot/$1" m with=() checked=()
  mkdir -p "$b/lib" "$b/examples"
  printf 'module Other\n\ndef Two : U 0 := Nat\n' > "$b/Other.fj"
  printf 'module M\n\nimport Other\n\ndef Two : U 0 := Sum Unit Unit\n\ndef two : Two := inl tt\n\ndef d : Two := %s\n\ntheorem t : %s\n\n%b\n' \
    "$2" "$3" "$4" > "$b/M.fj"
  printf 'module %s\n\ndef one : Nat := 1\n' "$5" > "$b/$5.fj"
  for m in Other M "$5"; do
    "$feijoa_bin" elaborate ${with[@]+"${with[@]}"} --write-interface "$b/lib/$m.fji" --write-core "$b/lib/$m.fjo" "$b/$m.fj"
    "$feijoa_bin" check-module --core "$b/lib/$m.fjo" ${checked[@]+"${checked[@]}"} --write-checked "$b/lib/$m.fjk" \
      --write-record "$b/lib/$m.fjr" "$b/$m.fj" > /dev/null
    if [[ "$m" == Other ]]; then with=(--interface "$b/lib/Other.fji"); checked=(--checked "$b/lib/Other.fjk"); fi
  done
}
kept='theorem k : Nat := 0\n\ndef o : Nat := 0\n\ndef gone : Nat := 0'
old_types_build old two 'Path Two two (inl tt) := <_> two' "$kept" First
old_types_build same 'inl tt' 'Path Two two two := <_> two' "$kept" First
old_types_build wrong 'inr tt' 'Path Two (inr tt) (inr tt) := <_> inr tt' 'axiom k : Nat\n\ntheorem o : Nat := 0' Second
old_types() { "$FEIJOA_BUILD/bin/old-types" "$ot/old" "$ot/$1" > "$ot/$1.txt"; }
old_types same && [[ "$(cat "$ot/same.txt")" == "with another text: 1 types and 1 bodies of definitions; gone, of another kind, or refused by the kernel: 0" ]] \
  || fail "old-types must accept a statement and a body that are only written differently: $(cat "$ot/same.txt")"
! old_types wrong || fail "old-types must fail when something is gone or means something else"
sort "$ot/wrong.txt" | diff - <(sort <<'EOF'
lib/First: the module is gone
lib/Second: a new module
M.gone: gone
M.k: was theorem, and is axiom
M.o: was def, and is theorem
M.t: the type is not the same: TYPE_MISMATCH
M.d: the body is not the same: PATH_BOUNDARY_MISMATCH
with another text: 1 types and 1 bodies of definitions; gone, of another kind, or refused by the kernel: 6
EOF
) || fail "old-types must name everything that is gone or means something else"

echo "  -> Object files: elaborate one module at a time, then check from the core files"
ob="$scratch/objects"
mkdir -p "$ob/src" "$ob/out"
printf 'module Base\n\naxiom ax : Nat\ndef twice (n : Nat) : Nat := succ (succ n)\n' > "$ob/src/Base.fj"
printf 'module Middle\n\nimport Base\n\ndef four : Nat := twice (twice zero)\n' > "$ob/src/Middle.fj"
printf 'module Client\n\nimport Middle\n\ntheorem t : Path Nat four 4 := <_> 4\ndef u : Nat := four\n' > "$ob/src/Client.fj"
elaborate_object() { # module, then everything that it imports
  local m=$1; shift
  local args=()
  local i
  for i in "$@"; do args+=(--interface "$ob/out/$i.fji"); done
  "$feijoa_bin" elaborate "${args[@]}" --write-interface "$ob/out/$m.fji" --write-core "$ob/out/$m.fjo" "$ob/src/$m.fj"
}
elaborate_object Base && elaborate_object Middle Base && elaborate_object Client Middle Base \
  || fail "feijoa elaborate failed on an honest module"
core=(--core "$ob/out/Base.fjo" --core "$ob/out/Middle.fjo" --core "$ob/out/Client.fjo")
"$feijoa_bin" check --json "$ob/src/Client.fj" > "$ob/plain.json"
"$feijoa_bin" check --json "${core[@]}" "$ob/src/Client.fj" > "$ob/core.json"
cmp "$ob/plain.json" "$ob/core.json" || fail "a check from core files must give the report of a plain check"
# The same inputs give the same bytes, and a changed proof leaves the interface file as it was.
cp "$ob/out/Client.fji" "$ob/first.fji"; cp "$ob/out/Client.fjo" "$ob/first.fjo"
elaborate_object Client Base Middle
cmp "$ob/first.fji" "$ob/out/Client.fji" && cmp "$ob/first.fjo" "$ob/out/Client.fjo" \
  || fail "elaborating twice must write the same bytes"
sed -i 's/:= <_> 4/:= <i> (<_> 4) @ i/' "$ob/src/Client.fj"
elaborate_object Client Base Middle
cmp "$ob/first.fji" "$ob/out/Client.fji" || fail "a changed proof must not change the interface file"
! cmp -s "$ob/first.fjo" "$ob/out/Client.fjo" || fail "a changed proof must change the core file"
# Missing, stale and damaged files are refused, and nothing falls back to the source.
expect_code 1 MISSING_CORE_FILE "check --core without an import's core file" -- check --json --core "$ob/out/Client.fjo" "$ob/src/Client.fj"
expect_code 1 DUPLICATE_OBJECT_FILE "two core files for one module" -- check --json "${core[@]}" --core "$ob/out/Base.fjo" "$ob/src/Client.fj"
expect_code 1 MISSING_INTERFACE "elaborate without an indirect import's interface" -- elaborate --json --interface "$ob/out/Middle.fji" "$ob/src/Client.fj"
expect_code 2 IO_ERROR "a core file that is not there" -- check --json --core "$ob/out/None.fjo" "$ob/src/Client.fj"
expect_code 2 BAD_OBJECT_FILE "an interface file in place of a core file" -- check --json --core "$ob/out/Base.fji" "$ob/src/Base.fj"
expect_code 2 BAD_OBJECT_FILE "a source file in place of an interface file" -- elaborate --json --interface "$ob/src/Base.fj" "$ob/src/Middle.fj"
python3 - "$ob/out/Base.fjo" "$ob/damaged.fjo" <<'PY'
import pathlib, sys
b = bytearray(pathlib.Path(sys.argv[1]).read_bytes())
b[len(b) // 2] ^= 4
pathlib.Path(sys.argv[2]).write_bytes(b)
PY
expect_code 2 BAD_OBJECT_FILE "a core file with one bit changed" -- check --json --core "$ob/damaged.fjo" "$ob/src/Base.fj"
python3 - "$ob/src/Base.fj" "$ob/out/Base.fjo" "$ob/out/Base.fji" <<'PY' || fail "a core file must record the SHA-256 digests of its source and its interface file"
import hashlib, pathlib, sys
source, core, interface = (pathlib.Path(p).read_bytes() for p in sys.argv[1:])
assert all(hashlib.sha256(b).digest() in core for b in (source, interface))
PY
sed -i 's/succ (succ n)/succ n/' "$ob/src/Base.fj"
expect_code 1 STALE_CORE_FILE "core made from an older source" -- check --json --core "$ob/out/Base.fjo" "$ob/src/Base.fj"
# The matcher and the kernel would accept the old core here, because its proof was right.
sed -i 's/<_> 4/nothing/' "$ob/src/Client.fj"
expect_code 1 UNKNOWN_NAME "elaborate on a proof that was broken" -- elaborate --json --interface "$ob/out/Middle.fji" --interface "$ob/out/Base.fji" --write-core "$ob/out/Client.fjo" "$ob/src/Client.fj"
sed -i 's/succ n$/succ (succ n)/' "$ob/src/Base.fj"
expect_code 1 STALE_CORE_FILE "the core file of the proof before it was broken" -- check --json "${core[@]}" "$ob/src/Client.fj"
sed -i 's/nothing/<_> 4/' "$ob/src/Client.fj"
"$feijoa_bin" check "${core[@]}" "$ob/src/Client.fj" > /dev/null || fail "core files are up to date again once the sources are"
sed -i 's/succ (succ n)/succ n/' "$ob/src/Base.fj"
elaborate_object Base || fail "feijoa elaborate failed on an honest module"
expect_code 1 STALE_CORE_FILE "core made against an older interface of an import" -- check --json "${core[@]}" "$ob/src/Middle.fj"
# No output may replace a file that the command reads.
ln -s "$ob/src/Middle.fj" "$ob/out/link.fj"
cp "$ob/src/Middle.fj" "$ob/middle.before"
cp "$ob/out/Base.fji" "$ob/base.before"
expect_code 2 USAGE_ERROR "elaborate writing over its source" -- elaborate --json --interface "$ob/out/Base.fji" --write-core "$ob/out/../src/Middle.fj" "$ob/src/Middle.fj"
expect_code 2 USAGE_ERROR "elaborate writing over the file that its source links to" -- elaborate --json --interface "$ob/out/Base.fji" --write-core "$ob/src/Middle.fj" "$ob/out/link.fj"
ln -s "$ob/out/link.fj" "$ob/out/link2.fj"
expect_code 2 USAGE_ERROR "elaborate writing over a link between its source and the file" -- elaborate --json --interface "$ob/out/Base.fji" --write-core "$ob/out/link.fj" "$ob/out/link2.fj"
expect_code 2 USAGE_ERROR "elaborate writing over an interface that it reads" -- elaborate --json --interface "$ob/out/Base.fji" --write-interface "$ob/out/Base.fji" "$ob/src/Middle.fj"
cmp "$ob/src/Middle.fj" "$ob/middle.before" && cmp "$ob/out/Base.fji" "$ob/base.before" \
  || fail "a refused elaboration changed a file that it reads"
expect_code 2 USAGE_ERROR "both outputs of elaborate in one file" -- elaborate --json --write-interface "$ob/out/Bad" --write-core "$ob/out/../out/Bad" "$ob/src/Base.fj"
mkdir "$ob/out/dir"
expect_code 2 IO_ERROR "an output of elaborate that cannot be written" -- elaborate --json --write-interface "$ob/out/Bad.fji" --write-core "$ob/out/dir" "$ob/src/Base.fj"
expect_code 2 USAGE_ERROR "--core with --goals" -- check --json --core "$ob/out/Base.fjo" --goals "$ob/src/Base.fj"
# The interface file can be made without the proofs. The full elaboration then tests that it is the same.
bases=(--interface "$ob/out/Middle.fji" --interface "$ob/out/Base.fji")
elaborate_object Middle Base && elaborate_object Client Middle Base || fail "feijoa elaborate failed on an honest module"
"$feijoa_bin" elaborate --statements "${bases[@]}" --write-interface "$ob/out/Early.fji" "$ob/src/Client.fj" \
  && cmp "$ob/out/Early.fji" "$ob/out/Client.fji" || fail "--statements must write the interface file of the full elaboration"
"$feijoa_bin" elaborate "${bases[@]}" --same-interface "$ob/out/Early.fji" --write-core "$ob/out/Early.fjo" "$ob/src/Client.fj" \
  && cmp "$ob/out/Early.fjo" "$ob/out/Client.fjo" || fail "--same-interface must not change the core file"
rm "$ob/out/Early.fjo"
sed 's/<_> 4/nothing/' "$ob/src/Client.fj" > "$ob/src/Wrong.fj"
"$feijoa_bin" elaborate --statements "${bases[@]}" --write-interface "$ob/out/Wrong.fji" "$ob/src/Wrong.fj" \
  && cmp "$ob/out/Wrong.fji" "$ob/out/Early.fji" || fail "a wrong proof must not change what --statements writes"
expect_code 1 UNKNOWN_NAME "a wrong proof whose interface was written before" -- elaborate --json "${bases[@]}" --same-interface "$ob/out/Wrong.fji" --write-core "$ob/out/Early.fjo" "$ob/src/Wrong.fj"
sed 's/u : Nat := four/u : Nat := zero/' "$ob/src/Client.fj" > "$ob/src/Other.fj"
expect_code 1 INTERFACE_MISMATCH "the interface of another version of the source" -- elaborate --json "${bases[@]}" --same-interface "$ob/out/Early.fji" --write-core "$ob/out/Early.fjo" "$ob/src/Other.fj"
[[ ! -e "$ob/out/Early.fjo" ]] || fail "a refused elaboration left a core file"
expect_code 2 USAGE_ERROR "--statements with --write-core" -- elaborate --json --statements "${bases[@]}" --write-core "$ob/out/Early.fjo" "$ob/src/Client.fj"
expect_code 2 USAGE_ERROR "--statements with --same-interface" -- elaborate --json --statements "${bases[@]}" --same-interface "$ob/out/Early.fji" "$ob/src/Client.fj"
expect_code 2 USAGE_ERROR "elaborate writing over the interface that it compares with" -- elaborate --json "${bases[@]}" --same-interface "$ob/out/Early.fji" --write-interface "$ob/out/Early.fji" "$ob/src/Client.fj"
# A step that fails leaves no file, and touches none that is there.
printf 'module Bad\n\ndef d : Nat := true\ndef e : Nat := nothing\n' > "$ob/src/Bad.fj"
expect_code 1 "" "elaborate on a module that does not elaborate" -- elaborate --json --write-interface "$ob/out/Bad.fji" --write-core "$ob/out/Bad.fjo" "$ob/src/Bad.fj"
[[ -z "$(find "$ob/out" -name 'Bad*' -o -name '*.tmp')" ]] || fail "a failed elaboration left a file"

echo "  -> Object files: check one module over the checked interfaces of its imports, and join such checks"
cm="$scratch/separate"
mkdir -p "$cm/src" "$cm/out"
printf 'module Base\n\naxiom ax : Nat\ndef twice (n : Nat) : Nat := succ (succ n)\ntheorem two : Nat := succ zero\n' > "$cm/src/Base.fj"
printf 'module Middle\n\nimport Base\n\ndef four : Nat := twice (twice zero)\n' > "$cm/src/Middle.fj"
printf 'module Client\n\nimport Middle\n\ntheorem t : Path Nat four 4 := <_> 4\n' > "$cm/src/Client.fj"
elaborate_apart() { # module, then everything that it imports
  local m=$1 i; shift
  local args=()
  for i in "$@"; do args+=(--interface "$cm/out/$i.fji"); done
  "$feijoa_bin" elaborate "${args[@]}" --write-interface "$cm/out/$m.fji" --write-core "$cm/out/$m.fjo" "$cm/src/$m.fj"
}
check_apart() { # the same, for the check
  local m=$1 i; shift
  local args=()
  for i in "$@"; do args+=(--checked "$cm/out/$i.fjk"); done
  "$feijoa_bin" check-module --core "$cm/out/$m.fjo" "${args[@]}" --write-checked "$cm/out/$m.fjk" --write-record "$cm/out/$m.fjr" "$cm/src/$m.fj"
}
elaborate_apart Base && elaborate_apart Middle Base && elaborate_apart Client Middle Base \
  || fail "feijoa elaborate failed on an honest module"
check_apart Base && check_apart Middle Base && check_apart Client Middle Base \
  || fail "feijoa check-module failed on an honest module"
# The order of the options changes nothing, and a changed proof in an import reaches no other module.
cp "$cm/out/Client.fjk" "$cm/first.fjk"; cp "$cm/out/Client.fjr" "$cm/first.fjr"; cp "$cm/out/Base.fjk" "$cm/base.fjk"
sed -i 's/two : Nat := succ zero/two : Nat := succ (succ zero)/' "$cm/src/Base.fj"
elaborate_apart Base && check_apart Base && check_apart Client Base Middle \
  || fail "feijoa check-module failed after a changed proof"
cmp "$cm/out/Base.fjk" "$cm/base.fjk" || fail "a changed proof must not change the checked interface"
cmp "$cm/out/Client.fjk" "$cm/first.fjk" && cmp "$cm/out/Client.fjr" "$cm/first.fjr" \
  || fail "checking twice must write the same bytes, in any order of --checked"
python3 - "$cm/out" <<'PY' || fail "a check record must hold the digests of the files that the check wrote and read"
import hashlib, pathlib, sys
out = pathlib.Path(sys.argv[1])
record = (out / "Client.fjr").read_bytes()
for name in ("Client.fjk", "Middle.fjk", "Base.fjk", "Client.fji", "Middle.fji", "Base.fji"):
    assert hashlib.sha256((out / name).read_bytes()).digest() in record, name
PY
# A join of these checks.
join_apart() { # root, then the modules whose files are given
  local root=$1 i; shift
  joined=(join --json)
  for i in "$@"; do joined+=(--module "$cm/out/$i.fjk" "$cm/out/$i.fjr"); done
  joined+=("$root")
}
join_apart Client Base Client Middle
"$feijoa_bin" "${joined[@]}" > "$cm/joined.json" || fail "feijoa join refused checks that fit together"
"$feijoa_bin" check --json "$cm/src/Client.fj" > "$cm/full.json" || fail "feijoa check failed on an honest module"
python3 - "$cm/joined.json" "$cm/full.json" <<'PY' || fail "a join must report what a full check does"
import json, sys
joined, full = (json.load(open(p)) for p in sys.argv[1:])
assert joined["status"] == full["status"] == "ok" and joined["modules"] == full["modules"]
assert joined["declarations"] == [{k: d[k] for k in ("name", "kind", "assumptions")}
                                  for d in full["declarations"]]
assert any(d["assumptions"] == ["Base.ax"] for d in joined["declarations"])
PY
"$feijoa_bin" join --module "$cm/out/Base.fjk" "$cm/out/Base.fjr" Base | grep -q "axiom Base.ax (assumptions: \[Base.ax\])" \
  || fail "feijoa join must print the axioms"
join_apart Client Client Middle
expect_code 1 MISSING_INTERFACE "a join without an import" -- "${joined[@]}"
join_apart Client Middle Base
expect_code 1 MISSING_INTERFACE "a join without its root" -- "${joined[@]}"
join_apart Base Base Client
"$feijoa_bin" "${joined[@]}" > "$cm/base.json" || fail "feijoa join must ignore a module that its root does not reach"
grep -q '"modules":\["Base"\]' "$cm/base.json" || fail "a join must report only on what its root reaches"
join_apart Client Client Middle Base Base
expect_code 1 DUPLICATE_OBJECT_FILE "a join with a module twice" -- "${joined[@]}"
expect_code 1 STALE_CHECKED_INTERFACE "a join with the record of another module" -- join --json --module "$cm/out/Base.fjk" "$cm/out/Middle.fjr" Base
expect_code 2 BAD_OBJECT_FILE "a join with the two files swapped" -- join --json --module "$cm/out/Base.fjr" "$cm/out/Base.fjk" Base
expect_code 2 BAD_OBJECT_FILE "a join with a checked interface for a record" -- join --json --module "$cm/out/Base.fjk" "$cm/out/Middle.fjk" Base
grep -q "cannot use '$cm/out/Middle.fjk'" "${mr:-$scratch}/last.err" || fail "a join must name the file that it cannot use"
expect_code 2 USAGE_ERROR "a join without a root" -- join --json --module "$cm/out/Base.fjk" "$cm/out/Base.fjr"
expect_code 2 USAGE_ERROR "a join with one file for a module" -- join --json Base --module "$cm/out/Base.fjk"
"$feijoa_bin" check-module --fuel 1000 --core "$cm/out/Base.fjo" --write-checked "$cm/fuel.fjk" --write-record "$cm/fuel.fjr" "$cm/src/Base.fj" \
  || fail "feijoa check-module failed with another --fuel"
join_apart Client Client Middle
expect_code 1 FUEL_MISMATCH "a join of checks with different --fuel" -- "${joined[@]}" --module "$cm/fuel.fjk" "$cm/fuel.fjr"
# `Base` gets another definition of `twice` and is checked again. `Middle` and `Client` are not.
cp -r "$cm" "$cm.stale"
sed -i 's/:= succ (succ n)/:= succ n/' "$cm.stale/src/Base.fj"
"$feijoa_bin" elaborate --write-interface "$cm.stale/out/Base.fji" --write-core "$cm.stale/out/Base.fjo" "$cm.stale/src/Base.fj" &&
  "$feijoa_bin" check-module --core "$cm.stale/out/Base.fjo" --write-checked "$cm.stale/out/Base.fjk" --write-record "$cm.stale/out/Base.fjr" "$cm.stale/src/Base.fj" \
  || fail "feijoa check-module failed on an honest module"
join_apart Client Client Middle Base
expect_code 1 STALE_CHECKED_INTERFACE "a join after one import changed" -- "${joined[@]//$cm\/out/$cm.stale/out}"
# What check-module refuses.
client=(check-module --json --core "$cm/out/Client.fjo")
expect_code 1 MISSING_INTERFACE "check-module without an indirect import" -- "${client[@]}" --checked "$cm/out/Middle.fjk" "$cm/src/Client.fj"
expect_code 1 DUPLICATE_OBJECT_FILE "two checked interfaces of one module" -- "${client[@]}" --checked "$cm/out/Middle.fjk" --checked "$cm/out/Base.fjk" --checked "$cm/base.fjk" "$cm/src/Client.fj"
expect_code 2 BAD_OBJECT_FILE "an interface file in place of a checked interface" -- "${client[@]}" --checked "$cm/out/Middle.fji" "$cm/src/Client.fj"
expect_code 2 BAD_OBJECT_FILE "a check record in place of a checked interface" -- "${client[@]}" --checked "$cm/out/Middle.fjr" "$cm/src/Client.fj"
expect_code 2 USAGE_ERROR "check-module without a core file" -- check-module --json "$cm/src/Base.fj"
expect_code 2 USAGE_ERROR "check-module with two core files" -- "${client[@]}" --core "$cm/out/Base.fjo" "$cm/src/Client.fj"
expect_code 2 USAGE_ERROR "check-module writing over a file that it reads" -- check-module --json --core "$cm/out/Base.fjo" --write-checked "$cm/out/Base.fjo" "$cm/src/Base.fj"
expect_code 1 STALE_CORE_FILE "check-module with the core of another source" -- check-module --json --core "$cm/out/Middle.fjo" --checked "$cm/out/Base.fjk" "$cm/src/Client.fj"
# `Middle`'s file refers to `Base.twice`, which this `Base` does not have.
printf 'module Base\n\naxiom ax : Nat\n' > "$cm/src/Base.fj"
elaborate_apart Base && check_apart Base || fail "feijoa check-module failed on an honest module"
expect_code 1 STALE_CHECKED_INTERFACE "checked interfaces that do not fit together" -- "${client[@]}" --checked "$cm/out/Middle.fjk" --checked "$cm/out/Base.fjk" "$cm/src/Client.fj"
# The elaborator lets this proof through, and the check must not. It leaves no file.
printf 'module Bad\n\ntheorem two : Nat := true\n' > "$cm/src/Bad.fj"
elaborate_apart Bad || fail "the elaborator refused a proof that the check is to refuse"
expect_code 1 "" "check-module on a wrong proof" -- check-module --json --core "$cm/out/Bad.fjo" --write-checked "$cm/out/Bad.fjk" --write-record "$cm/out/Bad.fjr" "$cm/src/Bad.fj"
[[ -z "$(find "$cm/out" -name 'Bad.fj[kr]' -o -name '*.tmp')" ]] || fail "a failed check left a file"

echo "  -> [#412] A Glue type over a 24-binder Pi type checks within 2 s (its old cost did not allocate, so no ladder sees it)"
# Reads lib/.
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

echo "  -> [#629] Reading a numeral of 200,000 digits takes under 1.5 s (4.9 s when each digit multiplied the whole number)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "#629 numeral time bound failed"
import pathlib, resource, subprocess, sys

path = pathlib.Path(sys.argv[2]) / "R629.fj"
path.write_text(f"module R629\n\ndef x : Nat := {'7' * 200_000}\n")
r = subprocess.run([sys.argv[1], "check", str(path)], capture_output=True, text=True, timeout=60)
t = resource.getrusage(resource.RUSAGE_CHILDREN)
assert r.returncode == 0, (r.returncode, r.stdout[-300:], r.stderr[-500:])
assert t.ru_utime + t.ru_stime < 1.5, f"{t.ru_utime + t.ru_stime:.1f} s of processor time; expected about 0.1 s"
PY

echo "  -> [#620] A module of 16,000 declarations checks in under 1.5 s of processor time (11.6 s when each looked through all names)"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "#620 declaration time bound failed"
import pathlib, resource, subprocess, sys

path = pathlib.Path(sys.argv[2]) / "R620.fj"
path.write_text("module R620\n\n" + "".join(f"def d{i} : Nat := zero\n" for i in range(16_000)))
r = subprocess.run([sys.argv[1], "check", str(path)], capture_output=True, text=True, timeout=60)
t = resource.getrusage(resource.RUSAGE_CHILDREN)
assert r.returncode == 0, (r.returncode, r.stdout[-300:], r.stderr[-500:])
assert t.ru_utime + t.ru_stime < 1.5, f"{t.ru_utime + t.ru_stime:.1f} s of processor time; expected about 0.15 s"
PY

echo "  -> [#494] A composition at Bool, Nat, Sum or List computes when its sides do on each face, and stays stuck when one does not"
c494="$scratch/c494"; mkdir -p "$c494"
cat > "$c494/Sides.fj" <<'FJ'
module Sides

theorem nat_split :
  Path (Path Nat 1 1)
    (<i> hcom Nat 0 1 [i = 0 \/ i = 1 -> k. split [i = 0 -> 1 | i = 1 -> 1]] 1)
    (<i> 1) :=
  <_> <i> 1

theorem bool_split :
  Path (Path Bool true true)
    (<i> hcom Bool 0 1 [i = 0 \/ i = 1 -> k. split [i = 0 -> true | i = 1 -> true]] true)
    (<i> true) :=
  <_> <i> true

theorem sum_split :
  Path (Path (Sum Nat Bool) (inl 2) (inl 2))
    (<i> hcom (Sum Nat Bool) 0 1 [i = 0 \/ i = 1 -> k. split [i = 0 -> inl 2 | i = 1 -> inl 2]] (inl 2))
    (<i> inl 2) :=
  <_> <i> inl 2

theorem list_split :
  Path (Path (List Nat) (cons 1 nil) (cons 1 nil))
    (<i> hcom (List Nat) 0 1 [i = 0 \/ i = 1 -> k. split [i = 0 -> cons 1 nil | i = 1 -> cons 1 nil]] (cons 1 nil))
    (<i> cons 1 nil) :=
  <_> <i> cons 1 nil

-- a side that no `split` writes: `p @ i` is `1` at both ends
theorem path_side : Pi (p : Path Nat 1 1) ->
  Path (Path Nat 1 1) (<i> hcom Nat 0 1 [i = 0 \/ i = 1 -> k. p @ i] 1) (<i> 1) :=
  fun p => <_> <i> 1

-- the composition is at a path type, so its `Nat` side is a `split` applied to a dimension
theorem square_side :
  Path (Path (Path Nat 1 1) (<_> 1) (<_> 1))
    (<j> hcom (Path Nat 1 1) 0 1 [j = 0 \/ j = 1 -> k. split [j = 0 -> <_> 1 | j = 1 -> <_> 1]] (<_> 1))
    (<j> <_> 1) :=
  <_> <j> <i> 1

theorem four_faces :
  Path (Path (Path Nat 2 2) (<_> 2) (<_> 2))
    (<j> <i> hcom Nat 0 1 [(i = 0 \/ i = 1) \/ (j = 0 \/ j = 1) -> k.
        split [i = 0 \/ i = 1 -> split [i = 0 -> 2 | i = 1 -> 2]
              | j = 0 \/ j = 1 -> split [j = 0 -> 2 | j = 1 -> 2]]] 2)
    (<j> <i> 2) :=
  <_> <j> <i> 2
FJ
expect_code 0 "" "#494 sides that compute on each face" -- check --json --root lib "$c494/Sides.fj"
# On i = 1 the side is a path from 1 to 1 that need not be constant.
cat > "$c494/Stuck.fj" <<'FJ'
module Stuck

theorem stuck : Pi (p : Path Nat 1 1) ->
  Path (Path Nat 1 1)
    (<i> hcom Nat 0 1 [i = 0 \/ i = 1 -> k. split [i = 0 -> 1 | i = 1 -> p @ k]] 1)
    (<i> 1) :=
  fun p => <_> <i> 1
FJ
expect_code 1 PATH_BOUNDARY_MISMATCH "#494 a side that is a constructor on one face only" -- check --json --root lib "$c494/Stuck.fj"

echo "  -> [#517] A composition in nested Glue types computes when its side does on each face, and stays stuck when it is claimed to be another value"
# Reads lib/.
c517="$scratch/c517"; mkdir -p "$c517"
live517() {  # going round the circle $1 times is claimed to be `inl $2` at every k, and not only where the side holds
  { cat examples/surface/LoopSpace.fj; cat <<FJ
theorem live : Path (Path (Sum Nat Nat) (inl $2) (inl $2))
  (<k> com (i. helix ((decodePos $1) @ i)) 0 1
         [k = 0 -> i. coe (m. helix ((decodePos $1) @ m)) 0 i int0] int0)
  (<k> inl $2) := <_> <k> inl $2
FJ
  } > "$c517/LoopSpace.fj"
}
# Two loops did not end within 250 s in the version before #700, and were refused after 4 s in the one after it.
for n in 1 2; do
  live517 "$n" "$n"
  expect_code 0 "" "#517 $n loops" -- check --json --timeout-ms 30000 --root lib "$c517/LoopSpace.fj"
done
live517 1 2
expect_code 1 PATH_BOUNDARY_MISMATCH "#517 one loop is not two" -- check --json --timeout-ms 30000 --root lib "$c517/LoopSpace.fj"

echo "  -> [#544] unglue computes on a glue term whose annotations are written differently, and stays stuck when they are different"
# Reads lib/.
c544="$scratch/c544"; mkdir -p "$c544"
cat > "$c544/Computes.fj" <<'FJ'
module Computes
import Foundations.Prelude

def same (X : U 0) : U 0 := X

-- into and out of the copy of `A` that a constant line in `U 0` gives
def there (A : U 0) (a : A) : coe (_. U 0) 0 1 A := coe (v. coe (_. U 0) 0 v A) 0 1 a
def back (A : U 0) (b : coe (_. U 0) 0 1 A) : A := coe (v. coe (_. U 0) 0 v A) 1 0 b

-- the middle `coe` writes the type with `same`, so the base types differ as written
def bit : Bool :=
  back (cBool 0) (coe (i. coe (_. U 0) 0 1 (same (cBool 0))) 0 1 (there (cBool 0) true))
theorem bit_true : bit = true := <_> true

-- they differ inside a type
def bits : List Bool :=
  back (cList (cBool 0)) (coe (i. coe (_. U 0) 0 1 (cList (same (cBool 0)))) 0 1
    (there (cList (cBool 0)) (cons true nil)))
theorem bits_true : bits = cons true nil := <_> cons true nil

-- the equivalences differ, on the two sides of a disjunction
def e : Equiv.{0, 0} Bool Bool := idEquiv.{0} Bool
def e2 : Equiv.{0, 0} Bool Bool :=
  (fun (x : Equiv.{0, 0} Bool Bool) => x : Equiv.{0, 0} Bool Bool -> Equiv.{0, 0} Bool Bool) (idEquiv.{0} Bool)
theorem equivs :
  Path (Path Bool true true)
    (<i> unglue [i = 0 \/ i = 1 -> split [i = 0 -> e2 | i = 1 -> e]] Bool
      ((glue [i = 0 \/ i = 1 -> (Bool, split [i = 0 -> e | i = 1 -> e2], true)] Bool true
          : Glue [i = 0 \/ i = 1 -> (Bool, split [i = 0 -> e | i = 1 -> e2])] Bool)
        : Glue [i = 0 \/ i = 1 -> (Bool, split [i = 0 -> e2 | i = 1 -> e])] Bool)) (<i> true) :=
  <_> <i> true

-- two stuck `unglue` terms
theorem neutral : Pi (g : Glue [0 = 1 -> (Bool, e)] Bool) ->
  Path Bool (unglue [0 = 1 -> e] Bool g) (unglue [0 = 1 -> e2] Bool g) :=
  fun g => <_> unglue [0 = 1 -> e] Bool g
FJ
expect_code 0 "" "#544 annotations that agree after evaluation" -- check --json --root lib "$c544/Computes.fj"
# The extractor computes them too. Its programs return the values that the kernel computes.
for entry in "bit true" "bits [true]"; do
  got=$("$feijoa_bin" extract --root lib "$c544/Computes.fj" --entry "Computes.${entry%% *}" --run '[]' 2>&1) \
    || fail "#544 the extractor refused ${entry%% *}: $got"
  [[ "$got" == "${entry#* }" ]] || fail "#544 ${entry%% *} extracted to $got, not ${entry#* }"
done
# The closed value is still only what it computes to.
{ cat "$c544/Computes.fj"; echo 'theorem wrong : bit = false := <_> false'; } | sed '1s/.*/module Wrong/' > "$c544/Wrong.fj"
expect_code 1 PATH_BOUNDARY_MISMATCH "#544 a closed Bool that is not false" -- check --json --root lib "$c544/Wrong.fj"
# Documented limits: equivalences on a face that can hold, and terms inside a base type, are normalized
# only at the head.
cat > "$c544/Limit.fj" <<'FJ'
module Limit
import Foundations.Prelude

def e : Equiv.{0, 0} Bool Bool := idEquiv.{0} Bool
def e2 : Equiv.{0, 0} Bool Bool := ((fun x => x), snd (idEquiv.{0} Bool))
theorem below_the_head :
  Path (Path Bool true true)
    (<i> unglue [i = 0 -> e2] Bool
      ((glue [i = 0 -> (Bool, e, true)] Bool true : Glue [i = 0 -> (Bool, e)] Bool)
        : Glue [i = 0 -> (Bool, e2)] Bool)) (<i> true) :=
  <_> <i> true
FJ
expect_code 1 PATH_BOUNDARY_MISMATCH "#544 equivalences that differ below the head" -- check --json --root lib "$c544/Limit.fj"
cat > "$c544/LimitPath.fj" <<'FJ'
module LimitPath
import Foundations.Prelude

def there (A : U 0) (a : A) : coe (_. U 0) 0 1 A := coe (v. coe (_. U 0) 0 v A) 0 1 a
def back (A : U 0) (b : coe (_. U 0) 0 1 A) : A := coe (v. coe (_. U 0) 0 v A) 1 0 b
def ident (n : Nat) : Nat := n
def loops (a : Nat) : U 0 := cPathP (_. cNat 0) a a
theorem end_of_a_path :
  back (loops 1) (coe (i. coe (_. U 0) 0 1 (loops (succ (ident 0)))) 0 1 (there (loops 1) (<_> 1)))
    =[Path Nat 1 1] (<_> 1) :=
  <_> <_> 1
FJ
expect_code 1 PATH_BOUNDARY_MISMATCH "#544 base types with an end that differs below the head" -- check --json --root lib "$c544/LimitPath.fj"
# A loop carried along a constant line has winding number 1.
{ cat examples/surface/LoopSpace.fj; cat <<'FJ'
def carry (p : base = base) : base = base :=
  <i> hcom S1 0 1 [i = 0 \/ i = 1 -> k. coe (_. S1) k 1 base] (coe (_. S1) 0 1 (p @ i))
theorem carried : winding (carry loopPath) = inl 1 := <_> inl 1
FJ
} > "$c544/Carry.fj"
expect_code 0 "" "#544 the winding number of a carried loop" -- check --json --root lib "$c544/Carry.fj"

echo "  -> [M12.8] Numbers that come out of loops compute within a time limit, and a wrong number is refused"
# Reads lib/.
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "M12.8 closed numbers failed"
import pathlib, re, subprocess, sys

feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2]) / "m128" / "Surface"
scratch.mkdir(parents=True, exist_ok=True)
source = pathlib.Path("examples/surface/ClosedNumbers.fj")

def check(path):
    # About 4 s with every import checked from source, on the machine that this was written on.
    return subprocess.run([feijoa, "check", "--root", "lib", "--timeout-ms", "30000", "--json", str(path)],
                          capture_output=True, text=True, timeout=120)

r = check(source)
assert r.returncode == 0 and '"status":"ok"' in r.stdout, (r.returncode, r.stdout[-300:], r.stderr[-500:])
text = source.read_text(encoding="utf-8")
# Each number is stated and then given as the end of a constant path; the control changes both.
for name, right, wrong in [("eightLoops", "int_of_nat 8", "int_of_nat 7"),
                           ("h1_one_plus_one", "int_of_nat 2", "int_of_nat 1")]:
    start = text.index(f"theorem {name} ")
    stop = (text + "\n\n").index("\n\n", start)
    changed, count = re.subn(rf"(= |<_> ){re.escape(right)}\b", rf"\g<1>{wrong}", text[start:stop])
    assert count == 2, (name, count)
    bad = scratch / "ClosedNumbers.fj"
    bad.write_text(text[:start] + changed + text[stop:], encoding="utf-8")
    r = check(bad)
    assert r.returncode == 1 and '"code":"PATH_BOUNDARY_MISMATCH"' in r.stderr and name in r.stderr, \
        (name, r.returncode, r.stderr[-500:])
PY

echo "  -> [#623] The evaluator frees what it no longer needs: a loop and three programs on lists of 1,000 stay under 120 MB"
python3 - "$feijoa_bin" "$scratch" <<'PY' || fail "a check that shares its arguments keeps too many of them"
# The evaluator stores each argument, to compute it once, and collects those that no waiting step needs.
# These took 17 to 71 MB when the test was written. While every argument was kept they took 209 to 399 MB,
# and with collections only between the parts of a term the lists took 178 to 276 MB (ADR-36).
import pathlib, resource, subprocess, sys
feijoa, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
N, LIMIT = 1000, 120
LOOP = """def neg (b : Bool) : Bool := match b with | true => false | false => true end
def even (n : Nat) : Bool := match n with | zero => true | succ k => neg (even k) end
def same (a b : Bool) : Bool := match a with | true => b | false => neg b end
def all (n : Nat) : Bool :=
  match n with | zero => true | succ k => (match same (even k) (even k) with | true => all k | false => false end) end
"""
LISTS = """def app (xs ys : List Nat) : List Nat := match xs with | nil => ys | cons h t => cons h (app t ys) end
def rev (xs : List Nat) : List Nat := match xs with | nil => nil | cons h t => app (rev t) (cons h nil) end
def upto (n : Nat) : List Nat := match n with | zero => nil | succ k => cons k (upto k) end
def nth (xs : List Nat) (i : Nat) : Nat :=
  match xs with | nil => 0 | cons h t => (match i with | zero => h | succ j => nth t j end) end
def pred (n : Nat) : Nat := match n with | zero => 0 | succ k => k end
def sub (n m : Nat) : Nat := match m with | zero => n | succ k => pred (sub n k) end
def below (n m : Nat) : Bool := match sub n m with | zero => true | succ k => false end
def ins (x : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | nil => cons x nil
  | cons h t => (match below x h with | true => cons x (cons h t) | false => cons h (ins x t) end)
  end
def sort (xs : List Nat) : List Nat := match xs with | nil => nil | cons h t => ins h (sort t) end
def full (xs : List Nat) : List Nat := match nth xs 1000000 with | zero => xs | succ k => nil end
"""
# The peak is over all programs that have run, so the first that fails is the one named.
for name, source, claim in (
    ("loop", LOOP, f"Path Bool (all {N}) true := <i> true"),
    ("reverse", LISTS, f"Path Nat (nth (rev (rev (upto {N}))) {N - 1}) 0 := <i> 0"),
    # The checker reads the reversed list to its end, and then again for one element.
    ("read twice", LISTS, f"Path Nat (nth (full (rev (rev (upto {N})))) 5) {N - 6} := <i> {N - 6}"),
    ("sort", LISTS, f"Path Nat (nth (sort (rev (upto {N}))) {N - 1}) {N - 1} := <i> {N - 1}"),
):
    path = scratch / "Mem623.fj"
    path.write_text(f"module Mem623\n{source}theorem t : {claim}\n")
    r = subprocess.run([feijoa, "check", "--fuel", "100000", str(path)], capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, (name, r.returncode, r.stderr[-500:])
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    assert peak <= LIMIT, f"{name}: {peak} MB for n = {N}, over the limit of {LIMIT} MB"
PY

echo "  -> Boundary and parity tests PASSED."
