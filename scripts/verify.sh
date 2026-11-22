#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "==> [1/7] Checking Lean toolchain matches lean-toolchain"
expected_tc=$(tr -d '[:space:]' < lean-toolchain)
expected_ver="${expected_tc##*:v}"
actual_ver=$(lean --version)
if [[ "$actual_ver" != *"$expected_ver"* ]]; then
  echo "ERROR: lean --version ($actual_ver) does not match lean-toolchain ($expected_tc)" >&2
  exit 1
fi
echo "    OK: $actual_ver"

echo "==> [2/7] Building mainline Lake targets (Feijoa, feijoa)"
build_log=$(mktemp)
trap 'rm -f -- "$build_log"' EXIT
lake build 2>&1 | tee "$build_log"
if grep -E '(^| )warning:' "$build_log" >/dev/null; then
  echo "ERROR: Mainline lake build emitted compiler warnings" >&2
  exit 1
fi

echo "==> [3/7] Running unit and negative test suite (lake test)"
lake test

echo "==> [4/7] Building and auditing Feijoa/Audit.lean (#print axioms)"
lake build FeijoaAudit
audit_out=$(lake env lean Feijoa/Audit.lean 2>&1)
echo "$audit_out"
python3 - "$audit_out" <<'PY'
import re, sys

out = sys.argv[1]
if re.search(r'(?m)\berror(\([^)]*\))?:', out):
    print("ERROR: Feijoa/Audit.lean produced errors", file=sys.stderr)
    sys.exit(1)
if re.search(r'(?m)\bwarning:', out):
    print("ERROR: Feijoa/Audit.lean produced warnings", file=sys.stderr)
    sys.exit(1)

# Theorems explicitly permitted to carry Lean 4.36.0 Init UTF-8 String Classical.choice (ADR-05).
CLASSICAL_BOUNDARY_ALLOWLIST = {
    "Feijoa.CLI.checkFiles_sound",
    "Feijoa.CLI.extractFromFiles_sound",
}

banned_always = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

entries = []
for m in re.finditer(r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out, flags=re.S):
    name = m.group(1)
    if m.group(2).startswith("does not"):
        axioms = []
    else:
        axioms = [a.strip() for a in m.group(3).split(",") if a.strip()]
    entries.append((name, axioms))

if not entries:
    print("ERROR: No #print axioms entries found in Feijoa/Audit.lean output", file=sys.stderr)
    sys.exit(1)

errors = []
for name, axioms in entries:
    for ax in axioms:
        if ax in banned_always:
            errors.append(f"{name} uses forbidden axiom {ax}")
        elif ax == "Classical.choice" and name not in CLASSICAL_BOUNDARY_ALLOWLIST:
            errors.append(f"{name} uses Classical.choice outside audited boundary allowlist")
        elif ax not in {"propext", "Quot.sound", "Classical.choice"}:
            errors.append(f"{name} uses unexpected axiom {ax}")

if errors:
    print("AXIOM AUDIT FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"    OK: Audited {len(entries)} headline theorems (0 forbidden axioms)")
PY

echo "==> [5/7] Scanning verified mainline modules for hygiene and DAG boundaries"
python3 - <<'PY'
import pathlib, re, sys

root = pathlib.Path(".")
errors = []

def strip_comments_and_strings(src: str) -> str:
    # Handle nested Lean block comments /- ... -/, line comments -- ..., and string literals "..."
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if src[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append('""')
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i:i+2] == "/-":
                block_depth = 1
                i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)

mainline_files = []
for p in [pathlib.Path("Feijoa.lean"), pathlib.Path("Main.lean")]:
    if p.exists():
        mainline_files.append(p)
for p in sorted(pathlib.Path("Feijoa").rglob("*.lean")):
    if "Experiments" in p.parts or p == pathlib.Path("Feijoa/Experiments.lean"):
        continue
    mainline_files.append(p)

banned_re = re.compile(r'\b(sorry|admit|axiom|partial|unsafe|native_decide)\b')
exp_import_re = re.compile(r'(?m)^\s*import\s+Feijoa\.Experiments\b')

for lf in mainline_files:
    raw = lf.read_text()
    cleaned = strip_comments_and_strings(raw)
    if exp_import_re.search(cleaned):
        errors.append(f"{lf}: mainline module imports Feijoa.Experiments")
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        for m in banned_re.finditer(line):
            errors.append(f"{lf}:{lineno}: forbidden keyword '{m.group(1)}'")

if errors:
    print("HYGIENE SCAN FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"    OK: Scanned {len(mainline_files)} mainline Lean files (0 hygiene/DAG violations)")
PY

echo "==> [6/7] Running native extraction integration test (tests/extraction.sh)"
bash tests/extraction.sh

echo "==> [7/7] Checking git diff formatting (git diff --check)"
git diff --check

echo "ALL VERIFICATION GATES PASSED."
