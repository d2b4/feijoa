#!/usr/bin/env bash
# The audit of the compiled environment, and the check that it covers every mainline module:
#   env_audit.sh PROGRAM_MAIN[,PROGRAM_MAIN...] [FEIJOA_AUDIT_ARGS...]
# //:env_audit_test runs it. To also replay every compiled declaration in Lean's kernel (#28):
#   bazel test //:env_audit_test --test_arg=--replay
# The replay fails now: https://github.com/d2b4/danblick/issues/47
set -euo pipefail

programs=$1
shift
report=$(mktemp)
trap 'rm -f -- "$report"' EXIT
LEAN_SYSROOT=$(lean --print-prefix)
LEAN_SYSROOT=$LEAN_SYSROOT LEAN_PATH=$FEIJOA_BUILD "$FEIJOA_BUILD/bin/feijoa-audit" "$@" | tee "$report"
python3 -B scripts/gates/audit_coverage.py "$report" "$programs"
