#!/usr/bin/env bash
# Checks that Bazel makes feijoa, and so every result of a .fj target, only if Lean accepted the proofs
# that its checker is sound (docs/design/specification.md). Compiling the proofs does not show that.
#   proof_dependency.sh WAITS [USER...]
# Bazel writes the file WAITS, in FEIJOA_BUILD. It is empty if //:feijoa does not depend on
# //:Feijoa.Audit. Each USER is a target that uses //:feijoa-unproved. //:proof_dependency_test runs it.
set -euo pipefail

waits=$FEIJOA_BUILD/$1
shift
if [[ ! -s "$waits" ]]; then
  echo "PROOF DEPENDENCY FAILED: //:feijoa is built without waiting for //:Feijoa.Audit" >&2
  exit 1
fi
if (( $# )); then
  echo "PROOF DEPENDENCY FAILED: these targets use //:feijoa-unproved: $*" >&2
  exit 1
fi
echo "    OK: //:feijoa waits for //:Feijoa.Audit, and no target uses //:feijoa-unproved"
