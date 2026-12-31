#!/usr/bin/env bash
# The recursive functions of `feijoa` with no proved cost bound are those in cost_gaps.txt
# (docs/design/proof-coverage.md). //:cost_coverage_test runs it. To write the list again:
#   bash scripts/gates/cost_coverage.sh --write
set -euo pipefail

if [[ "${1:-}" == --write ]]; then
  cd "$(dirname "$0")/../.."
  list=scripts/gates/cost_gaps.txt
  { grep '^#' "$list"; bash scripts/bazel.sh run //:lean_env -- sh -c '"$LEAN_PATH/bin/cost-coverage"'; } > "$list.new"
  mv "$list.new" "$list"
  exit
fi
LEAN_SYSROOT=$(lean --print-prefix) LEAN_PATH=$FEIJOA_BUILD "$FEIJOA_BUILD/bin/cost-coverage" scripts/gates/cost_gaps.txt
