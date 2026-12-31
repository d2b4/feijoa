#!/usr/bin/env bash
# The recursive functions of `feijoa` with no good bound on their steps are those in cost_gaps.txt and
# cost_exceptions.txt, and each phase in cost_phases.txt has a theorem or an issue
# (docs/design/checker-cost.md). //:cost_coverage_test runs it. To take out lines that are no longer true:
#   bash scripts/gates/cost_coverage.sh --write
set -euo pipefail

if [[ "${1:-}" == --write ]]; then
  cd "$(dirname "$0")/../.."
  list=scripts/gates/cost_gaps.txt
  { grep '^#' "$list"
    bash scripts/bazel.sh run //:lean_env -- sh -c '"$LEAN_PATH/bin/cost-coverage" --shrink "$0"' "$PWD/scripts/gates"
  } > "$list.new"
  mv "$list.new" "$list"
  exit
fi
LEAN_SYSROOT=$(lean --print-prefix) LEAN_PATH=$FEIJOA_BUILD "$FEIJOA_BUILD/bin/cost-coverage" scripts/gates
