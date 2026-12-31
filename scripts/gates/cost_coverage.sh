#!/usr/bin/env bash
# The recursive functions of `feijoa` with no good bound on their steps are those in cost_gaps.txt and
# cost_exceptions.txt, and each phase in cost_phases.txt has a theorem or an issue
# (docs/design/checker-cost.md). //:cost_coverage_test runs it. To take out lines that are no longer true:
#   bash scripts/gates/cost_coverage.sh --write
# A new version of Lean changes the fingerprints. After giving each line of cost_exceptions.txt its new one, write
# the whole list again. scripts/gates/cost_list.py then refuses functions that were not on it:
#   bash scripts/gates/cost_coverage.sh --new-lean
set -euo pipefail

if [[ "${1:-}" == --write || "${1:-}" == --new-lean ]]; then
  cd "$(dirname "$0")/../.."
  list=scripts/gates/cost_gaps.txt
  { grep '^#' "$list"
    if [[ "$1" == --write ]]; then
      bash scripts/bazel.sh run //:lean_env -- sh -c '"$LEAN_PATH/bin/cost-coverage" --shrink "$0"' "$PWD/scripts/gates"
    else
      bash scripts/bazel.sh run //:lean_env -- sh -c '"$LEAN_PATH/bin/cost-coverage"' |
        grep -vxFf <(sed -n '/^#/d; s/ | .*//p' scripts/gates/cost_exceptions.txt)
    fi
  } > "$list.new"
  mv "$list.new" "$list"
  exit
fi
LEAN_SYSROOT=$(lean --print-prefix) LEAN_PATH=$FEIJOA_BUILD "$FEIJOA_BUILD/bin/cost-coverage" scripts/gates
