#!/usr/bin/env bash
# Every check of this repository, which is `bazel test //...`: the build, the tests and the gates
# (docs/organization.md). Bazel runs again only what a change can affect. Options go to Bazel.
set -euo pipefail

cd "$(dirname "$0")/.."
git diff --check # it compares with the last commit, so it can't be a Bazel test
# Nor can this: cost_gaps.txt gets no new line (docs/design/checker-cost.md, "The rule"). Another Lean version
# changes the fingerprints, so then the lines are only compared with the compiled code.
if base=$(git merge-base HEAD origin/main 2>/dev/null) && git cat-file -e "$base:scripts/gates/cost_exceptions.txt" 2>/dev/null &&
   git diff --quiet "$base" -- lean-toolchain; then
  if git diff "$base" -- scripts/gates/cost_gaps.txt | grep '^+[^+#]'; then
    echo "These lines are new in scripts/gates/cost_gaps.txt, which only gets shorter. Prove a bound, or ask for an exception." >&2
    exit 1
  fi
fi
exec bash scripts/bazel.sh test "$@" //...
