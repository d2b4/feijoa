#!/usr/bin/env bash
# Every check of this repository: two that compare with other commits, and `bazel test //...`, which is the build,
# the tests and the other gates (docs/organization.md). Bazel runs again only what a change can affect. Options go
# to Bazel.
set -euo pipefail

cd "$(dirname "$0")/.."
git diff --check                     # it compares with the last commit
python3 scripts/gates/cost_list.py   # it compares with main
exec bash scripts/bazel.sh test "$@" //...
