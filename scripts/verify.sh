#!/usr/bin/env bash
# Every check of this repository, which is `bazel test //...`: the build, the tests and the gates
# (docs/organization.md). Bazel runs again only what a change can affect. Options go to Bazel.
set -euo pipefail

cd "$(dirname "$0")/.."
git diff --check # it compares with the last commit, so it can't be a Bazel test
exec bash scripts/bazel.sh test "$@" //...
