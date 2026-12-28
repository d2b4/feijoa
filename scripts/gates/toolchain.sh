#!/usr/bin/env bash
# Checks that Bazel's Lean is the one that lean-toolchain names. //:toolchain_test runs it.
set -euo pipefail

expected_tc=$(tr -d '[:space:]' < lean-toolchain)
expected_ver="${expected_tc##*:v}"
actual_ver=$(lean --version)
# Match the exact version token: a release candidate such as 4.36.0-rc1 must not pass for 4.36.0.
if [[ "$actual_ver" != *"version ${expected_ver},"* ]]; then
  echo "ERROR: lean --version ($actual_ver) does not match lean-toolchain ($expected_tc)" >&2
  exit 1
fi
echo "    OK: $actual_ver"
