#!/usr/bin/env bash
# Checks the syntax of the Python and shell scripts, from the repository root. //:syntax_test runs it.
set -euo pipefail

PYTHONDONTWRITEBYTECODE=1 python3 -m py_compile tools/*.py scripts/*.py scripts/gates/*.py
# One at a time: bash reads only the first file it is given, and takes the others as arguments.
for f in scripts/*.sh scripts/gates/*.sh tests/*.sh bazel/*.sh; do
  bash -n "$f"
done
echo "    OK: Python and shell scripts syntax-checked"
