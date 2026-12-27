#!/usr/bin/env bash
# Started by the rule gate_test in its runfiles:
#   bash gate_test.sh DIST FEIJOA FILES NAMES SCRIPT [ARGS...]
# Lays out a repository with what the test declares, and runs SCRIPT there.
set -euo pipefail

files=$PWD
dist=$(cd "$1" && pwd -P)
feijoa=$2
list=$files/$3
names=$files/$4
script=$5
shift 5

# The scripts make Unix sockets under TMPDIR, whose paths must be short.
export TMPDIR=/tmp
repo=$(mktemp -d /tmp/gate.XXXXXX)
trap 'rm -rf -- "$repo"' EXIT

# Copies, because tools/*.py find the repository from their own real path.
tar -chf - -T "$list" | tar -xf - -C "$repo"
if [[ -s "$names" ]]; then
  (
    cd "$repo"
    sed -n 's|/[^/]*$||p' "$names" | sort -u | tr '\n' '\0' | xargs -0r mkdir -p
    tr '\n' '\0' < "$names" | xargs -0 touch
  )
fi
if [[ -n "$feijoa" ]]; then
  mkdir -p "$repo/.bazel/bin/bin"
  ln -s "$files/$feijoa" "$repo/.bazel/bin/bin/feijoa"
fi

unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export FEIJOA_BUILD=$files PATH=$dist/bin:$PATH
cd "$repo"
case $script in
  *.py) python3 -B "$script" "$@" ;;
  *) bash "$script" "$@" ;;
esac
