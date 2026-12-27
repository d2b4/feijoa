#!/usr/bin/env bash
# Started by the rule gate_test in its runfiles: bash gate_test.sh DIST FEIJOA SCRIPT [ARGS...]
# Lays out a repository with what the test declares, and runs SCRIPT there.
set -euo pipefail

files=$PWD
dist=$(cd "$1" && pwd -P)
feijoa=$files/$2
script=$3
shift 3

# The scripts make Unix sockets under TMPDIR, whose paths must be short.
export TMPDIR=/tmp
repo=$(mktemp -d /tmp/gate.XXXXXX)
trap 'rm -rf -- "$repo"' EXIT

# Copies, because tools/*.py find the repository from their own real path.
for dir in Feijoa docs examples lib scripts tests tools; do
  [[ -d "$files/$dir" ]] || continue
  (cd "$files" && find "$dir" \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) -prune -o -type d -o -print0) |
    (cd "$files" && tar --null -T - -chf -) | tar -xf - -C "$repo"
done
find "$files" -maxdepth 1 -name '*.lean' -exec cp -L {} "$repo/" \;
mkdir -p "$repo/.bazel/bin/bin"
ln -s "$feijoa" "$repo/.bazel/bin/bin/feijoa"

unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export FEIJOA_BUILD=$files PATH=$dist/bin:$PATH
cd "$repo"
bash "$script" "$@"
