#!/usr/bin/env bash
# Started by the rule gate_test in its runfiles: bash gate_test.sh DIST FEIJOA LAKE SCRIPT [ARGS...]
# Lays out a repository with what the test declares, and runs SCRIPT there.
set -euo pipefail

files=$PWD
dist=$(cd "$1" && pwd -P)
feijoa=$files/$2
lake=$files/$3
script=$4
shift 4

# The scripts make Unix sockets under TMPDIR, whose paths must be short.
export TMPDIR=/tmp
repo=$(mktemp -d /tmp/gate.XXXXXX)
trap 'rm -rf -- "$repo"' EXIT

# Copies, because tools/*.py find the repository from their own real path.
for dir in Feijoa examples lib scripts tests tools; do
  [[ -d "$files/$dir" ]] || continue
  (cd "$files" && find "$dir" \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) -prune -o -type d -o -print0) |
    (cd "$files" && tar --null -T - -chf -) | tar -xf - -C "$repo"
done
mkdir -p "$repo/.lake/build/bin" "$repo/.lake/build/lib" "$repo/.shim"
ln -s "$files" "$repo/.lake/build/lib/lean"
ln -s "$feijoa" "$repo/.lake/build/bin/feijoa"
ln -s "$dist/bin/lean" "$dist/bin/leanc" "$lake" "$repo/.shim/"

unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
# The stand-in needs these two. Nothing is left to build here, and `lake build` would fail.
export FEIJOA_BAZEL_ROOT=$repo FEIJOA_LEAN_SYSROOT=$dist FEIJOA_SKIP_BUILD=1
export PATH=$repo/.shim:$PATH
cd "$repo"
bash "$script" "$@"
