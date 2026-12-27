#!/usr/bin/env bash
# Builds with Bazel and runs the gates of scripts/verify.sh on the result, with Lake absent.
# scripts/verify.sh starts this by itself in a checkout that has no .lake. With arguments, it runs
# that command on the build instead.
#
# The gates look for the build in .lake/build and call `lake`. So this builds with Bazel, links the
# result into a .lake of its own, and puts bazel/lake/lake first on the PATH. It refuses to run where
# Lake has a build, because it could not tell the two apart; use a separate worktree there.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=$PWD

if [[ -e .lake || -L .lake ]]; then
  echo "ERROR: $root/.lake exists. Run this in a worktree without a Lake build." >&2
  exit 2
fi

echo "==> Building with Bazel"
# The gates read these files, whatever a .bazelrc.user says about downloads.
bash scripts/bazel.sh build --remote_download_outputs=toplevel //:lean_env
bin=$(bash scripts/bazel.sh info bazel-bin 2> /dev/null)
modules="$bin/lean_env.runfiles/_main"

scratch=$(mktemp -d)
cleanup() {
  # Only links are inside, so nothing that Bazel built is deleted.
  rm -rf -- "$root/.lake" "$scratch"
}
trap cleanup EXIT
mkdir -p .lake/build/lib .lake/build/bin
ln -s "$modules" .lake/build/lib/lean
for program in feijoa feijoa-audit; do
  [[ -x "$modules/bin/$program" ]] || { echo "ERROR: Bazel built no $program" >&2; exit 1; }
  ln -s "$modules/bin/$program" ".lake/build/bin/$program"
done

FEIJOA_LEAN_SYSROOT=$(bash scripts/bazel.sh run --noshow_progress --ui_event_filters=-info,-stdout,-stderr \
  //:lean_env -- sh -c 'printf "%s" "$LEAN_SYSROOT"' 2> /dev/null)
[[ -x "$FEIJOA_LEAN_SYSROOT/bin/lean" ]] || { echo "ERROR: no Lean at '$FEIJOA_LEAN_SYSROOT'" >&2; exit 1; }
export FEIJOA_LEAN_SYSROOT FEIJOA_BAZEL_ROOT="$root"
# The gates also call `lean` directly, so the caller's own Lean settings must not reach them.
unset LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH

# Only `lean` and `leanc`: the toolchain's bin/ has a real `lake` too.
for tool in lean leanc; do
  ln -s "$FEIJOA_LEAN_SYSROOT/bin/$tool" "$scratch/$tool"
done
ln -s "$root/bazel/lake/lake" "$scratch/lake"
export PATH="$scratch:$PATH"

if [[ $# -gt 0 ]]; then
  "$@"
else
  bash scripts/verify.sh
fi
