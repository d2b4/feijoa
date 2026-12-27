#!/usr/bin/env bash
# Thin shim delegating to the standalone Python library gate (Issue #11).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# Bazel builds the program, unless FEIJOA_BIN or --feijoa-bin names one, or this is a Bazel test, for
# which gate_test.sh has set FEIJOA_BUILD.
if [[ -z "${FEIJOA_BIN:-}" && " $* " != *" --feijoa-bin"* ]]; then
  if [[ -z "${FEIJOA_BUILD:-}" ]]; then
    (cd "$root" && bash scripts/bazel.sh build --remote_download_outputs=toplevel //:feijoa >&2)
    export FEIJOA_BIN="$root/.bazel/bin/bin/feijoa"
  else
    export FEIJOA_BIN="$FEIJOA_BUILD/bin/feijoa"
  fi
fi
exec python3 "$(dirname "$0")/verify_lib.py" "$@"
