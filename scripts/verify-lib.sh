#!/usr/bin/env bash
# Thin shim delegating to the standalone Python library gate (Issue #11).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# Bazel builds the program, unless FEIJOA_BIN or --feijoa-bin names one.
if [[ -z "${FEIJOA_BIN:-}" && " $* " != *" --feijoa-bin"* ]]; then
  (cd "$root" && bash scripts/bazel.sh build --remote_download_outputs=toplevel //:feijoa >&2)
  export FEIJOA_BIN="$root/.bazel/bin/bin/feijoa"
fi
exec python3 "$(dirname "$0")/verify_lib.py" "$@"
