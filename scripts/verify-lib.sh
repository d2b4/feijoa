#!/usr/bin/env bash
# Thin shim delegating to the standalone Python library gate (Issue #11).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# Without a Lake build here, or a program named in FEIJOA_BIN, Bazel builds the program.
if [[ -z "${FEIJOA_BIN:-}" && ! -e "$root/.lake" && ! -L "$root/.lake" && " $* " != *" --feijoa-bin"* ]]; then
  (cd "$root" && bash scripts/bazel.sh build --remote_download_outputs=toplevel //:feijoa >&2)
  export FEIJOA_BIN="$root/.bazel/bin/bin/feijoa"
fi
exec python3 "$(dirname "$0")/verify_lib.py" "$@"
