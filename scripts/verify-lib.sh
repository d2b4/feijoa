#!/usr/bin/env bash
# Thin shim delegating to the standalone Python library gate (Issue #11).
set -euo pipefail
exec python3 "$(dirname "$0")/verify_lib.py" "$@"
