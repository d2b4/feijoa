#!/usr/bin/env bash
# Build the spike once, then: run.sh check|<entry> <root module> <counts.tsv> <module>=<file> ...
# Example: run.sh check V2.LoopSpace /tmp/counts.tsv V2.LoopSpace=examples/v2/LoopSpace.fj \
#            Foundations.Prelude=lib/Foundations/Prelude.fj
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../.." && pwd); out=${IRCOUNT_OUT:-/tmp/ircount}
mkdir -p "$out"
if [[ ! -x "$out/interp" || "$here/Interp.lean" -nt "$out/interp" ]]; then
  (cd "$repo" && bash scripts/bazel.sh run //:lean_env -- env 2>/dev/null | grep -E '^LEAN_(PATH|SYSROOT)=') > "$out/env"
  . "$out/env"
  "$LEAN_SYSROOT/bin/lean" -c "$out/i.c" "$here/Interp.lean" >&2
  L=$LEAN_SYSROOT/lib/lean
  "$LEAN_SYSROOT/bin/leanc" -O3 -o "$out/interp" "$out/i.c" -rdynamic -L"$L" -lleanshared -lleanshared_1 \
    -lleanshared_2 -lInit_shared -Wl,-rpath,"$L"
fi
set -a; . "$out/env"; set +a
ulimit -s unlimited
exec "$out/interp" "$@"
