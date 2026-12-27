#!/usr/bin/env bash
# Runs the Bazel that .bazelversion pins, downloading it once: bash scripts/bazel.sh test //...
# It needs only bash, curl and a SHA-256 tool, so it works the same on a cloud worker, on GitHub and
# on a personal machine.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
version=$(tr -d '[:space:]' < "$root/.bazelversion")

case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) platform=linux-x86_64 ;;
  Linux-aarch64 | Linux-arm64) platform=linux-arm64 ;;
  Darwin-arm64) platform=darwin-arm64 ;;
  Darwin-x86_64) platform=darwin-x86_64 ;;
  *) echo "ERROR: no pinned Bazel for $(uname -s) $(uname -m)" >&2; exit 2 ;;
esac

# The hashes Bazel publishes beside each release. A change of .bazelversion needs new ones here.
case "$version-$platform" in
  9.4.0-linux-x86_64) sha256=f7d70d1e2a3d34957b5dfe9c6af5951d86067c3ae0da424bbd8418c01fad7685 ;;
  9.4.0-linux-arm64) sha256=5d9b8944bccfe51e6de6926299f3f66a7032d02fd8c946a91caf9f3969ed18f1 ;;
  9.4.0-darwin-arm64) sha256=e5c965578ee480a1f1ada75f8679db1e32a1b1a6740a5c11100b8f9cbc803266 ;;
  9.4.0-darwin-x86_64) sha256=bb205ba00664e7630ff61d422b4a2370ac3ef7b27263cdd7f1293584a63f5bac ;;
  *) echo "ERROR: scripts/bazel.sh has no hash for Bazel $version on $platform" >&2; exit 2 ;;
esac

# The hash is in the path, so a file there has passed the check below.
dir="${XDG_CACHE_HOME:-$HOME/.cache}/feijoa-bazel-bin/$version-$sha256"
if [[ ! -x "$dir/bazel" ]]; then
  mkdir -p "$dir"
  tmp=$(mktemp "$dir/download.XXXXXX")
  trap 'rm -f -- "$tmp"' EXIT
  curl -sSfL --retry 3 -o "$tmp" \
    "https://github.com/bazelbuild/bazel/releases/download/$version/bazel-$version-$platform"
  if command -v sha256sum > /dev/null; then
    actual=$(sha256sum "$tmp")
  else
    actual=$(shasum -a 256 "$tmp")
  fi
  if [[ "${actual%% *}" != "$sha256" ]]; then
    echo "ERROR: Bazel $version for $platform has SHA-256 ${actual%% *}, expected $sha256" >&2
    exit 1
  fi
  chmod +x "$tmp"
  mv -f -- "$tmp" "$dir/bazel"
  trap - EXIT
fi
# FEIJOA_CACHE turns on the shared cache (bazel/README.md).
if [[ -n "${FEIJOA_CACHE:-}" ]]; then
  exec python3 "$root/bazel/cache/relay.py" "$dir/bazel" "$@"
fi
exec "$dir/bazel" "$@"
