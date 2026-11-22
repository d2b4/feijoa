#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
toolchain=$(lean --print-prefix)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

lake build feijoa
lake exe feijoa extract > "$scratch/Extracted.lean"
cd "$scratch"
unset LEAN_PATH LEAN_SRC_PATH
cat >> Extracted.lean <<'LEAN'

def main : IO UInt32 := do
  if extracted false && !(extracted true) then return 0
  IO.eprintln "the generated function failed the Boolean negation truth table"
  return 1
LEAN
"$toolchain/bin/lean" -c Extracted.c Extracted.lean
"$toolchain/bin/leanc" -o extracted Extracted.c
./extracted
