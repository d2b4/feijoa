#!/usr/bin/env bash
# Replay the object-file measurements in a scratch copy of the repository (never in the checkout).
# Usage: bash docs/experiments/object-files/run.sh <scratch copy with a built .lake>
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$1"
for p in Profile Object Parallel Actions; do
  cp "$here/$p.lean" "Spike$p.lean"
  printf '\n[[lean_exe]]\nname = "spike%s"\nroot = "Spike%s"\n' "$p" "$p" >> lakefile.toml
done
lake build spikeProfile spikeObject spikeParallel spikeActions
(cd lib; find . -name '*.fj' -not -path './statements/*' | sed 's#^\./##;s#\.fj$##;s#/#.#g') > mods.txt
mkdir -p objs; b=.lake/build/bin
$b/spikeProfile lib mods.txt Lib > profile.tsv; tail -2 profile.tsv
$b/spikeObject build lib mods.txt objs
$b/spikeObject use lib mods.txt objs Lib Numbers.CutsMinMax Numbers.RationalsOrderedField SyntheticHomotopy.Syllepsis Foundations.Prelude
$b/spikeParallel size lib mods.txt objs Lib
$b/spikeParallel par lib mods.txt objs Lib
rm -rf actions; mkdir actions
python3 "$here/actions.py" $b/spikeActions lib mods.txt actions
