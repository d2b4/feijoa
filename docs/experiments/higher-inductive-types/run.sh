#!/usr/bin/env bash
# Check the files of the proposal on higher inductive types, with the expected verdicts.
#   bash docs/experiments/higher-inductive-types/run.sh
# Needs a built `feijoa` (`bash scripts/bazel.sh build //:feijoa`) and Agda (tried with 2.6.3).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C.UTF-8
failed=0

expect() { # verdict, text that a refusal must contain, name, command...
  local want=$1 text=$2 name=$3 got=accepted
  shift 3
  "$@" >"$work/out" 2>&1 || got=refused
  if [ "$got" = "$want" ] && { [ "$want" = accepted ] || grep -qF -- "$text" "$work/out"; }; then
    echo "$name: $got, as expected"
  else
    echo "$name: $got, expected $want"
    cat "$work/out"
    failed=1
  fi
}

feijoa=$root/.bazel/bin/bin/feijoa
expect accepted '' GraphQuotient.fj "$feijoa" check --root "$root/lib" "$here/GraphQuotient.fj"
expect refused 'PATH_BOUNDARY_MISMATCH] [GraphQuotientCell.recCell]' GraphQuotientCell.fj \
  "$feijoa" check --root "$root/lib" "$here/GraphQuotientCell.fj"
expect refused 'PATH_BOUNDARY_MISMATCH] [CircleLoop.circleLoop]' CircleLoop.fj \
  "$feijoa" check --root "$root/lib" "$here/CircleLoop.fj"
expect refused 'PATH_BOUNDARY_MISMATCH] [PushoutCoeNorth.' PushoutCoeNorth.fj \
  "$feijoa" check --root "$root/lib" "$here/PushoutCoeNorth.fj"
# SuspCoe.fj and SuspCoeNorth.fj are left out: they use the built-in suspension, which ADR-32 removed.
expect accepted '' CircleBase.fj "$feijoa" check --root "$root/lib" "$here/CircleBase.fj"

cp "$here"/*.agda "$work"
cd "$work"
expect accepted '' SuspPole.agda agda SuspPole.agda
expect refused '!= merid (transp A i0 a) i' SuspMerid.agda agda SuspMerid.agda
expect accepted '' GraphQuotient.agda agda GraphQuotient.agda
expect accepted '' Circle.agda agda Circle.agda
expect refused '!= cell tt i' CircleLoop.agda agda CircleLoop.agda
exit $failed
