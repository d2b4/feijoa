#!/usr/bin/env bash
# The declarations of lib/ that take a hypothesis from an `include` and do not use it are those in
# unused_includes.txt. //:unused_includes_test runs it. To write the list again:
#   bash scripts/gates/unused_includes.sh --write
set -euo pipefail

list=scripts/gates/unused_includes.txt
if [[ "${1:-}" == --write ]]; then
  cd "$(dirname "$0")/../.."
  bash scripts/bazel.sh build --remote_download_outputs=all //:unused-includes //lib:all
  { grep '^#' "$list"; .bazel/bin/bin/unused-includes .bazel/bin/lib $(git ls-files 'lib/*.fj'); } > "$list.new"
  mv "$list.new" "$list"
  exit
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
find -L lib -name '*.fj' | LC_ALL=C sort | xargs "$FEIJOA_BUILD/bin/unused-includes" lib > "$tmp/found"

# compare LIST: whether the lines of LIST are what the program found.
compare() {
  diff <(grep -v '^#' "$1" | LC_ALL=C sort) <(LC_ALL=C sort "$tmp/found") > "$tmp/diff" || return 1
}
if ! compare "$list"; then
  sed -n -e 's/^> \(.*\)/takes a hypothesis that it does not use, and is not in the list: \1/p' \
    -e 's/^< \(.*\)/is in the list, and no longer true: \1/p' "$tmp/diff"
  echo "Put the \`include\` of the hypothesis below the declaration. If it is meant to stay, add the line to $list,"
  echo "and say why in the pull request: bash scripts/gates/unused_includes.sh --write"
  exit 1
fi

# The check itself: a line too few and a line too many are both noticed.
sed '$d' "$list" > "$tmp/less"
{ cat "$list"; echo "Foundations.Prelude.idmap: h"; } > "$tmp/more"
for wrong in less more; do
  if compare "$tmp/$wrong"; then echo "the check accepts a wrong list ($wrong)"; exit 1; fi
done
echo "unused includes: $(grep -vc '^#' "$list") declarations, as in the list"
