# Source this from the repository root. It builds the program, the tests and every module that the
# gates load, and sets
#   FEIJOA_BUILD  the folder with the compiled modules, and the programs in bin/
#   PATH          with that build's `lean` and `leanc` first
echo "==> Building with Bazel" >&2
# The gates read these files, whatever a .bazelrc.user says about downloads.
bash scripts/bazel.sh build --remote_download_outputs=toplevel //:lean_env >&2
# Not .bazel/bin itself: Bazel leaves out of it what it only found in a cache, and keeps there the
# outputs of deleted sources.
FEIJOA_BUILD=$(bash scripts/bazel.sh info bazel-bin 2> /dev/null)/lean_env.runfiles/_main
for program in feijoa feijoa-audit; do
  [[ -x "$FEIJOA_BUILD/bin/$program" ]] || { echo "ERROR: Bazel built no $program" >&2; exit 1; }
done
# The caller's own Lean settings must not reach the gates.
unset LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH
lean_prefix=$(bash scripts/bazel.sh run --noshow_progress --ui_event_filters=-info,-stdout,-stderr \
  //:lean_env -- lean --print-prefix 2> /dev/null)
[[ -x "$lean_prefix/bin/lean" ]] || { echo "ERROR: no Lean at '$lean_prefix'" >&2; exit 1; }
export FEIJOA_BUILD PATH="$lean_prefix/bin:$PATH"
