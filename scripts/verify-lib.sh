#!/usr/bin/env bash
# Library gate for `lib/` (Phase 12, milestone M12.1; PLAN.md).
#
# This gate is separate from scripts/verify.sh: the verified core never imports `lib/`, and a
# failure here is a finding about the library or the front end, not about the verified core.
# For every module under the library directory it checks:
#
#   [1] provenance: the file starts with a header naming its origin. A ported file names the
#       Quince file and commit, the original upstream source and that source's license; a file
#       written for Feijoa says so (lib/README.md gives the exact lines);
#   [2] ledger: lib/LEDGER.md has exactly one row for the module, and its "Reviewed" column is
#       filled, i.e. someone compared the kernel-level statements (`--emit-v1`) with the original;
#   [3] default pipeline: `feijoa check --json` accepts the module with an empty assumption list on
#       every declaration;
#   [4] kernel-level recheck: the `--emit-v1` output of the module and of everything it imports
#       rechecks under the directly verified `--v1-strict` pipeline, with the same declarations as
#       step [3] reported and no assumptions;
#   [5] root module: `Lib.fj` imports every other module that is not deferred (so one check
#       covers the library) and is accepted.
#
# Module names must be unique (a second file declaring one fails with DUPLICATE_MODULE).
# A module whose ledger row says `deferred: Dnn` is not checked by [3]-[4] while defect Dnn is
# open in docs/capability-map.md; the gate names it in its output, fails (DEFERRAL) once Dnn is
# closed or when a checked module imports it, and checks it with --include-deferred.
#
# It prints, per module, Feijoa lines (not blank, not a comment) and declarations; with --bench
# also the check time per declaration (the best of three checks of the module minus the best of
# three of a stub with the same imports), the third pilot number the tools can measure. The Rocq
# line count and the defects filed come from the ledger row. The checking must stay under the stop
# threshold (PLAN.md Phase 12; FEIJOA_LIB_BUDGET_S seconds, default 600). Runs made only to measure
# (--bench) are not charged to it, and one that runs out of time leaves the timing n/a. Every feijoa
# run gets what is left of the budget as a timeout, so a module that hangs fails the gate with BUDGET.
#
# Usage:
#   bash scripts/verify-lib.sh [LIB_DIR]          # default: lib
#   bash scripts/verify-lib.sh --bench [LIB_DIR]  # the same, plus check time per declaration
#   bash scripts/verify-lib.sh --include-deferred # also check the deferred modules
#   bash scripts/verify-lib.sh --self-test        # negative controls on fixtures; each must fail
#                                                 # for its stated reason (docs/testing.md section 5)
set -euo pipefail

caller_pwd="$PWD"
cd "$(dirname "$0")/.."
repo="$PWD"
feijoa_bin="${FEIJOA_BIN:-$repo/.lake/build/bin/feijoa}"
# A relative FEIJOA_BIN is the caller's, like a relative LIB_DIR (PR #1 re-review); a bare name is
# looked up on PATH.
case "$feijoa_bin" in
  /*) ;;
  */*) feijoa_bin="$caller_pwd/$feijoa_bin" ;;
  *) feijoa_bin="$(command -v "$feijoa_bin" || echo "$feijoa_bin")" ;;
esac

run_gate() {
  local lib_dir=$1 budget_s="${FEIJOA_LIB_BUDGET_S:-600}"
  local bench="${FEIJOA_LIB_BENCH:-0}" include_deferred="${FEIJOA_LIB_INCLUDE_DEFERRED:-0}"
  local capmap="${FEIJOA_CAPABILITY_MAP:-$repo/docs/capability-map.md}"
  [[ -x "$feijoa_bin" ]] || { echo "verify-lib: feijoa binary not found at $feijoa_bin (run lake build)" >&2; return 2; }
  [[ -d "$lib_dir" ]] || { echo "verify-lib: library directory '$lib_dir' does not exist" >&2; return 2; }
  python3 - "$feijoa_bin" "$lib_dir" "$budget_s" "$bench" "$include_deferred" "$capmap" <<'PY'
import json, pathlib, re, subprocess, sys, tempfile, time

feijoa, lib, budget = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(), float(sys.argv[3])
bench, include_deferred = sys.argv[4] == "1", sys.argv[5] == "1"
capmap = pathlib.Path(sys.argv[6])
start = time.monotonic()
measure_s = 0.0          # time in runs made only to measure; the budget does not count it
errors = []

def err(code, msg):
    errors.append(f"[{code}] {msg}")

class OverBudget(Exception):
    pass

def spent():
    return time.monotonic() - start - measure_s

def run(args, measure=False):
    """Run feijoa with what is left of the budget as a hard timeout, so a module that hangs fails
    the gate when the budget runs out instead of hanging it. A measurement-only run is not
    charged to the budget, but is still bounded by it; when it runs out of time it returns
    `(None, None)` and the timing is reported as unavailable, so an optional measurement cannot
    change the verdict (PR #1 review)."""
    global measure_s
    left = budget - spent()
    if left <= 0:
        if measure:
            return None, None
        raise OverBudget(args[-1])
    t0 = time.monotonic()
    try:
        r = subprocess.run([feijoa] + args, capture_output=True, text=True, timeout=left)
    except subprocess.TimeoutExpired:
        if measure:
            measure_s += time.monotonic() - t0
            return None, None
        raise OverBudget(args[-1])
    dt = time.monotonic() - t0
    if measure:
        measure_s += dt
    return r, dt

# Module names as the lexer reads them: `--` comments and whitespace may stand around each `.`, so
# `import Pilot . Slow` is `Pilot.Slow` (PR #1 review: reading only `[A-Za-z0-9_.]+` gave `Pilot`,
# which let a checked module import a deferred one unnoticed).
MODNAME = r'([A-Za-z0-9_]+(?:\s*\.\s*[A-Za-z0-9_]+)*)'

def code_of(src):
    return re.sub(r'--[^\n]*', '', src)

def parse_header(src):
    """`(module name or None, imports)` as the parser reads a header: `module Name`, then any number
    of `import Name`, with whitespace (line breaks included) and `--` comments between any two
    tokens. So `module Pilot.Example import Pilot.Slow` on one line imports Pilot.Slow (PR #1
    review: a line-anchored regex missed it). Each file is parsed once, and every step uses the
    result (deferrals, timing stubs, the root module's imports)."""
    code = code_of(src)
    m = re.match(r'\s*module\s+' + MODNAME, code)
    name = re.sub(r'\s+', '', m.group(1)) if m else None
    pos, imps = (m.end() if m else 0), []
    imp = re.compile(r'\s*import\s+' + MODNAME)
    while (mi := imp.match(code, pos)):
        imps.append(re.sub(r'\s+', '', mi.group(1)))
        pos = mi.end()
    return name, imps

def code_lines(src):
    return sum(1 for l in src.splitlines() if l.strip() and not l.strip().startswith("--"))

def own_decls(report, name):
    """The declarations of module `name` itself: `name.d`, not `name.Child.d` of an imported child."""
    return [d for d in report.get("declarations", []) if d["name"].rsplit(".", 1)[0] == name]

files = sorted(p for p in lib.rglob("*.fj") if not any(part.startswith(".") for part in p.relative_to(lib).parts))
mods = {}
for f in files:
    src = f.read_text(encoding="utf-8")
    name, imps = parse_header(src)
    rel = f.relative_to(lib)
    expected = ".".join(rel.with_suffix("").parts)
    if name is None:
        err("HEADER", f"{rel}: no module header")
        continue
    if name != expected:
        err("MODULE_PATH", f"{rel}: declares module {name}, expected {expected} from its path")
    if name in mods:
        err("DUPLICATE_MODULE", f"{rel}: declares module {name}, already declared by {mods[name][0].relative_to(lib)}")
        continue
    mods[name] = (f, src, imps)

# [1] provenance header: the leading comment block, before `module`.
HEADER_PORT = [r'^-- Ported from Quince: \S+\.v at [0-9a-f]{7,40}\s*$',
               r'^-- Upstream source: .+ \(license: [^)]+\)\s*$']
HEADER_ORIGINAL = r'^-- Origin: written for Feijoa\b.*$'
for name, (f, src, _) in mods.items():
    head = []
    for l in src.splitlines():
        if l.strip().startswith("--") or not l.strip():
            head.append(l)
        else:
            break
    if name == "Lib":
        continue
    original = any(re.match(HEADER_ORIGINAL, l) for l in head)
    ported = all(any(re.match(r, l) for l in head) for r in HEADER_PORT)
    if not (original or ported):
        err("HEADER", f"{f.relative_to(lib)}: missing provenance header (see lib/README.md)")

# [2] ledger rows: | Module | Origin | Upstream source | License | Rocq lines | Feijoa lines | Decls | ms/decl | Defects | Reviewed |
# A "Reviewed" cell must say who reviewed and when, or why a statement differs; a placeholder in
# any case or spelling does not count.
UNREVIEWED = {"", "-", "--", "—", "–", "?", "no", "none", "n/a", "na", "pending", "todo", "tbd",
              "unreviewed", "not reviewed", "not yet", "wip", "x"}
ledger = lib / "LEDGER.md"
rows = {}
if ledger.exists():
    # The ledger is the table whose header row starts with `Module`; any other table in the file is
    # not read, and a module name may start with any letter (PR #1 re-review: only rows starting
    # with a capital were read, anywhere in the file).
    in_table = False
    for l in ledger.read_text(encoding="utf-8").splitlines():
        # Split on unescaped pipes only: a cell may contain `\|` (NatDivides' `(n \| m)`), and
        # splitting on it shifted the Defects and Reviewed cells (PR #1 self-review).
        cells = [c.strip() for c in re.split(r'(?<!\\)\|', l.strip().strip("|"))] if l.strip().startswith("|") else []
        if not cells:
            in_table = False
            continue
        if cells[0] == "Module":
            in_table = True
            continue
        if not in_table or re.fullmatch(r'[-: ]+', cells[0]):
            continue
        if len(cells) != 10:
            err("LEDGER", f"ledger row for {cells[0].strip('`')} has {len(cells)} columns, expected 10 (escape a literal | as \\|)")
            continue
        rows.setdefault(cells[0].strip("`"), []).append(cells)
else:
    if [m for m in mods if m != "Lib"]:
        err("LEDGER", "lib/LEDGER.md is missing")
for name in mods:
    if name == "Lib":
        continue
    r = rows.get(name, [])
    if len(r) != 1:
        err("LEDGER", f"{name}: expected exactly one ledger row, found {len(r)}")
    elif r[0][9].strip().strip("`*_.").strip().lower() in UNREVIEWED:
        err("LEDGER", f"{name}: ledger row not reviewed against the kernel-level statements")
for name in rows:
    if name not in mods:
        err("LEDGER", f"ledger row for {name} names no module under lib/")

# [2b] deferral: a module whose ledger `Defects` cell says `deferred: Dnn` is not checked by steps
# [3]-[4] while defect Dnn is open, because checking it exceeds what the gate can afford (originally
# added for `D17`, when SyntheticHomotopy.EckmannHiltonSquares took about 900 s per check; `D17`
# is now closed and no module is currently deferred). It is still subject to steps [1]-[2]. The
# defect must be listed as open in docs/capability-map.md, so the deferral fails the gate as soon as
# the defect is closed; no checked module (Lib included) may import a deferred one, since checking
# the importer would check it; and --include-deferred checks it.
def open_defects(path):
    found = {}
    if not path.exists():
        return found
    for l in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r'^\|\s*\*\*`(D\d+)`', l)
        if m:
            cells = re.split(r'(?<!\\)\|', l)
            state = cells[3].strip() if len(cells) > 3 else ""
            found[m.group(1)] = state.startswith("**Open")
    return found
deferred = {}
for name, r in rows.items():
    if name in mods and len(r) == 1:
        m = re.search(r'(?i)\bdeferred:\s*`?(D\d+)`?', r[0][8])
        if m:
            deferred[name] = m.group(1)
if deferred:
    defects = open_defects(capmap)
    for name, dnn in sorted(deferred.items()):
        if name == "Lib":
            err("DEFERRAL", "the root module Lib cannot be deferred")
        elif dnn not in defects:
            err("DEFERRAL", f"{name}: deferred for {dnn}, which {capmap.name} does not list")
        elif not defects[dnn]:
            err("DEFERRAL", f"{name}: deferred for {dnn}, which is no longer open: check the module and remove the deferral")
bad_importers = set()
if deferred:
    for name, (f, src, imps) in sorted(mods.items()):
        if name in deferred:
            continue
        for imp in imps:
            if imp in deferred:
                err("DEFERRAL", f"{name} imports deferred module {imp}: checking it would check {imp}")
                bad_importers.add(name)
    # Through another module as well: Lib imports Own, which imports the deferred module.
    changed = True
    while changed:
        changed = False
        for name, (f, src, imps) in sorted(mods.items()):
            if name in deferred or name in bad_importers:
                continue
            via = [imp for imp in imps if imp in bad_importers]
            if via:
                err("DEFERRAL", f"{name} imports {via[0]}, which imports a deferred module: checking it would check that module")
                bad_importers.add(name)
                changed = True
# An importer of a deferred module is not launched at all: checking it would spend the budget on
# the deferred module before the DEFERRAL error is printed (PR #1 review).
checked = {n: v for n, v in mods.items() if (include_deferred or n not in deferred) and n not in bad_importers}

# [3] + [4] per module, in temporary directories that are removed afterwards.
stats = []
try:
    with tempfile.TemporaryDirectory(prefix="feijoa-lib-v1-") as mirror_dir, \
         tempfile.TemporaryDirectory(prefix="feijoa-lib-stub-") as stubs_dir:
        mirror, stubs = pathlib.Path(mirror_dir), pathlib.Path(stubs_dir)

        def best_ms(path, runs):
            best = None
            for _ in range(runs):
                _, dt = run(["check", "--root", str(lib), str(path)], measure=True)
                if dt is None:
                    return None
                best = dt * 1000 if best is None else min(best, dt * 1000)
            return best

        def own_ms(f, imps, check_ms):
            """Time spent on the module's own declarations (`--bench` only): the best of three
            checks of the module (one of them step [3]'s) minus the best of three checks of a stub
            with the same imports and no declarations; `None` when a timing run runs out of time."""
            stub = stubs / (f.stem + "Stub.fj")
            stub.write_text("module " + f.stem + "Stub\n\n" + "".join(f"import {m}\n" for m in imps), encoding="utf-8")
            again = best_ms(f, 2)
            stub_ms = best_ms(stub, 3)
            if again is None or stub_ms is None:
                return None
            return max(0.0, min(check_ms, again) - stub_ms)

        reports = {}
        for name, (f, src, imps) in sorted(checked.items()):
            r, dt = run(["check", "--json", "--root", str(lib), str(f)])
            if r.returncode != 0:
                tail = (r.stderr.strip().splitlines() or ["?"])[-1]
                err("CHECK", f"{name}: default pipeline rejected it: {tail}")
                continue
            try:
                rep = json.loads(r.stdout)
            except ValueError:
                first = (r.stdout.strip().splitlines() or ["(empty)"])[0][:120]
                err("CHECK", f"{name}: the default check printed no JSON report (first line: {first})")
                continue
            reports[name] = rep
            own = own_decls(rep, name)
            bad = [d["name"] for d in rep.get("declarations", []) if d.get("assumptions")]
            if bad:
                err("ASSUMPTIONS", f"{name}: declarations with assumptions: {', '.join(bad)}")
            e, _ = run(["check", "--emit-v1", "--root", str(lib), str(f)])
            if e.returncode != 0:
                err("EMIT_V1", f"{name}: --emit-v1 failed")
                continue
            out = mirror / f.relative_to(lib)
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(e.stdout, encoding="utf-8")
            # The timing is a measurement and never part of the verdict, so the default gate does not
            # make it (PR #1 review): only `--bench` runs the stub and the repetitions.
            ms = (own_ms(f, imps, dt * 1000) if own else 0.0) if bench else None
            stats.append((name, code_lines(src), len(own), None if ms is None else (ms / len(own) if own else 0.0)))
        # [4] The emitted V1 must recheck under --v1-strict with the same declarations as the
        # default report of step [3] and no assumptions: an emission that drops a declaration or
        # adds an axiom would otherwise pass, since a smaller or weaker valid module also rechecks.
        for name, (f, _, _) in sorted(checked.items()):
            mf = mirror / f.relative_to(lib)
            if not mf.exists() or name not in reports:
                continue
            v, _ = run(["check", "--v1-strict", "--json", "--root", str(mirror), str(mf)])
            if v.returncode != 0:
                tail = (v.stderr.strip().splitlines() or ["?"])[-1]
                err("V1_STRICT", f"{name}: emitted V1 does not recheck under --v1-strict: {tail}")
                continue
            try:
                srep = json.loads(v.stdout)
            except ValueError:
                err("V1_STRICT", f"{name}: --v1-strict --json printed no report")
                continue
            want = sorted(d["name"] for d in reports[name].get("declarations", []))
            got = sorted(d["name"] for d in srep.get("declarations", []))
            if got != want:
                missing, extra = sorted(set(want) - set(got)), sorted(set(got) - set(want))
                err("V1_STRICT", f"{name}: emitted V1 declares other declarations than the module "
                                 f"(missing: {', '.join(missing) or 'none'}; extra: {', '.join(extra) or 'none'})")
            sbad = [d["name"] for d in srep.get("declarations", []) if d.get("assumptions")]
            if sbad:
                err("V1_STRICT", f"{name}: emitted V1 rests on assumptions: {', '.join(sbad)}")
except OverBudget as ob:
    where = pathlib.Path(str(ob))
    where = where.relative_to(lib) if where.is_relative_to(lib) else where.name
    err("BUDGET", f"library gate ran out of its {budget:.0f} s budget (FEIJOA_LIB_BUDGET_S) while checking {where}")

# [5] root module imports every module that is not deferred
if "Lib" not in mods:
    err("ROOT", "lib/Lib.fj (module Lib) is missing")
else:
    missing = sorted(set(mods) - {"Lib"} - set(deferred) - set(mods["Lib"][2]))
    if missing:
        err("ROOT", f"Lib.fj does not import: {', '.join(missing)}")

elapsed = time.monotonic() - start
if spent() > budget and not any(e.startswith("[BUDGET]") for e in errors):
    err("BUDGET", f"library gate took {spent():.0f} s, over the {budget:.0f} s stop threshold")

if stats:
    print("    module | Feijoa lines | declarations" + (" | check ms/decl (best of three)" if bench else ""))
    for name, lines, decls, ms in stats:
        timing = (" | " + (f"{ms:.1f}" if ms is not None else "n/a (a timing run ran out of time)")) if bench else ""
        print(f"    {name} | {lines} | {decls}{timing}")
if errors:
    print("LIBRARY GATE FAILED:", file=sys.stderr)
    for e in errors:
        print("  - " + e, file=sys.stderr)
    sys.exit(1)
for name, dnn in sorted(deferred.items()):
    print(f"    deferred, not checked: {name} ({dnn} is open; --include-deferred checks it)"
          if not include_deferred else f"    deferred, checked (--include-deferred): {name} ({dnn})")
skipped = len(deferred) if not include_deferred else 0
print(f"    OK: {len(mods)} library modules ({len(mods) - (1 if 'Lib' in mods else 0)} besides Lib"
      + (f"; {skipped} deferred and not checked" if skipped else "") + f"), "
      f"{spent():.1f} s checking" + (f", {measure_s:.1f} s measuring" if measure_s >= 0.05 else ""))
PY
}

self_test() {
  # The fixtures define their own settings: options given before --self-test (exported while the
  # arguments are read) or set in the environment must not change the controls (PR #1 self-review).
  unset FEIJOA_LIB_BENCH FEIJOA_LIB_INCLUDE_DEFERRED FEIJOA_LIB_BUDGET_S FEIJOA_CAPABILITY_MAP
  local tmp; tmp=$(mktemp -d)
  # EXIT, not RETURN: a failing control ends the script through `set -e`, where a RETURN trap does
  # not run (PR #1 re-review). The path is expanded now, since `tmp` is local.
  trap "rm -rf -- '$tmp'" EXIT
  local runs=0
  # fixture <dir>: a minimal valid library with one ported and one original module
  fixture() {
    local d=$1; mkdir -p "$d/Pilot"
    cat > "$d/Pilot/Double.fj" <<'FJ'
-- Ported from Quince: Numbers/Example.v at b351c18
-- Upstream source: none, original to Quince (license: fixture)

module Pilot.Double

def double (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ k => succ (succ (double k))
  end

theorem doubleOne : double (succ zero) = succ (succ zero) := <i> succ (succ zero)
FJ
    cat > "$d/Pilot/Own.fj" <<'FJ'
-- Origin: written for Feijoa (fixture)

module Pilot.Own

import Pilot.Double

def four : Nat := double (double (succ zero))
FJ
    printf 'module Lib\n\nimport Pilot.Double\nimport Pilot.Own\n' > "$d/Lib.fj"
    cat > "$d/LEDGER.md" <<'MD'
| Module | Origin | Upstream source | License | Rocq lines | Feijoa lines | Decls | ms/decl | Defects | Reviewed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Pilot.Double` | Quince `Numbers/Example.v` at `b351c18` | none | fixture | 10 | 7 | 2 | 1 | none | fixture |
| `Pilot.Own` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | none | fixture |
MD
  }
  expect_pass() {
    runs=$((runs + 1))
    run_gate "$1" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; echo "verify-lib self-test: valid fixture '$2' rejected" >&2; return 1; }
  }
  expect_fail() {  # <dir> <reason-code> <description>
    runs=$((runs + 1))
    if run_gate "$1" > "$tmp/out" 2>&1; then
      echo "verify-lib self-test: control '$3' was accepted" >&2; return 1
    fi
    grep -q "\[$2\]" "$tmp/out" || { cat "$tmp/out" >&2; echo "verify-lib self-test: control '$3' failed, but not for [$2]" >&2; return 1; }
  }
  local n=0 d
  mk() { n=$((n + 1)); d="$tmp/c$n"; fixture "$d"; }

  mk; expect_pass "$d" "baseline"
  mk; sed -i '/^-- Upstream source/d' "$d/Pilot/Double.fj"; expect_fail "$d" HEADER "ported file without its upstream line"
  mk; sed -i 's/ at b351c18//' "$d/Pilot/Double.fj"; expect_fail "$d" HEADER "ported file without a Quince commit"
  mk; sed -i '/Pilot.Own/d' "$d/LEDGER.md"; expect_fail "$d" LEDGER "module without a ledger row"
  mk; sed -i 's/| none | fixture |$/| none | pending |/' "$d/LEDGER.md"; expect_fail "$d" LEDGER "ledger row not reviewed"
  mk; echo '| `Pilot.Gone` | x | x | x | 0 | 0 | 0 | 0 | none | fixture |' >> "$d/LEDGER.md"; expect_fail "$d" LEDGER "ledger row for a missing module"
  mk; sed -i 's/:= <i> succ (succ zero)/:= <i> succ zero/' "$d/Pilot/Double.fj"; expect_fail "$d" CHECK "false theorem"
  mk; printf '\naxiom cheat : Path Nat zero (succ zero)\n\ntheorem useCheat : Path Nat zero (succ zero) := cheat\n' >> "$d/Pilot/Own.fj"
  expect_fail "$d" ASSUMPTIONS "declaration resting on an axiom"
  mk; sed -i '/import Pilot.Own/d' "$d/Lib.fj"; expect_fail "$d" ROOT "root module missing an import"
  mk; rm "$d/Lib.fj"; expect_fail "$d" ROOT "no root module"
  mk; sed -i 's/^module Pilot.Own/module Pilot.Other/' "$d/Pilot/Own.fj"; expect_fail "$d" MODULE_PATH "module name that does not match its path"
  mk; FEIJOA_LIB_BUDGET_S=0 expect_fail "$d" BUDGET "run over the time budget"
  # Step [4] must catch emitted V1 that the strict pipeline rejects: a wrapper corrupts --emit-v1.
  cat > "$tmp/corrupting-feijoa" <<SH
#!/usr/bin/env bash
if [[ " \$* " == *" --emit-v1 "* ]]; then "$feijoa_bin" "\$@" && echo 'def broken : Nat := succ'; else exec "$feijoa_bin" "\$@"; fi
SH
  chmod +x "$tmp/corrupting-feijoa"
  mk; feijoa_bin="$tmp/corrupting-feijoa" expect_fail "$d" V1_STRICT "emitted V1 that --v1-strict rejects"
  # Step [4] must also catch emitted V1 that is valid but weaker (PR #1 review): a wrapper that keeps
  # only the module and import lines (every declaration dropped), and one that turns a theorem into
  # an axiom with the same name and statement.
  cat > "$tmp/emptying-feijoa" <<SH
#!/usr/bin/env bash
if [[ " \$* " == *" --emit-v1 "* ]]; then "$feijoa_bin" "\$@" | grep -E '^(module|import) '; else exec "$feijoa_bin" "\$@"; fi
SH
  cat > "$tmp/axiomatizing-feijoa" <<SH
#!/usr/bin/env bash
if [[ " \$* " == *" --emit-v1 "* ]]; then
  "$feijoa_bin" "\$@" | python3 -c 'import re,sys; sys.stdout.write(re.sub(r"(?m)^theorem (\\w+) : (.*) :=\\n  .*\$", r"axiom \\1 : \\2", sys.stdin.read()))'
else exec "$feijoa_bin" "\$@"; fi
SH
  chmod +x "$tmp/emptying-feijoa" "$tmp/axiomatizing-feijoa"
  mk; feijoa_bin="$tmp/emptying-feijoa" expect_fail "$d" V1_STRICT "emitted V1 with every declaration dropped"
  mk; feijoa_bin="$tmp/axiomatizing-feijoa" expect_fail "$d" V1_STRICT "emitted V1 with a theorem turned into an axiom"
  # A second file for one module name is reported, not silently overwritten (PR #1 review).
  mk; mkdir -p "$d/Sub"; printf 'module Lib\n\nimport Pilot.Double\n' > "$d/Sub/Lib.fj"
  expect_fail "$d" DUPLICATE_MODULE "a second file declaring module Lib"
  # A placeholder in the Reviewed column fails in any case or spelling (PR #1 review).
  mk; sed -i 's/| none | fixture |$/| none | Pending |/' "$d/LEDGER.md"; expect_fail "$d" LEDGER "ledger row marked Pending"
  mk; sed -i 's/| none | fixture |$/| none | TODO |/' "$d/LEDGER.md"; expect_fail "$d" LEDGER "ledger row marked TODO"
  # A module that hangs fails with BUDGET when the budget runs out, instead of hanging the gate.
  cat > "$tmp/hanging-feijoa" <<SH
#!/usr/bin/env bash
exec sleep 600
SH
  chmod +x "$tmp/hanging-feijoa"
  local t0=$SECONDS
  mk; FEIJOA_LIB_BUDGET_S=3 feijoa_bin="$tmp/hanging-feijoa" expect_fail "$d" BUDGET "a check that hangs"
  (( SECONDS - t0 < 60 )) || { echo "verify-lib self-test: the hanging check was not stopped by the budget" >&2; return 1; }
  # Deferral (PR #1 review): a module whose ledger row says `deferred: Dnn` is not checked while
  # Dnn is open in the capability map. The gate names it, refuses a closed or unknown defect and a
  # checked importer, and checks it with --include-deferred.
  defer_fixture() {  # <dir> <defect>: add a deferred module Pilot.Slow and a capability map
    local dd=$1 dnn=$2
    printf -- '-- Origin: written for Feijoa (fixture)\n\nmodule Pilot.Slow\n\ndef slow : Nat := zero\n' > "$dd/Pilot/Slow.fj"
    echo "| \`Pilot.Slow\` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | deferred: \`$dnn\` | fixture |" >> "$dd/LEDGER.md"
    cat > "$dd/capmap.md" <<'MD'
| Defect | Who | State | Check |
| --- | --- | --- | --- |
| **`D90` an open defect** | fixture | **Open.** Fixture. | none |
| **`D91` a closed defect** | fixture | **Closed.** Fixture. | none |
MD
  }
  mk; defer_fixture "$d" D90; FEIJOA_CAPABILITY_MAP="$d/capmap.md" expect_pass "$d" "a module deferred for an open defect"
  grep -q 'deferred, not checked: Pilot.Slow (D90' "$tmp/out" \
    || { cat "$tmp/out" >&2; echo "verify-lib self-test: the gate did not name the deferred module" >&2; return 1; }
  mk; defer_fixture "$d" D91; FEIJOA_CAPABILITY_MAP="$d/capmap.md" expect_fail "$d" DEFERRAL "a deferral for a closed defect"
  mk; defer_fixture "$d" D99; FEIJOA_CAPABILITY_MAP="$d/capmap.md" expect_fail "$d" DEFERRAL "a deferral for a defect the capability map does not list"
  # An importer of a deferred module fails with DEFERRAL and is never launched (PR #1 review); a
  # wrapper logs every feijoa invocation. A spaced name (`Pilot . Slow`) is the same import.
  cat > "$tmp/logging-feijoa" <<SH
#!/usr/bin/env bash
echo "\$*" >> "$tmp/invocations.log"
exec "$feijoa_bin" "\$@"
SH
  chmod +x "$tmp/logging-feijoa"
  not_launched() {  # <file name> <description>
    if grep -q -- "$1" "$tmp/invocations.log" 2>/dev/null; then
      echo "verify-lib self-test: $2: the gate launched feijoa on $1" >&2; return 1
    fi
  }
  mk; defer_fixture "$d" D90; sed -i 's/^import Pilot.Double$/import Pilot.Double\nimport Pilot.Slow/' "$d/Pilot/Own.fj"
  rm -f "$tmp/invocations.log"
  FEIJOA_CAPABILITY_MAP="$d/capmap.md" feijoa_bin="$tmp/logging-feijoa" expect_fail "$d" DEFERRAL "a checked module that imports a deferred one"
  not_launched "Pilot/Own.fj" "a checked module that imports a deferred one"
  not_launched "/Lib.fj" "a module that imports a deferred one through another"
  mk; defer_fixture "$d" D90; printf 'import Pilot.Slow\n' >> "$d/Lib.fj"
  rm -f "$tmp/invocations.log"
  FEIJOA_CAPABILITY_MAP="$d/capmap.md" feijoa_bin="$tmp/logging-feijoa" expect_fail "$d" DEFERRAL "the root module importing a deferred one"
  not_launched "/Lib.fj" "the root module importing a deferred one"
  mk; defer_fixture "$d" D90; sed -i 's/^import Pilot.Double$/import Pilot.Double\nimport Pilot . Slow/' "$d/Pilot/Own.fj"
  rm -f "$tmp/invocations.log"
  FEIJOA_CAPABILITY_MAP="$d/capmap.md" feijoa_bin="$tmp/logging-feijoa" expect_fail "$d" DEFERRAL "a spaced import of a deferred module"
  not_launched "Pilot/Own.fj" "a spaced import of a deferred module"
  not_launched "/Lib.fj" "a module that imports a deferred one through a spaced import"
  # An import on the module line is an import, as the parser reads tokens, not lines (PR #1 review).
  mk; defer_fixture "$d" D90; sed -i 's/^module Pilot.Own$/module Pilot.Own import Pilot.Slow/' "$d/Pilot/Own.fj"
  grep -q '^module Pilot.Own import Pilot.Slow$' "$d/Pilot/Own.fj" || { echo "verify-lib self-test: fixture edit for the same-line import did not apply" >&2; return 1; }
  rm -f "$tmp/invocations.log"
  FEIJOA_CAPABILITY_MAP="$d/capmap.md" feijoa_bin="$tmp/logging-feijoa" expect_fail "$d" DEFERRAL "an import of a deferred module on the module line"
  not_launched "Pilot/Own.fj" "an import of a deferred module on the module line"
  not_launched "/Lib.fj" "a module that imports a deferred one through a same-line import"
  # The default gate makes no timing runs (PR #1 review): no stub is checked without --bench.
  mk; rm -f "$tmp/invocations.log"; feijoa_bin="$tmp/logging-feijoa" expect_pass "$d" "baseline, logging invocations"
  not_launched "Stub.fj" "the default gate (timing runs belong to --bench)"
  mk; defer_fixture "$d" D90; printf '\ntheorem bad : Path Nat zero (succ zero) := <i> zero\n' >> "$d/Pilot/Slow.fj"
  FEIJOA_CAPABILITY_MAP="$d/capmap.md" FEIJOA_LIB_INCLUDE_DEFERRED=1 expect_fail "$d" CHECK "a false deferred module under --include-deferred"
  # Ledger rows split on unescaped pipes only (PR #1 self-review): an escaped `\|` in a cell keeps
  # the columns in place, and a row with the wrong number of columns fails.
  mk; sed -i 's/| Quince `Numbers\/Example.v` at `b351c18` |/| Quince `Numbers\/Example.v` at `b351c18`, `(n \\| m)` |/' "$d/LEDGER.md"
  grep -qF '(n \| m)' "$d/LEDGER.md" || { echo "verify-lib self-test: fixture edit for the escaped pipe did not apply" >&2; return 1; }
  expect_pass "$d" "a ledger cell with an escaped pipe"
  mk; sed -i 's/| Quince `Numbers\/Example.v` at `b351c18` |/| Quince | `Numbers\/Example.v` |/' "$d/LEDGER.md"
  expect_fail "$d" LEDGER "a ledger row with an extra column"
  # Only the ledger table is read (PR #1 re-review): a module name may start with a lowercase letter,
  # and another table in LEDGER.md is not read as module rows.
  mk; mkdir -p "$d/pilot"; printf -- '-- Origin: written for Feijoa (fixture)\n\nmodule pilot.Lower\n\ndef one : Nat := succ zero\n' > "$d/pilot/Lower.fj"
  printf 'import pilot.Lower\n' >> "$d/Lib.fj"
  sed -i '/^| `Pilot.Own`/a | `pilot.Lower` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | none | fixture |' "$d/LEDGER.md"
  expect_pass "$d" "a module name that starts with a lowercase letter"
  mk; printf '\n| Note | Text |\n| --- | --- |\n| Pilot.Ghost | not a module |\n' >> "$d/LEDGER.md"
  expect_pass "$d" "a second table in the ledger"
  # A default check whose output is not a JSON report is a coded CHECK failure (PR #1 self-review).
  cat > "$tmp/noisy-feijoa" <<SH
#!/usr/bin/env bash
if [[ " \$* " == *" --json "* && " \$* " != *" --v1-strict "* ]]; then echo 'warning: something'; fi
exec "$feijoa_bin" "\$@"
SH
  chmod +x "$tmp/noisy-feijoa"
  mk; feijoa_bin="$tmp/noisy-feijoa" expect_fail "$d" CHECK "a default check that prints a line before its JSON report"
  # A relative library path is the caller's (PR #1 self-review).
  mk; runs=$((runs + 1))
  (cd "$(dirname "$d")" && bash "$repo/scripts/verify-lib.sh" "$(basename "$d")") > "$tmp/out" 2>&1 \
    || { cat "$tmp/out" >&2; echo "verify-lib self-test: a relative LIB_DIR was not resolved against the caller's directory" >&2; return 1; }
  # A timing-only run that runs out of time leaves the timing unavailable and the verdict unchanged
  # (PR #1 review): the stub of Pilot.Double hangs, and the gate must still pass.
  cat > "$tmp/slowstub-feijoa" <<SH
#!/usr/bin/env bash
if [[ " \$* " == *"DoubleStub.fj"* ]]; then exec sleep 600; fi
exec "$feijoa_bin" "\$@"
SH
  chmod +x "$tmp/slowstub-feijoa"
  mk; FEIJOA_LIB_BENCH=1 FEIJOA_LIB_BUDGET_S=8 feijoa_bin="$tmp/slowstub-feijoa" expect_pass "$d" "a timing run that hangs"
  grep -q 'Pilot.Double | .* | n/a' "$tmp/out" \
    || { cat "$tmp/out" >&2; echo "verify-lib self-test: the hung timing run was not reported as unavailable" >&2; return 1; }
  # A relative FEIJOA_BIN is the caller's, like a relative LIB_DIR (PR #1 re-review).
  mk; runs=$((runs + 1))
  local rel_bin; rel_bin=$(python3 -c 'import os, sys; print(os.path.relpath(sys.argv[1], sys.argv[2]))' "$feijoa_bin" "$tmp")
  (cd "$tmp" && FEIJOA_BIN="$rel_bin" bash "$repo/scripts/verify-lib.sh" "$d") > "$tmp/out" 2>&1 \
    || { cat "$tmp/out" >&2; echo "verify-lib self-test: a relative FEIJOA_BIN was not resolved against the caller's directory" >&2; return 1; }
  # The gate leaves no temporary directories behind (PR #1 review).
  local before after
  before=$(find "${TMPDIR:-/tmp}" -maxdepth 1 -name 'feijoa-lib-*' 2>/dev/null | wc -l)
  mk; expect_pass "$d" "baseline, counting temporary directories"
  after=$(find "${TMPDIR:-/tmp}" -maxdepth 1 -name 'feijoa-lib-*' 2>/dev/null | wc -l)
  [[ "$after" -le "$before" ]] || { echo "verify-lib self-test: the gate left $((after - before)) temporary directories" >&2; return 1; }
  echo "    OK: library gate self-test ($runs runs, each failure checked for its reason)"
}

lib_arg="$repo/lib"
for arg in "$@"; do
  case "$arg" in
    --self-test) self_test; exit ;;
    --bench) export FEIJOA_LIB_BENCH=1 ;;
    --include-deferred) export FEIJOA_LIB_INCLUDE_DEFERRED=1 ;;
    -*) echo "verify-lib: unknown option '$arg'" >&2; exit 2 ;;
    /*) lib_arg=$arg ;;
    *) lib_arg="$caller_pwd/$arg" ;;  # relative to where the script was called from
  esac
done
run_gate "$lib_arg"
