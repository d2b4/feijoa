#!/usr/bin/env python3
"""Library gate for `lib/` (Phase 12, milestone M12.1; PLAN.md).

Standalone Python rewrite of `scripts/verify-lib.sh` (Issue #11) with
kernel-checked V1 statement snapshots under `lib/statements/` (Issue #19).

This gate is separate from `scripts/verify.sh`: the verified core never imports
`lib/`, and a failure here is a finding about the library or the front end, not
about the verified core. For every module under the library directory it checks:

  [1] provenance: the file starts with a header naming its origin (Quince file
      and commit + upstream source & license, or written for Feijoa);
  [2] ledger: `lib/LEDGER.md` has exactly one row for the module, and its
      "Reviewed" column is filled (not a placeholder);
  [3] default pipeline: `feijoa check --json` accepts the module with an empty
      assumption list on every declaration;
  [4] kernel-level recheck & statement snapshots:
      - `--emit-v1` output of the module and its imports rechecks under
        `--v1-strict` with the same declarations as step [3] and no assumptions;
      - for every non-`Lib`, non-deferred module `M`, the committed V1 snapshot
        `statements/<relpath>` (`module Statements.<M>`) binds every declaration
        `d` of `M` via `def <d>_reviewed : <reviewed type> := <M>.<d>` and
        rechecks under `--v1-strict` against the emitted V1 library with zero
        assumptions (catching semantic statement drift in the verified kernel);
  [5] root module: `Lib.fj` imports every other module that is not deferred and
      is accepted.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

# Module names as the lexer reads them: `--` comments and whitespace may stand around each `.`,
# so `import Pilot . Slow` is `Pilot.Slow`.
MODNAME_RE = r"([A-Za-z0-9_]+(?:\s*\.\s*[A-Za-z0-9_]+)*)"

HEADER_PORT_RES = [
    re.compile(r"^-- Ported from Quince: \S+\.v at [0-9a-f]{7,40}\s*$"),
    re.compile(r"^-- Upstream source: .+ \(license: [^)]+\)\s*$"),
]
HEADER_ORIGINAL_RE = re.compile(r"^-- Origin: written for Feijoa\b.*$")

UNREVIEWED = {
    "", "-", "--", "—", "–", "?", "no", "none", "n/a", "na",
    "pending", "todo", "tbd", "unreviewed", "not reviewed", "not yet", "wip", "x",
}

EMITTED_DECL_RE = re.compile(
    r"^(def|opaque|theorem|axiom)\s+([A-Za-z0-9_]+)(\.\{[^}]*\})?\s*:\s*(.+?)\s*:=$"
)


class OverBudget(Exception):
    pass


def resolve_caller_path(raw: str, caller_cwd: pathlib.Path) -> pathlib.Path:
    p = pathlib.Path(raw)
    if p.is_absolute():
        return p
    return caller_cwd / p


def resolve_feijoa_bin(explicit: Optional[str], caller_cwd: pathlib.Path) -> pathlib.Path:
    raw = explicit if explicit is not None else os.environ.get("FEIJOA_BIN")
    if not raw:
        return REPO_ROOT / ".lake" / "build" / "bin" / "feijoa"
    if "/" in raw:
        return resolve_caller_path(raw, caller_cwd)
    found = shutil.which(raw)
    return pathlib.Path(found) if found else pathlib.Path(raw)


def code_of(src: str) -> str:
    return re.sub(r"--[^\n]*", "", src)


# Keywords that can follow an import clause: another `import`, or the first token of a top-level
# item. After `import qualified` they make `qualified` the imported module's name.
HEADER_FOLLOW_KEYWORDS = (
    r"(?:import|module|def|opaque|theorem|axiom|structure|section|universe|variable|include|end)"
)


def parse_header(src: str) -> Tuple[Optional[str], List[str]]:
    """Return `(module_name, imports)` as the parser reads a header: `module Name`,
    then any number of `import` clauses, with whitespace (including newlines) and
    `--` comments allowed between any two tokens. A clause is
    `import [qualified] Name [as Alias] [(a, b) | hiding (a, b)]` (Phase 11.4); only `Name` is
    returned (issue #159). As in `parseV2ImportSpecs`, `qualified` is the qualifier only when a
    name follows it: before a keyword it is the module's name. The parser rejects a list after
    `qualified`, which this also reads, so such a file fails the gate elsewhere."""
    code = code_of(src)
    m = re.match(r"\s*module\s+" + MODNAME_RE, code)
    name = re.sub(r"\s+", "", m.group(1)) if m else None
    pos = m.end() if m else 0
    imps: List[str] = []
    imp_re = re.compile(
        r"\s*import\s+(?:qualified\s+(?!" + HEADER_FOLLOW_KEYWORDS + r"\b)(?=[A-Za-z0-9_]))?" + MODNAME_RE
        + r"(?:\s+as\s+[A-Za-z0-9_]+(?:\s*\.\s*[A-Za-z0-9_]+)*)?"
        + r"(?:\s*\([^)]*\)|\s+hiding\s*\([^)]*\))?")
    while (mi := imp_re.match(code, pos)):
        imps.append(re.sub(r"\s+", "", mi.group(1)))
        pos = mi.end()
    return name, imps


def code_lines(src: str) -> int:
    return sum(1 for ln in src.splitlines() if ln.strip() and not ln.strip().startswith("--"))


def own_decls(report: Dict[str, Any], name: str) -> List[Dict[str, Any]]:
    """Declarations of module `name` itself: `name.d`, not `name.Child.d`."""
    return [d for d in report.get("declarations", []) if d["name"].rsplit(".", 1)[0] == name]


def snapshot_decl_mismatch(report: Dict[str, Any], name: str,
                           lib_report: Dict[str, Any]) -> Optional[str]:
    """`None` when the kernel-checked snapshot module `Statements.<name>` declares exactly one
    `<d>_reviewed` per declaration `<d>` of `<name>`, as step [4a] checks emitted V1 modules.
    The bindings themselves are read from the snapshot's text, so an extra declaration that the
    text reader misses (indented, or on the same line) could otherwise carry the binding the
    reader sees (issue #159). Otherwise, what is missing and extra."""
    want = sorted(f"Statements.{name}.{d['name'].rsplit('.', 1)[1]}_reviewed" for d in own_decls(lib_report, name))
    got = sorted(d["name"] for d in own_decls(report, f"Statements.{name}"))
    if got == want:
        return None
    missing = sorted(set(want) - set(got))
    extra = sorted(set(got) - set(want))
    return f"missing: {', '.join(missing) or 'none'}; extra: {', '.join(extra) or 'none'}"


def open_defects(path: pathlib.Path) -> Dict[str, bool]:
    found: Dict[str, bool] = {}
    if not path.exists():
        return found
    for ln in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\|\s*\*\*`(D\d+)`", ln)
        if m:
            cells = re.split(r"(?<!\\)\|", ln)
            state = cells[3].strip() if len(cells) > 3 else ""
            found[m.group(1)] = state.startswith("**Open")
    return found


def render_statement_snapshot(mod_name: str, emitted_v1: str) -> str:
    """Build a canonical kernel-checked V1 statement snapshot (`Statements.<mod_name>`)
    from the `--emit-v1` output of `mod_name`."""
    lines = emitted_v1.splitlines()
    imps = [ln for ln in lines if ln.startswith("import ")]
    if f"import {mod_name}" not in imps:
        imps.append(f"import {mod_name}")
    decls: List[str] = []
    for ln in lines:
        m = EMITTED_DECL_RE.match(ln)
        if m:
            _, nm, lps, ty = m.groups()
            lps = lps or ""
            decls.append(f"def {nm}_reviewed{lps} : {ty} :=\n  {mod_name}.{nm}{lps}")
    parts = [
        f"-- Kernel-checked V1 statement snapshot for {mod_name}",
        "-- Regenerate with: python3 scripts/verify_lib.py --update-statements",
        f"module Statements.{mod_name}",
        "",
        "\n".join(imps),
    ]
    if decls:
        parts.append("")
        parts.append("\n\n".join(decls))
    return "\n".join(parts) + "\n"


def parse_snapshot_bindings(src: str) -> Tuple[Optional[str], List[Tuple[str, str, str]]]:
    """Parse `(module_name, [(decl_name, lvl_params, rhs_text), ...])` from a V1 snapshot file
    so the gate verifies each `<d>_reviewed` actually binds `<M>.<d>` (preventing a bypassed RHS)."""
    code = code_of(src)
    mod_name, _ = parse_header(src)
    # Split declarations by top-level keywords `def|opaque|theorem|axiom` at line starts.
    bindings: List[Tuple[str, str, str]] = []
    # Match declarations across newlines: `def name.{...} : <ty> := <rhs>` until next decl or EOF.
    decl_pat = re.compile(
        r"(?m)^(def|opaque|theorem|axiom)\s+([A-Za-z0-9_]+)(\.\{[^}]*\})?\s*:"
    )
    matches = list(decl_pat.finditer(code))
    for idx, m in enumerate(matches):
        kw, nm, lps = m.group(1), m.group(2), m.group(3) or ""
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(code)
        body_seg = code[m.end():end]
        if ":=" in body_seg:
            _, rhs = body_seg.rsplit(":=", 1)
            rhs_clean = re.sub(r"\s+", "", rhs)
        else:
            rhs_clean = ""
        bindings.append((nm, re.sub(r"\s+", "", lps), f"{kw}:{rhs_clean}"))
    return mod_name, bindings


def run_gate(
    lib_dir: pathlib.Path,
    feijoa_bin: pathlib.Path,
    budget: float = 600.0,
    bench: bool = False,
    bench_modules: Optional[Sequence[str]] = None,
    include_deferred: bool = False,
    capmap: pathlib.Path = REPO_ROOT / "docs" / "capability-map.md",
    update_statements: bool = False,
) -> int:
    if not (feijoa_bin.is_file() and os.access(feijoa_bin, os.X_OK)):
        print(f"verify-lib: feijoa binary not found at {feijoa_bin} (run lake build)", file=sys.stderr)
        return 2
    if not lib_dir.is_dir():
        print(f"verify-lib: library directory '{lib_dir}' does not exist", file=sys.stderr)
        return 2

    lib = lib_dir.resolve()
    feijoa = str(feijoa_bin)
    statements_dir = lib / "statements"
    start = time.monotonic()
    measure_s = 0.0
    errors: List[str] = []

    def err(code: str, msg: str) -> None:
        errors.append(f"[{code}] {msg}")

    def spent() -> float:
        return time.monotonic() - start - measure_s

    def run(args: Sequence[str], measure: bool = False) -> Tuple[Optional[subprocess.CompletedProcess[str]], Optional[float]]:
        nonlocal measure_s
        left = budget - spent()
        if left <= 0:
            if measure:
                return None, None
            raise OverBudget(args[-1])
        t0 = time.monotonic()
        try:
            r = subprocess.run([feijoa, *args], capture_output=True, text=True, timeout=left)
        except subprocess.TimeoutExpired:
            if measure:
                measure_s += time.monotonic() - t0
                return None, None
            raise OverBudget(args[-1])
        dt = time.monotonic() - t0
        if measure:
            measure_s += dt
        return r, dt

    # Discover library `.fj` files (excluding hidden dirs and `statements/` snapshot dir).
    files = sorted(
        p for p in lib.rglob("*.fj")
        if not any(part.startswith(".") for part in p.relative_to(lib).parts)
        and p.relative_to(lib).parts[0] != "statements"
    )
    mods: Dict[str, Tuple[pathlib.Path, str, List[str]]] = {}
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

    # [1] Provenance header
    for name, (f, src, _) in mods.items():
        if name == "Lib":
            continue
        head: List[str] = []
        for ln in src.splitlines():
            if ln.strip().startswith("--") or not ln.strip():
                head.append(ln)
            else:
                break
        original = any(HEADER_ORIGINAL_RE.match(ln) for ln in head)
        ported = all(any(r.match(ln) for ln in head) for r in HEADER_PORT_RES)
        if not (original or ported):
            err("HEADER", f"{f.relative_to(lib)}: missing provenance header (see lib/README.md)")

    # [2] Ledger rows
    ledger = lib / "LEDGER.md"
    rows: Dict[str, List[List[str]]] = {}
    if ledger.exists():
        in_table = False
        for ln in ledger.read_text(encoding="utf-8").splitlines():
            cells = [c.strip() for c in re.split(r"(?<!\\)\|", ln.strip().strip("|"))] if ln.strip().startswith("|") else []
            if not cells:
                in_table = False
                continue
            if cells[0] == "Module":
                in_table = True
                continue
            if not in_table or re.fullmatch(r"[-: ]+", cells[0]):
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
        r_list = rows.get(name, [])
        if len(r_list) != 1:
            err("LEDGER", f"{name}: expected exactly one ledger row, found {len(r_list)}")
        elif r_list[0][9].strip().strip("`*_.").strip().lower() in UNREVIEWED:
            err("LEDGER", f"{name}: ledger row not reviewed against the kernel-level statements")
    for name in rows:
        if name not in mods:
            err("LEDGER", f"ledger row for {name} names no module under lib/")

    # [2b] Deferrals
    deferred: Dict[str, str] = {}
    for name, r_list in rows.items():
        if name in mods and len(r_list) == 1:
            m = re.search(r"(?i)\bdeferred:\s*`?(D\d+)`?", r_list[0][8])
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

    bad_importers: set[str] = set()
    if deferred:
        for name, (_, _, imps) in sorted(mods.items()):
            if name in deferred:
                continue
            for imp in imps:
                if imp in deferred:
                    err("DEFERRAL", f"{name} imports deferred module {imp}: checking it would check {imp}")
                    bad_importers.add(name)
        changed = True
        while changed:
            changed = False
            for name, (_, _, imps) in sorted(mods.items()):
                if name in deferred or name in bad_importers:
                    continue
                via = [imp for imp in imps if imp in bad_importers]
                if via:
                    err("DEFERRAL", f"{name} imports {via[0]}, which imports a deferred module: checking it would check that module")
                    bad_importers.add(name)
                    changed = True

    checked = {
        n: v for n, v in mods.items()
        if (include_deferred or n not in deferred) and n not in bad_importers
    }

    # Check orphan statement snapshots before running feijoa.
    if statements_dir.is_dir() and not update_statements:
        for sf in sorted(statements_dir.rglob("*.fj")):
            if any(part.startswith(".") for part in sf.relative_to(statements_dir).parts):
                continue
            s_rel = sf.relative_to(statements_dir)
            s_mod = ".".join(s_rel.with_suffix("").parts)
            if s_mod == "Lib" or s_mod not in mods:
                err("STATEMENTS", f"statements/{s_rel}: snapshot names no library module under lib/")

    # [3] + [4] Default check, --emit-v1, --v1-strict recheck, and kernel-checked statement snapshots.
    stats: List[Tuple[str, int, int, Optional[float]]] = []
    try:
        with tempfile.TemporaryDirectory(prefix="feijoa-lib-v1-") as mirror_dir, \
             tempfile.TemporaryDirectory(prefix="feijoa-lib-stub-") as stubs_dir:
            mirror, stubs = pathlib.Path(mirror_dir), pathlib.Path(stubs_dir)

            def best_ms(path: pathlib.Path, runs: int) -> Optional[float]:
                best: Optional[float] = None
                for _ in range(runs):
                    _, dt = run(["check", "--root", str(lib), str(path)], measure=True)
                    if dt is None:
                        return None
                    best = dt * 1000 if best is None else min(best, dt * 1000)
                return best

            def fresh_umbrella_name(base: str) -> str:
                cand = base
                idx = 0
                while cand in mods:
                    cand = f"{base}_{idx}"
                    idx += 1
                return cand

            def own_ms(f: pathlib.Path, imps: List[str], check_ms: Optional[float] = None) -> Optional[float]:
                stub = stubs / (f.stem + "Stub.fj")
                stub.write_text(
                    "module " + f.stem + "Stub\n\n" + "".join(f"import {m}\n" for m in imps),
                    encoding="utf-8",
                )
                again = best_ms(f, 2 if check_ms is not None else 3)
                stub_ms = best_ms(stub, 3)
                if again is None or stub_ms is None:
                    return None
                best_mod = min(check_ms, again) if check_ms is not None else again
                return max(0.0, best_mod - stub_ms)

            bench_set: Optional[set[str]] = set(bench_modules) if bench_modules else None
            if bench_set is not None:
                bench = True
                unknown_bench = sorted(bench_set - set(checked))
                if unknown_bench:
                    err("BENCH", f"--bench-module named unknown or deferred module(s): {', '.join(unknown_bench)}")

            # [3] Default pipeline + V1 emission: try a single graph pass via `--emit-v1-dir`
            # (linear in library size, Issue #52), falling back to per-module runs only when the
            # batch run fails so every failing module keeps exact attribution.
            reports: Dict[str, Dict[str, Any]] = {}
            emitted_texts: Dict[str, str] = {}
            batch_ok = False
            if checked:
                all_mod = fresh_umbrella_name("VerifyLibAll")
                all_file = stubs / f"{all_mod}.fj"
                all_file.write_text(
                    f"module {all_mod}\n\n" + "".join(f"import {n}\n" for n in sorted(checked)),
                    encoding="utf-8",
                )
                rb, _ = run(["check", "--json", "--emit-v1-dir", str(mirror), "--root", str(lib), str(all_file)])
                assert rb is not None
                if rb.returncode == 0:
                    try:
                        batch_rep = json.loads(rb.stdout)
                    except ValueError:
                        batch_rep = None
                    if batch_rep is not None:
                        all_emitted_present = all((mirror / f.relative_to(lib)).is_file() for f, _, _ in checked.values())
                        if all_emitted_present:
                            batch_ok = True
                            umbrella_emitted = mirror / f"{all_mod}.fj"
                            umbrella_emitted.unlink(missing_ok=True)
                            for name, (f, src, imps) in sorted(checked.items()):
                                own = own_decls(batch_rep, name)
                                reports[name] = {"declarations": own}
                                bad = [d["name"] for d in own if d.get("assumptions")]
                                if bad:
                                    err("ASSUMPTIONS", f"{name}: declarations with assumptions: {', '.join(bad)}")
                                out = mirror / f.relative_to(lib)
                                emitted_texts[name] = out.read_text(encoding="utf-8")
                                want_bench = bench and (bench_set is None or name in bench_set)
                                ms = (own_ms(f, imps) if own else 0.0) if want_bench else None
                                stats.append((name, code_lines(src), len(own), None if ms is None else (ms / len(own) if own else 0.0)))
                            extra_bad = [
                                d["name"] for d in batch_rep.get("declarations", [])
                                if d.get("assumptions") and d.get("name", "").rsplit(".", 1)[0] not in checked
                            ]
                            if extra_bad:
                                err("ASSUMPTIONS", f"unlisted declarations with assumptions: {', '.join(extra_bad)}")

            if not batch_ok:
                for name, (f, src, imps) in sorted(checked.items()):
                    r, dt = run(["check", "--json", "--root", str(lib), str(f)])
                    assert r is not None and dt is not None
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
                    assert e is not None
                    if e.returncode != 0:
                        err("EMIT_V1", f"{name}: --emit-v1 failed")
                        continue
                    out = mirror / f.relative_to(lib)
                    out.parent.mkdir(parents=True, exist_ok=True)
                    out.write_text(e.stdout, encoding="utf-8")
                    emitted_texts[name] = e.stdout
                    want_bench = bench and (bench_set is None or name in bench_set)
                    ms = (own_ms(f, imps, dt * 1000) if own else 0.0) if want_bench else None
                    stats.append((name, code_lines(src), len(own), None if ms is None else (ms / len(own) if own else 0.0)))

            # If --update-statements was requested, write fresh snapshots now before checking them.
            if update_statements:
                for name, (f, _, _) in sorted(checked.items()):
                    if name == "Lib" or name not in emitted_texts:
                        continue
                    snap_file = statements_dir / f.relative_to(lib)
                    snap_file.parent.mkdir(parents=True, exist_ok=True)
                    snap_file.write_text(render_statement_snapshot(name, emitted_texts[name]), encoding="utf-8")

            # [4] Combined --v1-strict recheck of emitted V1 modules ([4a]) and kernel-checked V1
            # statement snapshots ([4b], Issue #19): validate snapshot structure first, then verify
            # both in ONE `--v1-strict` graph pass (avoiding re-checking the entire V1 library a
            # second time), falling back to per-module / per-snapshot checks on failure for exact
            # attribution.
            v1_candidates = [
                (name, f) for name, (f, _, _) in sorted(checked.items())
                if (mirror / f.relative_to(lib)).exists() and name in reports
            ]

            valid_snaps: List[Tuple[str, pathlib.Path, pathlib.Path]] = []
            for name, (f, _, _) in sorted(checked.items()):
                if name == "Lib" or name not in reports or name not in emitted_texts:
                    continue
                rel = f.relative_to(lib)
                snap_file = statements_dir / rel
                if not snap_file.exists():
                    err("STATEMENTS", f"{name}: missing statement snapshot statements/{rel} "
                                      f"(run python3 scripts/verify_lib.py --update-statements)")
                    continue
                snap_src = snap_file.read_text(encoding="utf-8")
                snap_mod, bindings = parse_snapshot_bindings(snap_src)
                expected_snap_mod = f"Statements.{name}"
                if snap_mod != expected_snap_mod:
                    err("STATEMENTS", f"{name}: statements/{rel} declares module {snap_mod}, expected {expected_snap_mod}")
                    continue
                # Verify every snapshot declaration binds `<name>.<decl>` (no axioms or bypassed proofs).
                own_short = [d["name"].rsplit(".", 1)[1] for d in own_decls(reports[name], name)]
                emitted_lps: Dict[str, str] = {}
                for ln in emitted_texts[name].splitlines():
                    m = EMITTED_DECL_RE.match(ln)
                    if m:
                        emitted_lps[m.group(2)] = re.sub(r"\s+", "", m.group(3) or "")
                seen_snaps: set[str] = set()
                rhs_ok = True
                for b_name, b_lps, b_kw_rhs in bindings:
                    kw, rhs_clean = b_kw_rhs.split(":", 1)
                    if kw != "def":
                        err("STATEMENTS", f"{name}: statements/{rel} declaration '{b_name}' must be 'def', not '{kw}'")
                        rhs_ok = False
                        continue
                    if not b_name.endswith("_reviewed"):
                        err("STATEMENTS", f"{name}: statements/{rel} unexpected declaration '{b_name}' (expected '<decl>_reviewed')")
                        rhs_ok = False
                        continue
                    orig = b_name[: -len("_reviewed")]
                    seen_snaps.add(orig)
                    want_lps = emitted_lps.get(orig, "")
                    want_rhs = f"{name}.{orig}{want_lps}"
                    if b_lps != want_lps or rhs_clean != want_rhs:
                        err("STATEMENTS", f"{name}: statements/{rel} '{b_name}' must have body '{want_rhs}', got '{rhs_clean}'")
                        rhs_ok = False
                missing_snaps = sorted(set(own_short) - seen_snaps)
                extra_snaps = sorted(seen_snaps - set(own_short))
                if missing_snaps or extra_snaps:
                    err("STATEMENTS", f"{name}: statements/{rel} declaration mismatch "
                                      f"(missing: {', '.join(missing_snaps) or 'none'}; extra: {', '.join(extra_snaps) or 'none'})")
                    rhs_ok = False
                if not rhs_ok:
                    continue
                valid_snaps.append((name, rel, snap_file))

            v1_batch_ok = False
            snaps_batch_ok = False
            if v1_candidates or valid_snaps:
                for _, rel, snap_file in valid_snaps:
                    dest = mirror / "Statements" / rel
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(snap_file, dest)
                v1_all_mod = fresh_umbrella_name("VerifyV1AndStatementsAll")
                v1_all_file = stubs / f"{v1_all_mod}.fj"
                v1_all_file.write_text(
                    f"module {v1_all_mod}\n\n"
                    + "".join(f"import {name}\n" for name, _ in v1_candidates)
                    + "".join(f"import Statements.{name}\n" for name, _, _ in valid_snaps),
                    encoding="utf-8",
                )
                vb, _ = run(["check", "--v1-strict", "--json", "--root", str(mirror), str(v1_all_file)])
                assert vb is not None
                if vb.returncode == 0:
                    try:
                        srep_all = json.loads(vb.stdout)
                    except ValueError:
                        srep_all = None
                    if srep_all is not None:
                        v1_batch_ok = True
                        snaps_batch_ok = True
                        for name, _ in v1_candidates:
                            want = sorted(d["name"] for d in own_decls(reports[name], name))
                            got = sorted(d["name"] for d in own_decls(srep_all, name))
                            if got != want:
                                missing = sorted(set(want) - set(got))
                                extra = sorted(set(got) - set(want))
                                err("V1_STRICT", f"{name}: emitted V1 declares other declarations than the module "
                                                 f"(missing: {', '.join(missing) or 'none'}; extra: {', '.join(extra) or 'none'})")
                            sbad = [d["name"] for d in own_decls(srep_all, name) if d.get("assumptions")]
                            if sbad:
                                err("V1_STRICT", f"{name}: emitted V1 rests on assumptions: {', '.join(sbad)}")
                        for name, _, _ in valid_snaps:
                            mismatch = snapshot_decl_mismatch(srep_all, name, reports[name])
                            if mismatch:
                                err("STATEMENTS", f"{name}: statement snapshot declares other declarations than its bindings ({mismatch})")
                            sv_bad = [d["name"] for d in own_decls(srep_all, f"Statements.{name}") if d.get("assumptions")]
                            if sv_bad:
                                err("STATEMENTS", f"{name}: statement snapshot rests on assumptions: {', '.join(sv_bad)}")
                        known_mods = {n for n, _ in v1_candidates} | {f"Statements.{n}" for n, _, _ in valid_snaps}
                        extra_sbad = [
                            d["name"] for d in srep_all.get("declarations", [])
                            if d.get("assumptions") and d.get("name", "").rsplit(".", 1)[0] not in known_mods
                        ]
                        if extra_sbad:
                            err("V1_STRICT", f"unlisted emitted V1 declarations rest on assumptions: {', '.join(extra_sbad)}")

            if not v1_batch_ok:
                for name, f in v1_candidates:
                    mf = mirror / f.relative_to(lib)
                    v, _ = run(["check", "--v1-strict", "--json", "--root", str(mirror), str(mf)])
                    assert v is not None
                    if v.returncode != 0:
                        tail = (v.stderr.strip().splitlines() or ["?"])[-1]
                        err("V1_STRICT", f"{name}: emitted V1 does not recheck under --v1-strict: {tail}")
                        continue
                    try:
                        srep = json.loads(v.stdout)
                    except ValueError:
                        err("V1_STRICT", f"{name}: --v1-strict --json printed no report")
                        continue
                    want = sorted(d["name"] for d in own_decls(reports[name], name))
                    got = sorted(d["name"] for d in own_decls(srep, name))
                    if got != want:
                        missing = sorted(set(want) - set(got))
                        extra = sorted(set(got) - set(want))
                        err("V1_STRICT", f"{name}: emitted V1 declares other declarations than the module "
                                         f"(missing: {', '.join(missing) or 'none'}; extra: {', '.join(extra) or 'none'})")
                    sbad = [d["name"] for d in srep.get("declarations", []) if d.get("assumptions")]
                    if sbad:
                        err("V1_STRICT", f"{name}: emitted V1 rests on assumptions: {', '.join(sbad)}")

            if not snaps_batch_ok:
                for name, rel, snap_file in valid_snaps:
                    sv, _ = run(["check", "--v1-strict", "--json", "--root", str(mirror), str(snap_file)])
                    assert sv is not None
                    if sv.returncode != 0:
                        tail = (sv.stderr.strip().splitlines() or ["?"])[-1]
                        err("STATEMENTS", f"{name}: reviewed statement snapshot rejected by --v1-strict: {tail}")
                        continue
                    try:
                        sv_rep = json.loads(sv.stdout)
                    except ValueError:
                        err("STATEMENTS", f"{name}: --v1-strict --json on statements/{rel} printed no report")
                        continue
                    mismatch = snapshot_decl_mismatch(sv_rep, name, reports[name])
                    if mismatch:
                        err("STATEMENTS", f"{name}: statement snapshot declares other declarations than its bindings ({mismatch})")
                    sv_bad = [d["name"] for d in sv_rep.get("declarations", []) if d.get("assumptions")]
                    if sv_bad:
                        err("STATEMENTS", f"{name}: statement snapshot rests on assumptions: {', '.join(sv_bad)}")
    except OverBudget as ob:
        where_p = pathlib.Path(str(ob))
        where = where_p.relative_to(lib) if where_p.is_relative_to(lib) else where_p.name
        err("BUDGET", f"library gate ran out of its {budget:.0f} s budget (FEIJOA_LIB_BUDGET_S) while checking {where}")

    # [5] Root module imports every module that is not deferred
    if "Lib" not in mods:
        err("ROOT", "lib/Lib.fj (module Lib) is missing")
    else:
        missing_root = sorted(set(mods) - {"Lib"} - set(deferred) - set(mods["Lib"][2]))
        if missing_root:
            err("ROOT", f"Lib.fj does not import: {', '.join(missing_root)}")

    if spent() > budget and not any(e.startswith("[BUDGET]") for e in errors):
        err("BUDGET", f"library gate took {spent():.0f} s, over the {budget:.0f} s stop threshold")

    if stats:
        print("    module | Feijoa lines | declarations" + (" | check ms/decl (best of three)" if bench else ""))
        for name, lines_n, decls_n, ms in stats:
            if not bench:
                timing = ""
            elif bench_set is not None and name not in bench_set:
                timing = " | -"
            else:
                timing = " | " + (f"{ms:.1f}" if ms is not None else "n/a (a timing run ran out of time)")
            print(f"    {name} | {lines_n} | {decls_n}{timing}")
    if errors:
        print("LIBRARY GATE FAILED:", file=sys.stderr)
        for e in errors:
            print("  - " + e, file=sys.stderr)
        return 1
    for name, dnn in sorted(deferred.items()):
        print(
            f"    deferred, not checked: {name} ({dnn} is open; --include-deferred checks it)"
            if not include_deferred else f"    deferred, checked (--include-deferred): {name} ({dnn})"
        )
    skipped = len(deferred) if not include_deferred else 0
    print(
        f"    OK: {len(mods)} library modules ({len(mods) - (1 if 'Lib' in mods else 0)} besides Lib"
        + (f"; {skipped} deferred and not checked" if skipped else "")
        + f"), {spent():.1f} s checking"
        + (f", {measure_s:.1f} s measuring" if measure_s >= 0.05 else "")
    )
    return 0


def _write_exec(path: pathlib.Path, content: str) -> pathlib.Path:
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return path


def _make_fixture(d: pathlib.Path, feijoa_bin: pathlib.Path) -> None:
    (d / "Pilot").mkdir(parents=True, exist_ok=True)
    (d / "Pilot" / "Double.fj").write_text(
        "-- Ported from Quince: Numbers/Example.v at b351c18\n"
        "-- Upstream source: none, original to Quince (license: fixture)\n\n"
        "module Pilot.Double\n\n"
        "def double (n : Nat) : Nat :=\n"
        "  match n with\n"
        "  | zero => zero\n"
        "  | succ k => succ (succ (double k))\n"
        "  end\n\n"
        "theorem doubleOne : double (succ zero) = succ (succ zero) := <i> succ (succ zero)\n",
        encoding="utf-8",
    )
    (d / "Pilot" / "Own.fj").write_text(
        "-- Origin: written for Feijoa (fixture)\n\n"
        "module Pilot.Own\n\n"
        "import Pilot.Double\n\n"
        "def four : Nat := double (double (succ zero))\n",
        encoding="utf-8",
    )
    (d / "Lib.fj").write_text(
        "module Lib\n\nimport Pilot.Double\nimport Pilot.Own\n",
        encoding="utf-8",
    )
    (d / "LEDGER.md").write_text(
        "| Module | Origin | Upstream source | License | Rocq lines | Feijoa lines | Decls | ms/decl | Defects | Reviewed |\n"
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |\n"
        "| `Pilot.Double` | Quince `Numbers/Example.v` at `b351c18` | none | fixture | 10 | 7 | 2 | 1 | none | fixture |\n"
        "| `Pilot.Own` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | none | fixture |\n",
        encoding="utf-8",
    )
    # Pre-populate matching V1 statement snapshots for the baseline fixture.
    (d / "statements" / "Pilot").mkdir(parents=True, exist_ok=True)
    (d / "statements" / "Pilot" / "Double.fj").write_text(
        "module Statements.Pilot.Double\n\n"
        "import Pilot.Double\n\n"
        "def double_reviewed : Pi (n : Nat) -> Nat :=\n"
        "  Pilot.Double.double\n\n"
        "def doubleOne_reviewed : PathP (_. Nat) (double (succ zero)) (succ (succ zero)) :=\n"
        "  Pilot.Double.doubleOne\n",
        encoding="utf-8",
    )
    (d / "statements" / "Pilot" / "Own.fj").write_text(
        "module Statements.Pilot.Own\n\n"
        "import Pilot.Double\n"
        "import Pilot.Own\n\n"
        "def four_reviewed : Nat :=\n"
        "  Pilot.Own.four\n",
        encoding="utf-8",
    )


def _add_deferred_fixture(d: pathlib.Path, dnn: str) -> None:
    (d / "Pilot" / "Slow.fj").write_text(
        "-- Origin: written for Feijoa (fixture)\n\n"
        "module Pilot.Slow\n\n"
        "def slow : Nat := zero\n",
        encoding="utf-8",
    )
    (d / "statements" / "Pilot" / "Slow.fj").write_text(
        "module Statements.Pilot.Slow\n\n"
        "import Pilot.Slow\n\n"
        "def slow_reviewed : Nat :=\n"
        "  Pilot.Slow.slow\n",
        encoding="utf-8",
    )
    with (d / "LEDGER.md").open("a", encoding="utf-8") as fh:
        fh.write(f"| `Pilot.Slow` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | deferred: `{dnn}` | fixture |\n")
    (d / "capmap.md").write_text(
        "| Defect | Who | State | Check |\n"
        "| --- | --- | --- | --- |\n"
        "| **`D90` an open defect** | fixture | **Open.** Fixture. | none |\n"
        "| **`D91` a closed defect** | fixture | **Closed.** Fixture. | none |\n",
        encoding="utf-8",
    )


def _add_extra_modules(d: pathlib.Path, k: int) -> None:
    """Add `k` one-declaration modules `Pilot.ExtraN`, each with a ledger row, a statement
    snapshot and an import in `Lib.fj`, so invocation counts can be compared across library sizes."""
    for i in range(k):
        (d / "Pilot" / f"Extra{i}.fj").write_text(
            f"-- Origin: written for Feijoa (fixture)\n\nmodule Pilot.Extra{i}\n\ndef e{i} : Nat := zero\n",
            encoding="utf-8",
        )
        (d / "statements" / "Pilot" / f"Extra{i}.fj").write_text(
            f"module Statements.Pilot.Extra{i}\n\nimport Pilot.Extra{i}\n\n"
            f"def e{i}_reviewed : Nat :=\n  Pilot.Extra{i}.e{i}\n",
            encoding="utf-8",
        )
        with (d / "LEDGER.md").open("a", encoding="utf-8") as fh:
            fh.write(f"| `Pilot.Extra{i}` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | none | fixture |\n")
        with (d / "Lib.fj").open("a", encoding="utf-8") as fh:
            fh.write(f"import Pilot.Extra{i}\n")


def self_test(feijoa_bin: pathlib.Path) -> int:
    """Reason-checked positive & negative controls for every gate rule (docs/testing.md §5)."""
    script_path = pathlib.Path(__file__).resolve()
    clean_env = {
        k: v for k, v in os.environ.items()
        if k not in {"FEIJOA_LIB_BENCH", "FEIJOA_LIB_INCLUDE_DEFERRED", "FEIJOA_LIB_BUDGET_S", "FEIJOA_CAPABILITY_MAP"}
    }
    clean_env["FEIJOA_BIN"] = str(feijoa_bin)

    with tempfile.TemporaryDirectory(prefix="feijoa-lib-selftest-") as td:
        tmp = pathlib.Path(td)
        runs = 0
        counter = 0

        def mk() -> pathlib.Path:
            nonlocal counter
            counter += 1
            d = tmp / f"c{counter}"
            _make_fixture(d, feijoa_bin)
            return d

        def invoke(
            d: pathlib.Path,
            *,
            bin_override: Optional[pathlib.Path] = None,
            budget: Optional[float] = None,
            bench: bool = False,
            bench_modules: Optional[Sequence[str]] = None,
            include_deferred: bool = False,
            capmap: Optional[pathlib.Path] = None,
            update_statements: bool = False,
            cwd: Optional[pathlib.Path] = None,
            env_override: Optional[Dict[str, str]] = None,
            lib_arg: Optional[str] = None,
        ) -> subprocess.CompletedProcess[str]:
            cmd = [sys.executable, str(script_path)]
            if bench:
                cmd.append("--bench")
            if bench_modules:
                for bm in bench_modules:
                    cmd += ["--bench-module", bm]
            if include_deferred:
                cmd.append("--include-deferred")
            if update_statements:
                cmd.append("--update-statements")
            if budget is not None:
                cmd += ["--budget", str(budget)]
            if capmap is not None:
                cmd += ["--capmap", str(capmap)]
            if bin_override is not None:
                cmd += ["--feijoa-bin", str(bin_override)]
            cmd.append(lib_arg if lib_arg is not None else str(d))
            env = dict(clean_env)
            if env_override:
                env.update(env_override)
            return subprocess.run(cmd, capture_output=True, text=True, cwd=str(cwd) if cwd else None, env=env)

        def expect_pass(d: pathlib.Path, desc: str, **kw: Any) -> str:
            nonlocal runs
            runs += 1
            r = invoke(d, **kw)
            out = r.stdout + r.stderr
            if r.returncode != 0:
                print(out, file=sys.stderr)
                raise AssertionError(f"verify-lib self-test: valid fixture '{desc}' rejected (rc={r.returncode})")
            return out

        def expect_fail(d: pathlib.Path, code: str, desc: str, needle: Optional[str] = None, **kw: Any) -> str:
            nonlocal runs
            runs += 1
            r = invoke(d, **kw)
            out = r.stdout + r.stderr
            if r.returncode == 0:
                raise AssertionError(f"verify-lib self-test: control '{desc}' was accepted")
            if f"[{code}]" not in out:
                print(out, file=sys.stderr)
                raise AssertionError(f"verify-lib self-test: control '{desc}' failed, but not for [{code}]")
            if needle is not None and needle not in out:
                print(out, file=sys.stderr)
                raise AssertionError(f"verify-lib self-test: control '{desc}' failed for [{code}], but did not mention {needle!r}")
            return out

        def sub_file(path: pathlib.Path, old: str, new: str) -> None:
            txt = path.read_text(encoding="utf-8")
            assert old in txt, f"fixture edit did not match {old!r} in {path}"
            path.write_text(txt.replace(old, new, 1), encoding="utf-8")

        # --- Original 37 controls (ported from scripts/verify-lib.sh) ---
        d = mk(); expect_pass(d, "baseline")

        d = mk()
        (d / "Pilot" / "Double.fj").write_text(
            "\n".join(ln for ln in (d / "Pilot" / "Double.fj").read_text(encoding="utf-8").splitlines()
                      if not ln.startswith("-- Upstream source")) + "\n",
            encoding="utf-8",
        )
        expect_fail(d, "HEADER", "ported file without its upstream line")

        d = mk(); sub_file(d / "Pilot" / "Double.fj", " at b351c18", ""); expect_fail(d, "HEADER", "ported file without a Quince commit")
        d = mk()
        (d / "LEDGER.md").write_text(
            "\n".join(ln for ln in (d / "LEDGER.md").read_text(encoding="utf-8").splitlines() if "Pilot.Own" not in ln) + "\n",
            encoding="utf-8",
        )
        expect_fail(d, "LEDGER", "module without a ledger row")

        d = mk(); sub_file(d / "LEDGER.md", "| 1 | none | fixture |\n", "| 1 | none | pending |\n"); expect_fail(d, "LEDGER", "ledger row not reviewed")
        d = mk()
        with (d / "LEDGER.md").open("a", encoding="utf-8") as fh:
            fh.write("| `Pilot.Gone` | x | x | x | 0 | 0 | 0 | 0 | none | fixture |\n")
        expect_fail(d, "LEDGER", "ledger row for a missing module")

        d = mk(); sub_file(d / "Pilot" / "Double.fj", ":= <i> succ (succ zero)", ":= <i> succ zero"); expect_fail(d, "CHECK", "false theorem")

        d = mk()
        with (d / "Pilot" / "Own.fj").open("a", encoding="utf-8") as fh:
            fh.write("\naxiom cheat : Path Nat zero (succ zero)\n\ntheorem useCheat : Path Nat zero (succ zero) := cheat\n")
        expect_fail(d, "ASSUMPTIONS", "declaration resting on an axiom")

        d = mk(); sub_file(d / "Lib.fj", "import Pilot.Own\n", ""); expect_fail(d, "ROOT", "root module missing an import")
        d = mk(); (d / "Lib.fj").unlink(); expect_fail(d, "ROOT", "no root module")
        d = mk(); sub_file(d / "Pilot" / "Own.fj", "module Pilot.Own", "module Pilot.Other"); expect_fail(d, "MODULE_PATH", "module name mismatching path")
        d = mk(); expect_fail(d, "BUDGET", "run over the time budget", budget=0)

        # Wrapper binaries for V1_STRICT and timing/logging controls (intercept both --emit-v1 and --emit-v1-dir).
        def _mk_emit_tamper_wrapper(name: str, py_transform: str) -> pathlib.Path:
            return _write_exec(
                tmp / name,
                f'#!/usr/bin/env python3\n'
                f'import pathlib, re, subprocess, sys\n'
                f'args = sys.argv[1:]\n'
                f'if "--emit-v1" in args:\n'
                f'    r = subprocess.run(["{feijoa_bin}", *args], capture_output=True, text=True)\n'
                f'    sys.stderr.write(r.stderr)\n'
                f'    if r.returncode != 0: sys.exit(r.returncode)\n'
                f'    txt = r.stdout\n'
                f'    {py_transform}\n'
                f'    sys.stdout.write(txt)\n'
                f'    sys.exit(0)\n'
                f'if "--emit-v1-dir" in args:\n'
                f'    d = pathlib.Path(args[args.index("--emit-v1-dir") + 1])\n'
                f'    r = subprocess.run(["{feijoa_bin}", *args])\n'
                f'    if r.returncode != 0: sys.exit(r.returncode)\n'
                f'    for f in sorted(d.rglob("*.fj")):\n'
                f'        txt = f.read_text(encoding="utf-8")\n'
                f'        {py_transform}\n'
                f'        f.write_text(txt, encoding="utf-8")\n'
                f'    sys.exit(0)\n'
                f'sys.exit(subprocess.run(["{feijoa_bin}", *args]).returncode)\n',
            )

        corrupting = _mk_emit_tamper_wrapper(
            "corrupting-feijoa",
            'txt = txt + "\\ndef broken : Nat := succ\\n"',
        )
        d = mk(); expect_fail(d, "V1_STRICT", "emitted V1 that --v1-strict rejects", bin_override=corrupting)

        emptying = _mk_emit_tamper_wrapper(
            "emptying-feijoa",
            'txt = "\\n".join(ln for ln in txt.splitlines() if re.match(r"^(module|import) ", ln)) + "\\n"',
        )
        axiomatizing = _mk_emit_tamper_wrapper(
            "axiomatizing-feijoa",
            'txt = re.sub(r"(?m)^theorem (\\w+) : (.*) :=\\n  .*$", r"axiom \\1 : \\2", txt)',
        )
        d = mk(); expect_fail(d, "V1_STRICT", "emitted V1 with every declaration dropped", bin_override=emptying)
        d = mk(); expect_fail(d, "V1_STRICT", "emitted V1 with a theorem turned into an axiom", bin_override=axiomatizing)

        d = mk(); (d / "Sub").mkdir(); (d / "Sub" / "Lib.fj").write_text("module Lib\n\nimport Pilot.Double\n", encoding="utf-8")
        expect_fail(d, "DUPLICATE_MODULE", "a second file declaring module Lib")

        d = mk(); sub_file(d / "LEDGER.md", "| 1 | none | fixture |\n", "| 1 | none | Pending |\n"); expect_fail(d, "LEDGER", "ledger row marked Pending")
        d = mk(); sub_file(d / "LEDGER.md", "| 1 | none | fixture |\n", "| 1 | none | TODO |\n"); expect_fail(d, "LEDGER", "ledger row marked TODO")

        hanging = _write_exec(tmp / "hanging-feijoa", "#!/usr/bin/env bash\nexec sleep 600\n")
        t0 = time.monotonic()
        d = mk(); expect_fail(d, "BUDGET", "a check that hangs", budget=3, bin_override=hanging)
        assert time.monotonic() - t0 < 60, "verify-lib self-test: hanging check was not stopped by budget"

        # Deferrals
        d = mk(); _add_deferred_fixture(d, "D90")
        out = expect_pass(d, "a module deferred for an open defect", capmap=d / "capmap.md")
        assert "deferred, not checked: Pilot.Slow (D90" in out, out
        d = mk(); _add_deferred_fixture(d, "D91"); expect_fail(d, "DEFERRAL", "a deferral for a closed defect", capmap=d / "capmap.md")
        d = mk(); _add_deferred_fixture(d, "D99"); expect_fail(d, "DEFERRAL", "a deferral for an unlisted defect", capmap=d / "capmap.md")

        inv_log = tmp / "invocations.log"
        logging_bin = _write_exec(
            tmp / "logging-feijoa",
            f'#!/usr/bin/env bash\necho "$*" >> "{inv_log}"\nexec "{feijoa_bin}" "$@"\n',
        )

        def not_launched(pattern: str, desc: str) -> None:
            if inv_log.exists() and pattern in inv_log.read_text(encoding="utf-8"):
                raise AssertionError(f"verify-lib self-test: {desc}: the gate launched feijoa on {pattern}")

        d = mk(); _add_deferred_fixture(d, "D90")
        sub_file(d / "Pilot" / "Own.fj", "import Pilot.Double", "import Pilot.Double\nimport Pilot.Slow")
        inv_log.unlink(missing_ok=True)
        expect_fail(d, "DEFERRAL", "a checked module that imports a deferred one", capmap=d / "capmap.md", bin_override=logging_bin)
        not_launched("Pilot/Own.fj", "a checked module that imports a deferred one")
        not_launched("/Lib.fj", "a module that imports a deferred one through another")

        d = mk(); _add_deferred_fixture(d, "D90")
        with (d / "Lib.fj").open("a", encoding="utf-8") as fh:
            fh.write("import Pilot.Slow\n")
        inv_log.unlink(missing_ok=True)
        expect_fail(d, "DEFERRAL", "the root module importing a deferred one", capmap=d / "capmap.md", bin_override=logging_bin)
        not_launched("/Lib.fj", "the root module importing a deferred one")

        d = mk(); _add_deferred_fixture(d, "D90")
        sub_file(d / "Pilot" / "Own.fj", "import Pilot.Double", "import Pilot.Double\nimport Pilot . Slow")
        inv_log.unlink(missing_ok=True)
        expect_fail(d, "DEFERRAL", "a spaced import of a deferred module", capmap=d / "capmap.md", bin_override=logging_bin)
        not_launched("Pilot/Own.fj", "a spaced import of a deferred module")
        not_launched("/Lib.fj", "a module that imports a deferred one through a spaced import")

        d = mk(); _add_deferred_fixture(d, "D90")
        sub_file(d / "Pilot" / "Own.fj", "module Pilot.Own", "module Pilot.Own import Pilot.Slow")
        inv_log.unlink(missing_ok=True)
        expect_fail(d, "DEFERRAL", "an import of a deferred module on the module line", capmap=d / "capmap.md", bin_override=logging_bin)
        not_launched("Pilot/Own.fj", "an import of a deferred module on the module line")
        not_launched("/Lib.fj", "a module that imports a deferred one through a same-line import")

        # Phase 11.4 import clauses (issue #159): a selective list, a `hiding` list, an alias or
        # `qualified ... as` must not end the header, or the deferred import after them is missed.
        for src, want in [
            ("module A\nimport B (y)\nimport C\n", ["B", "C"]),
            ("module A\nimport B hiding (y)\nimport C\n", ["B", "C"]),
            ("module A\nimport B as X\nimport C\n", ["B", "C"]),
            ("module A\nimport qualified B as QB\nimport C\n", ["B", "C"]),
            ("module A\nimport qualified\nimport C\n", ["qualified", "C"]),
            ("module A\nimport qualified\ndef d : Nat := zero\n", ["qualified"]),
            ("module A\nimport qualified.X\nimport C\n", ["qualified.X", "C"]),
        ]:
            got = parse_header(src)
            assert got == ("A", want), f"verify-lib self-test: parse_header({src!r}) = {got}, expected {want}"
        for desc, imports in [
            ("after an aliased import", "import Pilot.Double as D\nimport Pilot.Slow"),
            ("after a selective import list", "import Pilot.Double (double)\nimport Pilot.Slow"),
            ("after a hiding list", "import Pilot.Double hiding (doubleOne)\nimport Pilot.Slow"),
            ("as a qualified import with an alias", "import Pilot.Double\nimport qualified Pilot.Slow as S"),
        ]:
            d = mk(); _add_deferred_fixture(d, "D90")
            sub_file(d / "Pilot" / "Own.fj", "import Pilot.Double", imports)
            expect_fail(d, "DEFERRAL", f"an import of a deferred module {desc}", capmap=d / "capmap.md",
                        needle="Pilot.Own imports deferred module Pilot.Slow")

        # Checker-invocation counts (issue #125). A check pass that succeeds launches feijoa
        # BATCH_RUNS times whatever the library's size M: one default+`--emit-v1-dir` graph run and
        # one combined `--v1-strict` run over the emitted modules and snapshots. When a batch run
        # fails, the per-module fallback launches at most per_module_bound(M): per module a default
        # check and an `--emit-v1` (2M), then a `--v1-strict` recheck and a snapshot recheck
        # (2M), plus the two batch attempts. Each bound is checked at two library sizes, and each
        # has a negative control: a real run that launches more must trip it.
        BATCH_RUNS = 2

        def per_module_bound(m: int) -> int:
            return 4 * m + BATCH_RUNS

        def logged_runs(d: pathlib.Path, desc: str, **kw: Any) -> List[str]:
            inv_log.unlink(missing_ok=True)
            expect_pass(d, desc, **kw)
            return [ln for ln in inv_log.read_text(encoding="utf-8").splitlines() if ln.strip()]

        def assert_runs_at_most(lines: List[str], bound: int, desc: str) -> None:
            if len(lines) > bound:
                raise AssertionError(
                    f"verify-lib self-test: {desc}: {len(lines)} feijoa runs, over the bound of {bound}: {lines}")

        def assert_trips(lines: List[str], bound: int, desc: str) -> None:
            try:
                assert_runs_at_most(lines, bound, desc)
            except AssertionError as exc:
                if f"{len(lines)} feijoa runs, over the bound of {bound}" not in str(exc):
                    raise
                return
            raise AssertionError(
                f"verify-lib self-test: negative control '{desc}' did not trip its bound ({len(lines)} runs, bound {bound})")

        def lib_size(d: pathlib.Path) -> int:
            return sum(1 for p in d.rglob("*.fj") if p.relative_to(d).parts[0] != "statements")

        # Fails the two batch runs (by their umbrella file's name), so the gate takes its per-module fallback.
        nobatch_bin = _write_exec(
            tmp / "nobatch-feijoa",
            f'#!/usr/bin/env bash\necho "$*" >> "{inv_log}"\n'
            f'case "${{@: -1}}" in */VerifyLibAll*.fj|*/VerifyV1AndStatementsAll*.fj) '
            f'echo "nobatch fixture: batch run refused" >&2; exit 1;; esac\n'
            f'exec "{feijoa_bin}" "$@"\n',
        )

        d = mk(); small_m = lib_size(d)
        inv_lines = logged_runs(d, "baseline, logging invocations", bin_override=logging_bin)
        not_launched("Stub.fj", "the default gate (timing runs belong to --bench)")
        assert_runs_at_most(inv_lines, BATCH_RUNS, f"batch check pass over {small_m} modules")
        assert len(inv_lines) == BATCH_RUNS, (
            f"verify-lib self-test: expected {BATCH_RUNS} graph-level feijoa runs (default+emit, combined v1-strict+statements), got {len(inv_lines)}: {inv_lines}"
        )

        d = mk(); _add_extra_modules(d, 8); big_m = lib_size(d)
        assert big_m == small_m + 8, (small_m, big_m)
        big_lines = logged_runs(d, f"{big_m} modules, logging invocations", bin_override=logging_bin)
        assert_runs_at_most(big_lines, BATCH_RUNS, f"batch check pass over {big_m} modules")

        for m, extra in [(small_m, 0), (big_m, 8)]:
            d = mk(); _add_extra_modules(d, extra)
            fb_lines = logged_runs(d, f"per-module fallback over {m} modules", bin_override=nobatch_bin)
            assert_runs_at_most(fb_lines, per_module_bound(m), f"per-module fallback over {m} modules")
            # Negative control: the fallback launches more than BATCH_RUNS, so the O(1) bound trips.
            assert_trips(fb_lines, BATCH_RUNS, f"per-module fallback over {m} modules against the batch bound")

        # Negative control for the O(M) bound: `--bench` launches six timing runs per module on top
        # of the batch runs, more than a check pass may, so the per-module bound trips.
        d = mk(); _add_extra_modules(d, 8)
        bench_lines = logged_runs(d, f"--bench over {big_m} modules, logging invocations", bench=True, bin_override=logging_bin)
        assert_trips(bench_lines, per_module_bound(big_m), f"--bench over {big_m} modules against the per-module bound")

        d = mk(); _add_deferred_fixture(d, "D90")
        with (d / "Pilot" / "Slow.fj").open("a", encoding="utf-8") as fh:
            fh.write("\ntheorem bad : Path Nat zero (succ zero) := <i> zero\n")
        expect_fail(d, "CHECK", "a false deferred module under --include-deferred", capmap=d / "capmap.md", include_deferred=True)

        d = mk(); sub_file(d / "LEDGER.md", "| Quince `Numbers/Example.v` at `b351c18` |", r"| Quince `Numbers/Example.v` at `b351c18`, `(n \| m)` |")
        expect_pass(d, "a ledger cell with an escaped pipe")

        d = mk(); sub_file(d / "LEDGER.md", "| Quince `Numbers/Example.v` at `b351c18` |", "| Quince | `Numbers/Example.v` |")
        expect_fail(d, "LEDGER", "a ledger row with an extra column")

        d = mk()
        (d / "pilot").mkdir()
        (d / "pilot" / "Lower.fj").write_text("-- Origin: written for Feijoa (fixture)\n\nmodule pilot.Lower\n\ndef one : Nat := succ zero\n", encoding="utf-8")
        (d / "statements" / "pilot").mkdir(parents=True)
        (d / "statements" / "pilot" / "Lower.fj").write_text("module Statements.pilot.Lower\n\nimport pilot.Lower\n\ndef one_reviewed : Nat :=\n  pilot.Lower.one\n", encoding="utf-8")
        with (d / "Lib.fj").open("a", encoding="utf-8") as fh:
            fh.write("import pilot.Lower\n")
        with (d / "LEDGER.md").open("a", encoding="utf-8") as fh:
            fh.write("| `pilot.Lower` | written for Feijoa | none | none | 0 | 1 | 1 | 1 | none | fixture |\n")
        expect_pass(d, "a module name that starts with a lowercase letter")

        d = mk()
        with (d / "LEDGER.md").open("a", encoding="utf-8") as fh:
            fh.write("\n| Note | Text |\n| --- | --- |\n| Pilot.Ghost | not a module |\n")
        expect_pass(d, "a second table in the ledger")

        noisy = _write_exec(
            tmp / "noisy-feijoa",
            f'#!/usr/bin/env bash\nif [[ " $* " == *" --json "* && " $* " != *" --v1-strict "* ]]; then echo "warning: something"; fi\nexec "{feijoa_bin}" "$@"\n',
        )
        d = mk(); expect_fail(d, "CHECK", "a default check that prints a line before its JSON report", bin_override=noisy)

        # Relative LIB_DIR resolved against caller's cwd (also via bash shim verify-lib.sh)
        d = mk()
        expect_pass(d, "relative LIB_DIR resolved against caller cwd", cwd=d.parent, lib_arg=d.name)

        slowstub = _write_exec(
            tmp / "slowstub-feijoa",
            f'#!/usr/bin/env bash\nif [[ " $* " == *"DoubleStub.fj"* ]]; then exec sleep 600; fi\nexec "{feijoa_bin}" "$@"\n',
        )
        d = mk()
        out = expect_pass(d, "a timing run that hangs", bench=True, budget=8, bin_override=slowstub)
        assert re.search(r"Pilot\.Double \| .* \| n/a", out), out

        # Relative FEIJOA_BIN resolved against caller's cwd
        d = mk()
        rel_bin = os.path.relpath(str(feijoa_bin), str(tmp))
        expect_pass(d, "relative FEIJOA_BIN resolved against caller cwd", cwd=tmp, env_override={"FEIJOA_BIN": rel_bin})

        # Temp directory cleanup check
        tmp_base = pathlib.Path(tempfile.gettempdir())
        before = len(list(tmp_base.glob("feijoa-lib-v1-*"))) + len(list(tmp_base.glob("feijoa-lib-stub-*")))
        d = mk(); expect_pass(d, "baseline, counting temporary directories")
        after = len(list(tmp_base.glob("feijoa-lib-v1-*"))) + len(list(tmp_base.glob("feijoa-lib-stub-*")))
        assert after <= before, f"verify-lib self-test: leaked {after - before} temporary directories"

        # --- Issue #19 kernel-checked statement snapshot controls ---
        d = mk(); (d / "statements" / "Pilot" / "Own.fj").unlink()
        expect_fail(d, "STATEMENTS", "missing statement snapshot file", needle="statements/Pilot/Own.fj")

        d = mk()
        (d / "statements" / "Pilot" / "Ghost.fj").write_text("module Statements.Pilot.Ghost\n", encoding="utf-8")
        expect_fail(d, "STATEMENTS", "orphan statement snapshot file", needle="statements/Pilot/Ghost.fj")

        # Statement drift: doubleOne changes meaning (double zero = zero instead of double 1 = 2); kernel rejects doubleOne_reviewed!
        d = mk()
        sub_file(
            d / "Pilot" / "Double.fj",
            "theorem doubleOne : double (succ zero) = succ (succ zero) := <i> succ (succ zero)",
            "theorem doubleOne : double zero = zero := <i> zero",
        )
        expect_fail(d, "STATEMENTS", "drifted statement rejected by V1 kernel", needle="doubleOne_reviewed")

        # Definitionally equal restatement (alpha-renamed binder + decimal literal `2` for `succ (succ zero)`): kernel ACCEPTS!
        d = mk()
        (d / "statements" / "Pilot" / "Double.fj").write_text(
            "module Statements.Pilot.Double\n\n"
            "import Pilot.Double\n\n"
            "def double_reviewed : Pi (m : Nat) -> Nat :=\n"
            "  Pilot.Double.double\n\n"
            "def doubleOne_reviewed : PathP (_. Nat) (double 1) 2 :=\n"
            "  Pilot.Double.doubleOne\n",
            encoding="utf-8",
        )
        expect_pass(d, "definitionally equal restatement accepted by V1 kernel")

        # New declaration added to module without updating statement snapshot -> STATEMENTS mismatch naming `extra`
        d = mk()
        with (d / "Pilot" / "Own.fj").open("a", encoding="utf-8") as fh:
            fh.write("\ndef extra : Nat := zero\n")
        expect_fail(d, "STATEMENTS", "new declaration missing from statement snapshot", needle="extra")

        # Adversarial bypass: snapshot gives a different RHS instead of referencing Pilot.Own.four
        d = mk()
        sub_file(d / "statements" / "Pilot" / "Own.fj", "Pilot.Own.four", "zero")
        expect_fail(d, "STATEMENTS", "statement snapshot bypassing library declaration RHS", needle="Pilot.Own.four")

        # Adversarial bypass (issue #159): a second declaration the text reader does not split off,
        # indented or on the same line, carries `Pilot.Own.four` while `four_reviewed` binds `zero`.
        for desc, snap_tail in [
            ("an indented declaration", "def four_reviewed : Nat :=\n  zero\n  def hidden : Nat := Pilot.Own.four\n"),
            ("a declaration on the same line", "def four_reviewed : Nat := zero def hidden : Nat := Pilot.Own.four\n"),
        ]:
            d = mk()
            sub_file(d / "statements" / "Pilot" / "Own.fj", "def four_reviewed : Nat :=\n  Pilot.Own.four\n", snap_tail)
            expect_fail(d, "STATEMENTS", f"statement snapshot hiding its binding in {desc}",
                        needle="extra: Statements.Pilot.Own.hidden")

        # Adversarial bypass: snapshot replaces `def` with `axiom`
        d = mk()
        sub_file(d / "statements" / "Pilot" / "Own.fj", "def four_reviewed : Nat :=\n  Pilot.Own.four", "axiom four_reviewed : Nat")
        expect_fail(d, "STATEMENTS", "statement snapshot using axiom", needle="must be 'def'")

        # --update-statements regenerates snapshots so a drifted fixture passes again
        d = mk()
        sub_file(
            d / "Pilot" / "Double.fj",
            "theorem doubleOne : double (succ zero) = succ (succ zero) := <i> succ (succ zero)",
            "theorem doubleOne : double zero = zero := <i> zero",
        )
        expect_pass(d, "--update-statements refreshes snapshot after intentional statement change", update_statements=True)
        expect_pass(d, "refreshed snapshot passes normal gate")

        # --bench-module measures only the requested module(s) and rejects unknown module names
        d = mk()
        bm_out = expect_pass(d, "--bench-module measures only selected module", bench_modules=["Pilot.Double"])
        assert "Pilot.Double | 7 | 2 | " in bm_out and "Pilot.Double | 7 | 2 | -" not in bm_out, bm_out
        assert "Pilot.Own | 3 | 1 | -" in bm_out, bm_out
        expect_fail(d, "BENCH", "--bench-module rejects unknown module", needle="Pilot.NoSuch", bench_modules=["Pilot.NoSuch"])

    print(f"    OK: library gate self-test ({runs} runs, each failure checked for its reason)")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="verify_lib.py",
        description="Library gate for lib/ (Phase 12, M12.1) with kernel-checked V1 statement snapshots.",
    )
    p.add_argument("lib_dir", nargs="?", default=None, help="Library directory to check (default: <repo>/lib)")
    p.add_argument("--bench", action="store_true", help="Also measure check time per declaration (best of three minus stub)")
    p.add_argument("--bench-module", action="append", default=None, metavar="MOD",
                   help="Measure check time per declaration only for MOD (repeatable; implies --bench)")
    p.add_argument("--include-deferred", action="store_true", help="Also check modules marked deferred in LEDGER.md")
    p.add_argument("--update-statements", action="store_true", help="Regenerate lib/statements/*.fj from --emit-v1 and verify them")
    p.add_argument("--self-test", action="store_true", help="Run reason-checked positive/negative controls on fixtures")
    p.add_argument("--feijoa-bin", default=None, help="Path to compiled feijoa binary (default: $FEIJOA_BIN or .lake/build/bin/feijoa)")
    p.add_argument("--budget", type=float, default=None, help="Checking budget in seconds (default: $FEIJOA_LIB_BUDGET_S or 600)")
    p.add_argument("--capmap", default=None, help="Capability map path for deferral checks (default: docs/capability-map.md)")
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    caller_cwd = pathlib.Path.cwd()
    args = build_parser().parse_args(argv)
    feijoa_bin = resolve_feijoa_bin(args.feijoa_bin, caller_cwd)

    if args.self_test:
        if not (feijoa_bin.is_file() and os.access(feijoa_bin, os.X_OK)):
            print(f"verify-lib: feijoa binary not found at {feijoa_bin} (run lake build)", file=sys.stderr)
            return 2
        try:
            return self_test(feijoa_bin)
        except AssertionError as exc:
            print(str(exc), file=sys.stderr)
            return 1

    lib_dir = resolve_caller_path(args.lib_dir, caller_cwd) if args.lib_dir else (REPO_ROOT / "lib")
    budget = args.budget if args.budget is not None else float(os.environ.get("FEIJOA_LIB_BUDGET_S", "600"))
    bench = args.bench or bool(args.bench_module) or os.environ.get("FEIJOA_LIB_BENCH") == "1"
    include_deferred = args.include_deferred or os.environ.get("FEIJOA_LIB_INCLUDE_DEFERRED") == "1"
    capmap_raw = args.capmap if args.capmap is not None else os.environ.get("FEIJOA_CAPABILITY_MAP")
    capmap = resolve_caller_path(capmap_raw, caller_cwd) if capmap_raw else (REPO_ROOT / "docs" / "capability-map.md")

    return run_gate(
        lib_dir=lib_dir,
        feijoa_bin=feijoa_bin,
        budget=budget,
        bench=bench,
        bench_modules=args.bench_module,
        include_deferred=include_deferred,
        capmap=capmap,
        update_statements=args.update_statements,
    )


if __name__ == "__main__":
    sys.exit(main())
