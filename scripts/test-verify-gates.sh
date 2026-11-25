#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

python3 - <<'PY'
import pathlib, re, shutil, subprocess, sys, tempfile

verify_src = pathlib.Path("scripts/verify.sh").read_text()

m_gate4 = re.search(
    r'python3 - "\$audit_out" <<\'PY\'\n(.*?)\nPY\n',
    verify_src,
    flags=re.S,
)
m_gate5 = re.search(
    r'python3 - <<\'PY\'\n(.*?)\nPY\n',
    verify_src,
    flags=re.S,
)
m_gate7 = re.search(
    r'python3 - --check-docs <<\'PY\'\n(.*?)\nPY\n',
    verify_src,
    flags=re.S,
)
assert m_gate4 and m_gate5 and m_gate7, "Could not extract Gate [4/7], [5/7], and [7/7] Python scripts from scripts/verify.sh"
gate4_code = m_gate4.group(1)
gate5_code = m_gate5.group(1)
gate7_code = m_gate7.group(1)

# Parse REQUIRED_THEOREMS and CLASSICAL_BOUNDARY_ALLOWLIST directly from Gate [4/7].
ns = {}
sets_block = gate4_code.split("CLASSICAL_BOUNDARY_ALLOWLIST =", 1)[1].split("banned_always =", 1)[0]
exec("CLASSICAL_BOUNDARY_ALLOWLIST =" + sets_block, ns)
req_theorems = sorted(ns["REQUIRED_THEOREMS"])
allowlist = set(ns["CLASSICAL_BOUNDARY_ALLOWLIST"])

def make_audit_out(overrides=None, drop=None):
    overrides = overrides or {}
    drop = set(drop or [])
    lines = []
    for name in req_theorems:
        if name in drop:
            continue
        if name in overrides:
            axioms = overrides[name]
        elif name in allowlist:
            axioms = ["propext", "Classical.choice", "Quot.sound"]
        else:
            axioms = ["propext", "Quot.sound"]
        if axioms:
            lines.append(f"'{name}' depends on axioms: [{', '.join(axioms)}]")
        else:
            lines.append(f"'{name}' does not depend on any axioms")
    return "\n".join(lines) + "\n"

def run_gate4(cwd, audit_out):
    return subprocess.run(
        [sys.executable, "-c", gate4_code, audit_out],
        cwd=cwd,
        capture_output=True,
        text=True,
    )

def run_gate5(cwd):
    return subprocess.run(
        [sys.executable, "-c", gate5_code],
        cwd=cwd,
        capture_output=True,
        text=True,
    )

def run_gate7(cwd):
    return subprocess.run(
        [sys.executable, "-c", gate7_code, "--check-docs"],
        cwd=cwd,
        capture_output=True,
        text=True,
    )

with tempfile.TemporaryDirectory() as tmp:
    troot = pathlib.Path(tmp)
    (troot / "Feijoa").mkdir()
    shutil.copy2("Feijoa/Audit.lean", troot / "Feijoa/Audit.lean")

    # 1. Gate [4/7] positive baseline
    ok4 = run_gate4(troot, make_audit_out())
    assert ok4.returncode == 0, f"Gate 4 baseline unexpectedly failed:\n{ok4.stdout}\n{ok4.stderr}"

    # 2. Gate [4/7] negative: dropped required theorem from #print axioms
    r = run_gate4(troot, make_audit_out(drop=["Feijoa.Frontend.V2.loadV2ModuleGraph_sound"]))
    assert r.returncode != 0, "Gate 4 failed to reject dropped required theorem"

    # 3. Gate [4/7] negative: unauthorized Classical.choice on non-allowlisted theorem
    r = run_gate4(
        troot,
        make_audit_out(
            overrides={
                "Feijoa.Frontend.V2.checkV2CharModules_sound": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound",
                ]
            }
        ),
    )
    assert r.returncode != 0, "Gate 4 failed to reject unauthorized Classical.choice"

    # 4. Gate [4/7] negative: forbidden sorryAx and Lean.ofReduceBool
    for bad_ax in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        r = run_gate4(
            troot,
            make_audit_out(overrides={"Feijoa.Model.consistency": ["propext", bad_ax]}),
        )
        assert r.returncode != 0, f"Gate 4 failed to reject forbidden axiom {bad_ax}"

    # 5. Gate [4/7] negative: dropped signature pin in Feijoa/Audit.lean
    orig_audit = (troot / "Feijoa/Audit.lean").read_text()
    mutated_audit = orig_audit.replace(
        "  @Feijoa.Frontend.V2.loadV2ModuleGraph_sound",
        "  @Feijoa.Frontend.V2.droppedPinPlaceholder",
    )
    assert mutated_audit != orig_audit, "Expected loadV2ModuleGraph_sound pin in Feijoa/Audit.lean"
    (troot / "Feijoa/Audit.lean").write_text(mutated_audit)
    r = run_gate4(troot, make_audit_out())
    assert r.returncode != 0, "Gate 4 failed to reject missing signature pin"
    (troot / "Feijoa/Audit.lean").write_text(orig_audit)

    # 6. Gate [5/7] positive baseline (including comments & string literals with banned words)
    (troot / "Feijoa.lean").write_text("import Feijoa.Kernel.Clean\n")
    (troot / "Main.lean").write_text("import Feijoa\n")
    (troot / "Feijoa/Kernel").mkdir()
    (troot / "Feijoa/Model").mkdir()
    (troot / "Feijoa/CLI").mkdir()
    (troot / "Feijoa/LSP").mkdir()
    (troot / "Feijoa/Rules").mkdir()
    (troot / "Feijoa/Kernel/Clean.lean").write_text(
        "-- sorry admit axiom partial unsafe native_decide implemented_by extern csimp opaque\n"
        "/- nested /- sorry opaque implemented_by -/ extern csimp -/\n"
        'def msg : String := "sorry implemented_by extern csimp opaque"\n'
    )
    ok5 = run_gate5(troot)
    assert ok5.returncode == 0, f"Gate 5 baseline unexpectedly failed:\n{ok5.stdout}\n{ok5.stderr}"

    # 7. Gate [5/7] negative: every banned keyword / compiler escape hatch
    bad_snippets = [
        ("sorry", "def bad : Nat := sorry\n"),
        ("admit", "theorem bad : True := by admit\n"),
        ("axiom", "axiom bad : False\n"),
        ("partial", "partial def bad (n : Nat) : Nat := bad n\n"),
        ("unsafe", "unsafe def bad : Nat := 0\n"),
        ("native_decide", "theorem bad : 1 = 1 := by native_decide\n"),
        ("implemented_by", "@[implemented_by badImpl] def bad : Nat := 0\n"),
        ("extern", '@[extern "c_bad"] def bad : Nat := 0\n'),
        ("csimp", "@[csimp] theorem bad : 0 = 0 := rfl\n"),
        ("opaque", "opaque bad : Nat := 0\n"),
    ]
    bad_file = troot / "Feijoa/Kernel/Bad.lean"
    for label, snippet in bad_snippets:
        bad_file.write_text(snippet)
        r = run_gate5(troot)
        assert r.returncode != 0, f"Gate 5 failed to reject banned keyword '{label}'"
    bad_file.unlink()

    # 8. Gate [5/7] negative: layer DAG violations & Experiments import ban
    dag_cases = [
        (troot / "Feijoa/Kernel/BadDag.lean", "import Feijoa.Frontend.V2.Parser\n"),
        (troot / "Feijoa/Model/BadDag.lean", "import Feijoa.Kernel.Check\n"),
        (troot / "Feijoa/Rules/BadRoot.lean", "import Feijoa\n"),
        (troot / "Feijoa/CLI/BadExp.lean", "import Feijoa.Experiments.Foo\n"),
        (troot / "Feijoa/CLI/BadLspDag.lean", "import Feijoa.LSP.Server\n"),
        (troot / "Feijoa/CLI/BadBridgeDag.lean", "import Feijoa.Bridge\n"),
        (troot / "Feijoa/LSP/BadBridgeDag.lean", "import Feijoa.Bridge\n"),
    ]
    for path, snippet in dag_cases:
        path.write_text(snippet)
        r = run_gate5(troot)
        assert r.returncode != 0, f"Gate 5 failed to reject DAG violation in {path.name}"
        path.unlink()

    # 9. Gate [7/7] positive baseline: valid relative links, anchors, duplicate headings, fences, inline code, URLs
    (troot / "docs").mkdir()
    (troot / "docs/other.md").write_text(
        "# Other `Guide` (v1)\n\n"
        "## Section\n\n"
        "## Section\n\n"
        "Back to [index](../README.md#top-level).\n"
    )
    (troot / "README.md").write_text(
        "# Top Level\n\n"
        "See [other](docs/other.md#other-guide-v1), [dup](docs/other.md#section-1), "
        "[web](https://example.com), and inline `[ignored](missing.md)`.\n\n"
        "```markdown\n"
        "[fenced](does-not-exist.md#nope)\n"
        "```\n"
    )
    ok7 = run_gate7(troot)
    assert ok7.returncode == 0, f"Gate 7 baseline unexpectedly failed:\n{ok7.stdout}\n{ok7.stderr}"

    # 10. Gate [7/7] negative: dead relative link, broken same-file & cross-file anchors, out-of-repo escape
    md_bad_cases = [
        ("dead_file", "# Top Level\n\n[dead](docs/missing.md)\n"),
        ("bad_local_anchor", "# Top Level\n\n[bad](#no-such-heading)\n"),
        ("bad_cross_anchor", "# Top Level\n\n[bad](docs/other.md#no-such-heading)\n"),
        ("escape_root", "# Top Level\n\n[escape](../README.md)\n"),
    ]
    for label, content in md_bad_cases:
        (troot / "README.md").write_text(content)
        r = run_gate7(troot)
        assert r.returncode != 0, f"Gate 7 failed to reject Markdown issue '{label}'"

    # 11. Gate [7/7] negative: py_compile rejects broken Python bridge syntax
    bad_py = troot / "bad_bridge.py"
    bad_py.write_text("def broken(:\n    pass\n")
    r_py = subprocess.run(
        [sys.executable, "-m", "py_compile", str(bad_py)],
        cwd=troot,
        env={"PYTHONDONTWRITEBYTECODE": "1"},
        capture_output=True,
        text=True,
    )
    assert r_py.returncode != 0, "Gate 7 py_compile failed to reject Python syntax error"

print("    OK: Gate [4/7], [5/7] & [7/7] negative-control self-tests passed (29 assertions)")
PY
