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
ns = {"re": re}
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

# Every gate invocation is counted, and every negative control must fail *for the stated reason*:
# asserting only a non-zero exit let a control pass while the gate failed for an unrelated cause.
CHECKS = [0]

def expect_ok(r, label):
    CHECKS[0] += 1
    assert r.returncode == 0, f"{label}: unexpectedly failed:\n{r.stdout}\n{r.stderr}"

def expect_fail(r, needle, label):
    CHECKS[0] += 1
    assert r.returncode != 0, f"{label}: gate did not fail"
    assert needle in (r.stdout + r.stderr), f"{label}: gate failed without mentioning {needle!r}:\n{r.stdout}\n{r.stderr}"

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
    (troot / "docs").mkdir()
    shutil.copy2("Feijoa/Audit.lean", troot / "Feijoa/Audit.lean")
    shutil.copy2("Main.lean", troot / "Main.lean")
    shutil.copy2("docs/capability-map.md", troot / "docs/capability-map.md")

    # 1. Gate [4/7] positive baseline
    expect_ok(run_gate4(troot, make_audit_out()), "Gate 4 baseline")

    # 2. Gate [4/7] negative: dropped required theorem from #print axioms
    r = run_gate4(troot, make_audit_out(drop=["Feijoa.Frontend.V2.loadV2ModuleGraph_sound"]))
    expect_fail(r, "required headline theorem missing from #print axioms", "dropped required theorem")

    # 2b. Gate [4/7] negative: Main.lean calls an accepting entry point with no pinned theorem
    orig_main = (troot / "Main.lean").read_text()
    (troot / "Main.lean").write_text(orig_main + "\n-- planted\ndef planted := checkV2FilesUnpinned\n")
    expect_fail(run_gate4(troot, make_audit_out()), "checkV2FilesUnpinned", "unpinned production entry point")
    (troot / "Main.lean").write_text(orig_main)

    # 2c. Gate [4/7] negative: the pin for a production entry point is removed from the audit file
    orig_audit0 = (troot / "Feijoa/Audit.lean").read_text()
    assert "Feijoa.CLI.checkV2FilesWithHintsStrict files" in orig_audit0
    (troot / "Feijoa/Audit.lean").write_text(
        orig_audit0.replace("Feijoa.CLI.checkV2FilesWithHintsStrict files", "Feijoa.CLI.somethingElse files"))
    expect_fail(run_gate4(troot, make_audit_out()), "no pin stating a property of Feijoa.CLI.checkV2FilesWithHintsStrict",
                "production entry point without its own pin")
    (troot / "Feijoa/Audit.lean").write_text(orig_audit0)

    # 2d. Gate [4/7] negative: the capability map states a stale headline count
    orig_cap = (troot / "docs/capability-map.md").read_text()
    import re as _re
    stale = _re.sub(r"`(\d+)/(\d+)` headline theorems", "`1/1` headline theorems", orig_cap)
    assert stale != orig_cap, "capability map must state `N/N` headline theorems"
    (troot / "docs/capability-map.md").write_text(stale)
    expect_fail(run_gate4(troot, make_audit_out()), "states 1/1 headline theorems", "stale headline count")
    (troot / "docs/capability-map.md").write_text(orig_cap)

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
    expect_fail(r, "uses Classical.choice outside audited boundary allowlist", "unauthorized Classical.choice")

    # 4. Gate [4/7] negative: forbidden sorryAx and Lean.ofReduceBool
    for bad_ax in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        r = run_gate4(
            troot,
            make_audit_out(overrides={"Feijoa.Model.consistency": ["propext", bad_ax]}),
        )
        expect_fail(r, f"uses forbidden axiom {bad_ax}", f"forbidden axiom {bad_ax}")

    # 5. Gate [4/7] negative: dropped signature pin in Feijoa/Audit.lean
    orig_audit = (troot / "Feijoa/Audit.lean").read_text()
    mutated_audit = orig_audit.replace(
        "  @Feijoa.Frontend.V2.loadV2ModuleGraph_sound",
        "  @Feijoa.Frontend.V2.droppedPinPlaceholder",
    )
    assert mutated_audit != orig_audit, "Expected loadV2ModuleGraph_sound pin in Feijoa/Audit.lean"
    (troot / "Feijoa/Audit.lean").write_text(mutated_audit)
    r = run_gate4(troot, make_audit_out())
    expect_fail(r, "missing explicit signature pin", "missing signature pin")
    (troot / "Feijoa/Audit.lean").write_text(orig_audit)

    # 6. Gate [5/7] positive baseline (including comments & string literals with banned words)
    (troot / "Feijoa.lean").write_text("import Feijoa.Kernel.Clean\n")
    (troot / "Main.lean").write_text("import Feijoa\n")
    (troot / "docs/capability-map.md").unlink()
    (troot / "docs").rmdir()
    (troot / "Feijoa/Kernel").mkdir()
    (troot / "Feijoa/Model").mkdir()
    (troot / "Feijoa/CLI").mkdir()
    (troot / "Feijoa/LSP").mkdir()
    (troot / "Feijoa/Rules").mkdir()
    (troot / "Feijoa/Kernel/Clean.lean").write_text(
        "-- sorry admit axiom partial unsafe native_decide implemented_by extern csimp opaque\n"
        "/- nested /- sorry opaque implemented_by -/ extern csimp -/\n"
        'def msg : String := "sorry partial unsafe opaque"\n'
        "def quote : Char := '\"'\n"
        "def apostrophe : Char := '\\''\n"
        "def x' : Nat := 0\n"
        "theorem ok' : x' = x' := rfl\n"
        "set_option maxHeartbeats 400000 in\n"
        "theorem ok'' : 0 = 0 := rfl\n"
    )
    expect_ok(run_gate5(troot), "Gate 5 baseline")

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
        ("lcProof", "theorem bad : False := lcProof\n"),
        ("unsafeCast", "def bad : Nat := unsafeCast ()\n"),
        ("bv_decide", "theorem bad : 1 = 1 := by bv_decide\n"),
    ]
    bad_file = troot / "Feijoa/Kernel/Bad.lean"
    for label, snippet in bad_snippets:
        bad_file.write_text(snippet)
        expect_fail(run_gate5(troot), label, f"banned keyword '{label}'")

    # 7b. Gate [5/7] negative: lexical forms that used to blind the scan, and non-keyword escapes
    #     (2026-11-26 review, defect D6). A quote character literal must not open a string.
    lexical_cases = [
        ("forbidden keyword 'sorry'",
         "def quote : Char := '\"'\ntheorem bad : False := sorry\n"),
        ("forbidden keyword 'implemented_by'",
         "def quote : Char := '\"'\ndef impl : Nat := 0\n@[implemented_by impl] def bad : Nat := 1\n"),
        ("forbidden keyword 'partial'",
         "def a : Char := '\"'\ndef b : Char := '\\''\npartial def bad (n : Nat) : Nat := bad n\n"),
        ("forbidden keyword 'sorry'",
         "def x' : Nat := 0\ntheorem bad : x' = 1 := sorry\n"),
        ("'+native'", "theorem bad : 2 + 2 = 4 := by decide +native\n"),
        ("skipKernelTC", "set_option debug.skipKernelTC true in\ntheorem bad : True := trivial\n"),
        ("option 'autoImplicit' is not in the mainline allowlist",
         "set_option autoImplicit true\ndef bad : Nat := 0\n"),
        ("escape hatch in raw text",
         "/- hidden from the stripped scan: @[implemented_by impl] -/\ndef bad : Nat := 0\n"),
    ]
    for needle, snippet in lexical_cases:
        bad_file.write_text(snippet)
        expect_fail(run_gate5(troot), needle, f"lexical case {needle!r}")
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
        expect_fail(run_gate5(troot), "mainline module imports" if "Experiments" in snippet else "layer DAG violation",
                    f"DAG violation in {path.name}")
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
    (troot / "docs/experiments").mkdir()
    (troot / "docs/experiments/poc1-good.md").write_text(
        "# PoC 1\n\n- **Artifact:** spike\n- **Replay:** `abc1234` holds `Feijoa/Experiments/Spike.lean`\n")
    expect_ok(run_gate7(troot), "Gate 7 baseline")

    # 9b. Gate [7/7] negative: a PoC report that does not say whether its code can be replayed
    (troot / "docs/experiments/poc2-noreplay.md").write_text("# PoC 2\n\n- **Artifact:** ephemeral spike\n")
    expect_fail(run_gate7(troot), "missing '- **Replay:**' line", "PoC report without replay line")
    (troot / "docs/experiments/poc2-noreplay.md").unlink()

    # 10. Gate [7/7] negative: dead relative link, broken same-file & cross-file anchors, out-of-repo escape
    md_bad_cases = [
        ("dead link target", "# Top Level\n\n[dead](docs/missing.md)\n"),
        ("broken anchor", "# Top Level\n\n[bad](#no-such-heading)\n"),
        ("broken anchor", "# Top Level\n\n[bad](docs/other.md#no-such-heading)\n"),
        ("link escapes repository root", "# Top Level\n\n[escape](../README.md)\n"),
    ]
    for needle, content in md_bad_cases:
        (troot / "README.md").write_text(content)
        expect_fail(run_gate7(troot), needle, f"Markdown issue '{needle}'")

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
    CHECKS[0] += 1
    assert r_py.returncode != 0, "Gate 7 py_compile failed to reject Python syntax error"

print(f"    OK: Gate [4/7], [5/7] & [7/7] self-tests passed ({CHECKS[0]} gate runs, each failure checked for its reason)")
PY
