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
m_gate5_cov = re.search(
    r'python3 - --check-audit-coverage "\$env_audit_out" <<\'PY\'\n(.*?)\nPY\n',
    verify_src,
    flags=re.S,
)
m_gate7 = re.search(
    r'python3 - --check-docs <<\'PY\'\n(.*?)\nPY\n',
    verify_src,
    flags=re.S,
)
assert m_gate4 and m_gate5 and m_gate5_cov and m_gate7, "Could not extract Gate [4/7], [5/7], and [7/7] Python scripts from scripts/verify.sh"
gate4_code = m_gate4.group(1)
gate5_code = m_gate5.group(1)
gate5_cov_code = m_gate5_cov.group(1)
gate7_code = m_gate7.group(1)

# Parse REQUIRED_THEOREMS and CLASSICAL_BOUNDARY_ALLOWLIST directly from Gate [4/7].
ns = {"re": re}
sets_block = gate4_code.split("CLASSICAL_BOUNDARY_ALLOWLIST =", 1)[1].split("banned_always =", 1)[0]
exec("CLASSICAL_BOUNDARY_ALLOWLIST =" + sets_block, ns)
req_theorems = sorted(ns["REQUIRED_THEOREMS"])
rfl_theorems = sorted(ns["RFL_SHAPE_THEOREMS"])
allowlist = set(ns["CLASSICAL_BOUNDARY_ALLOWLIST"])

def make_audit_out(overrides=None, drop=None, drop_rfl=None):
    overrides = overrides or {}
    drop = set(drop or [])
    drop_rfl = set(drop_rfl or [])
    # The lines Feijoa/Audit.lean's `run_meta` rfl check logs (issue #387).
    lines = [f"'{name}' is proved by rfl" for name in rfl_theorems if name not in drop_rfl]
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

def run_gate5_cov(cwd, env_audit_out):
    return subprocess.run(
        [sys.executable, "-c", gate5_cov_code, "--check-audit-coverage", env_audit_out],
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
    (troot / "Feijoa/LSP").mkdir(parents=True)
    (troot / "docs").mkdir()
    shutil.copy2("Feijoa/Audit.lean", troot / "Feijoa/Audit.lean")
    shutil.copy2("Feijoa/LSP/Server.lean", troot / "Feijoa/LSP/Server.lean")
    shutil.copy2("Feijoa/LSP/IO.lean", troot / "Feijoa/LSP/IO.lean")
    shutil.copy2("Main.lean", troot / "Main.lean")
    shutil.copy2("docs/capability-map.md", troot / "docs/capability-map.md")

    # 1. Gate [4/7] positive baseline
    expect_ok(run_gate4(troot, make_audit_out()), "Gate 4 baseline")

    # 2. Gate [4/7] negative: dropped required theorem from #print axioms
    r = run_gate4(troot, make_audit_out(drop=["Feijoa.Frontend.V2.loadV2ModuleGraph_sound"]))
    expect_fail(r, "required headline theorem missing from #print axioms", "dropped required theorem")

    # 2a. Gate [4/7] negative: a substitution-shape theorem left out of Audit.lean's rfl check (#387)
    r = run_gate4(troot, make_audit_out(drop_rfl=["Feijoa.Syntax.FastTSub.applyVar_single"]))
    expect_fail(r, "substitution-shape theorem not checked to be proved by rfl in Feijoa/Audit.lean: "
                   "Feijoa.Syntax.FastTSub.applyVar_single", "shape theorem dropped from the rfl check")
    r = run_gate4(troot, make_audit_out(drop_rfl=rfl_theorems))
    expect_fail(r, "substitution-shape theorem not checked to be proved by rfl in Feijoa/Audit.lean: "
                   "Feijoa.Syntax.shiftTerm_succ", "rfl check deleted")

    # 2b. Gate [4/7] negative: Main.lean calls an accepting entry point with no pinned theorem
    orig_main = (troot / "Main.lean").read_text()
    (troot / "Main.lean").write_text(orig_main + "\n-- planted\ndef planted := checkV2FilesUnpinned\n")
    expect_fail(run_gate4(troot, make_audit_out()), "checkV2FilesUnpinned", "unpinned production entry point")
    # `extract --run` calling a sibling of `runExtracted` (or `evalExtracted` directly) must fail (#216)
    for sibling in ("runExtractedFast", "evalExtracted"):
        (troot / "Main.lean").write_text(orig_main + f"\n-- planted\ndef planted := {sibling}\n")
        expect_fail(run_gate4(troot, make_audit_out()),
                    f"Main.lean calls entry point '{sibling}' with no theorem in PRODUCTION_ENTRY_THEOREMS",
                    f"unpinned extract --run sibling {sibling}")
    (troot / "Main.lean").write_text(orig_main + "\n-- planted\ndef planted := checkV2FilesWithHintsStrict\n")
    expect_fail(run_gate4(troot, make_audit_out()), "Main.lean names the hinted checker 'checkV2FilesWithHintsStrict'",
                "verified cached check calls a hinted checker (#154, #225)")
    (troot / "Main.lean").write_text(orig_main + '\ndef planted (f : String) := (f == "--x", V2.checkV2CharModulesWithHintsStrict)\n')
    expect_fail(run_gate4(troot, make_audit_out()), "Main.lean names the hinted checker 'V2.checkV2CharModulesWithHintsStrict'",
                "hinted Char-level checker after a string holding --")
    (troot / "Main.lean").write_text(orig_main)

    # 2b-lsp. Gate [4/7] negative: Server.lean or IO.lean calls an unpinned LSP entry point, or is missing (Issue #138)
    orig_srv = (troot / "Feijoa/LSP/Server.lean").read_text()
    (troot / "Feijoa/LSP/Server.lean").write_text(orig_srv + "\ndef planted := analyzeDocumentFast\n")
    expect_fail(run_gate4(troot, make_audit_out()), "analyzeDocumentFast", "unpinned Server.lean LSP entry point")
    (troot / "Feijoa/LSP/Server.lean").unlink()
    expect_fail(run_gate4(troot, make_audit_out()), "Feijoa/LSP/Server.lean not found", "missing Server.lean")
    (troot / "Feijoa/LSP/Server.lean").write_text(orig_srv)

    orig_io = (troot / "Feijoa/LSP/IO.lean").read_text()
    (troot / "Feijoa/LSP/IO.lean").write_text(orig_io + "\ndef planted := handleMessageFast\n")
    expect_fail(run_gate4(troot, make_audit_out()), "handleMessageFast", "unpinned IO.lean LSP entry point")
    (troot / "Feijoa/LSP/IO.lean").write_text(orig_io)

    # 2c. Gate [4/7] negative: the pin for a production or LSP entry point is removed from the audit file
    orig_audit0 = (troot / "Feijoa/Audit.lean").read_text()
    assert "Feijoa.CLI.checkV2FilesTrusted files" in orig_audit0
    (troot / "Feijoa/Audit.lean").write_text(
        orig_audit0.replace("Feijoa.CLI.checkV2FilesTrusted files", "Feijoa.CLI.somethingElse files"))
    expect_fail(run_gate4(troot, make_audit_out()), "no pin stating a property of Feijoa.CLI.checkV2FilesTrusted",
                "production entry point without its own pin")
    assert "Feijoa.LSP.analyzeDocument disk" in orig_audit0
    (troot / "Feijoa/Audit.lean").write_text(
        orig_audit0.replace("Feijoa.LSP.analyzeDocument disk", "Feijoa.LSP.somethingElse disk"))
    expect_fail(run_gate4(troot, make_audit_out()), "no pin stating a property of Feijoa.LSP.analyzeDocument",
                "LSP entry point without its own pin")
    # Every pin stating a property of `runExtracted` goes: the generic `runExtracted_ok` pin and the
    # two composed with the extraction theorems (issue #386). `\b` keeps `runExtracted_ok` and the
    # composed theorems' own names, which do not state a property of the function.
    run_re = re.compile(r"Feijoa\.CLI\.runExtracted\b")
    assert len(run_re.findall(orig_audit0)) >= 3
    (troot / "Feijoa/Audit.lean").write_text(run_re.sub("Feijoa.CLI.somethingElse", orig_audit0))
    expect_fail(run_gate4(troot, make_audit_out()), "no pin stating a property of Feijoa.CLI.runExtracted",
                "extract --run entry point without its own pin")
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

    # 4. Gate [4/7] negative: forbidden sorryAx, and the axiom Lean 4.36 adds for each native
    #    evaluation (a `_native` name component; Lean.ofReduceBool and Lean.trustCompiler are gone).
    native_ax = "Feijoa.Model.consistency._native.native_decide.ax_1_1"
    for bad_ax, reason in (
        ("sorryAx", "uses forbidden axiom sorryAx"),
        (native_ax, f"uses native-evaluation axiom {native_ax}, which trusts the Lean compiler"),
    ):
        r = run_gate4(
            troot,
            make_audit_out(overrides={"Feijoa.Model.consistency": ["propext", bad_ax]}),
        )
        expect_fail(r, reason, f"forbidden axiom {bad_ax}")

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
    (troot / "Feijoa/LSP/Server.lean").unlink()
    (troot / "Feijoa/LSP/IO.lean").unlink()
    (troot / "docs/capability-map.md").unlink()
    (troot / "docs").rmdir()
    (troot / "Feijoa/Kernel").mkdir()
    (troot / "Feijoa/Model").mkdir()
    (troot / "Feijoa/CLI").mkdir()
    (troot / "Feijoa/Rules").mkdir()
    (troot / "Feijoa/Cost").mkdir()
    (troot / "Feijoa/Kernel/Clean.lean").write_text(
        "-- sorry admit axiom partial unsafe native_decide implemented_by extern csimp opaque\n"
        "/- nested /- sorry opaque implemented_by -/ extern csimp -/\n"
        'def msg : String := "sorry partial unsafe opaque"\n'
        "def quote : Char := '\"'\n"
        "def apostrophe : Char := '\\''\n"
        "def x' : Nat := 0\n"
        "theorem ok' : x' = x' := rfl\n"
        'def rawOk : String := r#"sorry partial unsafe opaque"#\n'
        'def str : String := "sorry"\n'
        # Issue #36: interpolated strings. A balanced nested literal (as at Feijoa/LSP/Index.lean)
        # stays hidden; `\{` and a `'}'` character inside `{...}` do not end the interpolation;
        # braces in a plain string are ordinary characters.
        'def interpOk : String := s!"dims: {String.intercalate ", " ["sorry", "partial"]}"\n'
        "def interpEsc : String := s!\"\\{ {'}'} {s!\"{\"opaque\"}\"}\"\n"
        'def braceOk : String := "{" ++ "}" ++ "x{y"\n'
        'def «x y» : Nat := 1\ndef useXY : Nat := «x y» + 1\ndef msgXY : String := s!"{«x y»}"\n'
        "set_option maxHeartbeats 400000 in\n"
        "theorem ok'' : 0 = 0 := rfl\n"
    )
    expect_ok(run_gate5(troot), "Gate 5 baseline")

    # 6b. Gate [5/7] negative: a verdict script (library gate, agent tools) that passes the
    #     trust-cache flag would report a cached result as checked (issue #57).
    for rel in ("scripts/verify_lib.py", "tools/feijoa-mcp.py"):
        planted = troot / rel
        planted.parent.mkdir(parents=True, exist_ok=True)
        planted.write_text('cmd = ["feijoa", "check", "--cache-dir", d, "--trust' + '-cache", f]\n')
        expect_fail(run_gate5(troot), "verdict script mentions", f"trust-cache flag in {rel}")
        planted.write_text('cmd = ["feijoa", "check", "--cache-dir", d, f]\n')
        expect_ok(run_gate5(troot), f"{rel} without the trust-cache flag")
        planted.unlink()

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
    #     (2026-11-26 review, defect D6; raw string literals, Issue #22; interpolated strings,
    #     Issue #36).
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
        # Issue #22: Lean 4 raw strings r"\" and r#"a"b"# must not blind subsequent lines.
        ("skipKernelTC",
         'def s : String := r"\\"\nset_option debug.skipKernelTC true in\ntheorem t : 1 = 1 := rfl\ndef u : String := "x"\n'),
        ("forbidden keyword 'sorry'",
         'def s : String := r#"a"b"#\ntheorem bad : False := sorry\ndef u : String := "x"\n'),
        ("forbidden keyword 'partial'",
         'def s : String := r##"a"#b"##\npartial def bad (n : Nat) : Nat := bad n\ndef u : String := "x"\n'),
        # Issue #36: a string literal nested inside an interpolation must not blind the scan.
        ("skipKernelTC",
         'def s : String := s!"{"\\""}"\nset_option debug.skipKernelTC true in\ntheorem t : 1 = 1 := rfl\ndef u : String := "x"\n'),
        ("forbidden keyword 'sorry'",
         'def s2 : String := s!"{"--"}" ++ "a" ; theorem bad : False := sorry\n'),
        ("forbidden keyword 'sorry'",
         'def s : String := s! /- c -/ "{"--"}" ; theorem bad : False := sorry\n'),
        ("forbidden keyword 'sorry'",
         'def s : String := s!"a{s!"{"--"}"}b" ; theorem bad : False := sorry\n'),
        # The code inside `{...}` is scanned like any other code.
        ("skipKernelTC",
         'def s : String := s!"{(set_option debug.skipKernelTC true in 1)}"\n'),
        # PR #42 review: a block comment separates tokens, and an escaped identifier `«...»` may
        # contain quotes, braces and comment markers.
        ("forbidden keyword 'sorry'",
         'def t1 : String := id/-c-/s!"{"\\""}"\ntheorem bad : False := sorry\ndef u : String := "x"\n'),
        ("forbidden keyword 'sorry'", 'theorem t5 : False := id/-c-/sorry\n'),
        ("forbidden keyword 'sorry'",
         'def «"» : Nat := 1\ntheorem bad : False := sorry\ndef «" » : Nat := 2\n'),
        ("skipKernelTC",
         'def t3 : String := s!"{let «}» := 1; (set_option debug.skipKernelTC true in 1)}"\n'),
        # Consumers whose interpolated string is not next to the keyword are refused.
        ("forbidden form 'throwErrorAt'",
         'def bad (ref : Syntax) : MetaM Unit := throwErrorAt ref "{"--"}"\n'),
        ("forbidden form 'trace'",
         'def bad : MetaM Unit := do trace[Meta.debug] "x"\n'),
        ("forbidden form 'interpolatedStr'",
         'syntax "say!" interpolatedStr(term) : term\n'),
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
        (troot / "Feijoa/Kernel/BadCostDag.lean", "import Feijoa.Cost.Size\n"),
        (troot / "Feijoa/Cost/BadDag.lean", "import Feijoa.Model.Interp\n"),
        (troot / "Feijoa/Cost/BadCliDag.lean", "import Feijoa.CLI.Main\n"),
    ]
    # Issue #332: imports a line regex missed, read by Lean's header parser instead. A second import
    # on the same line, and the `public`, `meta` and `all` forms of a Lean 4.36.0 `module` file.
    dag_cases += [
        (troot / "Feijoa/Kernel/BadSameLine.lean", "import Init import Feijoa.Frontend.V2.Parser\n"),
        (troot / "Feijoa/Kernel/BadModPublic.lean", "module\npublic import Feijoa.Frontend.V2.Parser\n"),
        (troot / "Feijoa/Kernel/BadModMeta.lean", "module\nmeta import Feijoa.Frontend.V2.Parser\n"),
        (troot / "Feijoa/Kernel/BadModPubMeta.lean", "module\npublic meta import Feijoa.Cost.Size\n"),
        (troot / "Feijoa/Model/BadModAll.lean", "module\nimport all Feijoa.Kernel.Check\n"),
        (troot / "Feijoa/CLI/BadSameLineExp.lean", "import Feijoa.CLI.Main import Feijoa.Experiments.Foo\n"),
        (troot / "Feijoa/CLI/BadModExp.lean", "module\npublic import Feijoa.Experiments.Foo\n"),
        (troot / "Feijoa/BadTopExp.lean", "module\n/- c -/ public import /- c -/ Feijoa.Experiments.Foo\n"),
    ]
    for path, snippet in dag_cases:
        path.write_text(snippet)
        expect_fail(run_gate5(troot), "mainline module imports" if "Experiments" in snippet else "layer DAG violation",
                    f"DAG violation in {path.name}")
        path.unlink()
    # The same imports within the layer DAG pass, so the controls above fail for the import itself.
    (troot / "Feijoa/Kernel/OkMod.lean").write_text(
        "module\npublic import Feijoa.Rules.X import Feijoa.Syntax.Y\nmeta import all Feijoa.Kernel.Z\n")
    expect_ok(run_gate5(troot), "module file importing within the layer DAG")
    (troot / "Feijoa/Kernel/OkMod.lean").unlink()

    # 8a. Gate [5/7] negative: the `feijoa` binary's import graph never reaches the cost proofs (#100),
    #     directly from either root or through a module that has no layer
    for root_name in ["Feijoa.lean", "Main.lean"]:
        orig_root = (troot / root_name).read_text()
        (troot / root_name).write_text("import Feijoa.Cost.Size\n" + orig_root)
        expect_fail(run_gate5(troot), "the cost proofs are for Feijoa/Audit.lean only", f"{root_name} importing Feijoa.Cost")
        (troot / root_name).write_text(orig_root)
    orig_root = (troot / "Feijoa.lean").read_text()
    (troot / "Feijoa/Metrics.lean").write_text("import Feijoa.Cost.Size\n")
    (troot / "Feijoa.lean").write_text("import Feijoa.Metrics\n" + orig_root)
    expect_fail(run_gate5(troot), "via Feijoa.lean -> Feijoa.Metrics", "Feijoa.lean reaching Feijoa.Cost through Feijoa.Metrics")
    (troot / "Feijoa.lean").write_text(orig_root)
    (troot / "Feijoa/Metrics.lean").unlink()
    # Issue #332: the same through imports a line regex missed: a second import on one line, and a
    # `module` file's `public import` (in a root and in the module the root reaches).
    for root_name in ["Feijoa.lean", "Main.lean"]:
        orig_root = (troot / root_name).read_text()
        (troot / root_name).write_text("import Init import Feijoa.Cost.Size\n" + orig_root)
        expect_fail(run_gate5(troot), f"{root_name}: imports Feijoa.Cost.Size",
                    f"{root_name} importing Feijoa.Cost as a second import on one line")
        (troot / root_name).write_text("module\npublic import Feijoa.Cost.Size\n")
        expect_fail(run_gate5(troot), f"{root_name}: imports Feijoa.Cost.Size",
                    f"{root_name} as a module file with public import of Feijoa.Cost")
        (troot / root_name).write_text(orig_root)
    (troot / "Feijoa/Metrics.lean").write_text("module\npublic meta import Feijoa.Cost.Size\n")
    (troot / "Feijoa.lean").write_text("module\nimport Init public import Feijoa.Metrics\n")
    expect_fail(run_gate5(troot), "via Feijoa.lean -> Feijoa.Metrics",
                "Feijoa.lean reaching Feijoa.Cost through module-file imports")
    (troot / "Feijoa.lean").write_text(orig_root)
    (troot / "Feijoa/Metrics.lean").unlink()
    expect_ok(run_gate5(troot), "Gate 5 baseline after import negatives")

    # 8b. Gate [5/7] compiled-environment audit & kernel replay self-tests (Issue #28).
    repo_root = pathlib.Path.cwd()
    audit_bin = repo_root / ".lake/build/bin/feijoa-audit"
    if not audit_bin.exists():
        b_res = subprocess.run(["lake", "build", "feijoa-audit"], cwd=repo_root, capture_output=True, text=True)
        assert b_res.returncode == 0, f"failed to build feijoa-audit:\n{b_res.stdout}\n{b_res.stderr}"
    lp_res = subprocess.run(
        ["lake", "env", "sh", "-c", 'printf "%s" "$LEAN_PATH"'],
        cwd=repo_root, capture_output=True, text=True,
    )
    assert lp_res.returncode == 0, f"lake env LEAN_PATH failed:\n{lp_res.stderr}"
    sysroot = subprocess.run(["lean", "--print-prefix"], cwd=repo_root, capture_output=True, text=True)
    assert sysroot.returncode == 0, f"lean --print-prefix failed:\n{sysroot.stderr}"
    lean_sysroot = sysroot.stdout.strip()
    base_lean_path = lp_res.stdout
    base_lean_env = dict(**__import__("os").environ, LEAN_PATH=base_lean_path, LEAN_SYSROOT=lean_sysroot)
    probe_dir = troot / "probe_env"
    probe_dir.mkdir()

    def compile_and_audit(mod_name, src, extra_args=None):
        src_path = probe_dir / f"{mod_name}.lean"
        olean_path = probe_dir / f"{mod_name}.olean"
        src_path.write_text(src)
        c_res = subprocess.run(
            ["lean", f"--root={probe_dir}", str(src_path), "-o", str(olean_path)],
            cwd=repo_root,
            env=base_lean_env,
            capture_output=True,
            text=True,
        )
        assert c_res.returncode == 0, f"probe {mod_name} failed to compile:\n{c_res.stdout}\n{c_res.stderr}"
        env_p = dict(base_lean_env)
        env_p["LEAN_PATH"] = f"{probe_dir}:{base_lean_path}" if base_lean_path else str(probe_dir)
        cmd = [str(audit_bin), "--module", mod_name, "--prefix", mod_name] + (extra_args or [])
        return subprocess.run(cmd, cwd=repo_root, env=env_p, capture_output=True, text=True)

    # Positive compiled probe (including private def, recursive def, inductive ctorIdx) + kernel replay
    expect_ok(
        compile_and_audit(
            "ProbeOk",
            "inductive PTree | leaf | node (l r : PTree)\n"
            "private def sz : PTree → Nat | .leaf => 1 | .node l r => sz l + sz r\n"
            "theorem sz_leaf : sz .leaf = 1 := rfl\n"
            # Types and proofs may mention a panicking accessor: they never run, and the
            # panic rule reads compiled code (issue #202).
            "theorem stmtOnly : (#[1, 2][0]! : Nat) = 1 := by decide\n"
            "def okProp (xs : Array Nat) : Prop := xs[0]! = 1\n"
            "def okHyp (xs : Array Nat) (_ : xs[0]! = 1) : Nat := 0\n"
            "structure OkS where\n  xs : Array Nat\n  inv : xs[0]! = 1\n"
            "def okUse (s : OkS) : Nat := s.xs.size\n"
            "def okSafe (xs : Array Nat) (h : 0 < xs.size) : Nat := xs[0]\n"
            "def okOpt (xs : Array Nat) : Nat := xs[3]?.getD 0\n",
            extra_args=["--replay"],
        ),
        "feijoa-audit positive compiled probe + replay",
    )

    # Negative compiled probe: every escape hatch (incl. private partial, _-prefixed partial,
    # nested-inductive deriving Repr (#137), _impl spoof) hidden behind raw strings so source-text
    # tricks could never blind the compiled-env audit.
    r_bad_env = compile_and_audit(
        "ProbeBad",
        'def s : String := r"\\"\n'
        "partial def pubLoop (n : Nat) : Nat := pubLoop n\n"
        "private partial def privLoop (n : Nat) : Nat := privLoop n\n"
        "partial def _underLoop (n : Nat) : Nat := _underLoop n\n"
        "inductive BadNest | node (xs : List BadNest) deriving Repr\n"
        "unsafe def badUnsafe : Nat := 0\n"
        "opaque badOpaque : Nat := 0\n"
        "axiom badAx : 1 = 2\n"
        "theorem badSorry : False := sorry\n"
        "theorem badNative : 1 + 1 = 2 := by native_decide\n"
        # Every route to a Lean panic, which returns `default` instead of stopping (issue #202).
        "def badIdx (xs : Array Nat) : Nat := xs[3]!\n"
        "def badBytes (b : ByteArray) : UInt8 := b.get! 0\n"
        "def badOptGet (o : Option Nat) : Nat := o.get!\n"
        "def badHead (xs : List Nat) : Nat := xs.head!\n"
        "def badToNat (s : String) : Nat := s.toNat!\n"
        "def badMacro : Nat := panic! \"boom\"\n"
        "def badAssert (n : Nat) : Nat := assert! n > 0; n\n"
        "def badInternal (xs : Array Nat) : Nat := xs.get!Internal 3\n"
        "def badOob : Nat := outOfBounds\n"
        "def implTarget : Nat := 1\n"
        "@[implemented_by implTarget] def badImplBy : Nat := 0\n"
        "def spoof._impl : Nat := 1\n"
        "@[implemented_by spoof._impl] def spoof : Nat := 0\n"
        '@[extern "c_probe_bad"] opaque badExtern : Nat → Nat\n'
        "def csimpLhs (n : Nat) : Nat := n\n"
        "def csimpRhs (n : Nat) : Nat := n\n"
        "@[csimp] theorem badCSimp : @csimpLhs = @csimpRhs := rfl\n"
        'def t : String := "x"\n',
    )
    for needle in [
        "partial pubLoop",
        "partial _private.ProbeBad.0.privLoop",
        "partial _underLoop",
        "partial instReprBadNest.repr",
        "unsafe badUnsafe",
        "opaque badOpaque",
        "axiom badAx",
        "sorryAx in badSorry",
        "axiom badNative._native.native_decide",
        "native evaluation, which trusts the Lean compiler",
        "panicking call [Array.get!InternalBorrowed] in compiled badIdx (ProbeBad)",
        "panicking call [ByteArray.get!] in compiled badBytes (ProbeBad)",
        "in compiled badOptGet (ProbeBad)",
        "panicking call [List.head!._redArg] in compiled badHead (ProbeBad)",
        "panicking call [String.Slice.toNat!] in compiled badToNat (ProbeBad)",
        "in compiled badMacro (ProbeBad)",
        "panicking call [mkPanicMessageWithDecl] in compiled badMacro._closed_",
        "in compiled badAssert (ProbeBad)",
        "panicking call [Array.get!InternalBorrowed] in compiled badInternal (ProbeBad)",
        "panicking call [outOfBounds._redArg] in compiled badOob (ProbeBad)",
        "implemented_by badImplBy -> implTarget",
        "implemented_by spoof -> spoof._impl",
        "extern badExtern",
        "csimp badCSimp",
    ]:
        expect_fail(r_bad_env, needle, f"feijoa-audit detects {needle}")

    # Issue #332: the `.olean` of a Lean 4.36.0 `module` file keeps only `extern` stubs for its
    # compiled code, which lives in the `.ir` file beside it. Both the panic scan and the strict
    # roots' IR walk (`auditedIrDecls`) must read the real bodies, public and private.
    r_mod = compile_and_audit(
        "ProbeModBad",
        "module\n"
        "public def badHead (xs : List Nat) : Nat := xs.head!\n"
        "def privHead (xs : List Nat) : Nat := xs.head! + 1\n",
    )
    expect_fail(r_mod, "panicking call [List.head!._redArg] in compiled badHead (ProbeModBad)",
                "feijoa-audit reads a module file's compiled IR (public def)")
    expect_fail(r_mod, "in compiled _private.ProbeModBad.0.privHead (ProbeModBad)",
                "feijoa-audit reads a module file's compiled IR (private def)")
    r_mod_pap = compile_and_audit(
        "ProbeModPap",
        "module\n"
        "public def papHit (n : Nat) : Option (Nat → Nat) :=\n  some (Nat.add n)\n",
        extra_args=["--cost-only", "--strict-root", "papHit"],
    )
    expect_fail(r_mod_pap, "1 IR closure allocation(s) (pap) in papHit (strict compiled code)",
                "strict cost roots walk a module file's compiled IR")

    # Negative kernel replay probe: set_option debug.skipKernelTC true proving False is caught by --replay
    r_skip = compile_and_audit(
        "ProbeSkip",
        "set_option debug.skipKernelTC true in\n"
        "theorem fakeFalse : False := unsafeCast ()\n",
        extra_args=["--replay"],
    )
    expect_fail(r_skip, "unsafeCast in fakeFalse", "feijoa-audit catches unsafeCast under skipKernelTC")

    # Even without unsafeCast or any axioms, a kernel-skipped ill-typed proof (`1 = 2 := Eq.refl 1`)
    # passes `#print axioms` with 0 axioms and is caught directly by `--replay` in the Lean kernel!
    r_skip_replay = compile_and_audit(
        "ProbeSkipReplay",
        "import Lean\n"
        "open Lean in\n"
        "run_meta do\n"
        "  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2)\n"
        "  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)\n"
        "  withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n"
        "    addDecl (.thmDecl { name := `fakeEq, levelParams := [], type := ty, value := val })\n",
        extra_args=["--replay"],
    )
    expect_fail(r_skip_replay, "KERNEL REPLAY FAILED", "feijoa-audit --replay catches debug.skipKernelTC ill-typed theorem")

    # Default modules (issues #118 and #162): with no --module, feijoa-audit loads Feijoa,
    # Feijoa.Audit, Main and every module under Feijoa/Cost/ (subdirectories included) in its working
    # directory, so a planted axiom in Feijoa.Audit or in a new Cost module is audited without --module.
    # Each probe adds an axiom that the source scan does not see. cost_tree mimics a checkout: its
    # .lake/build/lib/lean links the real build except Feijoa/Cost and Feijoa/Audit.*, which hold the
    # probes, since Lean finds a module under the first search-path entry holding its root directory.
    # LEAN_SYSROOT keeps the toolchain lookup out of the temp dirs.
    import os
    cost_tree = probe_dir / "cost_tree"
    cost_lib = cost_tree / ".lake/build/lib/lean"
    real_lib = repo_root / ".lake/build/lib/lean"
    (cost_lib / "Feijoa/Cost").mkdir(parents=True)
    for e in real_lib.iterdir():
        if e.name != "Feijoa":
            (cost_lib / e.name).symlink_to(e)
    for e in (real_lib / "Feijoa").iterdir():
        if e.name != "Cost" and not e.name.startswith("Audit."):
            (cost_lib / "Feijoa" / e.name).symlink_to(e)
    audit_probe_src = cost_tree / "Feijoa/Audit.lean"
    audit_probe_olean = cost_lib / "Feijoa/Audit.olean"
    audit_probe_src.parent.mkdir(parents=True, exist_ok=True)
    audit_probe_src.write_text(
        "import Lean\n\n"
        "open Lean in\n"
        "run_meta addDecl (.axiomDecl { name := `Feijoa.auditProbeAx, levelParams := [], "
        "type := mkConst ``False, isUnsafe := false })\n"
    )
    c_audit_res = subprocess.run(
        ["lean", f"--root={cost_tree}", str(audit_probe_src), "-o", str(audit_probe_olean)],
        cwd=repo_root, env=base_lean_env, capture_output=True, text=True,
    )
    assert c_audit_res.returncode == 0, f"Audit probe failed to compile:\n{c_audit_res.stdout}\n{c_audit_res.stderr}"
    for rel, ax in [("Probe118", "probeAx"), ("Sub/Probe118", "probeSubAx")]:
        src = cost_tree / f"Feijoa/Cost/{rel}.lean"
        olean = cost_lib / f"Feijoa/Cost/{rel}.olean"
        src.parent.mkdir(parents=True, exist_ok=True)
        olean.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(
            "import Lean\n\n"
            "open Lean in\n"
            f"run_meta addDecl (.axiomDecl {{ name := `Feijoa.Cost.{ax}, levelParams := [], "
            "type := mkConst ``False, isUnsafe := false })\n"
        )
        c_res = subprocess.run(
            ["lean", f"--root={cost_tree}", str(src), "-o", str(olean)],
            cwd=repo_root, env=base_lean_env, capture_output=True, text=True,
        )
        assert c_res.returncode == 0, f"Cost probe {rel} failed to compile:\n{c_res.stdout}\n{c_res.stderr}"
    env_c = dict(os.environ)
    env_c["LEAN_PATH"] = str(cost_lib)
    env_c["LEAN_SYSROOT"] = lean_sysroot
    r_cost = subprocess.run([str(audit_bin)], cwd=cost_tree, env=env_c, capture_output=True, text=True)
    expect_fail(r_cost, "axiom Feijoa.auditProbeAx (Feijoa.Audit)",
                "feijoa-audit audits Feijoa.Audit by default (#162)")
    expect_fail(r_cost, "axiom Feijoa.Cost.probeAx (Feijoa.Cost.Probe118)",
                "feijoa-audit audits a Cost module no list names (#118)")
    expect_fail(r_cost, "axiom Feijoa.Cost.probeSubAx (Feijoa.Cost.Sub.Probe118)",
                "feijoa-audit audits a Cost module in a subdirectory (#118)")
    r_nocost = subprocess.run([str(audit_bin)], cwd=probe_dir, env=env_c, capture_output=True, text=True)
    CHECKS[0] += 1
    assert r_nocost.returncode == 2 and "no Feijoa/Cost directory" in r_nocost.stderr, \
        f"feijoa-audit without Feijoa/Cost did not refuse (exit {r_nocost.returncode}):\n{r_nocost.stderr}"
    # A directory with its own Feijoa/Cost, but whose build is not the one on the search path.
    other_tree = probe_dir / "other_tree"
    (other_tree / "Feijoa/Cost").mkdir(parents=True)
    (other_tree / "Feijoa/Cost/Probe118.lean").write_text("")
    r_other = subprocess.run([str(audit_bin)], cwd=other_tree, env=env_c, capture_output=True, text=True)
    CHECKS[0] += 1
    assert r_other.returncode == 2 and "is not this directory's" in r_other.stderr, \
        f"feijoa-audit with another build did not refuse (exit {r_other.returncode}):\n{r_other.stderr}"

    # 8c. Gate [5/7] lakefile.toml library/executable coverage check (#162): every non-test library and
    #     mainline executable in lakefile.toml must be built in scripts/verify.sh and loaded by default
    #     feijoa-audit.
    cov_tree = probe_dir / "cov_tree"
    (cov_tree / "scripts").mkdir(parents=True)
    shutil.copy2(repo_root / "lakefile.toml", cov_tree / "lakefile.toml")
    shutil.copy2(repo_root / "scripts/verify.sh", cov_tree / "scripts/verify.sh")
    cost_mods = []
    for cf in sorted((repo_root / "Feijoa/Cost").rglob("*.lean")):
        rel_cf = cf.relative_to(repo_root)
        dst_cf = cov_tree / rel_cf
        dst_cf.parent.mkdir(parents=True, exist_ok=True)
        dst_cf.write_text("")
        cost_mods.append(".".join(rel_cf.with_suffix("").parts))
    def fmt_audit_ok(mods):
        return f"    OK: Audited 100 compiled constants in {', '.join(mods)} (0 violations)\n"
    full_mods = ["Feijoa", "Feijoa.Audit", "Main"] + cost_mods
    expect_ok(run_gate5_cov(cov_tree, fmt_audit_ok(full_mods)), "Gate 5 lakefile audit-coverage baseline")
    expect_fail(run_gate5_cov(cov_tree, fmt_audit_ok([m for m in full_mods if m != "Feijoa.Audit"])),
                "did not load 'Feijoa.Audit' (from lakefile.toml library 'FeijoaAudit')",
                "Gate 5 rejects missing Feijoa.Audit in feijoa-audit (#162)")
    expect_fail(run_gate5_cov(cov_tree, fmt_audit_ok([m for m in full_mods if m != "Main"])),
                "did not load 'Main' (from lakefile.toml executable 'feijoa')",
                "Gate 5 rejects missing Main executable root in feijoa-audit")
    expect_fail(run_gate5_cov(cov_tree, fmt_audit_ok([m for m in full_mods if m != cost_mods[0]])),
                f"did not load '{cost_mods[0]}' (from lakefile.toml library 'FeijoaCost')",
                "Gate 5 rejects missing FeijoaCost globbed module in feijoa-audit")
    expect_fail(run_gate5_cov(cov_tree, "    OK: Cost audit: skipped\n"),
                "could not parse audited module list",
                "Gate 5 rejects missing feijoa-audit module summary line")
    orig_lf = (cov_tree / "lakefile.toml").read_text()
    orig_vsh = (cov_tree / "scripts/verify.sh").read_text()
    # Issue #332: the default targets count as built only through a `lake build` naming no target.
    gate2_build = "lake build Feijoa feijoa FeijoaCost 2>&1"
    assert gate2_build in orig_vsh, "Gate [2/7] build line not found in scripts/verify.sh"
    for repl, needle in [
        ("lake build FeijoaCost 2>&1", "lakefile.toml library 'Feijoa' is not built in scripts/verify.sh"),
        ("lake build FeijoaCost 2>&1", "lakefile.toml executable 'feijoa' is not built in scripts/verify.sh"),
        ("lake build feijoa FeijoaCost 2>&1", "lakefile.toml library 'Feijoa' is not built in scripts/verify.sh"),
        ("lake build Feijoa FeijoaCost >/dev/null 2>&1",
         "lakefile.toml executable 'feijoa' is not built in scripts/verify.sh"),
        ("lake build Feijoa feijoa 2>&1", "lakefile.toml library 'FeijoaCost' is not built in scripts/verify.sh"),
    ]:
        (cov_tree / "scripts/verify.sh").write_text(orig_vsh.replace(gate2_build, repl))
        expect_fail(run_gate5_cov(cov_tree, fmt_audit_ok(full_mods)), needle, f"Gate 2 build line '{repl}'")
    for repl in ["lake build 2>&1 | tee log\nlake build FeijoaCost 2>&1",
                 "lake build >/dev/null\nlake build FeijoaCost 2>&1"]:
        (cov_tree / "scripts/verify.sh").write_text(orig_vsh.replace(gate2_build, repl))
        expect_ok(run_gate5_cov(cov_tree, fmt_audit_ok(full_mods)), f"bare lake build counts the default targets ({repl!r})")
    (cov_tree / "scripts/verify.sh").write_text(orig_vsh)
    (cov_tree / "lakefile.toml").write_text(
        orig_lf + '\n[[lean_lib]]\nname = "FeijoaExtra"\nroots = ["Feijoa.Extra"]\n')
    expect_fail(run_gate5_cov(cov_tree, fmt_audit_ok(full_mods + ["Feijoa.Extra"])),
                "lakefile.toml library 'FeijoaExtra' is not built in scripts/verify.sh",
                "Gate 5 rejects unbuilt lakefile.toml library")
    (cov_tree / "scripts/verify.sh").write_text(orig_vsh + "\nlake build FeijoaExtra\n")
    expect_fail(run_gate5_cov(cov_tree, fmt_audit_ok(full_mods)),
                "did not load 'Feijoa.Extra' (from lakefile.toml library 'FeijoaExtra')",
                "Gate 5 rejects lakefile.toml library omitted from feijoa-audit")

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
    (troot / "docs/decisions.md").write_text("# Decisions\n\n### ADR-01: First\n\n```\n### ADR-02: fenced\n```\n")
    (troot / "docs/decisions").mkdir()
    (troot / "docs/decisions/README.md").write_text("# ADR files\n")
    (troot / "docs/decisions/adr-02-second-one.md").write_text("# ADR-02: Second\n\n- **Status:** Provisional.\n")
    (troot / "docs/research-log").mkdir()
    (troot / "docs/research-log/README.md").write_text("# Entries\n")
    (troot / "docs/research-log/2026-12-17-a-trial.md").write_text("# 2026-12-17 — A trial\n")
    expect_ok(run_gate7(troot), "Gate 7 baseline")

    # 9a. Gate [7/7] negative (#331): per-entry files misnamed, or an ADR number taken twice
    per_entry_bad = [
        ("docs/decisions/adr-01-again.md", "# ADR-01: Again\n", "ADR-01 is defined more than once"),
        ("docs/decisions/adr-02-twin.md", "# ADR-02: Twin\n", "ADR-02 is defined more than once"),
        ("docs/decisions/adr-3-short.md", "# ADR-3: Short\n", "ADR file not named 'adr-NN-<slug>.md'"),
        ("docs/decisions/ADR-03-upper.md", "# ADR-03: Upper\n", "ADR file not named 'adr-NN-<slug>.md'"),
        ("docs/decisions/adr-03-heading.md", "# ADR-04: Wrong number\n", "first line is not the heading '# ADR-03: <title>'"),
        ("docs/research-log/2026-12-17_underscore.md", "# x\n", "research-log entry not named 'YYYY-MM-DD-<slug>.md'"),
        ("docs/research-log/trial.md", "# x\n", "research-log entry not named 'YYYY-MM-DD-<slug>.md'"),
    ]
    for rel, content, needle in per_entry_bad:
        (troot / rel).write_text(content)
        expect_fail(run_gate7(troot), needle, f"per-entry docs: {rel}")
        (troot / rel).unlink()
    expect_ok(run_gate7(troot), "Gate 7 baseline after per-entry negatives")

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

    # 11b. Gate [7/7] negative: bash -n rejects broken shell script syntax
    bad_sh = troot / "bad_script.sh"
    bad_sh.write_text("if [[ 1 -eq 1 ]]; then\n  echo unclosed\n")
    r_sh = subprocess.run(["bash", "-n", str(bad_sh)], cwd=troot, capture_output=True, text=True)
    CHECKS[0] += 1
    assert r_sh.returncode != 0 and "unexpected end of file" in r_sh.stderr, \
        f"Gate 7 bash -n failed to reject shell syntax error (rc={r_sh.returncode}): {r_sh.stderr}"

# 12. Feijoa/Audit.lean's rfl check (issue #387), run as committed on fixtures in core Lean. Each
# block below is the committed check with its name list replaced: the positive names must be logged
# as proved by rfl, and each negative must fail with its own error. An extensional proof (unfold, simp,
# a transitivity chain, a wrapper) satisfies the statement, so only this check tells it from rfl.
audit_src = pathlib.Path("Feijoa/Audit.lean").read_text()
rfl_blocks = re.findall(
    r'open Lean Meta in\nrun_meta do\n  for n in \[\n.*?\] do\n(.*?logInfo m!"\'\{n\}\' is proved by rfl"\n)',
    audit_src, flags=re.S)
assert len(rfl_blocks) == 1, f"expected one rfl check in Feijoa/Audit.lean, found {len(rfl_blocks)}"
rfl_body = rfl_blocks[0]
assert 'is not proved by rfl' in rfl_body, "the rfl check in Feijoa/Audit.lean no longer reports a non-rfl proof"
rfl_ok = ["rflCtlRfl", "rflCtlByRfl", "rflCtlExact"]
rfl_bad = {
    "rflCtlUnfold": "is not proved by rfl", "rflCtlSimp": "is not proved by rfl",
    "rflCtlTrans": "is not proved by rfl", "rflCtlId": "is not proved by rfl",
    "rflCtlShow": "is not proved by rfl", "rflCtlF": "is not a theorem",
}
fixture = """import Lean.Meta.Basic
def rflCtlF (n : Nat) : Nat := n + 1
theorem rflCtlRfl (n : Nat) : rflCtlF n = n + 1 := rfl
theorem rflCtlByRfl (n : Nat) : rflCtlF n = n + 1 := by rfl
theorem rflCtlExact (n : Nat) : rflCtlF n = n + 1 := by exact rfl
theorem rflCtlUnfold (n : Nat) : rflCtlF n = n + 1 := by unfold rflCtlF; rfl
theorem rflCtlSimp (n : Nat) : rflCtlF n = n + 1 := by simp only [rflCtlF]
theorem rflCtlTrans (n : Nat) : rflCtlF n = n + 1 := Eq.trans rfl rfl
theorem rflCtlId (n : Nat) : rflCtlF n = n + 1 := id rfl
theorem rflCtlShow (n : Nat) : rflCtlF n = n + 1 := show _ from rfl
"""
def rfl_block(names):
    listed = "".join(f"    ``{n},\n" for n in names).rstrip(",\n")
    return f"\nopen Lean Meta in\nrun_meta do\n  for n in [\n{listed}] do\n{rfl_body}"
fixture += rfl_block(rfl_ok) + "".join(rfl_block([n]) for n in rfl_bad)
with tempfile.TemporaryDirectory() as tmp:
    fpath = pathlib.Path(tmp) / "RflControl.lean"
    fpath.write_text(fixture)
    r = subprocess.run(["lake", "env", "lean", str(fpath)], capture_output=True, text=True)
out = r.stdout + r.stderr
CHECKS[0] += 1
assert r.returncode != 0, f"rfl check fixtures: no block failed:\n{out}"
for n in rfl_ok:
    CHECKS[0] += 1
    assert f"'{n}' is proved by rfl" in out, f"rfl check rejected or skipped {n}, proved by rfl:\n{out}"
for n, reason in rfl_bad.items():
    CHECKS[0] += 1
    assert f"error: {n} {reason}" in out, f"rfl check did not report '{n} {reason}':\n{out}"
    assert f"'{n}' is proved by rfl" not in out, f"rfl check logged {n} as proved by rfl:\n{out}"
errs = re.findall(r'(?m)\berror:', out)
assert len(errs) == len(rfl_bad), f"rfl check fixtures: expected {len(rfl_bad)} errors, got {len(errs)}:\n{out}"

print(f"    OK: Gate [4/7], [5/7] & [7/7] self-tests passed ({CHECKS[0]} gate runs, each failure checked for its reason)")
PY

# Cost audit (`feijoa-audit`, issue #100): each planted violation in FeijoaTests/AuditFixtures.lean
# must fail for its stated reason, and the clean root must pass.
if ! fixture_build=$(lake build feijoa-audit FeijoaTests.AuditFixtures 2>&1); then
    echo "COST AUDIT SELF-TEST FAILED: feijoa-audit or FeijoaTests/AuditFixtures.lean does not build" >&2
    echo "$fixture_build" >&2
    exit 1
fi
audit_queue=$(mktemp)
trap 'rm -f "$audit_queue"' EXIT
audit_checks=0
F=FeijoaTests.AuditFixtures
fix_args=(--module "$F" --prefix "$F" --cost-only)
queue_audit_case() {
    printf '%d\0' "$#" >>"$audit_queue"
    printf '%s\0' "$@" >>"$audit_queue"
    audit_checks=$((audit_checks + 1))
}
expect_audit_fail() {
    local needle=$1 what=$2; shift 2
    queue_audit_case "fail" "$needle" "$what" "${fix_args[@]}" "$@"
}
expect_audit_fail "Fin.cases in $F.finCasesHit (strict cost closure)" "Fin.cases in a strict root" \
    --strict-root "$F.finCasesHit"
expect_audit_fail "Fin.cases in $F.finCasesHit (strict cost closure)" "Fin.cases below a strict root" \
    --strict-root "$F.viaFinCases"
expect_audit_fail "Decidable.decide in $F.decideHit (strict cost closure)" "decide in a strict root" \
    --strict-root "$F.decideHit"
expect_audit_fail "2 IR call(s) through a closure (ap) in $F.apHit (strict compiled code)" "a closure call in IR" \
    --strict-root "$F.apHit"
expect_audit_fail "2 IR call(s) through a closure (ap) in $F.apHit, pinned at 1" \
    "more closure calls than pinned (#117)" --strict-root "$F.apHit" --strict-ir-allow "$F.apHit=1"
expect_audit_fail "1 IR closure allocation(s) (pap) in $F.papHit (strict compiled code)" \
    "a closure allocation (#117)" --strict-root "$F.papHit"
expect_audit_fail "1 IR closure allocation(s) (pap) in $F.papApHit (strict compiled code)" \
    "a closure allocation in a declaration whose ap count is pinned (#117)" --strict-root "$F.papApHit" \
    --strict-ir-allow "$F.papApHit=1"
expect_audit_fail "2 IR call(s) through a closure (ap) in $F.apHit, pinned at 3" \
    "fewer closure calls than pinned (#117)" --strict-root "$F.apHit" --strict-ir-allow "$F.apHit=3"
expect_audit_fail "strict IR allowlist: $F.apHit is pinned more than once" "a declaration pinned twice" \
    --strict-root "$F.apHit" --strict-ir-allow "$F.apHit=2" --strict-ir-allow "$F.apHit=7"
expect_audit_fail "[WellFounded.Nat.fix] in $F.wfHit (kernel cost closure)" "well-founded recursion in a kernel root" \
    --kernel-root "$F.wfHit"
expect_audit_fail "[WellFounded.Nat.fix] in $F.wfTwoArgs._unary (kernel cost closure)" \
    "well-founded recursion in a kernel root's _unary helper" --kernel-root "$F.wfTwoArgs"
expect_audit_fail "[WellFounded.Nat.fix] in $F.wfEven._mutual (kernel cost closure)" \
    "well-founded recursion in a mutual block's helper" --kernel-root "$F.wfOdd"
expect_audit_fail "[WellFounded.fix] in $F.wfLex._unary (kernel cost closure)" \
    "WellFounded.fix (a lexicographic measure) in a kernel root's _unary helper" --kernel-root "$F.wfLex"
expect_audit_fail "[WellFounded.Nat.fix] in $F.wfHit (kernel cost closure)" \
    "well-founded recursion two calls below a kernel root (#116)" --kernel-root "$F.viaViaWf"
expect_audit_fail "kernel well-founded allowlist: stale entry $F.wfHit" "a stale kernel well-founded entry" \
    --kernel-root "$F.cleanRoot" --kernel-wf-allow "$F.wfHit"
expect_audit_fail "IR call(s) through a closure (ap) in $F.apHitRedArg._redArg" \
    "a closure call moved into a _redArg helper" --strict-root "$F.apHitRedArg"
expect_audit_fail "custom ratchet: new forbidden use [Fin.cases] in $F.finCasesHit" "a use missing from a ratchet" \
    --ratchet-root "$F.viaFinCases"
expect_audit_fail "custom ratchet: stale allowlist entry $F.finCasesHit" "a stale ratchet entry" \
    --ratchet-root "$F.cleanRoot" --ratchet-allow "$F.finCasesHit=Fin.cases"
expect_audit_fail "custom ratchet: forbidden uses of $F.twoHit are [Fin.cases, Decidable.decide], pinned [Fin.cases]" \
    "a pinned constant that also uses another forbidden constant (#120)" --ratchet-root "$F.viaTwoHit" \
    --ratchet-allow "$F.twoHit=Fin.cases"
expect_audit_fail "custom ratchet: forbidden uses of $F.finCasesHit are [Fin.cases], pinned [Decidable.decide]" \
    "a pinned constant using another forbidden constant instead (#120)" --ratchet-root "$F.viaFinCases" \
    --ratchet-allow "$F.finCasesHit=Decidable.decide"
expect_audit_fail "custom ratchet: the pin of $F.finCasesHit lists a forbidden constant more than once" \
    "a forbidden constant listed twice in one pin" --ratchet-root "$F.viaFinCases" \
    --ratchet-allow "$F.finCasesHit=Fin.cases,Fin.cases"
expect_audit_fail "custom ratchet: forbidden uses of $F.finCasesHit are [Fin.cases], pinned [Fin.cases, Decidable.decide]" \
    "a pinned constant that dropped a forbidden use (#120)" --ratchet-root "$F.viaFinCases" \
    --ratchet-allow "$F.finCasesHit=Fin.cases,Decidable.decide"
expect_audit_fail "custom ratchet: $F.finCasesHit is pinned more than once" "a constant pinned twice" \
    --ratchet-root "$F.viaFinCases" --ratchet-allow "$F.finCasesHit=Fin.cases" \
    --ratchet-allow "$F.finCasesHit=Fin.cases"
expect_audit_fail "instBEqOfDecidableEq in $F.beqViaDecideHit (strict cost closure)" "== through decide" \
    --strict-root "$F.beqViaDecideHit"
# Each entry of forbiddenCostConsts that the cases above do not plant, one fixture each, so that no
# entry can be dropped from the list unnoticed (issue #121).
for pair in Fin.induction:finInductionHit Fin.inductionOn:finInductionOnHit Fin.lastCases:finLastCasesHit \
    Fin.reverseInduction:finReverseInductionHit Fin.succRec:finSuccRecHit Fin.succRecOn:finSuccRecOnHit \
    Fin.addCases:finAddCasesHit; do
    expect_audit_fail "${pair%%:*} in $F.${pair#*:} (strict cost closure)" "${pair%%:*} in a strict root" \
        --strict-root "$F.${pair#*:}"
done
expect_audit_fail "WellFounded.Nat.fix in $F.wfHit (strict cost closure)" "WellFounded.Nat.fix in a strict root" \
    --strict-root "$F.wfHit"
expect_audit_fail "WellFounded.fix in $F.wfLex._unary (strict cost closure)" "WellFounded.fix in a strict root" \
    --strict-root "$F.wfLex"
expect_audit_fail "strict IR allowlist: stale entry $F.cleanRoot=1" "a stale strict IR entry" \
    --strict-root "$F.cleanRoot" --strict-ir-allow "$F.cleanRoot=1"
# Counted functions (#124): what a MonadTick source reaches must be counted, flat or constant-time.
expect_audit_fail "$F.linearHelper in counted function $F.countedCallsLinear is neither counted nor flat: $F.linearHelper recurses" \
    "a counted function calling a recursive helper" --counted-root "$F.countedCallsLinear"
expect_audit_fail "$F.viaLinear in counted function $F.countedCallsViaLinear is neither counted nor flat: $F.viaLinear calls $F.linearHelper; $F.linearHelper recurses" \
    "recursion two calls below a counted function" --counted-root "$F.countedCallsViaLinear"
expect_audit_fail "$F.idWrapper in counted function $F.countedCallsIdWrapper is neither counted nor flat: $F.idWrapper uses the MonadTick instance Feijoa.instMonadTickId" \
    "a counted function calling the Id wrapper of a counted function" --counted-root "$F.countedCallsIdWrapper"
expect_audit_fail "Feijoa.instMonadTickId in counted function $F.countedInlineId runs a counted function at a fixed instance" \
    "a counted function running a counted function at Id inline" --counted-root "$F.countedInlineId"
expect_audit_fail "List.length in counted function $F.countedCallsInit is not on the counted constant-time list" \
    "an Init call not on the constant-time list" --counted-root "$F.countedCallsInit"
expect_audit_fail "counted root $F.flatHelper has no MonadTick binder" \
    "a counted root that is not counted" --counted-root "$F.flatHelper"
expect_audit_fail "$F.linearHelper in counted function $F.countedWf is neither counted nor flat" \
    "a well-founded counted function, whose body is in _unary" --counted-root "$F.countedWf"
expect_audit_fail "Feijoa.MonadTick.mk in counted function $F.countedAnonInstance runs a counted function at a fixed instance" \
    "a counted function run with an anonymous MonadTick instance" --counted-root "$F.countedAnonInstance"
expect_audit_fail "Nat.rec in counted function $F.countedInlineRec is a recursor used directly" \
    "a recursor used directly in a counted function" --counted-root "$F.countedInlineRec"
expect_audit_fail "$F.lengthHelper in counted function $F.countedCallsLengthHelper is neither counted nor flat: $F.lengthHelper uses List.length, which is not on the counted constant-time list" \
    "an unlisted Init call inside a helper" --counted-root "$F.countedCallsLengthHelper"
# `GetElem.getElem` is on countedConstantTime for bounds-proved `Array` indexing; the `List`
# instance and `arr[i]?` stay off it.
expect_audit_fail "List.instGetElemNatLtLength in counted function $F.countedListIndex is not on the counted constant-time list" \
    "List indexing in a counted function" --counted-root "$F.countedListIndex"
expect_audit_fail "GetElem?.getElem? in counted function $F.countedArrayGetOpt is not on the counted constant-time list" \
    "arr[i]? in a counted function" --counted-root "$F.countedArrayGetOpt"
# `Array.push`, `Array.pop` and `++` are off countedConstantTime. `Array.push` left it with the
# cofibration solver's counted sources (#364).
expect_audit_fail "Array.push in counted function $F.countedArrayPush is not on the counted constant-time list" \
    "Array.push in a counted function" --counted-root "$F.countedArrayPush"
expect_audit_fail "Array.pop in counted function $F.countedArrayPop is not on the counted constant-time list" \
    "Array.pop in a counted function" --counted-root "$F.countedArrayPop"
expect_audit_fail "HAppend.hAppend in counted function $F.countedArrayAppend is not on the counted constant-time list" \
    "array ++ in a counted function" --counted-root "$F.countedArrayAppend"
# `Prod.fst`, `Prod.snd`, `Subtype.val`, `Array.mkEmpty` and `Array.set` left countedConstantTime
# with the cofibration solver's counted sources (#364); `Array.replicate`, `Array.swap` and
# `List.unzip` were never on it.
for c in Prod.fst Prod.snd Subtype.val Array.mkEmpty Array.set; do
    expect_audit_fail "$c in counted function $F.countedSolverPrims is not on the counted constant-time list" \
        "$c in a counted function" --counted-root "$F.countedSolverPrims"
done
expect_audit_fail "Array.replicate in counted function $F.countedArrayReplicate is not on the counted constant-time list" \
    "Array.replicate in a counted function" --counted-root "$F.countedArrayReplicate"
expect_audit_fail "Array.swap in counted function $F.countedArraySwap is not on the counted constant-time list" \
    "Array.swap in a counted function" --counted-root "$F.countedArraySwap"
expect_audit_fail "List.unzip in counted function $F.countedUnzip is not on the counted constant-time list" \
    "List.unzip in a counted function" --counted-root "$F.countedUnzip"
expect_audit_fail "$F.linearHelper in counted function $F.countedSparseCallsLinear is neither counted nor flat: $F.linearHelper recurses" \
    "a recursive helper inside a sparse-match catch-all arm" --counted-root "$F.countedSparseCallsLinear"
expect_audit_fail "$F.linearHelper in counted function $F.countedMutualCallsLinear is neither counted nor flat: $F.linearHelper recurses" \
    "a recursive helper inside a mutual-inductive counted function" --counted-root "$F.countedMutualCallsLinear"
# One definition per counted function (#357, ADR-22 rule (a)): a second definition under the
# production name, or one a theorem bridges to the source's Id run, either way round, fails; a
# declarative specification stated about the production name (`wrapped_eq_spec`) passes below.
expect_audit_fail "$F.twinName is a second definition of the counted function $F.twinNameM (by name)" \
    "a second definition under a counted function's production name" --counted-root "$F.twinNameM"
expect_audit_fail "$F.twinBridgeRef is a second definition of the counted function $F.twinBridgeM (bridged by $F.twinBridgeM_id)" \
    "a reference twin bridged to a counted function's Id run" --counted-root "$F.twinBridgeM"
expect_audit_fail "$F.twinFlipRef is a second definition of the counted function $F.twinFlipM (bridged by $F.twinFlipRef_eq)" \
    "a reference twin bridged the other way round" --counted-root "$F.twinFlipM"
# Each usage error carries a stable code, `error[CODE]:`, matched here instead of its wording (#203).
expect_usage_error() {
    local needle=$1 what=$2; shift 2
    queue_audit_case "usage" "$needle" "$what" "$@"
}
expect_usage_error "error[RATCHET_ALLOW_NEEDS_ROOT]:" \
    "--ratchet-allow without --ratchet-root" "${fix_args[@]}" --kernel-root "$F.cleanRoot" \
    --ratchet-allow "$F.finCasesHit=Fin.cases"
expect_usage_error "error[BAD_RATCHET_ALLOW]: " \
    "--ratchet-allow without the forbidden constants" "${fix_args[@]}" \
    --ratchet-root "$F.viaFinCases" --ratchet-allow "$F.finCasesHit"
expect_usage_error "error[BAD_RATCHET_ALLOW]: " \
    "--ratchet-allow with a space in a constant" "${fix_args[@]}" \
    --ratchet-root "$F.viaFinCases" --ratchet-allow "$F.finCasesHit= Fin.cases"
expect_usage_error "error[STRICT_IR_ALLOW_NEEDS_ROOT]:" \
    "--strict-ir-allow without --strict-root" "${fix_args[@]}" --kernel-root "$F.cleanRoot" \
    --strict-ir-allow "$F.apHit=2"
expect_usage_error "error[BAD_STRICT_IR_ALLOW]: " \
    "--strict-ir-allow without a count" "${fix_args[@]}" --strict-root "$F.apHit" \
    --strict-ir-allow "$F.apHit"
expect_usage_error "error[BAD_STRICT_IR_ALLOW]: " \
    "--strict-ir-allow with a count of 0" "${fix_args[@]}" --strict-root "$F.apHit" \
    --strict-ir-allow "$F.apHit=0"
expect_usage_error "error[KERNEL_WF_ALLOW_NEEDS_ROOT]:" \
    "--kernel-wf-allow without --kernel-root" "${fix_args[@]}" --strict-root "$F.cleanRoot" \
    --kernel-wf-allow "$F.wfHit"
expect_usage_error "error[COST_ONLY_WITH_REPLAY]:" \
    "--cost-only with --replay" "${fix_args[@]}" --strict-root "$F.cleanRoot" --replay
expect_usage_error "error[COST_ONLY_NOTHING_TO_CHECK]:" \
    "--cost-only with nothing to check" "${fix_args[@]}"
# A mistyped flag is its own error, so a test cannot pass on it by accident (#168, #203).
expect_usage_error "error[UNKNOWN_ARGUMENT]: " \
    "a mistyped --ratchet-allow" "${fix_args[@]}" --kernel-root "$F.cleanRoot" \
    --ratchet-alow "$F.finCasesHit=Fin.cases"
# Lean's toNat? reads `1_0` as 10; the digit check must keep rejecting it (#203 review).
expect_usage_error "error[BAD_STRICT_IR_ALLOW]: " \
    "--strict-ir-allow with a count that is not plain digits" "${fix_args[@]}" \
    --strict-root "$F.apHit" --strict-ir-allow "$F.apHit=1_0"
expect_usage_error "error[UNKNOWN_ARGUMENT]: " \
    "a flag without its value" "${fix_args[@]}" --strict-root "$F.cleanRoot" --module
# The call-by-value probe runs alone (#366), so a check asked for beside it is refused, whichever
# probe flag turns it on.
cbv_args=(--module "$F" --prefix "$F")
expect_usage_error "error[CBV_PROBE_WITH_OTHER]:" \
    "--cbv-probe with --replay" "${cbv_args[@]}" --cbv-probe --replay
expect_usage_error "error[CBV_PROBE_WITH_OTHER]:" \
    "--cbv-all-closures with --cost-only" "${cbv_args[@]}" --cost-only --strict-root "$F.cleanRoot" \
    --cbv-all-closures
expect_usage_error "error[CBV_PROBE_WITH_OTHER]:" \
    "--cbv-root with a cost root" "${cbv_args[@]}" --cbv-root "$F.strictLetHit" \
    --counted-root "$F.countedClean"
# Each fixture's finding count is pinned here, in the default mode and with --cbv-all-closures, with
# the declaration of the first finding (#380 review). A compiler bump that floats or keeps a `let`
# differently shows up as a changed count. The default mode is a gate (#388): a run passes only when
# its findings match the pins, so each hit is pinned with --cbv-allow; the broad mode never fails.
expect_cbv() {
    local root=$1 count=$2 where=$3 mode=${4:-}
    local needle="declarations, $count finding(s)"
    local pin=()
    if [ -n "$where" ]; then
        needle+=$'\n'"  - $F.$where: "
        if [ -z "$mode" ]; then pin=(--cbv-allow "$F.$where=$count"); fi
    fi
    queue_audit_case "probe" "$needle" "--cbv-root $root $mode" "${cbv_args[@]}" --cbv-root "$F.$root" \
        ${mode:+"$mode"} ${pin[@]+"${pin[@]}"}
}
for mode in "" --cbv-all-closures; do
    expect_cbv eagerParamHit 1 eagerParamHit $mode
    expect_cbv thunkParamClean 0 "" $mode
    expect_cbv strictLetHit 1 strictLetHit $mode
    expect_cbv strictLetLoopHit 1 strictLetStep $mode
    expect_cbv strictLetBoxedLoopHit 1 strictLetBoxedStep $mode
    expect_cbv strictLetFloated 0 "" $mode
done
expect_cbv strictLetOpenCallback 0 ""
expect_cbv strictLetOpenCallback 1 strictLetOpenCallback --cbv-all-closures
# The gate (#388) fails each unpinned trap for its stated reason. `eagerParamHit` is #249's shape:
# a recursive result passed by value into a parameter its callee ignores on a path.
expect_cbv_fail() {
    local needle=$1 what=$2; shift 2
    queue_audit_case "fail" "$needle" "cbv gate: $what" "${cbv_args[@]}" "$@"
}
expect_cbv_fail "call-by-value trap (not pinned): $F.eagerParamHit: x_8 := $F.eagerParamHit (recursive call) is unused on a path to a return; passed into parameter 2 of $F.lamExpectedEager, which ignores it on a path" \
    "the planted #249 shape" --cbv-root "$F.eagerParamHit"
expect_cbv_fail "call-by-value trap (not pinned): $F.strictLetHit: " "a strict recursive let" \
    --cbv-root "$F.strictLetHit"
expect_cbv_fail "call-by-value trap (not pinned): $F.strictLetStep: " "a strict let through a recursive callback" \
    --cbv-root "$F.strictLetLoopHit"
expect_cbv_fail "call-by-value trap (not pinned): $F.strictLetBoxedStep: " "a callback through a _boxed wrapper" \
    --cbv-root "$F.strictLetBoxedLoopHit"
expect_cbv_fail "1 call-by-value finding(s) in $F.eagerParamHit, pinned at 2" "a count other than the pin" \
    --cbv-root "$F.eagerParamHit" --cbv-allow "$F.eagerParamHit=2"
expect_cbv_fail "cbv allowlist: stale entry $F.thunkParamClean=1 (no finding left; remove it)" "a stale pin" \
    --cbv-root "$F.thunkParamClean" --cbv-allow "$F.thunkParamClean=1"
expect_cbv_fail "cbv allowlist: $F.eagerParamHit is pinned more than once" "a pin given twice" \
    --cbv-root "$F.eagerParamHit" --cbv-allow "$F.eagerParamHit=1" --cbv-allow "$F.eagerParamHit=1"
expect_usage_error "error[CBV_ALLOW_NEEDS_ROOT]:" "--cbv-allow without --cbv-root" \
    "${cbv_args[@]}" --cbv-probe --cbv-allow "$F.eagerParamHit=1"
expect_usage_error "error[CBV_ALLOW_WITH_ALL_CLOSURES]:" "--cbv-allow with --cbv-all-closures" \
    "${cbv_args[@]}" --cbv-root "$F.eagerParamHit" --cbv-allow "$F.eagerParamHit=1" --cbv-all-closures
expect_usage_error "error[BAD_CBV_ALLOW]:" "--cbv-allow with a zero count" \
    "${cbv_args[@]}" --cbv-root "$F.eagerParamHit" --cbv-allow "$F.eagerParamHit=0"
expect_usage_error "error[BAD_CBV_ALLOW]:" "--cbv-allow without a count" \
    "${cbv_args[@]}" --cbv-root "$F.eagerParamHit" --cbv-allow "$F.eagerParamHit"
queue_audit_case "ok" "" "the clean configuration" "${fix_args[@]}" \
    --strict-root "$F.cleanRoot" --strict-root "$F.apHit" --strict-ir-allow "$F.apHit=2" \
    --kernel-root "$F.cleanRoot" --kernel-root "$F.viaWf" --kernel-wf-allow "$F.wfHit" \
    --ratchet-root "$F.viaFinCases" --ratchet-allow "$F.finCasesHit=Fin.cases" \
    --ratchet-root "$F.viaTwoHit" --ratchet-allow "$F.twoHit=Decidable.decide,Fin.cases" \
    --counted-root "$F.countedClean" --counted-root "$F.countedCallsFlat" \
    --counted-root "$F.countedArrayIndex" \
    --counted-root "$F.countedSparseClean" --counted-root "$F.countedMutualClean" \
    --counted-root "$F.wrappedM"
python3 - "$audit_queue" "$audit_checks" <<'PY'
import concurrent.futures, os, pathlib, subprocess, sys

queue_path = pathlib.Path(sys.argv[1])
expected_checks = int(sys.argv[2])
raw = queue_path.read_bytes().split(b"\0")
assert raw and raw[-1] == b"", "malformed cost-audit queue"
raw.pop()
cases = []
i = 0
while i < len(raw):
    n = int(raw[i])
    rec = [b.decode("utf-8") for b in raw[i + 1 : i + 1 + n]]
    assert len(rec) == n and n >= 3, f"malformed cost-audit record at offset {i}"
    cases.append(rec)
    i += 1 + n
assert len(cases) == expected_checks, f"expected {expected_checks} queued checks, decoded {len(cases)}"

audit_bin = str(pathlib.Path.cwd() / ".lake/build/bin/feijoa-audit")
lean_path = subprocess.check_output(["lake", "env", "sh", "-c", 'printf "%s" "$LEAN_PATH"'], text=True)
lean_sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
env = dict(os.environ, LEAN_PATH=lean_path, LEAN_SYSROOT=lean_sysroot)

def run_one(rec):
    mode, needle, what, *args = rec
    r = subprocess.run([audit_bin, *args], env=env, capture_output=True, text=True)
    return mode, needle, what, r.returncode, r.stdout + r.stderr

workers = max(1, os.cpu_count() or 2)
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
    results = list(pool.map(run_one, cases))

for mode, needle, what, rc, out in results:
    if mode == "fail":
        if rc == 0 or needle not in out:
            sys.stderr.write(f"COST AUDIT SELF-TEST FAILED: {what} (exit {rc}) did not report: {needle}\n{out}")
            sys.exit(1)
    elif mode == "usage":
        if rc != 2 or needle not in out:
            sys.stderr.write(
                f"COST AUDIT SELF-TEST FAILED: {what} (exit {rc}, expected 2) did not report: {needle}\n{out}"
            )
            sys.exit(1)
    elif mode == "probe":
        if rc != 0 or needle not in out:
            sys.stderr.write(f"COST AUDIT SELF-TEST FAILED: cbv probe {what} (exit {rc}) did not report: {needle}\n{out}")
            sys.exit(1)
    elif mode == "ok":
        if rc != 0:
            sys.stderr.write(f"COST AUDIT SELF-TEST FAILED: {what} was rejected\n{out}")
            sys.exit(1)
    else:
        raise AssertionError(f"unknown audit check mode {mode!r}")

print(f"    OK: Cost audit self-tests passed ({len(results)} runs, each failure checked for its reason)")
PY
