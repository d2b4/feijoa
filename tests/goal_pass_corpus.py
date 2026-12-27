#!/usr/bin/env python3
"""`check` and `check --goals` exit alike on every corpus module, and an accepted one has no goal (#414).

Batch elaboration and the goal pass share `elabV2DeclDrained` (Feijoa/Frontend/V2/Elab.lean). This
keeps them in step on the whole corpus that scripts/compare-builds.py defines, where #375's drift
rejected 26 library modules under --goals alone.

Both passes go through every module that a file imports, so one file that imports all of lib/ answers
for each library module. Checking them one by one repeats their imports, which took 20 minutes on
GitHub; that is done only if either pass does not accept that one file, to find the module.

What this rests on, and what it leaves out: that a module gets the same answer in every load is
tested (FeijoaTests/V2/ImportLocality.lean, #459), not proved. The library modules are checked here
only as imports. `check` finds the globals of the file it is given by another route (`allGlobals`)
than those of an import, and here only the examples and the one file go through it.

Usage, from the repository root:
  goal_pass_corpus.py <path-to-feijoa-binary>
  goal_pass_corpus.py --self-test   # planted disagreements, with a stand-in for the binary
"""
import contextlib
import io
import json
import os
import pathlib
import runpy
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

EVERYTHING = "All414"


def disagreements(exe, files):
    """One line for each file of `files` on which the two passes of `exe` disagree."""
    lib = {".".join(pathlib.PurePath(f).relative_to("lib").with_suffix("").parts): f
           for f in files if f.startswith("lib/")}
    others = [f for f in files if not f.startswith("lib/")]
    assert lib and others, "the corpus is empty"

    def check(flags, f):
        r = subprocess.run([exe, "check", *flags, "--json", "--root", "lib", f], capture_output=True, text=True)
        return r.returncode, (r.stdout or r.stderr).strip()

    def refusal(flags, f):
        """Why this pass does not accept `f` with every library module, or None if it does."""
        name = " ".join(["check", *flags])
        rc, out = check(flags, f)
        if rc != 0:
            return f"{name} exits {rc}: {out[:300]}"
        j = json.loads(out)
        if j["status"] != "ok":
            return f"{name} reports: {out[:300]}"
        missing = sorted(lib.keys() - set(j["modules"]))
        if missing:
            return f"{name} does not report {len(missing)} modules: {', '.join(missing[:5])}"

    def disagreement(f):
        (b, _), (g, out) = check([], f), check(["--goals"], f)
        if b != g:
            return f"{f}: check exit {b} but check --goals exit {g}: {out[:300]}"
        if b == 0 and json.loads(out.splitlines()[-1]).get("status") != "ok":
            return f"{f}: check accepts it but check --goals reports: {out[:300]}"

    with tempfile.TemporaryDirectory() as scratch, ThreadPoolExecutor(os.cpu_count() or 4) as ex:
        everything = pathlib.Path(scratch, EVERYTHING + ".fj")
        everything.write_text(f"module {EVERYTHING}\n\n" + "".join(f"import {m}\n" for m in lib))
        together = [ex.submit(refusal, flags, str(everything)) for flags in ([], ["--goals"])]
        bad = [d for d in ex.map(disagreement, others) if d]
        refusals = [r for r in (t.result() for t in together) if r]
        if refusals:
            print("     one by one, because the library as a whole was not accepted:", file=sys.stderr)
            for r in refusals:
                print(f"       {r}", file=sys.stderr)
            bad += [d for d in ex.map(disagreement, lib.values()) if d]
    return bad


# Answers as `feijoa check --json` does for a library of A and B and an example C, with one fault.
STAND_IN = '''#!/usr/bin/env python3
import json, pathlib, sys
fault = "@FAULT@"
name = pathlib.Path(sys.argv[-1]).stem
goals = "--goals" in sys.argv
modules = ["A", "B", name] if name == "All414" else [name]
if fault == "missing" and goals and name == "All414":
    modules.remove("B")
if goals and "B" in modules and fault in ("rejects", "goal"):
    if fault == "rejects":
        print(json.dumps({"status": "error", "code": "PLANTED"}), file=sys.stderr)
    else:
        print(json.dumps({"status": "goals", "goals": ["PLANTED"]}))
    sys.exit(1)
status = "goals" if fault == "goal-exit-0" and goals and "B" in modules else "ok"
print(json.dumps({"status": status, "modules": modules}))
'''


def self_test():
    files = ["examples/C.fj", "lib/A.fj", "lib/B.fj"]
    # fault -> what the run must print about the whole library, and the start of each disagreement.
    cases = {
        "none": (None, []),
        "rejects": ('check --goals exits 1: {"status": "error", "code": "PLANTED"}',
                    ["lib/B.fj: check exit 0 but check --goals exit 1"]),
        "goal": ('check --goals exits 1: {"status": "goals"', ["lib/B.fj: check exit 0 but check --goals exit 1"]),
        "goal-exit-0": ('check --goals reports: {"status": "goals"',
                        ["lib/B.fj: check accepts it but check --goals reports"]),
        # Every module agrees on its own, so this one passes; the log still says why it took longer.
        "missing": ("check --goals does not report 1 modules: B", []),
    }
    for fault, (reason, expected) in cases.items():
        with tempfile.TemporaryDirectory() as d:
            exe = pathlib.Path(d, "feijoa")
            exe.write_text(STAND_IN.replace("@FAULT@", fault))
            exe.chmod(0o755)
            log = io.StringIO()
            with contextlib.redirect_stderr(log):
                bad = disagreements(str(exe), files)
        ok = len(bad) == len(expected) and all(b.startswith(e) for b, e in zip(bad, expected))
        if not ok or (reason or "") not in log.getvalue() or (reason is None and log.getvalue()):
            sys.exit(f"SELF-TEST FAILED for {fault!r}: {bad}\n{log.getvalue()}")
    print(f"     self-test: {len(cases)} cases")


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    if sys.argv[1] == "--self-test":
        return self_test()
    files = runpy.run_path("scripts/compare-builds.py")["corpus"]()
    bad = disagreements(sys.argv[1], files)
    for line in bad:
        print(line, file=sys.stderr)
    print(f"     {len(files)} corpus files, {len(bad)} disagreements")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
