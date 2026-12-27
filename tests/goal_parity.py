"""`feijoa check` and `feijoa check --goals` exit alike on every corpus module (#414).

Usage, from the repository root: python3 tests/goal_parity.py FEIJOA SCRATCH_DIR

Batch elaboration and the goal pass share `elabSurfaceDeclDrained` (Feijoa/Frontend/Surface/Elab.lean). This
keeps them in step on the corpus that scripts/compare-builds.py defines, where #375's drift rejected
26 library modules under --goals alone. An accepted file must also have no goal.

One generated file that imports all of lib/ answers for the library modules. Checking them one by
one repeats their imports, which took 20 minutes on GitHub. That is done only if either pass does not
accept the generated file, to find the module. Two limits:
- That a module gets the same answer inside a larger load as alone is tested
  (FeijoaTests/Surface/ImportLocality.lean), not proved.
- `check` gives the last module of a load its globals by another route than its imports (`allGlobals`,
  not `globalsAt`), and --goals has no such route. The two are compared on that route for the examples
  and the generated file only, so not for a library module checked as its own root.

Before the corpus, it tests itself: stand-ins for `feijoa` that are wrong about one module of a small
library must be caught for that reason.
"""
import json, os, pathlib, runpy, subprocess, sys
from concurrent.futures import ThreadPoolExecutor


def module_name(root, f):
    return ".".join(pathlib.PurePath(f).relative_to(root).with_suffix("").parts)


def compare(exe, root, lib_files, others, scratch):
    """The disagreements, and why the library was checked one by one (empty if it was not)."""
    lib = {module_name(root, f): f for f in lib_files}

    def check(flags, f):
        r = subprocess.run([*exe, "check", *flags, "--json", "--root", str(root), str(f)],
                           capture_output=True, text=True)
        return r.returncode, (r.stdout or r.stderr).strip()

    def refusal(flags, f):
        rc, out = check(flags, f)
        command = " ".join(["check", *flags])
        if rc != 0:
            return f"{command} exits {rc} on the whole library: {out[:300]}"
        j = json.loads(out)
        if j["status"] != "ok":
            return f"{command} accepts the whole library but reports: {out[:300]}"
        if missing := sorted(lib.keys() - set(j["modules"])):
            return f"{command} on the whole library leaves out {', '.join(missing)}"
        return None

    def disagreement(f):
        (b, _), (g, out) = check([], f), check(["--goals"], f)
        if b != g:
            return f"{f}: check exit {b} but check --goals exit {g}: {out[:300]}"
        if b == 0 and json.loads(out.splitlines()[-1]).get("status") != "ok":
            return f"{f}: check accepts it but check --goals reports: {out[:300]}"
        return None

    everything = pathlib.Path(scratch, "All414.fj")
    everything.write_text("module All414\n\n" + "".join(f"import {m}\n" for m in lib))
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
        together = [ex.submit(refusal, flags, everything) for flags in ([], ["--goals"])]
        bad = [d for d in ex.map(disagreement, others) if d]
        reasons = [r for t in together if (r := t.result())]
        if reasons:
            bad += [d for d in ex.map(disagreement, lib.values()) if d]
    return bad, reasons


# Runs the real program, then gives a wrong answer about the module WRONG.
STAND_IN = '''
import json, subprocess, sys
exe, mode, wrong, *args = sys.argv[1:]
r = subprocess.run([exe, *args], capture_output=True, text=True)
if r.returncode == 0:
    j = json.loads(r.stdout)
    if wrong in j["modules"]:
        if mode == "refuse" and "--goals" in args:
            sys.exit('{"status":"error","code":"STAND_IN"}')
        if mode == "goal" and "--goals" in args:
            j["status"] = "goals"
        if mode == "omit" and args[-1].endswith("All414.fj"):
            j["modules"].remove(wrong)
    r.stdout = json.dumps(j)
sys.stdout.write(r.stdout); sys.stderr.write(r.stderr)
sys.exit(r.returncode)
'''


def self_test(feijoa, scratch):
    root = pathlib.Path(scratch, "goal-parity")
    root.mkdir()
    sources = {
        "One": "module One\n\ndef one : Nat := succ zero\n",
        "Two": "module Two\n\ndef two : Nat := succ (succ zero)\n",
        "Three": "module Three\nimport One\n\ndef three : Nat := succ (succ one)\n",
    }
    for name, text in sources.items():
        (root / f"{name}.fj").write_text(text)
    lib = [root / f"{name}.fj" for name in sources]
    example = pathlib.Path(scratch, "Example414.fj")
    example.write_text("module Example414\nimport One\n\ndef example414 : Nat := one\n")

    def run(mode, wrong):
        exe = [feijoa] if mode is None else [sys.executable, "-c", STAND_IN, feijoa, mode, wrong]
        return compare(exe, root, lib, [example], scratch)

    assert run(None, None) == ([], []), run(None, None)
    # A wrong answer about a library module: found in the generated file, then named by itself.
    bad, reasons = run("refuse", "Two")
    assert len(bad) == 1 and bad[0].startswith(f"{root / 'Two.fj'}: check exit 0 but check --goals exit 1"), bad
    assert len(reasons) == 1 and "check --goals exits 1" in reasons[0] and "STAND_IN" in reasons[0], reasons
    bad, reasons = run("goal", "Two")
    assert len(bad) == 1 and bad[0].startswith(f"{root / 'Two.fj'}: check accepts it but check --goals reports"), bad
    assert len(reasons) == 1 and "check --goals accepts the whole library but reports" in reasons[0], reasons
    # A report that leaves a module out sends the library to the one-by-one check, which finds nothing.
    bad, reasons = run("omit", "Two")
    assert bad == [] and [r.split(" leaves out ")[1] for r in reasons] == ["Two", "Two"], (bad, reasons)
    # A wrong answer about an example does not touch the library.
    bad, reasons = run("refuse", "Example414")
    assert len(bad) == 1 and bad[0].startswith(f"{example}: check exit 0 but check --goals exit 1"), bad
    assert reasons == [], reasons


def main():
    feijoa, scratch = sys.argv[1:]
    self_test(feijoa, scratch)
    files = runpy.run_path("scripts/compare-builds.py")["corpus"]()
    lib = [f for f in files if f.startswith("lib/")]
    others = [f for f in files if not f.startswith("lib/")]
    assert lib and others, "the corpus is empty"
    bad, reasons = compare([feijoa], "lib", lib, others, scratch)
    for reason in reasons:
        print(f"     checked the library one by one, because {reason}", file=sys.stderr)
    for line in bad:
        print(line, file=sys.stderr)
    print(f"     {len(files)} corpus files, {len(bad)} disagreements")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
