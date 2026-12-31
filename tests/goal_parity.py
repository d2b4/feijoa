"""`feijoa check` and `feijoa check --goals` exit alike, and an accepted file has no goal (#414).

Usage, from the repository root:
  python3 tests/goal_parity.py FEIJOA FJ_GOALS SCRATCH_DIR   the test of tests/boundaries.sh
  python3 tests/goal_parity.py --whole FEIJOA                the weekly run on the whole library

Batch elaboration and the goal pass share `elabSurfaceDeclDrained` (Feijoa/Frontend/Surface/Elab.lean). #375 let
them drift apart, and --goals alone then rejected 26 library modules. Two checks keep them in step:
- `fj-goals` (tools/FjGoals.lean) compares them on one module. The Bazel build runs it on every module
  of lib/ and examples/, each time that the module or something it imports changes. Here it is only
  tested itself: it must reject what it is there to find.
- This compares the exit codes of the two commands on whole files with their imports: every example but
  the slow one below. With --whole it takes that one and lib/Lib.fj, which imports the library. Both
  commands then elaborate everything from source, which takes 4 min of processor time.
Two limits:
- That a module gets the same answer inside a larger load as alone is tested
  (FeijoaTests/Surface/ImportLocality.lean), not proved. Between two weekly runs, only that says that what
  `fj-goals` finds on each module also holds for the command on the modules that no example imports.
- `check` gives the last module of a load its globals by another route than its imports
  (`allGlobals`, not `globalsAt`), and --goals has no such route. The two are compared on that route for
  these files only, so not for a library module checked as its own root.
"""
import json, os, pathlib, runpy, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

# 40 s of linear arithmetic. `fj-goals` covers it, and it tests nothing about the commands that the
# others do not.
SLOW = "examples/surface/LinarithCorpus.fj"
LIBRARY = "lib/Lib.fj"


def disagreement(exe, root, f):
    def check(*flags):
        r = subprocess.run([*exe, "check", *flags, "--json", "--root", str(root), str(f)],
                           capture_output=True, text=True)
        return r.returncode, (r.stdout or r.stderr).strip()

    (b, _), (g, out) = check(), check("--goals")
    if b != g:
        return f"{f}: check exit {b} but check --goals exit {g}: {out[:300]}"
    if b == 0 and json.loads(out.splitlines()[-1]).get("status") != "ok":
        return f"{f}: check accepts it but check --goals reports: {out[:300]}"
    return None


# Runs the real program, then gives a wrong answer under --goals.
STAND_IN = '''
import json, subprocess, sys
exe, mode, *args = sys.argv[1:]
r = subprocess.run([exe, *args], capture_output=True, text=True)
if r.returncode == 0 and "--goals" in args:
    if mode == "refuse":
        sys.exit('{"status":"error","code":"STAND_IN"}')
    r.stdout = json.dumps(json.loads(r.stdout) | {"status": "goals"})
sys.stdout.write(r.stdout); sys.stderr.write(r.stderr)
sys.exit(r.returncode)
'''


def self_test(feijoa, fj_goals, scratch):
    root = pathlib.Path(scratch, "goal-parity")
    root.mkdir()
    sources = {
        "One": "module One\n\ndef one : Nat := succ zero\n",
        "Two": "module Two\nimport One\n\ndef two : Nat := succ one\n",
        "Same": "module One\n\ntheorem extra : Path Nat zero zero := <_> zero\n\ndef one : Nat := succ zero\n",
        "Hole": "module Two\nimport One\n\ndef two : Nat := ?h\n",
        "Wrong": "module Two\nimport One\n\ndef two : Nat := nothing\n",
        # Elaborated a second time with annotations, because the kernel can't infer the type of `(A, a)` (#618).
        "Again": "module Again\n\ndef g (P : Sigma (X : U 0) * X) (p : fst P -> fst P) : fst P -> fst P := p\n\n"
                 "def f (A : U 0) (a : A) : A -> A := g (A, a) (fun k => k)\n",
    }
    for name, text in sources.items():
        (root / f"{name}.fj").write_text(text)

    two = root / "Two.fj"
    assert (d := disagreement([feijoa], root, two)) is None, d
    for mode, message in {
        "refuse": "check exit 0 but check --goals exit 1: ",
        "goal": "check accepts it but check --goals reports: ",
    }.items():
        d = disagreement([sys.executable, "-c", STAND_IN, feijoa, mode], root, two)
        assert d and d.startswith(f"{two}: {message}"), (mode, d)

    for name, imports in {"One": [], "Two": ["One"], "Same": [], "Again": []}.items():
        subprocess.run([feijoa, "elaborate", *(a for i in imports for a in ("--interface", root / f"{i}.fji")),
                        "--write-interface", root / f"{name}.fji", "--write-core", root / f"{name}.fjo", root / f"{name}.fj"], check=True)

    def goals(source, own, *imports):
        r = subprocess.run([fj_goals, root / "out", root / f"{source}.fj",
                            root / f"{own}.fji", root / f"{own}.fjo", *(root / f"{i}.fji" for i in imports)], capture_output=True, text=True)
        return r.returncode, r.stderr

    assert (r := goals("Two", "Two", "One")) == (0, ""), r
    assert (r := goals("Again", "Again")) == (0, ""), r
    for args, message in {
        ("Hole", "Two", "One"): "the goal pass reports goals:",
        ("Wrong", "Two", "One"): "the goal pass rejects it:",
        ("One", "Same"): "the goal pass gives importers another interface",
        ("Two", "Two"): "MISSING_INTERFACE",
    }.items():
        rc, err = goals(*args)
        assert rc == 1 and message in err, (args, rc, err)


def main():
    if sys.argv[1] == "--whole":
        _, _, feijoa = sys.argv
        files = [LIBRARY, SLOW]
    else:
        feijoa, fj_goals, scratch = sys.argv[1:]
        self_test(feijoa, fj_goals, scratch)
        files = [f for f in runpy.run_path("scripts/compare-builds.py")["corpus"]() if f.startswith("examples/")]
        files.remove(SLOW)
        assert files, "the corpus is empty"
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
        bad = [d for d in ex.map(lambda f: disagreement([feijoa], "lib", f), files) if d]
    for line in bad:
        print(line, file=sys.stderr)
    print(f"     {len(files)} files, {len(bad)} disagreements")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
