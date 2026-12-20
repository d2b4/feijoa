#!/usr/bin/env python3
"""ADR-19 stages 1 and 2 (issues #383, #384): check the ports of five lib/Hierarchy modules.

Usage (from the repository root, after `lake build`): python3 tests/instance-args/check.py [FEIJOA]

`Hierarchy/{Ring,OrderedRing,OrderedField}.fj` beside this script are the lib/ modules of those
names rewritten with the features of stages 1 and 2: instance binders `[R : C ...]`, calls that
leave an instance argument to the elaborator, which fills it from the hypotheses in scope and their
parent projections, and methods, unqualified field names whose structure argument is such a slot.
`OrderedRing` and `OrderedField` are the spike's (Feijoa/Experiments/InstanceArgs); `Ring` is the
spike's without its stage-3 declared instances. `ApartRing` and `Field` pass instances to them as
`{{e}}`. The script copies lib/ to a scratch directory, replaces the five modules, checks each with
`feijoa check`, and compares every declaration statement of its emitted V1 with the original
module's. It exits non-zero on any difference. It also counts the hierarchy paths `X.a.b` that
remain.
"""
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FEIJOA = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".lake" / "build" / "bin" / "feijoa"
MODULES = ["Ring", "ApartRing", "Field", "OrderedRing", "OrderedField"]


def statements(v1_text, module):
    """Map each declaration of `module` in an `--emit-v1` dump to its statement line."""
    out = {}
    current = None
    for line in v1_text.splitlines():
        if line.startswith("module "):
            current = line.split()[1]
            continue
        m = re.match(r"(def|theorem|opaque|axiom) ([^ .]+(?:\.\{[^}]*\})?) : (.*?)( :=)?$", line)
        if m and current == module:
            out[m.group(2)] = m.group(3)
    return out


def emit(root, path):
    r = subprocess.run([str(FEIJOA), "check", "--root", str(root), "--emit-v1", str(path)],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"ERROR: feijoa check failed on {path}:\n{r.stdout}{r.stderr}")
    return r.stdout


def main():
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        lib = pathlib.Path(tmp) / "lib"
        shutil.copytree(ROOT / "lib", lib)
        originals = {m: emit(ROOT / "lib", ROOT / "lib" / "Hierarchy" / f"{m}.fj") for m in MODULES}
        for m in MODULES:
            shutil.copy(HERE / "Hierarchy" / f"{m}.fj", lib / "Hierarchy" / f"{m}.fj")
        for m in MODULES:
            ported = emit(lib, lib / "Hierarchy" / f"{m}.fj")
            mod = f"Hierarchy.{m}"
            before, after = statements(originals[m], mod), statements(ported, mod)
            if not before or set(before) != set(after):
                print(f"ERROR: {mod}: declarations differ: {sorted(set(before) ^ set(after))}")
                failures += 1
                continue
            diff = [d for d in before if before[d] != after[d]]
            for d in diff:
                print(f"ERROR: {mod}.{d}: V1 statement changed")
            failures += len(diff)
            src = (HERE / "Hierarchy" / f"{m}.fj").read_text()
            slots = src.count("[") - src.count("[i]")
            paths = len(re.findall(r"\b[A-Za-z]+\.[a-z_]+\.[a-z_A-Z]+", src))
            print(f"OK: {mod}: {len(before)} declarations checked, every V1 statement unchanged; "
                  f"{paths} hierarchy paths of two or more projections remain")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
