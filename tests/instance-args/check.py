#!/usr/bin/env python3
"""ADR-19 stages 1 to 3 (issues #383, #384, #385): check the ports of seven lib/Hierarchy modules.

Usage (from the repository root, after `bash scripts/bazel.sh build //:feijoa`): python3 tests/instance-args/check.py [FEIJOA]

`Hierarchy/*.fj` beside this script are the lib/ modules of those names rewritten with instance
arguments: instance binders `[R : C ...]`, calls that leave an instance argument to the elaborator,
methods (unqualified field names whose structure argument is such a slot) and declared instances
`instance def`. The elaborator fills a slot from the hypotheses in scope and their parent
projections (tier 1), else from the declared instances without premises (tier 2), else from those
with premises applied to tier-1 candidates (tier 3). `Ring`, `OrderedRing` and `OrderedField` are
the ADR-19 spike's modules unchanged (#350; the spike was deleted in #385). `Monoid` and `Group`
take their class arguments as instance binders, and their conversions `iscommutativemonoid_isabgroup`
and `iscommutativesemigroup_iscommutativemonoid` and the example `isabgroup_xorb` are declared
instances. `ApartRing` and `Field` pass instances to the others as `{{e}}` or leave them to the
search. The script copies lib/ to a scratch directory, replaces the seven modules, checks each with
`feijoa check`, and compares every declaration statement of its emitted core with the original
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
FEIJOA = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".bazel" / "bin" / "bin" / "feijoa"
MODULES = ["Monoid", "Group", "Ring", "ApartRing", "Field", "OrderedRing", "OrderedField"]


def statements(core_text, module):
    """Map each declaration of `module` in an `--emit-core` dump to its statement line."""
    out = {}
    current = None
    for line in core_text.splitlines():
        if line.startswith("module "):
            current = line.split()[1]
            continue
        m = re.match(r"(def|theorem|opaque|axiom) ([^ .]+(?:\.\{[^}]*\})?) : (.*?)( :=)?$", line)
        if m and current == module:
            out[m.group(2)] = m.group(3)
    return out


def emit(root, path):
    r = subprocess.run([str(FEIJOA), "check", "--root", str(root), "--emit-core", str(path)],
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
                print(f"ERROR: {mod}.{d}: core statement changed")
            failures += len(diff)
            src = (HERE / "Hierarchy" / f"{m}.fj").read_text()
            slots = src.count("[") - src.count("[i]")
            paths = len(re.findall(r"\b[A-Za-z]+\.[a-z_]+\.[a-z_A-Z]+", src))
            print(f"OK: {mod}: {len(before)} declarations checked, every core statement unchanged; "
                  f"{paths} hierarchy paths of two or more projections remain")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
