#!/usr/bin/env python3
"""Elaborates every module of lib/ and examples/ with and without its proofs, one at a time.

Prints the modules whose interface file differs, the time of both, and the longest chain of modules
that wait for each other, if importers wait for the whole elaboration or only for the interface.

Usage, from the repository root: python3 docs/experiments/object-files/interfaces.py [feijoa]
"""
import pathlib
import re
import subprocess
import sys
import tempfile
import time

feijoa = sys.argv[1] if len(sys.argv) > 1 else ".bazel/bin/bin/feijoa"
files, imports = {}, {}
for root in ("lib", "examples"):
    for path in sorted(pathlib.Path(root).rglob("*.fj")):
        text = path.read_text()
        name = re.search(r"^module\s+(\S+)", text, re.M)
        if name:
            files[name[1]] = path
            imports[name[1]] = re.findall(r"^import\s+(?:qualified\s+)?([\w.]+)", text, re.M)

closures = {}


def closure(name):
    """Everything that a module imports, each after its own imports."""
    if name not in closures:
        closures[name] = list(dict.fromkeys(m for i in imports[name] for m in [*closure(i), i]))
    return closures[name]


def elaborate(*args):
    start = time.time()
    run = subprocess.run([feijoa, "elaborate", *map(str, args)], capture_output=True, text=True)
    return time.time() - start, run


order = list(dict.fromkeys(m for name in files for m in [*closure(name), name]))
early, full, differ = {}, {}, {}
with tempfile.TemporaryDirectory() as directory:
    out = pathlib.Path(directory)
    for name in order:
        args = [files[name], *(a for i in closure(name) for a in ("--interface", out / f"{i}.fji"))]
        early[name], first = elaborate("--statements", *args, "--write-interface", out / f"{name}.early")
        full[name], second = elaborate(*args, "--write-interface", out / f"{name}.fji", "--write-core", out / f"{name}.fjo")
        second.check_returncode()
        if first.returncode or (out / f"{name}.early").read_bytes() != (out / f"{name}.fji").read_bytes():
            differ[name] = first.stderr.strip() or "another interface"

one, interface, two = {}, {}, {}
for name in order:
    one[name] = full[name] + max((one[i] for i in imports[name]), default=0)
    before = max((interface[i] for i in imports[name]), default=0)
    interface[name] = before + early[name]
    two[name] = interface[name] + full[name]

print(f"{len(order)} modules, {len(differ)} with another interface or none without proofs")
for name, why in differ.items():
    print(f"  {name}: {why}")
print(f"all elaborated in full {sum(full.values()):.1f} s, statements alone {sum(early.values()):.1f} s")
for what, ends in (("one step", one), ("two steps", two)):
    last = max(ends, key=ends.get)
    print(f"longest chain with {what} per module: {ends[last]:.1f} s, ending in {last}")
print("slowest:", ", ".join(f"{n} {full[n]:.1f} s" for n in sorted(full, key=full.get, reverse=True)[:6]))
