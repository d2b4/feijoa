"""Run the build steps of Actions.lean over the library, four at a time, as a build system would.

Usage: actions.py <spikeActions> <library root> <module list> <scratch directory>
"""

import concurrent.futures as cf
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import time

exe, root, listing, scratch = sys.argv[1:]
WORKERS = 4


def run(*args):
    start = time.monotonic()
    out = subprocess.run([exe, *args], check=True, capture_output=True, text=True).stdout
    return time.monotonic() - start, out


def build(src, out, order, modules=None):
    """Elaborate `modules` (default all) after their imports; return seconds per module."""
    os.makedirs(out, exist_ok=True)
    todo, done, times = set(modules or order), set(), {}
    done = set(order) - todo
    with cf.ThreadPoolExecutor(WORKERS) as pool:
        running = {}
        while todo or running:
            for m in [m for m in sorted(todo) if set(order[m]) <= done]:
                todo.remove(m)
                running[pool.submit(run, "elab", src, out, m, *order[m])] = m
            for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                m = running.pop(f)
                times[m] = f.result()[0]
                done.add(m)
    return times


def digests(out, suffix):
    return {p.stem: hashlib.sha256(p.read_bytes()).hexdigest() for p in pathlib.Path(out).glob("*" + suffix)}


def changed(a, b, suffix):
    x, y = digests(a, suffix), digests(b, suffix)
    return sorted(m for m in x if x[m] != y[m])


def size(out, suffix):
    return sum(p.stat().st_size for p in pathlib.Path(out).glob("*" + suffix))


order = {}
for line in run("order", root, listing)[1].splitlines():
    name, *deps = line.split()
    order[name] = deps

first, second = scratch + "/first", scratch + "/second"
start = time.monotonic()
elab = build(root, first, order)
wall = time.monotonic() - start
print(f"elaborate {len(elab)} modules: {sum(elab.values()):.1f} s of work, {wall:.1f} s at {WORKERS} at a time")
print(f"interface files {size(first, '.fji')} bytes, core files {size(first, '.fjo')} bytes")

start = time.monotonic()
with cf.ThreadPoolExecutor(WORKERS) as pool:
    check = dict(zip(order, pool.map(lambda m: run("check", root, first, m, *order[m])[0], order)))
print(f"recheck every module with its imports: {sum(check.values()):.1f} s of work, {time.monotonic() - start:.1f} s")
print(f"  Lib alone {check['Lib']:.1f} s; slowest others {sorted(check.values())[-3:]}")

# The same sources from another directory: are the files the same bytes?
copy = scratch + "/another/place/lib"
shutil.copytree(root, copy)
build(copy, second, order)
print("bytes that differ in a second run: interface", changed(first, second, ".fji"), "core", changed(first, second, ".fjo"))

# What an edit to one module changes in its own files.
target = pathlib.Path(copy, "Foundations/Logic.fj")
text = target.read_text()
head = text.index("\n", text.index("\nmodule ") + 1) + 1
proof = "Empty := true_ne_false (sym p)"
assert proof in text
for what, new in {
    "a comment line near the top": text[:head] + "-- a comment\n" + text[head:],
    "another proof of a theorem": text.replace(proof, "Empty := true_ne_false (sym (sym (sym p)))"),
}.items():
    out = scratch + "/edit"
    shutil.rmtree(out, ignore_errors=True)
    shutil.copytree(first, out)
    target.write_text(new)
    build(copy, out, order, ["Foundations.Logic"])
    print(f"{what} of Foundations.Logic: interface changed", bool(changed(first, out, ".fji")), "core changed", bool(changed(first, out, ".fjo")))
