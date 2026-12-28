"""Run `feijoa check-module` on every library module, imports first, and print what each run took.

    bash scripts/bazel.sh build //:feijoa //lib:modules
    python3 docs/experiments/object-files/check_modules.py .bazel/bin/bin/feijoa OUT_DIR

Every module reads the checked interfaces that the runs before it wrote, and each is checked twice,
the second time with its files given in reverse, which must write the same bytes. Then the script
joins the checks of each module and its imports, and compares the report with that of a full check on
the core files.
"""

import json
import pathlib
import re
import subprocess
import sys
import time

feijoa, out = sys.argv[1], pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
src = {}
for p in sorted(pathlib.Path("lib").rglob("*.fj")):
    text = re.sub(r"--[^\n]*", "", p.read_text())
    name = re.search(r"\bmodule\s+([\w.]+)", text)[1]
    src[name] = (p, re.findall(r"^\s*import\s+(?:qualified\s+)?([\w.]+)", text, re.M))

reach = {}  # each module, imports first, with everything that it imports


def visit(name):
    if name in reach:
        return
    found = []
    for i in src[name][1]:
        visit(i)
        found += [j for j in reach[i] + [i] if j not in found]
    reach[name] = found


for name in src:
    visit(name)


def check(name, imports, suffix):
    files = [arg for i in imports for arg in ("--checked", out / f"{i}.fjk")]
    written = [out / f"{name}.fjk{suffix}", out / f"{name}.fjr{suffix}"]
    start = time.monotonic()
    subprocess.run([feijoa, "check-module", "--core", f".bazel/bin/lib/{name}.fjo", *files,
                    "--write-checked", written[0], "--write-record", written[1], src[name][0]],
                   check=True)
    return time.monotonic() - start, [p.read_bytes() for p in written]


times = []
for name, imports in reach.items():
    seconds, files = check(name, imports, "")
    _, again = check(name, imports[::-1], ".again")
    assert files == again, f"{name}: the order of --checked changed the files"
    times.append((seconds, name, sum(map(len, files))))
for seconds, name, size in sorted(times, reverse=True)[:5]:
    print(f"{seconds:6.2f} s  {name}")
print(f"{sum(t[0] for t in times):6.2f} s  all {len(times)} modules, {sum(t[2] for t in times)} bytes")

times = []
for name, imports in reach.items():
    files = [arg for i in [name] + imports for arg in ("--module", out / f"{i}.fjk", out / f"{i}.fjr")]
    start = time.monotonic()
    run = subprocess.run([feijoa, "join", "--json", *files, name], check=True, capture_output=True)
    times.append((time.monotonic() - start, name))
    cores = [arg for i in [name] + imports for arg in ("--core", f".bazel/bin/lib/{i}.fjo")]
    full = subprocess.run([feijoa, "check", "--json", "--root", "lib", *cores, src[name][0]],
                          check=True, capture_output=True)
    report, full = ([(d["kind"], d["name"], sorted(d["assumptions"]))
                     for d in json.loads(r.stdout)["declarations"]] for r in (run, full))
    assert report == full, f"{name}: the join and the full check report differently"
for seconds, name in sorted(times, reverse=True)[:5]:
    print(f"{seconds:6.2f} s  join {name}")
print(f"{sum(t[0] for t in times):6.2f} s  all {len(times)} joins, each reports what the full check does")
