"""Checks that feijoa-audit loaded every mainline module. scripts/gates/env_audit.sh runs it:

python3 scripts/gates/audit_coverage.py AUDIT_OUTPUT PROGRAM_MAIN[,PROGRAM_MAIN...]
"""

import json, pathlib, re, subprocess, sys

audit_out = pathlib.Path(sys.argv[1]).read_text()
m = re.search(r'(?m)^\s*OK: Audited \d+ compiled constants in (.+?) \(0 violations\)\s*$', audit_out)
if not m:
    print("ENV AUDIT COVERAGE FAILED: could not parse audited module list from feijoa-audit output", file=sys.stderr)
    sys.exit(1)
audited = {s.strip() for s in m.group(1).split(",") if s.strip()}

# It must load the roots of the mainline with the main module of each program, every cost module, and
# through their imports every other module under Feijoa/ but the experiments, which nothing may import.
def name(p: pathlib.Path) -> str:
    return ".".join(p.with_suffix("").parts)

programs = set(sys.argv[2].split(","))
if "Main" not in programs:
    print(f"ENV AUDIT COVERAGE FAILED: Main is not among the main modules of the programs: {sorted(programs)}", file=sys.stderr)
    sys.exit(1)
roots = {"Feijoa", "Feijoa.Audit"} | programs
sources = {name(p): p for p in sorted(pathlib.Path("Feijoa").rglob("*.lean")) if "Experiments" not in p.parts}
cost = {m for m in sources if m.startswith("Feijoa.Cost.")}
errors = [f"feijoa-audit default run did not load '{m}'" for m in sorted((roots | cost) - audited)]
if not cost:
    errors.append("found no module under Feijoa/Cost")

sources |= {m: pathlib.Path(f"{m}.lean") for m in ("Feijoa", "Main")}
names = list(sources)
r = subprocess.run(["lean", "--deps-json", *map(str, sources.values())], capture_output=True, text=True)
if r.returncode != 0:
    print(f"ENV AUDIT COVERAGE FAILED: lean --deps-json (exit {r.returncode}):\n{r.stderr}", file=sys.stderr)
    sys.exit(1)
imports = {m: [i["module"] for i in res["result"]["imports"]] for m, res in zip(names, json.loads(r.stdout)["imports"], strict=True)}
loaded, todo = set(), list(audited)
while todo:
    if (m := todo.pop()) not in loaded:
        loaded.add(m)
        todo += imports.get(m, [])
errors += [f"feijoa-audit default run does not reach '{m}'; import it from Feijoa.lean" for m in sorted(sources.keys() - loaded)
           if m not in cost and m not in roots]

if errors:
    print("ENV AUDIT COVERAGE FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)
