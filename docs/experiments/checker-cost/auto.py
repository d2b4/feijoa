#!/usr/bin/env python3
"""How many functions on scripts/gates/cost_gaps.txt get a count and a linear bound with no work by hand.

python3 auto.py <repository> <scratch directory>, inside //:lean_env. About 10 minutes on 4 cores."""
import collections, concurrent.futures, os, pathlib, re, subprocess, sys

repo, work = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
work.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=f"{work}:{os.environ['LEAN_PATH']}")

# Operations on characters and numbers that `count_steps` has no count for take no step here.
source = (repo / "tools/CountSteps.lean").read_text()
free = ["Nat.pow", "Nat.div", "Nat.mod", "Nat.log2", "instDecidableEqChar", "Char.ofNat", "BitVec.ofNat", "BitVec.ofNatLT"]
last = "``instDecidableEqFin]"
assert source.count(last) == 1
(work / "CountSteps.lean").write_text(source.replace(last, "".join([last[:-1], *(f", ``{n}" for n in free), "]"])))
(work / "Auto.lean").write_text((repo / "docs/experiments/checker-cost/Auto.lean").read_text())
for m in ("CountSteps", "Auto"):
    subprocess.run(["lean", "-o", f"{m}.olean", "-i", f"{m}.ilean", f"{m}.lean"], cwd=work, env=env, check=True)

gaps = collections.defaultdict(list)
for line in (repo / "scripts/gates/cost_gaps.txt").read_text().splitlines():
    if line and not line.startswith(("#", "by hand")):
        module, name = line.split(": ")
        gaps[module].append(name.strip())


def run(module):
    file = work / (module.replace(".", "_") + ".lean")
    quoted = ["«" + "».«".join(n.split(".")) + "»" for n in gaps[module]]
    file.write_text(f"import Auto\nimport {module}\nset_option maxRecDepth 2000\n" + "".join(f"auto_bounds {q}\n" for q in quoted))
    try:
        p = subprocess.run(["lean", file.name], cwd=work, env=env, capture_output=True, text=True, timeout=600)
        return p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        return ((e.stdout or b"") + (e.stderr or b"")).decode()


names = {n for ns in gaps.values() for n in ns}
result, why = {}, collections.Counter()
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    for text in pool.map(run, sorted(gaps, key=lambda m: -len(gaps[m]))):
        for line in text.splitlines():
            part = line.split("\t")
            kind = part[1].removeprefix("callee-") if len(part) > 1 else ""
            if part[0] in names and kind in ("bounded", "counted", "nocount", "absent"):
                if result.get(part[0]) != "bounded":
                    result[part[0]] = kind
                    if kind == "nocount":
                        why[re.sub(r"  +.*|^count_steps: ", "", re.sub(r"  +.*", "", part[2]))[:70]] += 1
print(len(names), "functions:", dict(collections.Counter(result.values())), "no answer:", len(names - set(result)))
for reason, n in why.most_common(8):
    print(f"{n:4} {reason}")
