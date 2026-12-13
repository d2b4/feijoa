import hashlib, json, pathlib, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
"""Usage, from the repository root: python3 docs/experiments/same-head-12/run_corpus.py <dir with the four feijoa.* binaries>"""
I = sys.argv[1]
bins = ["current", "norule", "lastresort", "ondemand"]
files = sorted(str(p) for p in pathlib.Path("examples").glob("*.fj")) + sorted(str(p) for p in pathlib.Path("examples/v2").glob("*.fj")) \
      + sorted(str(p) for p in pathlib.Path("lib").rglob("*.fj") if "statements" not in p.parts)  # lib/statements: generated V1, rechecked by the gate
def run(b, f):
    exe = f"{I}/feijoa.{b}"
    r = subprocess.run([exe, "check", "--json", "--root", "lib", f], capture_output=True, text=True, timeout=900)
    try:
        j = json.loads(r.stdout or r.stderr)
        v = "ok" if j.get("status") == "ok" else f"{j.get('code')}@{(j.get('declaration') or '').split('.')[-1]}"
    except ValueError:
        v = f"?rc{r.returncode}"
    e = subprocess.run([exe, "check", "--emit-v1", "--root", "lib", f], capture_output=True, text=True, timeout=900)
    h = hashlib.sha256(e.stdout.encode()).hexdigest()[:10] if e.returncode == 0 else "-"
    return v, h
with ThreadPoolExecutor(max_workers=4) as ex:
    res = {(b, f): ex.submit(run, b, f) for f in files for b in bins}
diffs = 0
for f in files:
    cur = res[("current", f)].result()
    row = [res[(b, f)].result() for b in bins]
    marks = []
    for b, (v, h) in zip(bins, row):
        if b == "current":
            continue
        if v != cur[0]:
            marks.append(f"{b}: verdict {v}")
        elif h != cur[1]:
            marks.append(f"{b}: V1 differs")
    if marks:
        diffs += 1
    print(f"{f} | current {cur[0]} | " + ("; ".join(marks) if marks else "same in all"))
print(f"files: {len(files)}, files with a difference: {diffs}")
