"""Replay commits that edit Feijoa/Syntax or Feijoa/Rules on a Lake project holding only those layers.

Usage: python3 replay.py <plain|module> <repo> <outdir> <commit>...
The first commit's parent is built from scratch; then each commit's version of the two layers is
written over the tree and built, and Lake's per-module lines ("Built X (t)", "Replayed X") recorded.
In `module` mode convert.py runs after each checkout.
"""
import json, pathlib, re, shutil, subprocess, sys, time

mode, repo, out, commits = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3]), sys.argv[4:]
PATHS = ["Feijoa/Syntax", "Feijoa/Rules", "Feijoa/Syntax.lean", "Feijoa/Rules.lean"]
out.mkdir(parents=True, exist_ok=True)
(out / "lakefile.toml").write_text('name = "replay"\n\n[[lean_lib]]\nname = "Feijoa"\n')
shutil.copy(repo / "lean-toolchain", out / "lean-toolchain")

def materialize(rev):
    shutil.rmtree(out / "Feijoa", ignore_errors=True)
    present = subprocess.run(["git", "-C", str(repo), "ls-tree", "-r", "--name-only", rev, "--"] + PATHS,
                             capture_output=True, text=True, check=True).stdout.split()
    tar = subprocess.run(["git", "-C", str(repo), "archive", rev] + present, capture_output=True, check=True).stdout
    subprocess.run(["tar", "-x", "-C", str(out)], input=tar, check=True)
    if mode == "module":
        subprocess.run(["python3", str(pathlib.Path(__file__).with_name("convert.py")), str(out)], check=True, capture_output=True)
    return [p[:-5].replace("/", ".") for p in present if p.endswith(".lean")]

def secs(t):
    m = re.fullmatch(r"([\d.]+)(ms|s|min)", t)
    v = float(m.group(1))
    return v / 1000 if m.group(2) == "ms" else v * 60 if m.group(2) == "min" else v

def build(mods, label):
    t0 = time.time()
    p = subprocess.run(["lake", "build", "-v"] + mods, cwd=out, capture_output=True, text=True)
    wall = time.time() - t0
    (out / f"log-{label}.txt").write_text(p.stdout + p.stderr)
    built, replayed = {}, []
    for line in (p.stdout + p.stderr).splitlines():
        m = re.search(r"Built (Feijoa[\w.]*) \(([\d.]+(?:ms|s|min))\)", line)
        if m: built[m.group(1)] = secs(m.group(2))
        m = re.search(r"Replayed (Feijoa[\w.]*)$", line)
        if m: replayed.append(m.group(1))
    if p.returncode != 0:
        print(f"{label}: build failed, see log-{label}.txt", file=sys.stderr)
        sys.exit(1)
    return {"label": label, "wall": round(wall, 1), "built": built, "replayed_count": len(replayed),
            "sum": round(sum(built.values()), 1)}

results = []
start = commits[0] + "^"
results.append(build(materialize(start), "start"))
print(json.dumps({k: results[-1][k] for k in ("label", "wall", "sum")}), flush=True)
for c in commits:
    r = build(materialize(c), c)
    results.append(r)
    print(json.dumps(r), flush=True)
(out / "results.json").write_text(json.dumps(results, indent=1))
