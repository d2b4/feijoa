import json, os, subprocess, sys
"""Usage: python3 run_probes.py <dir with feijoa.norule, feijoa.current, feijoa.lastresort, feijoa.ondemand> [<probe dir>]"""
I = sys.argv[1]
P = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "probes")
bins = ["norule", "current", "lastresort", "ondemand"]
probes = sorted(f[:-3] for f in os.listdir(P) if f.endswith(".fj") and f != "ShCLib.fj")
def verdict(b, p):
    r = subprocess.run([f"{I}/feijoa.{b}", "check", "--json", "--root", P, f"{P}/{p}.fj"],
                       capture_output=True, text=True, timeout=600)
    try:
        j = json.loads(r.stdout or r.stderr)
    except ValueError:
        return f"?rc{r.returncode}"
    if j.get("status") == "ok":
        return "ok"
    d = (j.get("declaration") or "").split(".")[-1]
    return f"{j.get('code')}@{d}"
print("probe | " + " | ".join(bins))
for p in probes:
    print(p + " | " + " | ".join(verdict(b, p) for b in bins))
