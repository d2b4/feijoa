"""Compare what two extractors do with every definition of the library and the examples:

    python3 docs/experiments/fin-extraction/compare.py ROOT OLD NEW

ROOT is a checkout, and OLD and NEW are programs. It takes about 20 minutes on four cores. Definitions that are only
reachable through a file that takes over 5 s to check are left out. Where the two programs differ, it runs
both on the inputs of ARGS that they accept. It also names each definition that one of them takes much longer to extract."""
import collections, concurrent.futures as cf, json, pathlib, re, subprocess, sys, tempfile, time

root, progs = pathlib.Path(sys.argv[1]), sys.argv[2:4]
tmp = tempfile.mkdtemp()
ARGS = ("[]", "[3]", "[true]", "[5,2]", "[true,false]", "[[3,1,2]]", "[[3,1],[2]]", '[{"inl":3}]', "[2,3,4]",
        "[7,[3,1,2]]", "[[1,2],[3,4]]", "[[[1,2],[3]]]", "[[true,false],[true]]", "[2,6,4,3]",
        "[2,6,4,3,2]", "[2,3,4,5,6,7]", '[{"inl":3},{"inr":{"inr":2}}]', "[[true,false,true],[true,true]]",
        '[{"inr":{"inr":2}},4,{"inl":3},1]', '[{"inr":{"inr":2}},4,{"inl":3},1,{"inr":{"inr":0}},2]')

def run(*cmd, limit=20):
    try:
        r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=limit, cwd=root)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired: return "over 20 s", "", ""

def roots(f):
    # The files in a directory such as examples/finite_maps import each other from that directory.
    own = [f.parent] if f.parts[0] == "examples" and len(f.parts) > 2 else []
    return [x for r in ["lib", *own] for x in ("--root", r)]

def check(f):
    start = time.time()
    r = run(progs[0], "check", "--json", *roots(f), f)
    return time.time() - start, f, r

files = [f.relative_to(root) for d in ("lib", "examples") for f in sorted((root / d).rglob("*.fj"))]
entries, late = {}, set()
with cf.ThreadPoolExecutor(4) as pool:
    for t, f, r in sorted(pool.map(check, files)):
        if r[0] != 0:
            print("not checked:", f, r[0])
            continue
        rep = json.loads(r[1])
        for d in rep["declarations"]:
            if d.get("kind", "def") != "def": continue
            name = d["name"] if "." in d["name"] else d.get("module", rep["modules"][-1]) + "." + d["name"]
            if t < 5: entries.setdefault(name, f)
            else: late.add(name)
print(len(entries), "definitions;", len(late - set(entries)), "left out", flush=True)

def both(entry):
    name, f = entry
    ends, texts, codes, times = [], [], [], []
    for i, prog in enumerate(progs):
        out = pathlib.Path(tmp, f"{name}.{i}")
        start = time.time()
        code, _, err = run(prog, "extract", *roots(f), f, "--entry", name, "--output", out)
        times.append(time.time() - start)
        ends.append(code); codes.append("".join(re.findall(r"error\[(\S+)\]", err)))
        texts.append(out.read_text() if out.exists() else None)
        out.unlink(missing_ok=True)
    if max(times) > 2 * min(times) + 0.5: print("extraction times", name, *(f"{t:.1f} s" for t in times), flush=True)
    if ends[0] != ends[1]: return "one refuses", name, *ends, *codes
    if ends[0] != 0: return ("both refuse",) if codes[0] == codes[1] else ("refused with another code", name, *codes)
    if texts[0] == texts[1]: return "same program",
    ran = 0
    for arg in ARGS:
        a, b = (run(p, "extract", *roots(f), f, "--entry", name, "--run", arg)[:2] for p in progs)
        if a != b: return "another value", name, arg, a, b
        ran += a[0] == 0
    return ("another program, equal values",) if ran else ("another program, no input fits", name)

count = collections.Counter()
with cf.ThreadPoolExecutor(4) as pool:
    for r in pool.map(both, sorted(entries.items())):
        count[r[0]] += 1
        if len(r) > 1: print(*r, flush=True)
print(dict(count))
