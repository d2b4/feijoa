"""Compare two builds of feijoa on random nested `let`s, some with an argument that is not known yet where they end.

    python3 random_lets.py BASE HEAD DIR N SEED      (1,000 programs take about 15 seconds)

Prints how many of the N programs BASE accepts, how many of those HEAD accepts too, how many have the same core, and the
first programs that differ. DIR gets one folder for each program. The variable of a `let` is put into a type together with
its value, so a `let` that is shared although a type needs its value is refused (issue #721).
"""
import random, subprocess, sys, pathlib, concurrent.futures as cf
base, head, out, n, seed = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
PRE = """module Z
def W (m : Nat) : U 0 := Path Nat m m
def emp2 {m : Nat} : W (succ m) := <_> succ m
def len {n : Nat} (w : W n) : Nat := n
def kk (A : U 0) (a : A) (n : Nat) : Nat := n
def pl (a b : Nat) : Nat := natRec (_. Nat) b (_ r. succ r) a
"""
def gen(r):
    cnt = [0]
    def fresh(p): cnt[0] += 1; return f"{p}{cnt[0]}"
    def num(d, ns, es):            # ns: numbers in scope with their value's name; es: open proofs
        c = r.random()
        if d <= 0 or c < .15: return r.choice([x for x, _ in ns])
        if c < .22 and es: return f"len {r.choice(es)}"
        if c < .30: return f"succ ({num(d-1, ns, es)})"
        if c < .40: return f"pl ({num(d-1, ns, es)}) ({num(d-1, ns, es)})"
        if c < .52:                # dependent use: y = its own value, which needs unfolding
            x, v = r.choice([p for p in ns if p[1]] or [(ns[0][0], ns[0][0])])
            return f"kk (Path Nat {x} {v}) (<_> {x}) ({num(d-1, ns, es)})"
        if c < .60 and es: return f"kk (W {r.choice(['1','2'])}) {r.choice(es)} ({num(d-1, ns, es)})"
        if c < .68: e = fresh("e"); return f"(let {e} := emp2 in {num(d-1, ns, es+[e])})"
        if c < .74 and es: e = fresh("f"); return f"(let {e} := {r.choice(es)} in {num(d-1, ns, es+[e])})"
        x = fresh("x"); ann = r.choice([" : Nat", ""])
        v, root = r.choice(ns) if r.random() < .6 else (num(d-2, ns, es), None)
        known = (root or v) if v in dict(ns) else None
        return f"(let {x}{ann} := {v} in {num(d-1, ns+[(x, known)]*2, es)})"
    e = fresh("e")
    return f"def t (a b : Nat) : Nat := let {e} := emp2 in kk Nat ({num(7, [('a', None), ('b', None)], [e])}) (kk (W 1) {e} zero)\n"
def run(prog, f, core):
    p = subprocess.run([prog, "check", str(f), "--emit-core-dir", str(core)], capture_output=True, text=True, timeout=60)
    t = "".join(q.read_text() for q in sorted(core.rglob("*")) if q.is_file()) if core.exists() else ""
    return p.returncode, t, (p.stdout + p.stderr)
def one(i):
    r = random.Random(seed * 100000 + i); d = out / str(i); d.mkdir(parents=True, exist_ok=True); f = d / "Z.fj"
    f.write_text(PRE + gen(r)); a = run(base, f, d / "a"); b = run(head, f, d / "b"); return i, a, b
acc = same = both = 0; bad = []
with cf.ThreadPoolExecutor(4) as ex:
    for i, a, b in ex.map(one, range(n)):
        acc += a[0] == 0
        if a[0] == 0 and b[0] == 0: both += 1; same += a[1] == b[1]
        if a[0] != b[0]: bad.append((i, a[0], b[0], (a[2] if a[0] else b[2]).strip()[:150]))
        elif a[0] == 0 and a[1] != b[1]: bad.append((i, "core"))
print(n, "programs,", acc, "accepted by base,", both, "by both,", same, "with the same core"); print(len(bad), *bad[:12], sep="\n")
