"""Compare two builds of feijoa on random types that are named by definitions, with an omitted argument to find in them.

    python3 random_names.py BASE HEAD DIR N SEED      (1,000 programs take about 15 seconds)

Each program has a type `P n`, definitions that give it other names and take their arguments apart, and a call `get p` whose
`n` is found in the type of `p`. Prints how many programs BASE accepts, how many of those HEAD accepts too, and the first
ones that only one of them accepts.
"""
import concurrent.futures as cf, pathlib, random, subprocess, sys
base, head, out, n, seed = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
KINDS = {"N": "Nat", "PN": "Nat * Nat", "PP": "(Nat * Nat) * Nat", "F": "Nat -> Nat", "S": "Sum Nat Nat"}
PRE = """module Z
def second (x : Nat * Nat) : Nat := snd x
def pick (x : Sum Nat Nat) : Nat := match x with | inl a => a | inr b => succ b end
def call (f : Nat -> Nat) (n : Nat) : Nat := f n
"""
P = ["structure P (n : Nat) : U 0 where\n  good : n = n\nend\n", "def P (n : Nat) : U 0 := n = n\n",
     "def P (n : Nat) : U 0 := match n with | zero => Nat | succ _ => Nat end\n"]
def term(r, k, v, d):                       # a term of kind k from the variables v (name, kind)
    here = [x for x, j in v if j == k]
    if here and (d <= 0 or r.random() < .35): return r.choice(here)
    t = lambda j: term(r, j, v, d - 1)
    if k == "N":
        if d <= 0: return r.choice(["zero", "2"])
        return r.choice([lambda: f"(succ {t('N')})", lambda: f"(snd {t('PN')})", lambda: f"(fst {t('PN')})", lambda: f"(second {t('PN')})",
                         lambda: f"(pick {t('S')})", lambda: f"(call {t('F')} {t('N')})", lambda: f"(snd (fst {t('PP')}))", lambda: "zero"])()
    if k == "PN": return r.choice([f"({t('N')}, {t('N')})", f"(fst {t('PP')})"]) if d > 0 else f"({t('N')}, zero)"
    if k == "PP": return f"({t('PN')}, {t('N')})"
    if k == "F": x = f"z{r.randrange(99)}"; return f"(fun {x} => {term(r, 'N', v + [(x, 'N')], d - 1)})"
    return f"({r.choice(['inl', 'inr'])} {t('N')})"
def program(r):
    s, types = PRE + r.choice(P) + "def get {n : Nat} (p : P n) : Nat := n\n", [("P", ["N"])]
    for i in range(r.randrange(1, 4)):
        ks = [r.choice(list(KINDS)) for _ in range(r.randrange(1, 3))]
        f, js = r.choice(types[-2:])
        v = [(f"x{j}", k) for j, k in enumerate(ks)]
        s += f"def T{i} " + " ".join(f"({x} : {KINDS[k]})" for x, k in v) + f" : U 0 := {f} " + " ".join(term(r, k, v, 2) for k in js) + "\n"
        types.append((f"T{i}", ks))
    f, ks = types[-1]
    return s + f"def t (a b : Nat) (p : {f} " + " ".join(term(r, k, [("a", "N"), ("b", "N")], 2) for k in ks) + ") : Nat := get p\n"
def run(prog, f): return subprocess.run([prog, "check", str(f)], capture_output=True, text=True, timeout=60)
def one(i):
    d = out / str(i); d.mkdir(parents=True, exist_ok=True); f = d / "Z.fj"; f.write_text(program(random.Random(seed * 1000003 + i)))
    a, b = run(base, f), run(head, f)
    return i, a.returncode == 0, b.returncode == 0, a.stdout + a.stderr, b.stdout + b.stderr
with cf.ThreadPoolExecutor(4) as ex: rs = list(ex.map(one, range(n)))
print(f"{n} programs: base accepts {sum(x[1] for x in rs)}, head {sum(x[2] for x in rs)}, both {sum(x[1] and x[2] for x in rs)}")
for name, k in (("only base", 1), ("only head", 2)):
    l = [x for x in rs if x[k] and not x[3 - k]]
    print(name, len(l))
    for x in l[:4]: print("  ", out / str(x[0]) / "Z.fj", [y for y in x[5 - k].split("\n") if "error" in y][:1])
