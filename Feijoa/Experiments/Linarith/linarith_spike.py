#!/usr/bin/env python3
"""Spike (issue #313): price a `V2` `linarith` by certificate search over lib/'s `Q`.

Untrusted generator. For each goal of `corpus.txt` (the hypotheses and goal Rocq printed at
each `linarith` call in Quince) it

1. reads every term as a polynomial whose atoms are opaque (`of_nat N`, `e.1`, `box_a B`,
   `Q_max x y`, `inv_Q K` for a non-numeral `K`); `/ N` for a numeral `N` is the atom
   `inv_Q N` together with the field fact `N * (M * inv_Q N) - M = 0` for each monomial `M`;
2. searches, with an exact rational simplex, non-negative multipliers for the hypotheses (and
   the negated goal) whose sum is a non-positive constant, strict somewhere (Positivstellensatz
   for linear arithmetic, as Fourier-Motzkin would find);
3. prints an ordinary `.fj` theorem whose statement quantifies over the atoms and whose proof
   scales each hypothesis (`LinarithLemmas.fj`), adds them, and closes the last step with
   `ring iscommutativering_Q` (and `ring isdecfield_Q, lin_ne_N` for each field fact).

`feijoa check` is the only judge: a goal counts as closed only when its file checks.

Usage (from the repository root):
  python3 Feijoa/Experiments/Linarith/linarith_spike.py Feijoa/Experiments/Linarith/corpus.txt DIR
      [--no-check] [--no-eval] [--inline-inv] [--timeout=SECONDS]
writes DIR/G<nnn>.fj per goal and DIR/LinAll.fj (every goal the search closed, one module),
checks each with `.lake/build/bin/feijoa check --root lib --root Feijoa/Experiments/Linarith`,
three files at a time (`JOBS`), each with a time limit (default 60 s), and prints one line per
goal and a summary on standard output. A goal without atoms is proved by evaluation (`<i> true`)
unless `--no-eval`; `--inline-inv` writes `inv_Q N` in the final identity instead of a variable.
"""
import os
import re
import subprocess
import sys
import time
from fractions import Fraction
from math import lcm

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
FEIJOA = os.path.join(ROOT, ".lake", "build", "bin", "feijoa")
ABSTRACT_INV = "--inline-inv" not in sys.argv
CLOSED_BY_EVAL = "--no-eval" not in sys.argv

# ---- corpus -------------------------------------------------------------------------------
def read_corpus(path):
    goals, cur = [], None
    for line in open(path, encoding="utf-8"):
        line = line.rstrip()
        if not line.strip():
            continue
        if not line.startswith(" "):
            cur = {"site": line.strip(), "hyps": [], "goal": None}
            goals.append(cur)
            continue
        kind, rest = line.strip().split(" ", 1)
        rest = rest.strip()
        if rest.startswith("(") and rest.endswith(")"):
            rest = rest[1:-1]
        if kind == "h":
            cur["hyps"].append(rest)
        else:
            cur["goal"] = rest
    return goals

# ---- syntax: ('num', n) ('atom', key) ('add', a, b) ('neg', a) ('mul', a, b) ('inv', a) ----
TOK = re.compile(r"\s*(\.\+1|\.1|[A-Za-z_\u0370-\u03ff][A-Za-z_0-9'\u0370-\u03ff]*|\d+|≤|[-+*/();<=])")

def tokenize(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            if s[i].isspace():
                i += 1
                continue
            raise ValueError("bad token at %r" % s[i:])
        out.append(m.group(1))
        i = m.end()
    return out

class Parser:
    def __init__(self, s):
        self.ts, self.i = tokenize(s), 0

    def peek(self):
        return self.ts[self.i] if self.i < len(self.ts) else None

    def take(self):
        self.i += 1
        return self.ts[self.i - 1]

    def rel(self):
        a = self.expr()
        op = self.take()
        b = self.expr()
        assert self.peek() is None, self.ts
        return (op, a, b)

    def expr(self):
        t = self.term()
        while self.peek() in ("+", "-"):
            op = self.take()
            u = self.term()
            t = ("add", t, u if op == "+" else ("neg", u))
        return t

    def term(self):
        t = self.unary()
        while self.peek() in ("*", "/"):
            op = self.take()
            u = self.unary()
            t = ("mul", t, u if op == "*" else ("inv", u))
        return t

    def unary(self):
        if self.peek() == "-":
            self.take()
            return ("neg", self.unary())
        if self.peek() == "/":
            self.take()
            return ("inv", self.unary())
        return self.app()

    def starts_primary(self):
        p = self.peek()
        return p is not None and (p == "(" or p[0].isalnum() or p[0] == "_" or "\u0370" <= p[0] <= "\u03ff")

    def app(self):
        head, htext = self.primary()
        if head[0] == "atom" and self.starts_primary():
            args = [htext]
            while self.starts_primary():
                args.append(self.primary()[1])
            text = " ".join(args)
            return ("atom", text)
        return head

    def primary(self):
        """Returns (ast, source text used when this primary is an argument of an atom)."""
        p = self.take()
        if p == "(":
            start = self.i
            e = self.expr()
            if self.peek() == ";":  # a dependent pair `(e; ep)`
                self.take()
                self.expr()
                self.take()  # ")"
                text = "(" + " ".join(self.ts[start:self.i - 1]) + ")"
                if self.peek() == ".1":
                    self.take()
                    return e, render_src(e)  # `(e; ep).1` is `e`
                return ("atom", text), text
            assert self.take() == ")"
            return e, "(" + " ".join(self.ts[start:self.i - 1]) + ")"
        if p.isdigit():
            return ("num", int(p)), p
        if p == "Q_two":
            return ("num", 2), p
        name = p
        while self.peek() in (".1", ".+1"):
            name += self.take()
        return ("atom", name), name

def render_src(e):
    if e[0] == "atom":
        return e[1]
    if e[0] == "num":
        return str(e[1])
    return "(" + repr(e) + ")"

# ---- polynomials over Q with opaque atoms ------------------------------------------------
# A monomial is a sorted tuple of factor keys; a factor key is an atom key, `inv#N` for a
# numeral inverse, or `inv:<key>` for the inverse of a non-numeral term.
INV_AST = {}  # factor key -> ast of the inverted term

def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + c
        if r[m] == 0:
            del r[m]
    return r

def pscale(p, k):
    return {m: c * k for m, c in p.items()} if k else {}

def pmul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(sorted(m1 + m2))
            r[m] = r.get(m, 0) + c1 * c2
            if r[m] == 0:
                del r[m]
    return r

def poly(e):
    k = e[0]
    if k == "num":
        return {(): Fraction(e[1])} if e[1] else {}
    if k == "atom":
        return {(e[1],): Fraction(1)}
    if k == "add":
        return padd(poly(e[1]), poly(e[2]))
    if k == "neg":
        return pscale(poly(e[1]), -1)
    if k == "mul":
        return pmul(poly(e[1]), poly(e[2]))
    if k == "inv":
        a = poly(e[1])
        if list(a) == [()] and a[()].denominator == 1 and a[()] > 0:
            n = int(a[()])
            if n == 1:
                return {(): Fraction(1)}
            key = "inv#%d" % n
            INV_AST[key] = ("num", n)
            return {(key,): Fraction(1)}
        key = "inv:" + canon(e[1])
        INV_AST[key] = e[1]
        return {(key,): Fraction(1)}
    raise ValueError(e)

def evalq(e):
    """The value of a closed term (no atoms), with lib's `inv_Q 0 = 0`."""
    k = e[0]
    if k == "num":
        return Fraction(e[1])
    if k == "add":
        return evalq(e[1]) + evalq(e[2])
    if k == "neg":
        return -evalq(e[1])
    if k == "mul":
        return evalq(e[1]) * evalq(e[2])
    v = evalq(e[1])
    return 1 / v if v else Fraction(0)

def canon(e):
    k = e[0]
    if k in ("num", "atom"):
        return str(e[1])
    return k + "(" + ",".join(canon(x) for x in e[1:]) + ")"

# ---- rendering to Feijoa ------------------------------------------------------------------
def num(n):
    if n == 0:
        return "zero_Q"
    if n == 1:
        return "one_Q"
    return "(plus_Q one_Q %s)" % num(n - 1)

def snum(n):  # a signed integer numeral
    return num(n) if n >= 0 else "(neg_Q %s)" % num(-n)

class Names:
    def __init__(self):
        self.of = {}

    def var(self, key):
        if key not in self.of:
            base = "v_" + re.sub(r"_+", "_", re.sub(r"[^A-Za-z0-9]", "_",
                       key.replace("'", "p").replace(".+1", "_S").replace("δ", "delta")
                          .replace("-", "neg").replace("+", "plus"))).strip("_")
            name, k = base, 1
            while name in self.of.values():
                k += 1
                name = "%s_%d" % (base, k)
            self.of[key] = name
        return self.of[key]

def render(e, nm):
    k = e[0]
    if k == "num":
        return num(e[1])
    if k == "atom":
        return nm.var(e[1])
    if k == "add":
        return "(plus_Q %s %s)" % (render(e[1], nm), render(e[2], nm))
    if k == "neg":
        return "(neg_Q %s)" % render(e[1], nm)
    if k == "mul":
        return "(mult_Q %s %s)" % (render(e[1], nm), render(e[2], nm))
    if k == "inv":
        return "(inv_Q %s)" % render(e[1], nm)
    raise ValueError(e)

def render_factor(f, nm):
    if f.startswith("inv"):
        return "(inv_Q %s)" % render(INV_AST[f], nm)
    return nm.var(f)

def render_mono(m, nm):
    if not m:
        return "one_Q"
    out = render_factor(m[-1], nm)
    for f in reversed(m[:-1]):
        out = "(mult_Q %s %s)" % (render_factor(f, nm), out)
    return out

def atoms_of(e, acc):
    if e[0] == "atom":
        acc.setdefault(e[1], None)
    for x in e[1:]:
        if isinstance(x, tuple):
            atoms_of(x, acc)
    return acc

# ---- exact simplex: find x >= 0 with A x = b -----------------------------------------------
def feasible(A, b):
    m, n = len(A), len(A[0]) if A else 0
    T = []
    for i in range(m):
        row = [Fraction(v) for v in A[i]]
        rhs = Fraction(b[i])
        if rhs < 0:
            row, rhs = [-v for v in row], -rhs
        T.append(row + [Fraction(1 if j == i else 0) for j in range(m)] + [rhs])
    basis = [n + i for i in range(m)]
    width = n + m
    cost = [Fraction(0)] * n + [Fraction(1)] * m
    while True:
        # reduced costs, Bland's rule
        red = cost[:]
        for i in range(m):
            cb = cost[basis[i]]
            if cb:
                for j in range(width):
                    red[j] -= cb * T[i][j]
        enter = next((j for j in range(width) if red[j] < 0), None)
        if enter is None:
            break
        best, leave = None, None
        for i in range(m):
            if T[i][enter] > 0:
                r = T[i][-1] / T[i][enter]
                if best is None or r < best or (r == best and basis[i] < basis[leave]):
                    best, leave = r, i
        if leave is None:
            return None
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(m):
            if i != leave and T[i][enter]:
                f = T[i][enter]
                T[i] = [a - f * c for a, c in zip(T[i], T[leave])]
        basis[leave] = enter
    x = [Fraction(0)] * width
    for i in range(m):
        x[basis[i]] = T[i][-1]
    if any(x[n + i] for i in range(m)):
        return None
    return x[:n]

# ---- one goal -----------------------------------------------------------------------------
def relations(polys):
    """Field facts `N * M - M' = 0` for every monomial carrying a numeral inverse, closed."""
    seen, todo, out = set(), [], []
    for p in polys:
        todo.extend(p)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        for f in sorted(set(m)):
            if f.startswith("inv#"):
                n = int(f[4:])
                rest = list(m)
                rest.remove(f)
                rest = tuple(rest)
                out.append((n, m, rest, padd({m: Fraction(n)}, {rest: Fraction(-1)})))
                todo.append(rest)
    return out

def solve(g):
    hyps = [Parser(h).rel() for h in g["hyps"]]
    goal = None if g["goal"] == "Empty" else Parser(g["goal"]).rel()
    facts = []  # (poly >=/> 0, kind, info)
    for i, (op, a, b) in enumerate(hyps):
        d = padd(poly(b), pscale(poly(a), -1))
        if op == "<":
            facts.append((d, ">", ("lt", i)))
        elif op == "≤":
            facts.append((d, ">=", ("le", i)))
        else:
            facts.append((d, ">=", ("eq", i)))
            facts.append((pscale(d, -1), ">=", ("eqr", i)))
    if goal is not None:
        op, t, s = goal
        d = padd(poly(t), pscale(poly(s), -1))
        facts.append((d, ">=" if op == "<" else ">", ("goal",)))
    rels = relations([f[0] for f in facts])
    for j, r in enumerate(rels):
        facts.append((r[3], ">=", ("rel", j, 1)))
        facts.append((pscale(r[3], -1), ">=", ("rel", j, -1)))
    monos = sorted({m for f in facts for m in f[0]} - {()})
    nv = len(facts) + 1  # last unknown is c
    A, b = [], []
    for m in monos:
        A.append([f[0].get(m, 0) for f in facts] + [0])
        b.append(0)
    A.append([f[0].get((), 0) for f in facts] + [1])
    b.append(0)
    A.append([1 if f[1] == ">" else 0 for f in facts] + [1])
    b.append(1)
    x = feasible(A, b)
    return hyps, goal, facts, rels, x, nv

def emit(name, g, nm, ne_needed):
    hyps, goal, facts, rels, x, nv = solve(g)
    atoms = {}
    for (_, a, b) in hyps:
        atoms_of(a, atoms)
        atoms_of(b, atoms)
    if goal:
        atoms_of(goal[1], atoms)
        atoms_of(goal[2], atoms)
    for f in INV_AST.values():
        atoms_of(f, atoms)
    params = " ".join("(%s : Q)" % nm.var(a) for a in atoms)
    hparams = []
    for i, (op, a, b) in enumerate(hyps):
        rel = {"<": "lt_Q %s %s", "≤": "le_Q %s %s", "=": "Path Q %s %s"}[op]
        hparams.append("(h%d : %s)" % (i, rel % (render(a, nm), render(b, nm))))
    if goal is None:
        concl = "Empty"
    else:
        concl = ("lt_Q %s %s" if goal[0] == "<" else "le_Q %s %s") % (render(goal[1], nm), render(goal[2], nm))
    stmt = "%s %s : %s" % (params, " ".join(hparams), concl)
    if goal is not None and not atoms_of(goal[1], {}) and not atoms_of(goal[2], {}) and CLOSED_BY_EVAL:
        # A closed goal: `lt_Q a b` is `Q_ltb a b = true`, which the kernel evaluates.
        d = evalq(goal[2]) - evalq(goal[1])
        if d > 0 or (goal[0] == "≤" and d == 0):
            return "theorem %s %s :=\n  <i> true" % (name, stmt), {"closed": "eval"}, stmt
    if x is None:
        return None, "no certificate", stmt
    scale = lcm(*[v.denominator for v in x])
    lam = [int(v * scale) for v in x]
    G = 0
    for f, l in zip(facts, lam):
        if f[2][0] == "goal":
            G = l
    c = lam[-1]
    args = " ".join(nm.var(a) for a in atoms)
    hargs = " ".join("h%d" % i for i in range(len(hyps)))
    aux = []
    # positive part P, with its proof
    terms = []
    for f, l in zip(facts, lam):
        info = f[2]
        if l == 0 or info[0] in ("goal", "rel"):
            continue
        op, a, b = hyps[info[1]]
        A_, B_ = render(a, nm), render(b, nm)
        if info[0] == "lt":
            term, pf, strict = "(plus_Q %s (neg_Q %s))" % (B_, A_), \
                "(sub_pos_of_lt.{0, 0, 0} isstrictorderedring_Q %s %s h%d)" % (A_, B_, info[1]), True
        elif info[0] == "le":
            term, pf, strict = "(plus_Q %s (neg_Q %s))" % (B_, A_), "(lin_sub_nonneg %s %s h%d)" % (A_, B_, info[1]), False
        elif info[0] == "eq":
            term, pf, strict = "(plus_Q %s (neg_Q %s))" % (B_, A_), "(lin_sub_nonneg_eq %s %s h%d)" % (A_, B_, info[1]), False
        else:
            term, pf, strict = "(plus_Q %s (neg_Q %s))" % (A_, B_), "(lin_sub_nonneg_eq_r %s %s h%d)" % (A_, B_, info[1]), False
        if l != 1:
            pf = "(lin_mul_%s %s %s (<i> true) %s)" % ("pos" if strict else "nonneg", num(l), term, pf)
            term = "(mult_Q %s %s)" % (num(l), term)
        terms.append((term, pf, strict))
    if goal is not None and G > 0 and c > 0:
        terms.append((num(c), "(<i> true)", True))
    if not terms:
        terms.append(("zero_Q", "(Q_le_refl zero_Q)", False))
    P, Ppf, Pstrict = terms[-1]
    for term, pf, strict in reversed(terms[:-1]):
        comb = {(True, True): "lin_pos_pos", (True, False): "lin_pos_nonneg",
                (False, True): "lin_nonneg_pos", (False, False): "lin_nonneg_nonneg"}[(strict, Pstrict)]
        Ppf = "(%s %s %s %s %s)" % (comb, term, P, pf, Ppf)
        P = "(plus_Q %s %s)" % (term, P)
        Pstrict = Pstrict or strict
    # the target P equals: G * (s - t), or the constant -c when the hypotheses are contradictory
    if goal is not None and G > 0:
        st = "(plus_Q %s (neg_Q %s))" % (render(goal[2], nm), render(goal[1], nm))
        target = st if G == 1 else "(mult_Q %s %s)" % (num(G), st)
    else:
        target = "zero_Q" if c == 0 else "(neg_Q %s)" % num(c)
    # field facts: T = sum mu_j * r_j with each r_j = 0 by `ring isdecfield_Q, lin_ne_N`
    mus = []
    for f, l in zip(facts, lam):
        if f[2][0] == "rel" and l:
            mus.append((f[2][1], -l * f[2][2]))  # P = target - sum mu r
    net = {}
    for j, mu in mus:
        net[j] = net.get(j, 0) + mu
    mus = [(j, mu) for j, mu in sorted(net.items()) if mu]
    # The identity is a ring identity in which each inverse is an atom; stating it over a variable
    # `w` per inverse keeps `inv_Q (1 + ... + 1)` out of every monomial the normalizer copies.
    invs = sorted({"(inv_Q %s)" % render(a, nm) for a in INV_AST.values()}, key=len, reverse=True)
    wnames = ["w%d" % i for i in range(len(invs))]
    wparams = "".join(" (%s : Q)" % w for w in wnames)
    wargs = "".join(" " + t for t in invs)
    def absw(text):
        if not ABSTRACT_INV:
            return text
        for t, w in zip(invs, wnames):
            text = text.replace(t, w)
        return text
    if not ABSTRACT_INV:
        wparams = wargs = ""
    rel_terms = []
    for j, mu in mus:
        n, m, rest, _ = rels[j]
        r = "(plus_Q (mult_Q %s %s) (neg_Q %s))" % (num(n), render_mono(m, nm), render_mono(rest, nm))
        rname = "%s_rel%d" % (name, j)
        ne_needed.add(n)
        aux.append("theorem %s %s : Path Q %s zero_Q :=\n  by { ring isdecfield_Q, lin_ne_%d }" % (rname, params, r, n))
        rel_terms.append(("(mult_Q %s %s)" % (snum(mu), r), snum(mu), "(%s %s)" % (rname, args)))
    if rel_terms:
        T = rel_terms[-1][0]
        Tpf = "(trans.{0} (ringtac_mult_congr.{0} iscommutativering_Q %s %s) (ringtac_mult_0_r.{0} iscommutativering_Q %s))" % (
            rel_terms[-1][1], rel_terms[-1][2], rel_terms[-1][1])
        for term, mu, rp in reversed(rel_terms[:-1]):
            head = "(trans.{0} (ringtac_mult_congr.{0} iscommutativering_Q %s %s) (ringtac_mult_0_r.{0} iscommutativering_Q %s))" % (mu, rp, mu)
            Tpf = "(trans.{0} (ringtac_plus_cong.{0} iscommutativering_Q %s %s) (ringtac_plus_0_l.{0} iscommutativering_Q zero_Q))" % (head, Tpf)
            T = "(plus_Q %s %s)" % (term, T)
        aux.append("theorem %s_id %s : Path Q %s (plus_Q %s %s) :=\n  by { ring iscommutativering_Q }" % (
            name, params + wparams, absw(P), absw(target), absw(T)))
        EQ = "(trans.{0} (%s_id %s) (trans.{0} (ringtac_plus_congr.{0} iscommutativering_Q %s %s) (ringtac_plus_0_r.{0} iscommutativering_Q %s)))" % (
            name, args + wargs, target, Tpf, target)
    else:
        aux.append("theorem %s_id %s : Path Q %s %s :=\n  by { ring iscommutativering_Q }" % (
            name, params + wparams, absw(P), absw(target)))
        EQ = "(%s_id %s)" % (name, args + wargs)
    rel = "lt_Q" if Pstrict else "le_Q"
    moved = "(transport.{0, 0} (fun v => %s zero_Q v) %s %s)" % (rel, EQ, Ppf)
    if goal is not None and G > 0:
        t, s = render(goal[1], nm), render(goal[2], nm)
        if goal[0] == "<":
            assert Pstrict
            if G != 1:
                moved = "(lin_pos_of_mul_pos %s %s (<i> true) %s)" % (num(G), st, moved)
            body = "lt_of_sub_pos.{0, 0, 0} isstrictorderedring_Q %s %s %s" % (t, s, moved)
        else:
            if Pstrict:
                moved = "(lin_lt_le %s %s)" % (st if G == 1 else "(mult_Q %s %s)" % (num(G), st), moved)
            if G != 1:
                moved = "(lin_nonneg_of_mul_nonneg %s %s (<i> true) %s)" % (num(G), st, moved)
            body = "lin_le_of_sub_nonneg %s %s %s" % (t, s, moved)
    else:
        if Pstrict:
            absurd = "lin_absurd_lt %s %s (<i> true)" % (target, moved)
        else:
            absurd = "lin_absurd_le %s %s (<i> true)" % (target, moved)
        body = absurd if goal is None else "emptyRec _ (%s)" % absurd
    main = "theorem %s %s :=\n  %s" % (name, stmt, body)
    cert = {"G": G, "c": c, "used": sum(1 for f, l in zip(facts, lam) if l and f[2][0] not in ("goal", "rel")),
            "rels": len(mus), "maxcoef": max(abs(v) for v in lam)}
    return "\n".join(aux + [main]), cert, stmt

HEADER = """module %s

import Foundations.Prelude
import Numbers.Rationals
import Hierarchy.Operations
import Hierarchy.Ring
import Hierarchy.Field
import Hierarchy.OrderedRing
import Hierarchy.OrderedField
import Numbers.RationalsRing
import Numbers.RationalsField
import Numbers.RationalsOrder
import Numbers.RationalsOrderedField
import Hierarchy.RingTactic
import Hierarchy.FieldTactic
import LinarithLemmas
"""

def ne_lemma(n):
    return ("theorem lin_ne_%d : Path Q %s zero_Q -> Empty :=\n"
            "  fun p => ne_of_lt.{0, 0, 0} isstrictorderedring_Q zero_Q %s (<i> true) (sym.{0} p)") % (n, num(n), num(n))

TIMEOUT = float(next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--timeout=")), "60"))

def check(path, timeout=None):
    t0 = time.perf_counter()
    try:
        r = subprocess.run([FEIJOA, "check", "--root", os.path.join(ROOT, "lib"), "--root", HERE, path],
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return False, time.perf_counter() - t0, "TIMEOUT after %.0fs" % timeout
    dt = time.perf_counter() - t0
    err = "" if r.returncode == 0 else next((l for l in (r.stdout + r.stderr).splitlines() if "error" in l), "?")
    return r.returncode == 0, dt, err

def main():
    corpus, out = sys.argv[1], sys.argv[2]
    do_check = "--no-check" not in sys.argv
    os.makedirs(out, exist_ok=True)
    goals = read_corpus(corpus)
    closed, rows, allparts, all_ne = [], [], [], set()
    jobs = []
    for k, g in enumerate(goals, 1):
        name = "g%03d" % k
        INV_AST.clear()
        nm, ne = Names(), set()
        try:
            text, cert, stmt = emit(name, g, nm, ne)
        except Exception as ex:  # noqa: BLE001 -- a spike reports, it does not stop
            text, cert = None, "parse error: %s" % ex
        if text is None:
            rows.append((name, g["site"], "NO", cert, 0, 0.0))
            continue
        body = (HEADER % ("G%03d" % k)) + "\n" + "\n".join(ne_lemma(n) for n in sorted(ne)) + "\n\n-- " + g["site"] + "\n" + text + "\n"
        path = os.path.join(out, "G%03d.fj" % k)
        open(path, "w", encoding="utf-8").write(body)
        rows.append(None)
        jobs.append((len(rows) - 1, name, g, text, cert, ne, path))
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "3"))) as ex:
        results = list(ex.map(lambda j: check(j[6], TIMEOUT) if do_check else (True, 0.0, ""), jobs))
    for (i, name, g, text, cert, ne, path), (ok, dt, err) in zip(jobs, results):
        rows[i] = (name, g["site"], "ok" if ok else "FAIL", cert if ok else err, len(text), dt)
        if ok:
            closed.append(name)
            all_ne |= ne
            allparts.append("-- %s\n%s" % (g["site"], text))
    allpath = os.path.join(out, "LinAll.fj")
    open(allpath, "w", encoding="utf-8").write((HEADER % "LinAll") + "\n" + "\n".join(ne_lemma(n) for n in sorted(all_ne)) + "\n\n" + "\n\n".join(allparts) + "\n")
    base = os.path.join(out, "LinBase.fj")
    open(base, "w", encoding="utf-8").write((HEADER % "LinBase") + "\n" + "\n".join(ne_lemma(n) for n in sorted(all_ne)) + "\n")
    for r in rows:
        print("%s %-28s %-4s %6d chars %6.2fs  %s" % (r[0], r[1], r[2], r[4], r[5], r[3]))
    sizes = sorted(r[4] for r in rows if r[2] == "ok")
    print(("closed %d of %d goals" if do_check else "proofs written for %d of %d goals, not checked") % (len(closed), len(goals)))
    if sizes:
        print("proof size: min %d, median %d, max %d, total %d characters" % (
            sizes[0], sizes[len(sizes) // 2], sizes[-1], sum(sizes)))
    if do_check:
        best = lambda p: min(check(p)[1] for _ in range(3))
        ok_all, _, err = check(allpath)
        print("LinAll.fj: %s, best of 3 %.2fs; baseline LinBase.fj %.2fs" % (
            "ok" if ok_all else "FAIL " + err, best(allpath), best(base)))

if __name__ == "__main__":
    main()
