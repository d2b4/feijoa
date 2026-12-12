#!/usr/bin/env python3
"""Spike: emit Feijoa proof terms for commutative-ring identities over lib/'s `Q`.

Untrusted generator. It normalizes both sides of `lhs = rhs` to a sum of signed monomials,
recording each rewrite as an application of a `lib/` lemma, and prints an ordinary `.fj`
theorem whose proof is a chain of `trans`/`sym`/`ap`. `feijoa check --root lib` is the only
judge of the result. An `inv_Q t` is an atom that cancels against `t` when the identity's
hypotheses include `t <> 0`; a sum under `inv_Q` is not cleared (no `field_simp` step).

Input, one identity per line: `name : vars : lhs = rhs`, in infix syntax with `+ - * /`,
unary `-` and `/`, `0`, `1` and parentheses; `a / t` is `a * inv_Q t`, `/ t` is `inv_Q t`. Lines starting with `#` are skipped.
Usage: ring_paths.py corpus.txt > Out.fj
"""
import re
import sys

R = dict(plus="plus_Q", mult="mult_Q", neg="neg_Q", zero="zero_Q", one="one_Q", inv="inv_Q")

# ---- syntax -------------------------------------------------------------------------------
def tokens(s):
    return re.findall(r"[A-Za-z_][A-Za-z_0-9']*|\d+|[-+*/()]", s)

def parse(s):
    ts, i = tokens(s), 0
    def peek():
        return ts[i] if i < len(ts) else None
    def take():
        nonlocal i
        i += 1
        return ts[i - 1]
    def sum_():
        t = prod()
        while peek() in ("+", "-"):
            op = take()
            u = prod()
            t = ("add", t, u if op == "+" else ("neg", u))
        return t
    def prod():
        t = unary()
        while peek() in ("*", "/"):
            op = take()
            u = unary()
            t = ("mul", t, u if op == "*" else ("inv", u))
        return t
    def unary():
        if peek() == "-":
            take()
            return ("neg", unary())
        if peek() == "/":
            take()
            return ("inv", unary())
        if peek() == "(":
            take()
            t = sum_()
            assert take() == ")"
            return t
        tok = take()
        if tok == "0":
            return ("zero",)
        if tok == "1":
            return ("one",)
        return ("atom", tok)
    t = sum_()
    assert i == len(ts), f"trailing tokens in {s!r}"
    return t

def show(t):
    k = t[0]
    if k == "add":
        return f"({R['plus']} {show(t[1])} {show(t[2])})"
    if k == "mul":
        return f"({R['mult']} {show(t[1])} {show(t[2])})"
    if k == "neg":
        return f"({R['neg']} {show(t[1])})"
    if k == "inv":
        return f"({R['inv']} {show(t[1])})"
    if k == "zero":
        return R["zero"]
    if k == "one":
        return R["one"]
    return t[1]

# ---- proofs: None is refl ------------------------------------------------------------------
def trans(p, q):
    if p is None:
        return q
    if q is None:
        return p
    return f"(trans.{{0}} {p} {q})"

def sym(p):
    return None if p is None else f"(sym.{{0}} {p})"

def ap(ctx, p):
    """ctx is a format string with {} for the hole."""
    if p is None:
        return None
    return f"(ap.{{0, 0}} (fun (w : Q) => {ctx.format('w')}) {p})"

def lem(name, *args):
    return "(" + " ".join([name] + [show(a) if isinstance(a, tuple) else a for a in args]) + ")"

# ---- normal forms --------------------------------------------------------------------------
# A monomial is (sign, atoms): sign +1/-1, atoms a sorted tuple of atom terms. Its term is the
# product a1 * (a2 * (... * 1)), negated when sign is -1; a sum is m1 + (m2 + (... + 0)).
def akey(a):
    return (show(a[1]), 1) if a[0] == "inv" else (show(a), 0)

def mkey(m):
    return (tuple(akey(a) for a in m[1]), m[0])

def prod_term(atoms):
    t = ("one",)
    for a in reversed(atoms):
        t = ("mul", a, t)
    return t

def mono_term(m):
    p = prod_term(m[1])
    return p if m[0] > 0 else ("neg", p)

def sum_term(ms):
    t = ("zero",)
    for m in reversed(ms):
        t = ("add", mono_term(m), t)
    return t

class Fail(Exception):
    pass

class Ctx:
    def __init__(self, nonzero):
        self.nonzero = nonzero  # show(t) -> name of a proof of t = 0 -> Empty

    def cancel_atoms(self, a, c):
        """Proof of a * c = 1 when one is the inverse of the other, else None."""
        if c[0] == "inv" and show(c[1]) == show(a) and show(a) in self.nonzero:
            return lem("Q_mult_inv", a, self.nonzero[show(a)])
        if a[0] == "inv" and show(a[1]) == show(c) and show(c) in self.nonzero:
            return trans(lem("Q_mult_comm", a, c), lem("Q_mult_inv", c, self.nonzero[show(c)]))
        return None

    # product of atom lists: mult(prod A, prod B) = prod C
    def prod_insert(self, a, cs):
        if not cs:
            return [a], None
        c, rest = cs[0], cs[1:]
        X = prod_term(rest)
        inv = self.cancel_atoms(a, c)
        if inv is not None:
            p = trans(lem("Q_mult_assoc", a, c, X),
                      trans(ap("mult_Q {} " + show(X), inv), lem("Q_mult_1_l", X)))
            return list(rest), p
        if akey(a) <= akey(c):
            return [a] + list(cs), None
        swap = trans(lem("Q_mult_assoc", a, c, X),
                     trans(ap("mult_Q {} " + show(X), lem("Q_mult_comm", a, c)),
                           sym(lem("Q_mult_assoc", c, a, X))))
        out, q = self.prod_insert(a, rest)
        return [c] + out, trans(swap, ap("mult_Q " + show(c) + " {}", q))

    def prod_mul(self, A, B):
        PB = prod_term(B)
        if not A:
            return list(B), lem("Q_mult_1_l", PB)
        a, rest = A[0], A[1:]
        PA = prod_term(rest)
        p = sym(lem("Q_mult_assoc", a, PA, PB))
        C, q = self.prod_mul(rest, B)
        out, r = self.prod_insert(a, C)
        return out, trans(p, trans(ap("mult_Q " + show(a) + " {}", q), r))

    def mono_mul(self, m, n):
        """mult(M, N) = mono_term(result)."""
        PM, PN = prod_term(m[1]), prod_term(n[1])
        # Move signs out: result mult(PM, PN) or neg(mult(PM, PN)).
        if m[0] > 0 and n[0] > 0:
            sp, sign = None, 1
        elif m[0] < 0 and n[0] > 0:
            sp, sign = lem("Q_neg_mult", PM, PN), -1
        elif m[0] > 0 and n[0] < 0:
            sp, sign = lem("Q_mult_neg_r", PM, PN), -1
        else:
            sp = trans(lem("Q_neg_mult", PM, ("neg", PN)),
                       trans(ap("neg_Q {}", lem("Q_mult_neg_r", PM, PN)),
                             lem("Q_neg_neg", ("mul", PM, PN))))
            sign = 1
        C, q = self.prod_mul(m[1], n[1])
        q = q if sign > 0 else ap("neg_Q {}", q)
        return (sign, tuple(C)), trans(sp, q)

    # sums
    def sum_insert(self, m, cs):
        if not cs:
            return [m], None
        c, rest = cs[0], cs[1:]
        M, Cc, X = mono_term(m), mono_term(c), sum_term(rest)
        if m[1] == c[1] and m[0] != c[0]:
            z = lem("Q_plus_neg_r", M) if m[0] > 0 else lem("Q_plus_neg_l", Cc)
            p = trans(lem("Q_plus_assoc", M, Cc, X),
                      trans(ap("plus_Q {} " + show(X), z), lem("Q_plus_0_l", X)))
            return list(rest), p
        if mkey(m) <= mkey(c):
            return [m] + list(cs), None
        swap = trans(lem("Q_plus_assoc", M, Cc, X),
                     trans(ap("plus_Q {} " + show(X), lem("Q_plus_comm", M, Cc)),
                           sym(lem("Q_plus_assoc", Cc, M, X))))
        out, q = self.sum_insert(m, rest)
        return [c] + out, trans(swap, ap("plus_Q " + show(Cc) + " {}", q))

    def add_nf(self, A, B):
        SB = sum_term(B)
        if not A:
            return list(B), lem("Q_plus_0_l", SB)
        m, rest = A[0], A[1:]
        M, SR = mono_term(m), sum_term(rest)
        p = sym(lem("Q_plus_assoc", M, SR, SB))
        C, q = self.add_nf(rest, B)
        out, r = self.sum_insert(m, C)
        return out, trans(p, trans(ap("plus_Q " + show(M) + " {}", q), r))

    def neg_nf(self, A):
        if not A:
            return [], lem("Q_neg_zero")
        m, rest = A[0], A[1:]
        M, SR = mono_term(m), sum_term(rest)
        out, q = self.neg_nf(rest)
        nm = (-m[0], m[1])
        head = None if m[0] > 0 else lem("Q_neg_neg", prod_term(m[1]))
        p = trans(lem("Q_neg_plus", M, SR),
                  trans(ap("plus_Q {} " + show(("neg", SR)), head),
                        ap("plus_Q " + show(mono_term(nm)) + " {}", q)))
        return [nm] + out, p

    def mono_mul_sum(self, m, B):
        M = mono_term(m)
        if not B:
            return [], lem("Q_mult_0_r", M)
        n, rest = B[0], B[1:]
        N, SR = mono_term(n), sum_term(rest)
        r, pr = self.mono_mul(m, n)
        R_ = mono_term(r)
        out, q = self.mono_mul_sum(m, rest)
        # mult(M, N + SR) = mult(M,N) + mult(M,SR) = R + S = (R + 0) + S -> merge
        p = trans(lem("Q_distr_l", M, N, SR),
                  trans(ap("plus_Q {} " + show(("mul", M, SR)), pr),
                        ap("plus_Q " + show(R_) + " {}", q)))
        one = sym(lem("Q_plus_0_r", R_))
        p = trans(p, ap("plus_Q {} " + show(sum_term(out)), one))
        merged, s = self.add_nf([r], out)
        return merged, trans(p, s)

    def mul_nf(self, A, B):
        SB = sum_term(B)
        if not A:
            return [], lem("Q_mult_0_l", SB)
        m, rest = A[0], A[1:]
        M, SR = mono_term(m), sum_term(rest)
        x1, p1 = self.mono_mul_sum(m, B)
        x2, p2 = self.mul_nf(rest, B)
        p = trans(lem("Q_distr_r", M, SR, SB),
                  trans(ap("plus_Q {} " + show(("mul", SR, SB)), p1),
                        ap("plus_Q " + show(sum_term(x1)) + " {}", p2)))
        out, q = self.add_nf(x1, x2)
        return out, trans(p, q)

    def norm(self, t):
        k = t[0]
        if k == "zero":
            return [], None
        if k == "one":
            return [(1, ())], sym(lem("Q_plus_0_r", R["one"]))
        if k in ("atom", "inv"):
            a = ("mul", t, ("one",))
            return [(1, (t,))], sym(trans(lem("Q_plus_0_r", a), lem("Q_mult_1_r", t)))
        if k == "neg":
            A, p = self.norm(t[1])
            B, q = self.neg_nf(A)
            return B, trans(ap("neg_Q {}", p), q)
        A, p = self.norm(t[1])
        B, q = self.norm(t[2])
        SA = sum_term(A)
        op = "plus_Q" if k == "add" else "mult_Q"
        cong = trans(ap(op + " {} " + show(t[2]), p), ap(op + " " + show(SA) + " {}", q))
        C, r = (self.add_nf if k == "add" else self.mul_nf)(A, B)
        return C, trans(cong, r)

PREAMBLE = """\
theorem Q_neg_neg (x : Q) : neg_Q (neg_Q x) = x := group_inv_inv.{0} isabgroup_plus_Q.toIsGroup x
theorem Q_neg_zero : neg_Q zero_Q = zero_Q := group_inv_unit.{0} isabgroup_plus_Q.toIsGroup
theorem Q_neg_plus (x y : Q) : neg_Q (plus_Q x y) = plus_Q (neg_Q x) (neg_Q y) :=
  abgroup_inv_op.{0} isabgroup_plus_Q x y
theorem Q_mult_0_r (x : Q) : mult_Q x zero_Q = zero_Q :=
  ring_mult_0_r.{0} iscommutativering_Q.toIsRing x
theorem Q_mult_neg_r (x y : Q) : mult_Q x (neg_Q y) = neg_Q (mult_Q x y) :=
  ring_neg_mult_r.{0} iscommutativering_Q.toIsRing x y
"""

def main():
    out = ["module RingPaths", "",
           "import Foundations.Prelude", "import Numbers.Rationals", "import Numbers.RationalsRing",
           "import Numbers.RationalsField", "import Hierarchy.Monoid", "import Hierarchy.Group",
           "import Hierarchy.Ring", "", PREAMBLE]
    stats = []
    for line in open(sys.argv[1]):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        name, vs, eq = [s.strip() for s in line.split(":", 2)]
        lhs_s, rhs_s = eq.split("=")
        lhs, rhs = parse(lhs_s), parse(rhs_s)
        vars_ = vs.split()
        nonzero = {}
        binders = [f"({v} : Q)" for v in vars_ if not v.startswith("!")]
        for v in vars_:
            if v.startswith("!"):
                t = show(parse(v[1:]))
                nonzero[t] = f"ne{len(nonzero)}"
                binders.append(f"(ne{len(nonzero) - 1} : {t} = zero_Q -> Empty)")
        ctx = Ctx(nonzero)
        A, p = ctx.norm(lhs)
        B, q = ctx.norm(rhs)
        if A != B:
            stats.append((name, "not closed", 0))
            print(f"# {name}: not closed; normal forms differ", file=sys.stderr)
            continue
        proof = trans(p, sym(q)) or f"<i> {show(lhs)}"
        out.append(f"theorem {name} {' '.join(binders)} :\n    {show(lhs)} = {show(rhs)} :=\n  {proof}\n")
        stats.append((name, "closed", len(proof)))
    print("\n".join(out))
    for name, st, n in stats:
        print(f"# {name}\t{st}\t{n}", file=sys.stderr)

if __name__ == "__main__":
    main()
